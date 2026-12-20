"""Queries about one immutable export. Offsets into the editor body are in characters.

A claim belongs to the *checked program* and the text up to its insertion point.
The cursor view lists facts with their source locations. It is not a solver state.
"""
import hashlib
import json
import re
import time
from concurrent.futures import ThreadPoolExecutor

import verus_reader as reader

TABLES = """
CREATE TABLE IF NOT EXISTS claim(
    object TEXT, version INTEGER, check_key TEXT, prefix TEXT, at INTEGER, after TEXT,
    text TEXT, answer TEXT, message TEXT, seconds REAL, by TEXT, at_time REAL, strategy TEXT
);
CREATE INDEX IF NOT EXISTS claim_for_object ON claim(object,version);
CREATE TABLE IF NOT EXISTS removable(
    check_key TEXT, body_hash TEXT, start INTEGER, end INTEGER, text TEXT, seconds REAL,
    passed INTEGER, PRIMARY KEY(check_key, body_hash, start, end)
);
"""

def _hash(text):
    return hashlib.sha256(text.encode()).hexdigest()


def _expression(text):
    """Accept a single expression. It cannot end the containing assertion or add statements."""
    from store import Refused
    if not isinstance(text, str) or not text.strip():
        raise Refused('Enter an expression.')
    if reader.code_only(text) != text or re.search(r'''[;{}#"']|\b(?:admit|assume)\b''', text):
        raise Refused('Enter one expression without comments, attributes or statements.')
    stack = []
    for c in text:
        if c in '([':
            stack.append(c)
        if c in ')]' and (not stack or stack.pop() != {')': '(', ']': '['}[c]):
            raise Refused('Unmatched closing bracket in the expression.')
    if stack:
        raise Refused('Unmatched opening bracket in the expression.')
    return text.strip()


def _cursor(body, at):
    """Snap to the last statement boundary inside the braces. Skip array lengths and comments."""
    code = reader.code_only(body)
    start, stop = code.find('{'), code.rfind('}')
    cursor = start + 1
    depth = 0
    for i in range(cursor, min(stop, at)):
        c = code[i]
        depth += (c in '([') - (c in ')]')
        if not depth and c in ';{}' and not (c == '}' and re.match(r'\s*else\b', code[i+1:])):
            cursor = i + 1
    return cursor, body[:cursor].rsplit('\n', 1)[-1].strip()


def _success(code, out, name):
    """Require Verus's verdict on the requested function, even for a partial run."""
    if code != 0:
        return False
    try:
        data = json.loads(out)
        summary = data['verification-results']
        modules = data['times-ms']['smt']['smt-run-module-times']
        matched = [f for m in modules for f in m['function-breakdown']
                   if f['function'].removeprefix(reader.CRATE + '::') == name]
        # The time breakdown also lists skipped functions as successful with zero cost.
        checked = any(f['time-micros'] or f['rlimit'] for f in matched)
        return bool(summary['verified'] and summary['errors'] == 0 and checked and all(f['success'] for f in matched))
    except (KeyError, ValueError, TypeError):
        return False


def _aliases(target, text):
    """A macro's let names denote values at entry or return, not locals in the body."""
    aliases = {}
    sections = [(m.start(), m[1]) for m in re.finditer(r'\bon\s+(entry|return)\s*\{', reader.code_only(text))]
    for c in target['clauses']:
        if c['role'] != 'let':
            continue
        a, b = c['start'], c['end']
        binding = re.match(r'\s*let\s+(\w+)\s*=\s*(.*)', text[a:b], re.S)
        if binding:
            when = next((name for pos, name in reversed(sections) if pos < a), 'entry')
            aliases[binding[1]] = dict(text=binding[2], when=when, start=a, end=b)
    return aliases


def _call_facts(call, target, text, caller):
    """Show a postcondition in the caller's names, retaining its exact source for inspection."""
    scope = target.get('scope', [])
    params = [r['name'] for r in scope if r['kind'] == 'param']
    args = call.get('args', [])
    mapping = dict(zip(params, args)) if len(params) == len(args) else {}
    result = next((r['name'] for r in scope if r['kind'] == 'result'), None)
    expression = caller[call['start']:call['end']]
    if result:
        # A result binder may share its name with an unrelated caller local.
        # self.size() - suffix.len() does not bind self.size() to n.
        mapping[result] = call.get('result') or expression
    aliases = _aliases(target, text)
    for c in target['clauses']:
        if c['role'] != 'ensures':
            continue
        a, b = c['expr']
        original = text[a:b]
        # Avoid capture in quantified expressions and replacing identifiers in field names.
        def actual(m):
            value = mapping.get(m[0])
            if not value or value == m[0]:
                return m[0]
            return value if re.fullmatch(r'\w+', value) else f'({value})'
        displayed = (original if '|' in original or re.search(r'\blet\b', original)
                     else re.sub(r'(?<![.:])\b[A-Za-z_]\w*\b', actual, original))
        yield {'from': 'ensures of ' + target['name'], 'text': displayed, 'original': original,
               'object': call['object'], 'start': a, 'end': b, 'call': [call['start'], call['end']],
               'arguments': mapping, 'when': 'call', 'expression': expression, 'aliases': aliases}


def _literal(reduction, expr):
    """Only accept closed scalar and flat sequence literals from Verus's simplifier."""
    scalar = r'(?:-?\d+|true|false)'
    if re.fullmatch(scalar, reduction):
        return reduction
    seq = re.fullmatch(r'array_view\(\[((?:' + scalar + r'(?:,\s*' + scalar + r')*)?)\]\)', reduction)
    if seq:
        vals = seq[1]
        # Display SHA-256 words and bytes in FIPS notation, still as a Verus expression.
        width = 8 if re.match(r'sha256\s*\(', expr) else 2 if re.match(r'digest\s*\(', expr) else None
        if width and vals and re.fullmatch(r'[\d,\s]+', vals):
            vals = ', '.join(f'0x{int(x):0{width}x}' for x in vals.split(','))
        return f'seq![{vals}]'
    return None


def _proof_ranges(obj, piece):
    """VIR spans point into the item. The editor applies removals to its body only."""
    offset = len(piece['statement'])
    body = piece['body']
    ranges = set()
    for a, b, kind in obj.get('ghost', ()):
        if kind not in ('proof block', 'assert', 'lemma call', 'reveal'):
            continue
        a, b = a-offset, b-offset
        if 0 < a < b < len(body):
            if body[b:b+1] == ';':
                b += 1
            ranges.add((a, b))
    # Some versions of VIR lower a reveal into a fuel directive without a source span.
    code = reader.code_only(body)
    for match in re.finditer(r'\breveal(?:_with_fuel)?\s*\(', code):
        end = reader.closing(body, match.end()-1)
        semi = re.match(r'\s*;', code[end:])
        if semi:
            ranges.add((match.start(), end + semi.end()))
    return sorted(ranges)


class ProofQueries:
    def _point(self, object, at, n):
        from store import Refused
        if not self.resolve(n):
            raise Refused('Verus could not read this version.')
        objects = self.objects(n)
        pieces = {p['object']: p for p in self.pieces(n) if p['object']}
        if object not in objects or not pieces.get(object, {}).get('body'):
            raise Refused('This item has no body, so it has no program point to assert at.')
        at, after = _cursor(pieces[object]['body'], at)
        return objects, pieces, at, after

    def context(self, object, at, n=None):
        """Source facts on the path to this cursor, with postconditions linked back to their owner."""
        n = n or self.latest
        objects, pieces, at, after = self._point(object, at, n)
        here, piece = objects[object], pieces[object]
        pos = len(piece['statement']) + at
        text = piece['statement'] + piece['body']
        bindings, facts = {}, []
        aliases = _aliases(here, text)
        for c in here['clauses']:
            if c['role'] == 'requires':
                a, b = c['expr']
                facts.append({'text': text[a:b], 'from': 'requires', 'object': object, 'start': a, 'end': b,
                              'when': 'entry', 'aliases': {k: v for k, v in aliases.items() if v['when'] == 'entry'}})
        for row in here.get('scope', []):
            if not row['lo'] <= pos < row['hi']:
                continue
            kind = row['kind']
            if kind in ('param', 'local'):
                bindings[row['name']] = {k: row[k] for k in ('name','kind','type','mode','start','end') if k in row}
            elif kind == 'call':
                target = row.get('object')
                if target in objects and target in pieces:
                    callee = pieces[target]
                    facts.extend(_call_facts(row, objects[target], callee['statement'] + callee['body'], text))
            elif kind in ('if', 'else', 'loop invariant', 'assert'):
                a, b = row['start'], row['end']
                expr = text[a:b]
                facts.append({'text': f'!({expr})' if kind == 'else' else expr, 'from': kind,
                              'object': object, 'start': a, 'end': b})
        return dict(version=n, at=at, after=after, bindings=list(bindings.values()), facts=facts)

    def holds(self, object, at, claim, n=None, by=None, person='reader'):
        """Ask Verus both polarities at the same program point on two copies of one export."""
        from store import Refused
        if by not in (None, 'compute', 'bit_vector', 'nonlinear_arith'):
            raise Refused('Choose compute, bit_vector, nonlinear_arith or no proof strategy.')
        n = n or self.latest
        start_time = time.monotonic()
        claim = _expression(claim)
        objects, pieces, at, after = self._point(object, at, n)
        o, p = objects[object], pieces[object]
        start = self.offset(n, object, len(p['statement']) + at)
        exported = self.export(n)
        strategy = f' by ({by})' if by else ''
        def ask(text):
            said = f' assert({text}){strategy};'
            source = exported[:start] + said + exported[start:]
            code, out, err, _ = self.verify(source, '--time-expanded', '--multiple-errors', '9',
                                            '--verify-root', '--verify-function', o['name'])
            if _success(code, out, o['name']):
                return None
            messages = self.messages(err, source)
            mine = [m['text'] for m in messages if start <= m['at'] < start+len(said)]
            if code == 1 and mine and all(m in ('assertion failed', 'expression simplifies to false',
                                                '`bit_vector` assertion not satisfied') for m in mine):
                return mine[0]
            # A syntax error, timeout or failure elsewhere is not proof of the other polarity.
            raise Refused((mine or [m['text'] for m in messages] or ['Verus returned no result for this assertion.'])[0])
        with ThreadPoolExecutor(2) as pool:
            pos, neg = pool.map(ask, (claim, f'!({claim})'))
        answer = ('unreachable' if pos is None and neg is None else 'true' if pos is None else
                  'false' if neg is None else 'unproved')
        seconds, when = time.monotonic() - start_time, time.time()
        message = pos if answer == 'unproved' else None
        prefix = _hash(p['statement'] + p['body'][:at])
        self.write('INSERT INTO claim VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)', object, n, o['check'], prefix,
                   at, after, claim, answer, message, seconds, person, when, by)
        return dict(version=n, object=object, at=at, after=after, claim=claim, check_key=o['check'],
                    answer=answer, message=message, seconds=seconds, by=person, at_time=when, strategy=by)

    def claimed_ids(self):
        return {r['object'] for r in self.rows('SELECT DISTINCT object FROM claim')}

    def claims(self, object, n=None):
        n = n or self.latest
        rows = self.rows('SELECT * FROM claim WHERE object=? AND version<=? ORDER BY at_time', object, n)
        if not rows:
            return []
        now = self.rows('SELECT record FROM meaning WHERE version=? AND object=?', n, object)
        key = json.loads(now[0]['record'])['check'] if now else None
        piece = self.rows('SELECT statement,body FROM piece WHERE version=? AND object=?', n, object)
        out = []
        for row in rows:
            item = dict(row)
            prefix = item.pop('prefix')
            item['claim'] = item['text']
            item['stale'] = (key != item['check_key'] or not piece or
                             _hash(piece[0]['statement'] + piece[0]['body'][:item['at']]) != prefix)
            out.append(item)
        return out

    def evaluate(self, expr, n=None):
        """Read a candidate literal from Verus, then independently check the equality by computation.

        Only a successful second run can supply a value. The first run's partial simplification,
        a failed check or a timed-out interpreter yields the Verus diagnostic instead.
        """
        from store import Refused
        expr = _expression(expr)
        n = n or self.latest
        source = self.export(n)
        name = '__notebook_evaluate'
        helper = '__notebook_observe'
        def compute(test):
            trial = source + f'''
verus! {{
spec fn {helper}<T>(v:T) -> bool {{ v == arbitrary::<T>() }}
proof fn {name}() {{ assert({test}) by (compute_only); }}
}}
'''
            code, out, err, _ = self.verify(trial, '--rlimit', '5', '--time-expanded',
                                            '--verify-root', '--verify-function', name)
            messages = self.messages(err, trial)
            message = messages[0]['text'] if messages else 'Verus returned no result for this expression.'
            return _success(code, out, name), message

        _, diagnostic = compute(f'{helper}(({expr}))')
        reduced = re.search(r'instead got: (.*) == arbitrary\(\)$', diagnostic)
        value = _literal(reduced[1], expr) if reduced else None
        if value is None:
            raise Refused(diagnostic)
        ok, message = compute(f'({expr}) == {value}')
        if not ok:
            raise Refused(message)
        return dict(version=n, value=value, by='compute_only')

    def scan_removable(self, n, stop=lambda: False):
        """Check each deletion separately, at idle priority. Cache both outcomes, never a cancellation."""
        if n != self.latest or stop() or not self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']:
            return False
        states, _ = self.states(n)
        objects, source, changed = self.objects(n), self.export(n), False
        for piece in self.pieces(n):
            i = piece['object']
            if states.get(i) not in ('proved', 'assumes') or not piece['body']:
                continue
            o = objects[i]
            key, body_hash = o['check'], _hash(piece['body'])
            known = {(r['start'], r['end']) for r in self.rows(
                'SELECT start,end FROM removable WHERE check_key=? AND body_hash=?', key, body_hash)}
            for a, b in _proof_ranges(o, piece):
                if (a, b) in known:
                    continue
                if n != self.latest or stop():
                    return changed
                start = self.offset(n, i, len(piece['statement']) + a)
                end = self.offset(n, i, len(piece['statement']) + b)
                when = time.monotonic()
                code, out, _, _ = self.verify(source[:start] + source[end:], '--time-expanded',
                                               '--verify-root', '--verify-function', o['name'])
                if n != self.latest or stop() or code not in (0, 1):
                    return changed
                passed = _success(code, out, o['name'])
                self.write('INSERT OR REPLACE INTO removable VALUES(?,?,?,?,?,?,?)',
                           key, body_hash, a, b, piece['body'][a:b], time.monotonic()-when, passed)
                changed |= passed
        return changed

    def removable(self, n, objects):
        """Attach spans to document objects and count distinct affected lines, including nested proof blocks once."""
        for item in objects.values():
            if 'body' in item:
                item['removable'] = []
        if not self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']:
            return 0
        rows = self.rows('SELECT check_key,body_hash,start,end FROM removable WHERE passed=1')
        if not rows:
            return 0
        by_key = {}
        for row in rows:
            by_key.setdefault((row['check_key'], row['body_hash']), []).append([row['start'], row['end']])
        lines = set()
        for i, o in self.objects(n).items():
            if i not in objects or not (body := objects[i].get('body')):
                continue
            found = sorted(by_key.get((o['check'], _hash(body)), []))
            objects[i]['removable'] = found
            for a, b in found:
                lines.update((i, line) for line in range(body.count('\n', 0, a), body.count('\n', 0, b)+1))
        return len(lines)
