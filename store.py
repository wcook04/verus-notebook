"""Verified code as linked objects in SQLite. The .rs file is an export.

Every function, definition, property, assumption and passage of the standard is an object with a permanent id. An edit makes a new
version. A check result belongs to everything the check depended on (the body, the statement, and all it can see of what it uses), so it
can't outlive any of them. There is no session: each check is a fresh Verus process on the text exported from one version.
"""
import contextlib, hashlib, json, os, re, secrets, signal, sqlite3, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import cheats
import agents, evidence, history, nodes, proof_queries, requirements, verification
import verus_reader as reader

TABLES = """
CREATE TABLE IF NOT EXISTS version(n INTEGER PRIMARY KEY, at REAL, by TEXT, why TEXT, document TEXT, resolved INTEGER DEFAULT 0, problem TEXT);
CREATE TABLE IF NOT EXISTS piece(version INTEGER, position INTEGER, object TEXT, statement TEXT, body TEXT, PRIMARY KEY(version, position));
CREATE TABLE IF NOT EXISTS meaning(version INTEGER, object TEXT, name TEXT, record TEXT, PRIMARY KEY(version, object));
CREATE TABLE IF NOT EXISTS result(key TEXT PRIMARY KEY, passed INTEGER, messages TEXT, at REAL);
CREATE TABLE IF NOT EXISTS probed(key TEXT PRIMARY KEY, hollow TEXT, skipped TEXT, at REAL);
CREATE TABLE IF NOT EXISTS tried(key TEXT PRIMARY KEY, examples TEXT, at REAL);
CREATE TABLE IF NOT EXISTS reading(object TEXT, saw TEXT, meaning TEXT, person TEXT, at REAL, version INTEGER);
CREATE TABLE IF NOT EXISTS proposal(id TEXT PRIMARY KEY, version INTEGER, object TEXT, field TEXT, text TEXT, by TEXT, why TEXT, at REAL, outcome TEXT, report TEXT);
CREATE TABLE IF NOT EXISTS decision(proposal TEXT PRIMARY KEY, version INTEGER, by TEXT, at REAL);
CREATE TABLE IF NOT EXISTS note(id TEXT PRIMARY KEY, object TEXT, clause TEXT, passage TEXT, phrase INTEGER,
    start INTEGER, end INTEGER, text TEXT, by TEXT, at REAL, meaning TEXT, quote TEXT);
CREATE TABLE IF NOT EXISTS examined(key TEXT PRIMARY KEY, findings TEXT);
CREATE TABLE IF NOT EXISTS working(object TEXT PRIMARY KEY, by TEXT, doing TEXT, at REAL);
"""
# A trait's own method has no body: it says what is promised and there is nothing to prove, so it counts as a definition.
KIND = {'theorem': 'lemma'}
# Only this exact pair from the previous release can be replaced by the new example.
PREVIOUS_SOURCE = 'afba8d76641f25bfb5c43e382c45b5c9a79c9ff42643e9917f04b0b35307cc26'
PREVIOUS_DOCUMENT = '440be0cbe86a6208618bca7e71b7ac489b708147a3c6dc4b63fe6e76625e29e6'
CHECKED = ('lemma', 'function')


class Refused(Exception):
    """An edit that can't be applied, with a sentence for the person who made it."""


def digest(*parts):
    return hashlib.sha256('\0'.join(map(str, parts)).encode()).hexdigest()[:24]


def lines_of(code):
    return ' '.join(re.sub(r'//[^\n]*', '', code).split())


OUT_OF_TIME = 'Resource limit (rlimit) exceeded.'
CRASHED, UNCLEAR = 'Verus terminated abnormally and returned no result.', 'Verus returned no verification result for this item.'


def layout(piece):
    """Map visible character positions back to the original source without disturbing blank lines."""
    code = piece['statement'] + piece['body']
    indent = piece.get('indent', 0)
    if not indent: return code, []
    flush = set(json.loads(piece.get('flush') or '[]'))
    lines, starts, cursor = [], [], 0
    for number, line in enumerate(code.split('\n')):
        if number not in flush and line:
            starts.append(cursor)
            lines.append(' ' * indent + line)
        else: lines.append(line)
        cursor += len(line) + 1
    return '\n'.join(lines), starts


def cut(source, record, object_id, ids):
    """One editable member, plus a converter from source offsets to its displayed coordinates."""
    start = record['start']
    split, end = record['body'] or (record['end'], record['end'])
    indent = record.get('indent', 0)
    removed, flush, lines, at = [], [], [], start
    for number, line in enumerate(source[start:end].split('\n')):
        if indent and line.startswith(' ' * indent) and len(line) > indent:
            removed.append(at)
            lines.append(line[indent:])
        else:
            lines.append(line)
            if indent and line: flush.append(number)
        at += len(line) + 1

    def rel(x):
        if x is None: return None
        return x - start - sum(min(indent, x - a) for a in removed if a < x)

    def project(node, base=0):
        if isinstance(node, list): return [project(c, base) for c in node]
        if not isinstance(node, dict): return node
        row = {}
        for k, v in node.items():
            if k in ('start', 'end', 'lo', 'hi', 'label') and type(v) is int:
                row[k] = rel(v) - base
            elif k == 'object' and isinstance(v, str): row[k] = ids.get(v)
            elif k == 'uses': row[k] = [ids[x] for x in v if x in ids]
            elif k == 'expr' and isinstance(v, (list,tuple)): row[k] = [rel(a) - base for a in v]
            elif k == 'ast' and 'role' in node: row[k] = project(v, rel(node['start']))
            else: row[k] = project(v, base)
        return row

    text = '\n'.join(lines)
    part = dict(object=object_id, statement=text[:rel(split)], body=text[rel(split):], indent=indent, flush=json.dumps(flush))
    assert layout(part)[0] == source[start:end], record['name']
    meta = {k: project(record[k]) for k in ('mode','item','attrs','visibility','owner','trusted','refs','ast','scope','clauses') if k in record}
    meta['ghost'] = [[rel(a), rel(b), kind] for a, b, kind in record.get('ghost', ())]
    meta['indent'] = indent
    if record.get('container_end', end) and record.get('container_end', end) > end:
        meta['whole'] = source[start:record['container_end']]
    return part, meta


class Store(proof_queries.ProofQueries, nodes.NodeEdits, history.History):
    def __init__(self, path, verus, changed=lambda: None, runner=None):
        self.whole = set()  # texts Verus has checked from end to end since this program started
        self.runner = runner  # runs the real code on examples (sha256/run/examples.py); without one, nothing is tried
        self.lock, self.verus, self.changed, self.running = threading.RLock(), verus, changed, set()
        self.db = sqlite3.connect(path, check_same_thread=False)
        self.db.row_factory = sqlite3.Row
        self.db.executescript(TABLES + verification.SCHEMA + proof_queries.TABLES + nodes.TABLES + history.TABLES + evidence.TABLES)
        agents.setup(self)
        columns = {r['name'] for r in self.rows('PRAGMA table_info(piece)')}
        if 'indent' not in columns:
            self.db.executescript("ALTER TABLE piece ADD COLUMN indent INTEGER DEFAULT 0; ALTER TABLE piece ADD COLUMN flush TEXT DEFAULT '[]';")
        self.tool = digest(Path(verus).resolve(), reader.__doc__, 3)

    def rows(self, sql, *args):
        with self.lock: return self.db.execute(sql, args).fetchall()

    def write(self, sql, *args):
        with self.lock, self.db: self.db.execute(sql, args)

    # text

    @property
    def latest(self):
        return self.rows('SELECT max(n) n FROM version')[0]['n'] or 0

    def pieces(self, n):
        return [dict(r) for r in self.rows('SELECT * FROM piece WHERE version=? ORDER BY position', n)]

    def export(self, n=None):
        """The .rs file for one version: every piece, in order, byte for byte."""
        return self.render(self.pieces(n or self.latest))

    @staticmethod
    def render(pieces):
        return ''.join(layout(p)[0] for p in pieces)

    def offset(self, n, object, at):
        pos = 0
        for p in self.pieces(n):
            code, starts = layout(p)
            if p['object'] == object:
                return pos + at + p['indent'] * sum(x <= at for x in starts)
            pos += len(code)
        raise Refused('This version contains no such item.')

    def locate(self, n, absolute):
        pos = 0
        for p in self.pieces(n):
            code, starts = layout(p)
            if pos <= absolute < pos + len(code):
                x = absolute - pos
                for a in starts:
                    if x <= a: break
                    x -= min(x - a, p['indent'])
                return p['object'], x
            pos += len(code)
        return None, None

    def insert_pieces(self, n, pieces):
        self.db.executemany('INSERT INTO piece VALUES(?,?,?,?,?,?,?)', [
            (n, k, p['object'], p['statement'], p['body'], p.get('indent', 0), p.get('flush', '[]'))
            for k, p in enumerate(pieces)])

    def document(self, n=None):
        return json.loads(self.rows('SELECT document FROM version WHERE n=?', n or self.latest)[0]['document'])

    @staticmethod
    def _same_code(a, b):
        # Version numbers differ after an undo. Cell identities and layout must agree.
        fields = ('object', 'statement', 'body', 'indent', 'flush')
        return len(a) == len(b) and all(x.get(k) == y.get(k) for x, y in zip(a, b) for k in fields)

    def save(self, pieces, document, by, why, *, copy_of=None):
        with self.lock, self.db:
            n = self.latest + 1
            if n > 1: self.record_states(n - 1)
            self.db.execute('INSERT INTO version(n, at, by, why, document) VALUES(?,?,?,?,?)', (n, time.time(), by, why, json.dumps(document)))
            self.insert_pieces(n, pieces)
            if copy_of is not None:
                # Identical code must not briefly lose its source-bound evidence on a restore
                # or a passage edit. An unreadable or legacy version still needs the reader.
                if not self._same_code(pieces, self.pieces(copy_of)): raise Refused('The copied code has changed.')
                ready = self.rows('SELECT 1 FROM version WHERE n=? AND resolved AND problem IS NULL', copy_of)
                items = self.objects(copy_of) if ready else {}
                if items and all('mode' in o for o in items.values()):
                    self.db.execute('INSERT INTO meaning SELECT ?, object, name, record FROM meaning WHERE version=?', (n, copy_of))
                    self.db.execute('UPDATE version SET resolved=1 WHERE n=?', (n,))
        return n

    def start(self, source, document, by='import'):
        """Import only after Verus can read the file. Verification is a separate step."""
        return self._import([dict(object=None, statement=source, body='')], document, by, 'imported')

    def _import(self, pieces, document, by, why):
        base = self.latest
        source = self.render(pieces)
        records, errors = self._read(source)
        if records is None:
            raise Refused(errors[0]['text'] if errors else 'The import was cancelled.')
        with self.lock, self.db:
            if self.latest != base: raise Refused('The notebook changed during import.')
            n = base + 1
            prepared, meanings, problem = self._partition(n, source, pieces, records)
            if problem: raise Refused(problem['text'])
            if base: self.record_states(base)
            self.db.execute('INSERT INTO version(n, at, by, why, document) VALUES(?,?,?,?,?)',
                            (n, time.time(), by, why, json.dumps(document)))
            self._store_records(n, prepared, meanings)
            assert self.export(n) == source
            self._seed_notes(n)
        return n

    # meaning

    def _read(self, source):
        code, _, err, tree = self.verify(source, '--no-verify')
        if tree is not None: return reader.records(tree, source, 'subject.rs'), None
        if code == -signal.SIGTERM: return None, None
        found = self.messages(err, source)
        # Prefer a syntax error to the cascade of missing names that it causes.
        found = [m for m in found if not m['code']] or found
        return None, found or [dict(at=None, text=err.strip()[:400] or 'Verus terminated without a message.')]

    def resolve(self, n, records=None):
        """Read an existing edit. An unreadable edit stays in history with its diagnostics."""
        if self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']: return True
        previous = self.pieces(n)
        source = self.render(previous)
        if records is None:
            records, errors = self._read(source)
            if records is None:
                if errors: self.write('UPDATE version SET problem=? WHERE n=?', json.dumps(errors), n)
                return False
        pieces, meanings, problem = self._partition(n, source, previous, records)
        if problem:
            self.write('UPDATE version SET problem=? WHERE n=?', json.dumps([problem]), n)
            return False
        with self.lock, self.db:
            self.db.execute('DELETE FROM piece WHERE version=?', (n,))
            self._store_records(n, pieces, meanings)
        return True

    def _partition(self, n, source, previous, records):
        """Build a complete version off-database, carrying IDs across renames and imports."""
        held, at = [], 0
        for p in previous:
            size = len(layout(p)[0])
            if p['object']: held.append((at, at + size, p['object']))
            at += size
        before = {r['name']: r['object'] for r in self.rows('SELECT name, object FROM meaning WHERE version=(SELECT max(version) FROM meaning WHERE version<?)', n)}
        ids, taken = {}, set()
        for r in records:  # the same name first, then the same place in the text (a rename), then a new id
            if (i := before.get(r['name'])) and i not in taken: ids[r['name']] = i; taken.add(i)
        for r in records:
            if r['name'] in ids: continue
            i = next((o for a, b, o in held if a <= r['start'] < b and o not in taken), None)
            if not i:
                i, suffix = digest(r['name'])[:8], 0
                while i in taken or i in before.values():
                    suffix += 1
                    i = digest(r['name'], suffix)[:8]
            ids[r['name']] = i; taken.add(i)
        pieces, at, had, metadata = [], 0, {o for _, _, o in held}, {}
        for r in records:
            end = (r['body'] or [0, r['end']])[1]
            if r['start'] < at:  # written inside another object's text
                if ids[r['name']] not in had: continue
                return None, None, dict(at=at - 1, text=f"The text of this item contains the definition of {r['name']}.", code=None)
            pieces.append(dict(object=None, statement=source[at:r['start']], body=''))
            piece, metadata[r['name']] = cut(source, r, ids[r['name']], ids)
            pieces.append(piece)
            at = end
        pieces.append(dict(object=None, statement=source[at:], body=''))
        assert self.render(pieces) == source
        for name, expansion in cheats.expand(source).items():
            if name in metadata: metadata[name]['expanded'] = expansion
        around = digest(self.tool, *[lines_of(p['statement']) for p in pieces if not p['object']])
        meanings = []
        for r in records:
            if r['name'] not in metadata: continue
            words = [r['text'][:0]] + [c['words'] for c in r['clauses']] + re.findall(r'///[^\n]*', source[r['start']:r['end']])
            keep = dict(name=r['name'], kind='assumption' if r['status'] == 'assumed' else 'definition' if r['kind'] == 'function' and not r['body'] else KIND.get(r['kind'], r['kind']), path=r['path'],
                        meaning=r['id'], own=r['own'], words=digest(*words), check=digest(around, r['check'], *(c['key'] for c in r['clauses'])), gap=r['status'] == 'gap',
                        uses=[ids[u] for u in r['uses']], calls=[ids[u] for u in r['calls']], assumes=[ids[u] for u in r['assumes']],
                        **metadata[r['name']])
            meanings.append((n, ids[r['name']], r['name'], json.dumps(keep)))
        return pieces, meanings, None

    def _store_records(self, n, pieces, meanings):
        self.insert_pieces(n, pieces)
        self.db.executemany('INSERT OR REPLACE INTO meaning VALUES(?,?,?,?)', meanings)
        self.db.execute('UPDATE version SET resolved=1 WHERE n=?', (n,))

    def objects(self, n=None):
        """What each object says in version n, or in the last version Verus could read."""
        rows = self.rows('SELECT object, record FROM meaning WHERE version=(SELECT max(version) FROM meaning WHERE version<=?)', n or self.latest)
        return {r['object']: json.loads(r['record']) for r in rows}

    # checking

    def verify(self, source, *extra, logs=None):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / 'subject.rs'; file.write_text(source)
            mine = []
            def started(p): mine.append(p); self.running.add(p)
            try: return reader.run(file, self.verus, *extra, '--error-format=json', started=started, logs=logs)
            finally: self.running.difference_update(mine)

    def stop_checks(self):
        for p in list(self.running):
            with contextlib.suppress(ProcessLookupError, PermissionError): os.killpg(p.pid, signal.SIGTERM)

    def messages(self, err, source):
        """Each error, where it is in the exported text, and the line it points at."""
        offset, out = [0], []
        for l in source.split('\n'): offset.append(offset[-1] + len(l) + 1)
        for line in err.split('\n'):
            if not line.startswith('{'): continue
            m = json.loads(line)
            if m.get('level') != 'error' or not m['spans']: continue
            spans = []
            for x in m['spans']:
                place = x
                while place['expansion']: place = place['expansion']['span']  # inside a macro: use where the macro was used
                if place['file_name'].endswith('subject.rs'):
                    spans.append(dict(at=offset[place['line_start'] - 1] + place['column_start'] - 1, end=offset[place['line_end'] - 1] + place['column_end'] - 1,
                                      label=x['label'], main=x['is_primary'], macro=place is not x))
            if not spans: continue
            main = next((s for s in spans if s['main']), spans[0])
            named = next((s['label'][6:].partition(':')[0] for s in spans if (s['label'] or '').startswith('note: ')), None)
            out.append(dict(places=[main['at']] + [s['at'] for s in spans], at=main['at'], end=main['end'], text=m['message'], code=(m.get('code') or {}).get('code'), named=named, macro=main['macro'],
                            points=[dict(at=s['at'], end=s['end'], label=s['label']) for s in spans if not s['macro']]))
        return out

    @staticmethod
    def shown(source, o, a, m, clause):
        if not m['macro']: return source[m['at']:m['end']]
        c = next((c for c in o['clauses'] if c['key'] == clause), None)
        return source[a + c['start']:a + c['end']] if c else ''

    def unanswered(self, n, code):
        """Verus was stopped by a newer edit, which needs no word. Or it crashed, or its report leaves something out, which do."""
        if code != -signal.SIGTERM: self.write('UPDATE version SET problem=? WHERE n=?', json.dumps([dict(at=None, text=CRASHED if code < 0 else UNCLEAR)]), n)

    def check(self, n, always=False):
        try: return self._check(n, always)
        finally: self.record_states(n)

    def _check(self, n, always=False):
        """Check version n. Only questions Verus has not already answered are asked, unless `always`."""
        if not self.resolve(n): return
        source, objects = self.export(n), self.objects(n)
        wanted = {i: o for i, o in objects.items() if o['kind'] in CHECKED + ('definition',)}
        if not always:
            known = {r['key'] for r in self.rows('SELECT key FROM result')}
            wanted = {i: o for i, o in wanted.items() if o['check'] not in known}
        if not wanted and not always: return
        extra = []
        if len(wanted) == 1 and not always:
            name = next(iter(wanted.values()))['path'].removeprefix(reader.CRATE + '::')
            extra = ['--verify-root', '--verify-function', objects[next(iter(wanted))]['name']]
        code, out, err, tree = verification.run(self, n, source, '--time-expanded', '--multiple-errors', '4', *extra)
        done = lambda text: re.search(r'"verified": (\d+)', text) and code in (0, 1)
        if extra and (not done(out) or 'could not find function' in err or 'more than one match' in err):
            code, out, err, tree = verification.run(self, n, source, '--time-expanded', '--multiple-errors', '4')
            extra = []
        if not done(out):
            return self.unanswered(n, code)
        self.write('UPDATE version SET problem=NULL WHERE n=?', n)
        ranges, bodies, at = {}, set(), 0
        for p in self.pieces(n):
            size = len(layout(p)[0])
            if p['object']: ranges[p['object']] = (at, at + size)
            if p['object'] and p['body']: bodies.add(p['object'])
            at += size
        # Verus names each function it rejects. A message only says where to look: a body that breaks a trait's promise is reported
        # at the trait, which is not what failed.
        verdict = {f['function'].removeprefix(reader.CRATE + '::'): f['success']
                   for m in json.loads(out)['times-ms']['smt']['smt-run-module-times'] for f in m['function-breakdown']}
        named = {o['name']: i for i, o in objects.items()}
        if any(not ok and name not in named for name, ok in verdict.items()): return self.unanswered(n, 1)
        rejected = {named[name] for name, ok in verdict.items() if not ok}
        found = {}
        for m in self.messages(err, source):
            touched = [i for x in m['places'] for i, (a, b) in ranges.items() if a <= x < b]
            owner = next((i for i in touched if i in rejected), None if rejected else next(iter(touched), None))
            if owner is None and rejected: continue  # the function it belongs to is marked below
            if owner is None: return self.unanswered(n, 1)
            a, _ = ranges[owner]; clause = m['named'] if any(c['key'] == m['named'] for c in objects[owner]['clauses']) else None
            for point in m['points']:
                clause = clause or next((c['key'] for c in objects[owner]['clauses'] if c['role'] == 'ensures' and self.offset(n, owner, c['start']) <= point['at'] < self.offset(n, owner, c['end'])), None)
            found.setdefault(owner, []).append(dict(clause=clause, text=m['text'], line=' '.join(self.shown(source, objects[owner], a, m, clause).split())[:300]))
        report = json.loads(out)
        for i, o in objects.items():
            for key in verification.failed_clauses(report, o['name']):
                if not any(c['role'] == 'ensures' and c['key'] == key for c in o['clauses']): continue
                if not any(m['clause'] == key for m in found.get(i, [])):
                    found.setdefault(i, []).append(dict(clause=key, text='postcondition not satisfied', line=''))
        for i in rejected: found.setdefault(i, [dict(clause=None, text='', line='')])
        if code != 0 and not found: return self.unanswered(n, 1)
        # Passing takes Verus's word for that very function.
        if any(i not in found and o['kind'] in CHECKED and i in bodies and not verdict.get(o['name']) for i, o in wanted.items()): return self.unanswered(n, 1)
        # Running out of time is not a rejection, and it can come from errors elsewhere in the file. Ask again, about this one alone.
        late = [i for i, ms in found.items() if all('rlimit' in m['text'] for m in ms)]
        alone = lambda i: verification.run(self, n, source, '--verify-root', '--verify-function', objects[i]['name'])[:2]
        with ThreadPoolExecutor(2) as pool: again = [(1, '')] * len(late) if extra else list(pool.map(alone, late))
        if lost := min((code for code, _ in again if code < 0), default=0): return self.unanswered(n, lost)
        for i, (code, out) in zip(late, again):
            if code == 0 and re.search(r'"verified": [1-9]', out): del found[i]
            else: found[i] = [dict(clause=None, text=OUT_OF_TIME, line='')]
        # Should Verus ever reject what a saved result says passed, the rejection stands.
        wanted.update({i: objects[i] for i in found if i not in late})
        with self.lock, self.db:
            for i, o in wanted.items():
                self.db.execute('INSERT OR REPLACE INTO result VALUES(?,?,?,?)', (o['check'], i not in found, json.dumps(found.get(i, [])), time.time()))
        if not extra: self.whole.add(digest(source))

    def confirm(self, n):
        """Saved results are only as good as the list of what each one depends on. So once nothing is waiting, put the whole text to
        Verus, unless that has been done: whatever it rejects loses its green. True if a mark changed."""
        if not self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved'] or digest(self.export(n)) in self.whole: return False
        before = self.states(n); self.check(n, always=True)
        return self.states(n) != before

    def try_out(self, n):
        changed = evidence.try_out(self, n)
        if changed: self.record_states(n)
        return changed

    def unprobed(self, n):
        """Contracts Verus accepts that nobody has yet asked whether they say anything."""
        states, known = self.states(n)[0], {r['key'] for r in self.rows('SELECT key FROM probed')}
        if not self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved'] or any(s in ('failed', 'recheck', 'refuted') for s in states.values()): return []
        return [i for i, o in self.objects(n).items() if o['kind'] in CHECKED + ('assumption',) and o['clauses'] and o['check'] not in known]

    def probe(self, n):
        """Ask Verus whether each contract says anything about the code (see cheats.py). Needs a version that verifies. True if it learnt something."""
        todo = self.unprobed(n)
        if not todo: return False
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / 'subject.rs'; file.write_text(self.export(n))
            # It asks Verus some hundred questions, which takes a minute on all of SHA-256. In a process of its own, the next edit stops it.
            p = subprocess.Popen([sys.executable, cheats.__file__, '--json', str(file)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                 env=dict(os.environ, VERUS=self.verus, TMPDIR=tmp), start_new_session=True)
            self.running.add(p)
            try: out, err = p.communicate()
            finally: self.running.discard(p)
            if p.returncode < 0: return False
            if p.returncode not in (0, 1, 2) or not out: raise RuntimeError(err)
            result = json.loads(out)
        return self._save_probe(n, result)

    def _save_probe(self, n, result):
        # The checker examines inherited postconditions too. Only it can say which
        # items it examined. A missing result must never be counted as a clean bill.
        if not result['accepted']: return False
        skipped = {x['name']: x['why'] for x in result['not_examined']}
        examined = set(result['examined'])
        with self.lock, self.db:
            for o in self.objects(n).values():
                if o['name'] not in examined and o['name'] not in skipped: continue
                findings = cheats.findings(result, o)
                found = [dict(clause=f['clause'], text=f['check'], detail=f['text'], line='')
                         for f in findings if f['kind'] == 'problem']
                self.db.execute('INSERT OR REPLACE INTO examined VALUES(?,?)', (o['check'], json.dumps(findings)))
                self.db.execute('INSERT OR REPLACE INTO probed VALUES(?,?,?,?)', (o['check'], json.dumps(found), skipped.get(o['name']), time.time()))
        self.record_states(n)
        return True

    def states(self, n=None):
        with self.lock: return self.states_now(n or self.latest)

    def states_now(self, n):
        """The one mark each object carries, worked out from results that fit version n exactly."""
        version = self.rows('SELECT resolved, problem FROM version WHERE n=?', n)[0]
        objects = self.objects(n)
        results = {r['key']: r for r in self.rows('SELECT * FROM result')}
        hollow = {r['key']: json.loads(r['hollow']) for r in self.rows('SELECT key, hollow FROM probed')}
        tried = {r['key']: json.loads(r['examples']) for r in self.rows('SELECT key, examples FROM tried')}
        own, messages = {}, {}
        for i, o in objects.items():
            r = results.get(o['check'])
            if o['kind'] == 'assumption':
                own[i] = 'assumed'
                if against := tried.get(o['check']): own[i] = 'refuted'; messages[i] = [dict(a, text='Counterexample: a run of the published function returns a value that does not satisfy this `ensures` clause.') for a in against]
            elif o['kind'] == 'type': own[i] = ''
            elif not r: own[i] = 'recheck'
            elif not r['passed']: 
                own[i] = 'failed'; messages[i] = json.loads(r['messages'])
                for a in tried.get(o['check'], []):
                    said = next((m for m in messages[i] if m['clause'] == a['clause']), None)
                    if said: said['example'] = a['example']
                    else: messages[i].append(dict(clause=a['clause'] if a['clause'] != 'returns' else None, text='', line='', example=a['example']))
            elif o['gap']: own[i] = 'assumed'; messages[i] = [dict(clause=None, text='The body contains an `assume` statement or `admit()`. Verus accepts these without proof, and `verus --no-cheating` rejects them.', line='')]
            else: own[i] = 'proved' if o['kind'] in CHECKED else ''
            if own[i] in ('proved', 'assumed') and not o['gap'] and hollow.get(o['check']): own[i] = 'hollow'; messages[i] = hollow[o['check']]
        if not version['resolved']:  # the text has moved on from the last version Verus could read
            edited, at = self.unread(n), 0
            problem = json.loads(version['problem']) if version['problem'] else None
            for i in edited: own[i] = 'recheck'
            if problem:
                for p in self.pieces(n):
                    size = len(layout(p)[0])
                    here = [m for m in problem if m['at'] is not None and at <= m['at'] < at + size]
                    if p['object'] in own and here:
                        own[p['object']] = 'failed'; messages[p['object']] = [dict(clause=None, text=m['text'], line='') for m in here]
                    at += size
        elif version['problem']:  # readable, but the check itself gave no answer
            for i in [i for i in own if own[i] == 'recheck']: messages[i] = [dict(clause=None, text=json.loads(version['problem'])[0]['text'], line='')]
        out = {}
        for i, o in objects.items():
            below = self.beneath(objects, i)
            # code may lean on a contract that promises too little, but nothing may lean on assumptions that contradict each other
            bad = [b for b in below if own[b] in ('failed', 'recheck', 'refuted') or own[b] == 'hollow' and objects[b]['kind'] == 'assumption']
            if own[i] in ('failed', 'recheck', 'assumed', 'refuted', 'hollow', ''): out[i] = own[i]
            elif any(own[b] == 'recheck' for b in bad): out[i] = 'recheck'
            elif bad:
                out[i] = 'blocked'; messages[i] = [dict(clause=None, text='Verified against the contracts of the functions it calls. One of them is not verified: ' + ', '.join(objects[b]['name'] for b in bad), line='', objects=bad)]
            else: out[i] = 'assumes' if o['assumes'] else 'proved'
        return out, messages

    def unread(self, n):
        """Objects whose text differs from the last version Verus could read, and everything that could be affected by them."""
        last = self.rows('SELECT max(version) v FROM meaning WHERE version<=?', n)[0]['v']
        old = {p['object']: p for p in self.pieces(last) if p['object']}; new = {p['object']: p for p in self.pieces(n) if p['object']}
        objects = self.objects(last)
        said = {i for i in old if i not in new or new[i]['statement'] != old[i]['statement']}
        around = [p['statement'] for p in self.pieces(last) if not p['object']] != [p['statement'] for p in self.pieces(n) if not p['object']]
        if around: return set(objects)
        done = {i for i in new if i in old and new[i]['body'] != old[i]['body']}
        return done | said | {i for i in objects if self.beneath(objects, i) & said}

    def beneath(self, objects, i):
        seen, todo = set(), [i]
        while todo:
            o = objects.get(todo.pop())
            for u in (o['uses'] + o['calls'] if o else []):
                if u not in seen and u != i and u in objects: seen.add(u); todo.append(u)
        return seen

    def affected(self, n, m):
        """Objects that mean something different in version m than in n, and checks that now take something different on trust."""
        a, b = self.objects(n), self.objects(m)
        trust = lambda all, o: sorted((x, all[x]['meaning'], all[x]['gap']) for x in o['assumes'] if x in all)
        edited = [i for i in b if i in a and a[i]['own'] != b[i]['own']]
        moved = [i for i in b if i in a and a[i]['own'] == b[i]['own'] and a[i]['meaning'] != b[i]['meaning']]
        weaker = [i for i in b if i in a and a[i]['meaning'] == b[i]['meaning'] and (trust(a, a[i]) != trust(b, b[i]) or a[i]['gap'] != b[i]['gap'])]
        return dict(edited=edited, moved=moved, trust=weaker, gone=[i for i in a if i not in b], new=[i for i in b if i not in a],
                    reworded=[i for i in b if i in a and a[i]['meaning'] == b[i]['meaning'] and a[i]['words'] != b[i]['words']])

    # edits

    def edited(self, object, field, text, n=None):
        """The pieces and document of version n with one object's text replaced."""
        n = n or self.latest
        if field not in ('body', 'statement', 'passage'): raise Refused('Unknown field.')
        pieces, document = self.pieces(n), self.document(n)
        if field == 'passage':
            for p in document['passages']:
                if p['id'] == object: p['text'] = text; return pieces, document
        else:
            for p in pieces:
                if p['object'] == object:
                    if field == 'body' and not p['body']: raise Refused('This item has no body.')
                    keep = re.search(r'\s*\Z', p['statement'])[0] if field == 'statement' else ''
                    p[field] = text.rstrip() + keep if field == 'statement' else text.strip()
                    return pieces, document
        raise Refused('This version contains no such item.')

    def edit(self, object, field, text, by, why=''):
        with self.lock:
            pieces, document = self.edited(object, field, text)
            # Rapid undo can return to exactly the last readable text while the
            # intervening edits are still pending. Keep object edits available then.
            last = self.rows('SELECT max(n) FROM version WHERE resolved')[0][0]
            same = last and self._same_code(pieces, self.pieces(last))
            n = self.save(pieces, document, by, why or f'edited the {field}', copy_of=last if same else None)
        self.stop_checks(); self.changed()
        return n

    def remove(self, object, by):
        """Take an object out. Refused while anything else uses it."""
        with self.lock: n, pieces, document = self.latest, self.pieces(self.latest), self.document(self.latest)
        objects = self.objects(n); o = objects.get(object)
        if not o: raise Refused('This version contains no such item.')
        users = [x['name'] for i, x in objects.items() if i != object and object in x['uses'] + x['calls']]
        if users: raise Refused(f"Cannot delete: referenced by {', '.join(users[:3])}{f' and {len(users) - 3} more' if len(users) > 3 else ''}.")
        i = next(k for k, p in enumerate(pieces) if p['object'] == object)
        if pieces[i]['statement'].lstrip().startswith('property!') and i + 1 < len(pieces):  # the macro's own closing brace lies after the body
            pieces[i + 1]['statement'] = re.sub(r'\A\s*\}', '', pieces[i + 1]['statement'])
        del pieces[i]
        if 0 < i < len(pieces):  # a verus! { } left with nothing in it goes too
            above, below = re.search(r'\n*verus! \{\s*\Z', pieces[i - 1]['statement']), re.match(r'\s*\}', pieces[i]['statement'])
            if above and below and not pieces[i - 1]['object'] and not pieces[i]['object']:
                pieces[i - 1]['statement'] = pieces[i - 1]['statement'][:above.start()]; pieces[i]['statement'] = pieces[i]['statement'][below.end():]
        source = self.render(pieces)
        if self.verify(source, '--no-verify')[3] is None: raise Refused('Cannot delete: the rest of the file does not compile without this item.')
        document['order'] = [b for b in document['order'] if b.get('object') != o['name']]
        with self.lock:
            if self.latest != n: raise Refused('The document changed while the rest was compiling. Delete the cell again.')
            n = self.save(pieces, document, by, f"removed {o['name']}")
        self.stop_checks(); self.resolve(n); self.changed()
        return n

    def go_to(self, n, by):
        """Return to an earlier version by making it the newest one. Nothing is lost."""
        with self.lock:
            if type(n) is not int or not 1 <= n <= self.latest: raise Refused('Unknown version.')
            new = self.save(self.pieces(n), self.document(n), by, f'went back to version {n}', copy_of=n)
        self.stop_checks(); self.changed()
        return new

    # people and agents

    def needs_person(self, object, field, n=None):
        o = self.objects(n).get(object)
        return field == 'passage' or not o or field == 'statement' and o['kind'] != 'lemma' or o['kind'] in ('definition', 'assumption', 'type')

    def field_text(self, n, i, field):
        if field == 'passage':
            return next((p['text'] for p in self.document(n)['passages'] if p['id'] == i), None)
        return next((p[field] for p in self.pieces(n) if p['object'] == i), None)

    def proposal(self, row):
        item = dict(row)
        report = json.loads(item['report'])
        n, i, field = item['version'], item['object'], item['field']
        old = self.field_text(n, i, field)
        base = self.objects(n).get(i, {})
        now = self.objects().get(i, {})
        stale = (self.field_text(self.latest, i, field) != old or
                 base.get('check') != now.get('check') or i in self.unread(self.latest))
        return dict(item, base_version=n, old=old, stale=stale, report=report,
                    rechecks=report.get('rechecks', []), passed=report.get('passed'))

    def proposals(self, decided=False):
        where = 'IS NOT NULL' if decided else 'IS NULL'
        return [self.proposal(row) for row in self.rows(f'SELECT * FROM proposal WHERE outcome {where} ORDER BY at DESC')]

    @staticmethod
    def trust_edits(old, new):
        """Count constructs even if the trust attribute itself makes strict verification succeed."""
        pattern = re.compile(r'\b(assume|admit|assume_specification|external_body|trusted)\b')
        before, after = (pattern.findall(reader.code_only(code)) for code in (old, new))
        return {k: after.count(k) - before.count(k) for k in sorted(set(after)) if after.count(k) > before.count(k)}

    def propose(self, object, field, text, by, why, expected_version=None):
        """Verify an isolated snapshot. Only a human may enlarge what Verus takes on trust."""
        base = self.latest
        if expected_version is not None and base != expected_version:
            raise Refused('The text changed while Claude was working.')
        pieces, document = self.edited(object, field, text, base)
        old = self.field_text(base, object, field)
        before = self.states(base)[0]
        current = self.objects(base)
        added = self.trust_edits(old, text) if field != 'passage' else {}
        trial = Store(':memory:', self.verus, runner=self.runner)
        with contextlib.closing(trial.db):
            trial.save(self.pieces(base), self.document(base), 'base', '')
            for i, o in current.items():
                trial.write('INSERT INTO meaning VALUES(1,?,?,?)', i, o['name'], json.dumps(o))
            trial.write('UPDATE version SET resolved=1 WHERE n=1')
            for t in ('result','probed','tried','tested','examined'):
                for row in self.rows(f'SELECT * FROM {t}'):
                    trial.write(f'INSERT OR REPLACE INTO {t} VALUES({",".join("?" * len(row))})', *row)
            n = trial.save(pieces, document, by, why)
            trial.check(n, always=True)
            full = verification.latest(trial, n)
            strict = full['no_cheating'] if full else verification.strict(trial, trial.export(n))
            resolved = trial.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']
            changes = trial.affected(1, n) if resolved else None
            if resolved and not added:
                trial.try_out(n)
                trial.probe(n)
            states, messages = trial.states(n)
            rechecks = [i for i, o in trial.objects(n).items() if current.get(i, {}).get('check') != o['check']] if resolved else []
            passed = sum(states.get(i) in ('proved','assumes','') for i in rechecks)
        worse = [i for i in states if before.get(i) in ('proved','assumes') and states[i] not in ('proved','assumes')]
        # An old unmarked notebook can still accept a comment-only edit. Never infer that a changed program is safe that way.
        comment_only = lines_of(old) == lines_of(text)
        person = bool(self.needs_person(object, field, base) or not changes or added or worse or
                      any(changes[k] for k in ('edited','moved','trust','gone','new','reworded')) or
                      (not strict['ok'] and not comment_only) or
                      states.get(object) not in ('proved','assumes') or self.latest != base)
        if added or not strict['ok'] and not comment_only:
            why_review = strict['error'] or 'The proposal adds a trusted item. A person must review it.'
            messages.setdefault(object, []).insert(0, dict(clause=None, text=why_review, line=''))
        report = dict(changes=changes, worse=worse, state=states.get(object), messages=messages, needs_person=person,
                      rechecks=rechecks, passed=passed, no_cheating=strict, trust_added=added)
        id = secrets.token_hex(4)
        with self.lock:
            if self.latest != base: report['needs_person'] = True
            self.write('INSERT INTO proposal VALUES(?,?,?,?,?,?,?,?,?,?)', id, base, object, field, text, by, why, time.time(), None, json.dumps(report))
            if not report['needs_person']: self.decide(id, True, 'the store')
        self.changed()
        return dict(proposal=id, base_version=base, old=old, stale=self.latest != base and report['needs_person'], **report)

    def decide(self, id, accept, by):
        with self.lock:
            rows = self.rows('SELECT * FROM proposal WHERE id=?', id)
            if not rows or rows[0]['outcome']: raise Refused('This proposal has already been accepted or declined.')
            p, version = rows[0], None
            if accept:
                if self.proposal(p)['stale']:
                    raise Refused('The text was edited after this proposal was made. The proposal must be verified again against the current version.')
                version = self.edit(p['object'], p['field'], p['text'], p['by'], p['why'])
            with self.db:
                self.db.execute('UPDATE proposal SET outcome=? WHERE id=?', (f'{"accepted" if accept else "declined"} by {by}', id))
                self.db.execute('INSERT INTO decision VALUES(?,?,?,?)', (id, version, by, time.time()))
        self.changed()

    def read(self, object, by):
        o = self.objects()[object]
        self.write('INSERT INTO reading VALUES(?,?,?,?,?,?)', object, o['words'], o['meaning'], by, time.time(), self.latest); self.changed()

    def work_on(self, object, by, doing, attempt=1, of=1):
        return agents.work_on(self, object, by, doing, attempt, of)

    def open_notebook(self, source, document):
        """Upgrade a pristine import as a new version. User-edited source and passages always win."""
        n = self.latest
        if not n: return self.start(source, document)
        prior = self.document(n)
        code = self.export(n)
        old = self.objects(n)
        if old and all('mode' in o for o in old.values()): return n
        # The SHA-256 source bundled with the preceding notebook release.
        pristine = (n == 1 and self.rows('SELECT why FROM version WHERE n=1')[0]['why'] == 'imported'
                    and evidence.fingerprint(code) == PREVIOUS_SOURCE
                    and evidence.fingerprint(json.dumps(prior, sort_keys=True, separators=(',', ':'))) == PREVIOUS_DOCUMENT
                    and 'Sha256VarCore::finalize' in document.get('root', []))
        if pristine:
            return self.start(source, document, 'notebook upgrade')
        for field in ('title','code','root','outside'):
            if field in document: prior.setdefault(field, document[field])
        return self._import(self.pieces(n), prior, 'notebook upgrade', 'read the existing cells with the current Verus reader')

    def set_document(self, n, patch):
        """Refresh selected metadata without losing the version's source or edited passages."""
        with self.lock:
            document = self.document(n)
            document.update(patch)
            self.write('UPDATE version SET document=? WHERE n=?', json.dumps(document), n)

    def lookup(self, key, n=None):
        objects = self.objects(n)
        if key in objects: return key
        matches = [i for i, o in objects.items() if key in (o['name'], '@' + o['meaning'])]
        if not matches: raise Refused('This version contains no such item.')
        return matches[0]

    @staticmethod
    def _anchors(document, pieces, objects):
        """Quote and fingerprint a precise target. A later edit must never retarget a note silently."""
        passages = {p['id']: p for p in document.get('passages', [])}
        code = {p['object']: p['statement'] + p['body'] for p in pieces if p['object']}

        def anchor(note):
            i, passage = note.get('object'), note.get('passage')
            clause, phrase = note.get('clause'), note.get('phrase')
            start, end = note.get('start'), note.get('end')
            o, p = objects.get(i), passages.get(passage)
            if i is None and passage is None: raise Refused('Select an item or a passage.')
            if i is not None and (not o or i not in code): raise Refused('Unknown item.')
            if passage is not None and p is None: raise Refused('Unknown passage.')
            quote = ''
            if clause is not None:
                c = next((c for c in (o or {}).get('clauses', ()) if c['key'] == clause), None)
                if c is None: raise Refused('Unknown clause.')
                quote = code[i][c['start']:c['end']]
            if start is not None or end is not None:
                if not o or type(start) is not int or type(end) is not int or not 0 <= start < end <= len(code[i]):
                    raise Refused('Select a range inside this item.')
                quote = code[i][start:end]
            if phrase is not None:
                if not p or type(phrase) is not int or not 0 <= phrase < len(p.get('phrases', [])):
                    raise Refused('Unknown phrase.')
                f = p['phrases'][phrase]
                quote = f['text']
                if p['text'].count(quote) <= f.get('nth', 0): raise Refused('The phrase has changed.')
                if o and not any(t.get('object') == o['name'] and t.get('clause') == clause for t in f['to']):
                    raise Refused('The phrase has no such link.')
            elif p: quote = p['text']
            return o['meaning'] if o else digest(p['text']), quote
        return anchor

    def _save_note(self, row):
        self.db.execute('INSERT OR IGNORE INTO note VALUES(:id,:object,:clause,:passage,:phrase,:start,:end,:text,:by,:at,:meaning,:quote)', row)

    def seed_notes(self, n):
        with self.lock, self.db: self._seed_notes(n)

    def _seed_notes(self, n):
        doc, objects = self.document(n), self.objects(n)
        anchor = self._anchors(doc, self.pieces(n), objects)
        for row in requirements.seed_notes(doc, objects):
            self._save_note(dict(row, at=time.time(), quote=anchor(row)[1]))

    def add_note(self, data):
        with self.lock, self.db:
            n = self.latest
            if data.get('version', n) != n: raise Refused('This note refers to an earlier version.')
            row = {k: data.get(k) for k in ('object','clause','passage','phrase','start','end')}
            text, by = data.get('text', data.get('answer')), data.get('by', data.get('model'))
            if not all(isinstance(x, str) and x.strip() for x in (text, by)): raise Refused('A note needs text and an author.')
            obj = self.objects(n)
            if row['object']: row['object'] = self.lookup(row['object'], n)
            if row['object'] in self.unread(n): raise Refused('Wait for Verus to read the current item.')
            meaning, quote = self._anchors(self.document(n), self.pieces(n), obj)(row)
            row.update(id=secrets.token_hex(10), at=time.time(), text=text, by=by, meaning=meaning, quote=quote)
            self._save_note(row)
        self.changed()
        return dict(row, stale=False)

    def notes(self, n=None):
        n = n or self.latest
        anchor = self._anchors(self.document(n), self.pieces(n), self.objects(n))
        changed = self.unread(n)
        rows = [dict(x) for x in self.rows('SELECT * FROM note ORDER BY at,id')]
        for row in rows:
            try: row['stale'] = row['object'] in changed or anchor(row) != (row['meaning'], row['quote'])
            except Refused: row['stale'] = True
        return rows

    def delete_note(self, id):
        self.write('DELETE FROM note WHERE id=?', id)
        self.changed()

    def findings(self, out):
        rows = {r['key']: r for r in self.rows('SELECT * FROM probed LEFT JOIN examined USING(key)')}
        skipped, total, count, undecided, gaps = [], 0, 0, 0, 0
        for i, o in out.items():
            o['findings'], o['undecided'] = [], []
            row = rows.get(o['check'])
            if row is None and (o['kind'] not in CHECKED + ('assumption',) or not o['clauses']): continue
            if row is None or row['skipped']:
                skipped.append(dict(object=i, name=o['name'], why=row['skipped'] if row else 'pending'))
                if row is None: continue
            else: total += 1
            all_rows = json.loads(row['findings'] or '[]')
            o['findings'] = [f for f in all_rows if f['kind'] != 'undecided']
            o['undecided'] = [f for f in all_rows if f['kind'] == 'undecided']
            count += len(o['findings'])
            undecided += len(o['undecided'])
            gaps += sum(f['kind'] == 'gap' for f in o['findings'])
        return dict(contracts=total, findings=count, gaps=gaps, undecided=undecided, not_examined=skipped)
