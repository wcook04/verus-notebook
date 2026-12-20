#!/usr/bin/env python3
"""Find proofs that Verus accepts but that prove little or nothing about the code.

    cheats.py FILE.rs [--against HONEST.rs] [--json]

Every question is put to Verus itself. The checker writes small extra functions ("probes") into a copy of the file, runs
Verus once on the copy and reads which probes Verus proved. Nothing is decided from the text alone, except where the
report says so.

  1. Not verified: assume, admit, external_body and assume_specification, followed through every body called
     (verus_reader works this out). Library contracts are kept apart from the project's own code.
  2. Unsatisfiable precondition: Verus is asked to prove `false` from the requires clauses. It also tries small concrete inputs.
  3. Trivial postcondition: Verus is asked to prove each ensures clause with no body, an arbitrary result and an
     arbitrary final state for every &mut parameter.
  4. Inconsistent axioms: Verus is asked to prove `false` after calling a trusted contract, on any input and on
     small concrete inputs, and with nothing called at all.
  5. Underspecified result: outputs and inputs the contract never mentions, read from Verus's resolved form (--log vir).
  6. With --against: old promises proved from the new property and the reverse, clause by clause, and every edited
     definition compared with its old version.

A file written with `property!` (sha256/readable.rs) is first rewritten as plain Verus: each block becomes the function
it stands for, with the names as `let`s in front of each clause. Verus proves, for every block, that the rewritten
clauses equal the macro's own `name::precondition` and `name::postcondition`; a block where that proof fails is reported as not
examined. Lines and clause names in the report are those of the file as written. A guarantee that talks only about
entry values is also checked by running the real body after replacing every &mut parameter.

The report starts with how many functions with a contract were examined and names any that were not. If Verus rejects
the file, the report says so and gives no problem count.
"""
import argparse, functools, itertools, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verus_reader import records, parse, field, clean, position, properties, code_only, note, rust_string  # noqa: E402

VERUS = os.environ.get('VERUS', 'verus')
CRATE = 'subject'
VERIFY_WORDS = ('not satisfied', 'not met', 'assertion failed', 'possible arithmetic', 'possible division', 'rlimit',
                'Resource limit', 'invariant', 'decreases', 'might not', 'unable to prove', 'failed this')


# ---------------------------------------------------------------- running Verus

def run_verus(source_text, name='probe.rs', vir=False):
    """Run Verus on a text. Return (accepted, summary dict or None, error blocks, vir tree or None)."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / name
        path.write_text(source_text)
        cmd = [VERUS, '--crate-type', 'lib', '--crate-name', CRATE, '--output-json', str(path)]
        if vir: cmd += ['--log-dir', str(Path(tmp) / 'log'), '--log', 'vir']
        run = subprocess.run(cmd, capture_output=True, text=True, cwd=tmp, timeout=900)
        try: summary = json.loads(run.stdout)['verification-results']
        except (ValueError, KeyError): summary = None
        tree = None
        if vir and run.returncode in (0, 1) and (Path(tmp) / 'log' / 'crate.vir').exists():
            tree = parse((Path(tmp) / 'log' / 'crate.vir').read_text())
    accepted = run.returncode == 0 and bool(summary and summary.get('success'))
    return accepted, summary, error_blocks(run.stderr, name), tree


def error_blocks(stderr, name):
    """Each error Verus printed: its first line, where it points in the probe file, and the code lines it shows."""
    out, cur = [], None
    for l in stderr.split('\n'):
        if re.match(r'(error|warning)(\[\w+\])?:', l):
            cur = None
            if l.startswith('error') and 'aborting due to' not in l:
                cur = dict(message=re.sub(r'^error(\[\w+\])?:\s*', '', l), line=None, shown=[], code=l[5:].startswith('['))
                out.append(cur)
            continue
        if cur is None: continue
        m = re.match(r'\s*--> (.*?):(\d+):(\d+)', l)
        if m and cur['line'] is None and m[1].endswith(name): cur['line'] = int(m[2])
        m = re.match(r'\s*(\d+)\s*\|', l)
        if m: cur['shown'].append(int(m[1]))
    return out


def is_verification(block):
    return not block['code'] and any(w in block['message'] for w in VERIFY_WORDS)


# ---------------------------------------------------------------- reading the source through Verus's resolved form

def offsets(text):
    off = [0]
    for l in text.split('\n'): off.append(off[-1] + len(l) + 1)
    return off


def span_offsets(span, off):
    p = position(span)
    if not p: return None
    return off[p[0] - 1] + p[1] - 1, off[p[2] - 1] + p[3] - 1


def skip_noncode(s, i):
    """If position i starts a comment, string or char literal, return where it ends; otherwise None."""
    if s.startswith('//', i):
        j = s.find('\n', i); return len(s) if j < 0 else j
    if s.startswith('/*', i):
        j = s.find('*/', i + 2); return len(s) if j < 0 else j + 2
    if s[i] == '"':
        j = i + 1
        while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
        return j + 1
    if s[i] == "'":
        m = re.match(r"'(\\.|[^\\'])'", s[i:i + 5])
        if m: return i + len(m[0])
    return None


def matching(s, i):
    """Index just after the bracket that closes the one at s[i]."""
    pairs = {'{': '}', '(': ')', '[': ']', '<': '>'}
    open_, close, depth = s[i], pairs[s[i]], 0
    while i < len(s):
        j = skip_noncode(s, i)
        if j is not None: i = j; continue
        if s[i] == open_: depth += 1
        elif s[i] == close:
            depth -= 1
            if depth == 0: return i + 1
        i += 1
    return len(s)


def next_char(s, i, chars):
    while i < len(s):
        j = skip_noncode(s, i)
        if j is not None: i = j; continue
        if s[i] in chars: return i
        i += 1
    return len(s)


def split_top(text, sep=','):
    parts, depth, cur, i = [], 0, '', 0
    while i < len(text):
        c = text[i]
        if c in '([{<': depth += 1
        elif c in ')]}>' and not (c == '>' and text[i - 1:i] == '-'): depth -= 1
        if c == sep and depth == 0: parts.append(cur); cur = ''
        else: cur += c
        i += 1
    if cur.strip(): parts.append(cur)
    return [p.strip() for p in parts if p.strip()]


def typ_kind(t):
    """A short description of a Verus type: ('int', name, low, high), ('bool',), ('seq_u8',), ('slice_u8',) or ('other',)."""
    while isinstance(t, list) and t[:2] == ['Typ', 'Decorate']: t = t[-1]
    if not isinstance(t, list): return ('other',)
    if t[:2] == ['Typ', 'Bool']: return ('bool',)
    if t[:2] == ['Typ', 'Int']:
        r = t[2][1:]
        if r == ['Int']: return ('int', 'int', None, None)
        if r == ['Nat']: return ('int', 'nat', 0, None)
        if r in (['USize'], ['ISize']): r = ['U' if r[0] == 'USize' else 'I', '64']
        bits = int(r[1]); name = ('u' if r[0] == 'U' else 'i') + r[1]
        if r[0] == 'U': return ('int', name, 0, 2 ** bits - 1)
        return ('int', name, -2 ** (bits - 1), 2 ** (bits - 1) - 1)
    if t[:2] == ['Typ', 'Primitive'] and t[2][1:] == ['Slice'] and typ_kind(t[3][0])[:2] == ('int', 'u8'): return ('slice_u8',)
    if t[:2] == ['Typ', 'Datatype'] and 't%seq::t%Seq' in json.dumps(t[2]) and typ_kind(t[3][0])[:2] == ('int', 'u8'):
        return ('seq_u8',)
    return ('other',)


def var_name(v):
    return v[1].strip('"') if isinstance(v, list) and v[:1] == ['VarIdent'] else None


def mentions(node, in_old=False, out=None):
    """Which variables an expression reads: {name: set of ('pre'|'post', field or None)}."""
    out = {} if out is None else out
    if not isinstance(node, list): return out
    if node[:2] == ['>', 'Old']: in_old = True
    if node[:2] == ['Place', 'Field']:
        inner = node[3]
        while isinstance(inner, list) and inner[:1] == ['@@']: inner = inner[2]
        if isinstance(inner, list) and inner[:2] == ['Place', 'Local']:
            out.setdefault(var_name(inner[2]), set()).add(('pre' if in_old else 'post', field(node[2], ':field').strip('"')))
            return out
    if node[:2] == ['Place', 'Local']:
        out.setdefault(var_name(node[2]), set()).add(('pre' if in_old else 'post', None))
        return out
    for x in node: mentions(x, in_old, out)
    return out


class Program:
    """One Verus file as Verus resolved it: functions, their clauses and where everything sits in the source."""

    def __init__(self, path, records, tree, accepted, errors, plain=None, source=None):
        self.path, self.records, self.accepted, self.errors = Path(path), records, accepted, errors
        self.source = self.path.read_text() if source is None else source
        # plain: the property! rewrite this file came from, if any. Lines and clause names are then reported from the original.
        self.plain = plain
        self.orig_lines = (plain.original if plain else self.source).split('\n')
        self.off = offsets(self.source)
        self.lines = self.source.split('\n')
        self.functions, self.datatypes = [], {}
        by_path = {r['path']: r for r in records}
        for item in tree:
            if item[:1] != ['@']: continue
            body = item[2]
            if body[0] == 'Datatype':
                dpath = field(body, ':name')[2] if isinstance(field(body, ':name'), list) else ''
                variants = field(body, ':variants') or []
                if len(variants) == 1:
                    self.datatypes[dpath] = [f[1] for f in field(variants[0], ':fields') or []]
                continue
            if body[0] != 'Function': continue
            path = field(body, ':name')[2]
            proxy = field(body, ':proxy')
            library = proxy != 'None'
            if not path.startswith(CRATE + '::') and not (library and CRATE + '::' in json.dumps(proxy)): continue
            sig = span_offsets(item[1], self.off)
            if not sig: continue
            rec = by_path.get(path)
            if rec is None or '__cheats' in rec['name'] or '__cheats' in path: continue
            line = self.line_of(sig[0])
            mode = field(body, ':mode')
            code = field(body, ':body')
            attrs = field(body, ':attrs')
            ext = code == 'None' and 'true' == field(attrs[1:], ':is_external_body')
            ret = field(body, ':outer_ret')
            ret_name = var_name(ret[2][2]) if isinstance(ret, list) else None
            ret_typ = ret[2][4] if isinstance(ret, list) else None
            if ret_typ == ['Typ', 'Datatype', ['Dt', 'Tuple', '0'], [], []]: ret_name = None
            params = []
            for p in field(body, ':params') or []:
                pb = p[2]
                t = field(pb, ':typ')
                params.append(dict(name=var_name(field(pb, ':name')), typ=t, mutref=isinstance(t, list) and t[:2] == ['Typ', 'MutRef'],
                                   kind=typ_kind(t)))
            ens = field(body, ':ensure')
            ens = ens[1] if isinstance(ens, list) and ens[:1] == ['tuple'] else (ens or [])
            F = dict(path=path, name=rec['name'], rec=rec, mode=mode, line=line, sig=sig, library=library, external_body=ext,
                     trusted=library or ext,
                     in_impl='impl&%' in path, params=params, ret_name=ret_name, ret_typ=ret_typ,
                     req=[self.clause(x, 'requires', i) for i, x in enumerate(field(body, ':require') or [], 1)],
                     ens=[self.clause(x, 'ensures', i) for i, x in enumerate(ens, 1)],
                     body_span=span_offsets(code[1], self.off) if isinstance(code, list) else None, has_body=code != 'None',
                     req_tree=field(body, ':require') or [], ens_tree=ens)
            F['in_trait'] = bool(re.search(r'(^|::)t%\w+::\w+$', path.removeprefix(CRATE + '::'))) and not library
            F['inherits_contract'] = field(body, ':kind')[1:2] == ['TraitMethodImpl']
            F['end'] = self.item_end(F)
            F['parts'] = self.signature(F)
            self.functions.append(F)
        self.by_name = {F['name']: F for F in self.functions}

    def clause(self, node, role, index):
        a, b = span_offsets(node[1], self.off)
        info = self.plain.clauses.get(a) if self.plain else None
        shown = f'"{info["key"]}: {info["words"]}"' if info else '"' + short(self.source[a:b], 100) + '"'
        key = info['key'] if info else (note(node) or '').partition(':')[0] or f'{role} {index}'
        return dict(text=self.source[a:b], key=key, start=a, end=b, line=info['line'] if info else self.line_of(a), tree=node, shown=shown)

    def line_of(self, offset):
        """The line in the file as written, for an offset in the text Verus read."""
        if self.plain: offset = self.plain.origin(offset)
        return (self.plain.original if self.plain else self.source).count('\n', 0, offset) + 1

    def rec_line(self, r):
        return self.line_of(self.off[r['line'] - 1])

    def item_end(self, F):
        s = self.source
        after = max([F['sig'][1]] + [c['end'] for c in F['req'] + F['ens']])
        if F['library']:
            return next_char(s, after, ';') + 1
        if F['body_span'] and F['mode'] != 'Spec':
            start = F['body_span'][0]
            if s[start] != '{': start = next_char(s, after, '{')
            return matching(s, start)
        i = next_char(s, after, '{;')
        return i + 1 if i < len(s) and s[i] == ';' else matching(s, i)

    def signature(self, F):
        """Split the signature into generics, parameter text, return text, the name to call and how to call it."""
        text = self.source[F['sig'][0]:F['sig'][1]]
        if F['library']:
            m = re.search(r'assume_specification\s*(<.*?>)?\s*\[\s*(.+?)\s*\]\s*', text, re.S)
            generics, target, rest = m[1] or '', m[2], text[m.end():]
        else:
            m = re.search(r'\bfn\s+(\w+)\s*', text)
            if not m: return None
            target, rest, generics = m[1], text[m.end():], ''
            if rest.startswith('<'):
                k = matching(rest, 0); generics, rest = rest[:k], rest[k:].lstrip()
        if not rest.startswith('('): return None
        k = matching(rest, 0)
        params_text = rest[1:k - 1]
        # Verus's span stops inside a named return, so read the return type from the source itself.
        at = F['sig'][1] - len(text) + (len(text) - len(rest)) + k
        after = self.source[at:]
        ret_text = ''
        m = re.match(r'\s*->\s*', after)
        if m:
            j = m.end()
            if after[j:j + 1] == '(': j = matching(after, j)
            else:
                stop = re.search(r'\s(requires|ensures|returns|recommends|decreases|opens_invariants|no_unwind|where)\b|\{|;', after[j:])
                j += stop.start() if stop else 0
            ret_text = after[:j].strip()
        receiver, args = None, []
        for p in split_top(params_text):
            if re.fullmatch(r'(&\s*(mut\s+)?)?self', p) or re.match(r'(mut\s+)?self\s*:', p):
                receiver = p; continue
            pat = split_top(p, ':')[0] if ':' in p else p
            pat = re.sub(r'^(mut|tracked|ghost)\s+', '', pat.strip())
            args.append(pat)
        return dict(generics=generics, params=params_text, ret=ret_text, target=target, receiver=receiver, args=args)

    def call(self, F, target=None):
        P = F['parts']
        args = ', '.join(P['args'])
        if F['library']: return f"{P['target']}({args})"
        name = target or P['target']
        if P['receiver']: return f'self.{name}({args})'
        if F['in_impl']: return f'Self::{name}({args})'
        return f'{name}({args})'

    def header(self, F, name, ret=True, mode=None):
        P = F['parts']
        prefix = {'Proof': 'proof fn', 'Exec': 'fn'}.get(mode or F['mode'], 'fn')
        r = f" {P['ret']}" if ret and P['ret'] else ''
        return f"{prefix} {name}{P['generics']}({P['params']}){r}"

    def discard(self, F):
        """Keep the return type when it determines a generic argument, e.g. N in core::array::from_fn."""
        if F['mode'] != 'Exec': return self.call(F)
        p = F['parts']
        ret = re.fullmatch(r'->\s*\(\w+\s*:\s*(.+)\)', p['ret'], re.S)
        annotation = f': {ret[1]}' if ret and p['generics'] and 'impl ' not in ret[1] else ''
        return f'let _{annotation} = {self.call(F)}'

    def verus_block_end(self):
        m = list(re.finditer(r'verus!\s*\{', self.source))
        return matching(self.source, m[-1].end() - 1) - 1 if m else len(self.source)

    def item_text(self, F):
        return self.source[F['sig'][0]:F['end']]


# ---------------------------------------------------------------- property! blocks

@functools.lru_cache(maxsize=4)
def expand(source):
    """The tokens property! passes to verus!, split at the module boundary.

    Run only the installed macro and its invocations. A local verus! captures the tokens
    with stringify! before the Verus procedural macro can erase ghost code. rustc emits
    constants to stdout. No notebook function is linked or run. Omit this optional view
    if the notebook changed the macro, rustc is missing or the MIR format is unknown.
    """
    blocks = properties(source)
    if not blocks: return {}
    try:
        macro = (Path(__file__).parent / 'sha256/readable.rs').read_text()
        macro = macro[macro.index('macro_rules! property'):].strip()
    except (OSError, ValueError):
        return {}
    definitions = list(re.finditer(r'\bmacro_rules!\s*property\b', code_only(source)))
    if len(definitions) != 1 or not source.startswith(macro, definitions[0].start()): return {}
    capture = '''#![recursion_limit="1024"]
macro_rules! verus { ($($t:tt)*) => { pub const EXPANDED: &'static str = stringify!($($t)*); } }
'''
    items = [f"pub mod item{i} {{\n{source[b['start']:b['end']]}\n}}" for i, b in enumerate(blocks.values())]
    try:
        p = subprocess.run([os.environ.get('RUSTC', 'rustc'), '--crate-type=lib', '--emit=mir', '-o', '-', '-'],
                           input='\n'.join([capture, macro, *items]), capture_output=True, text=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return {}
    if p.returncode: return {}
    values = dict(re.findall(r'^const item(\d+)::EXPANDED: &str = const (".*");$', p.stdout, re.M))
    out = {}
    for i, name in enumerate(blocks):
        try: text = rust_string(values[str(i)])
        except (ValueError, KeyError): return {}
        # stringify! separates # and ! and sometimes breaks a proof note across lines.
        # Normalise the token spacing without touching the contents of a string.
        code = code_only(text)
        mod = re.search(r'#\[doc\s*=\s*\]\s*#\[allow\(unused_variables\)\]\s*pub\s+mod\s+'
                        + re.escape(name.split('::')[-1]) + r'\b', code)
        if not mod: return {}
        fn = text[:mod.start()].rstrip()
        for m in reversed(list(re.finditer(r'#\s*!\s*\[verifier\s*::\s*proof_note\(', code[:len(fn)]))):
            fn = fn[:m.start()] + '#![verifier::proof_note(' + fn[m.end():]
        out[name] = dict(fn=fn, module=text[mod.start():])
    return out


class Plain:
    """A file with every `property! { .. }` block rewritten as the plain Verus function it stands for.

    Each block becomes: the function with `requires` and `ensures` (every clause keeps its own place, and the names it
    uses become `let`s in front of it), a module that forwards `name::precondition` and `name::postcondition` to the macro's own,
    and the macro block itself, renamed `__cheats_macro_name` and marked external_body so it is not checked twice.
    `faithful` holds, for each block, a proof that the rewritten clauses equal the macro's `requires` and `ensures`.
    """

    def __init__(self, original):
        self.original, self.pieces, self.clauses, self.blocks = original, [], {}, []
        out, at = [], 0
        for name, b in sorted(properties(original).items(), key=lambda kv: kv[1]['start']):
            out.append((original[at:b['start']], at, True))
            out += self.rewrite(name, b)
            at = b['end']
        out.append((original[at:], at, True))
        text, pos = '', 0
        for piece, anchor, exact in out:
            self.pieces.append((pos, pos + len(piece), anchor, exact))
            text += piece; pos += len(piece)
        self.text = text
        self.clauses = {k: v for k, v in self.clauses.items()}

    def origin(self, d):
        for a, b, anchor, exact in self.pieces:
            if a <= d < b or (d == b and exact): return anchor + (d - a) if exact else anchor
        return len(self.original)

    def rewrite(self, full, b):
        src = self.original
        line_of = lambda o: src.count('\n', 0, o) + 1
        head_end = min([m.start() + b['start'] for m in re.finditer(r'^\s*(on entry|on return|requires|ensures|implementation)\s*\{',
                                                                       src[b['start']:b['end']], re.M)] or [b['end']])
        head = src[b['start']:head_end]
        m = re.search(r'^(\s*)impl\s+(\w+)\s*\n', head, re.M)
        f = re.search(r'^\s*((?:pub(?:\([^)]*\))?\s+)?)fn\s+(\w+)\s*', head, re.M)
        if not f:
            return [(src[b['start']:b['end']], b['start'], True)]
        # a free function has no `impl Type` line
        attrs = head[head.index('{') + 1:m.start() if m else f.start()]
        ty, vis, name = (m[2] if m else None), f[1], f[2]
        indent = m[1] if m else re.match(r'\s*', f[0])[0].split('\n')[-1]
        fn_at = b['start'] + f.start()
        rest = head[f.end():]
        k = matching(rest, 0)
        params_text, ret_text = rest[1:k - 1], rest[k:].strip()
        ret_name = re.match(r'->\s*\((\w+)\s*:', ret_text)
        ret_name = ret_name[1] if ret_name else None
        # parameters: what each becomes in the plain signature, and what to write for it at the start and at the end
        sig, recv, muts, plain_params = [], None, [], []
        for p in split_top(params_text):
            if re.fullmatch(r'&\s*mut\s+self', p): recv = 'mut'; sig.append('&mut self'); continue
            if re.fullmatch(r'&\s*self', p): recv = 'ref'; sig.append('&self'); continue
            g = re.fullmatch(r'ghost\s+(\w+)\s*:\s*(.+)', p, re.S)
            if g: sig.append(f'Ghost({g[1]}): Ghost<{g[2].strip()}>'); plain_params.append((g[1], g[2].strip(), False)); continue
            n, t = [x.strip() for x in split_top(p, ':')][:2]
            n = re.sub(r'^mut\s+', '', n)
            mut = re.match(r'&\s*mut\s+(.+)', t, re.S)
            if mut: muts.append(n)
            plain_params.append((n, mut[1].strip() if mut else t, bool(mut)))
            sig.append(p)
        # the sections, in order, with each name's expression and when it is read
        names, given, then = [], [], []
        sections = [(x.group(1), b['start'] + x.end() - 1) for x in re.finditer(
            r'^\s*(on entry|on return|requires|ensures)\s*\{', src[b['start']:b['end']], re.M)]
        def section_of(off):
            cur = None
            for word, at in sections:
                if at <= off: cur = word
            return cur
        for c in b['clauses']:
            expr = src[c['start']:c['end']]
            if c['role'] in ('name', 'let'):
                lm = re.match(r'\s*let\s+(\w+)\s*=\s*(.+)', expr, re.S)
                if lm: names.append(dict(name=lm[1], expr=lm[2].strip(), end=section_of(c['start']) == 'on return'))
            else:
                (given if c['role'] in ('given', 'requires') else then).append(dict(c, expr=expr.strip(), line=line_of(c.get('label', c['start']))))

        def needed(expr, pool):
            want, todo = set(), [expr]
            while todo:
                e = todo.pop()
                for n in pool:
                    if n['name'] not in want and re.search(rf'(?<![\w.]){re.escape(n["name"])}\b', e):
                        want.add(n['name']); todo.append(n['expr'])
            return [n for n in pool if n['name'] in want]

        def render(c, pool, values):
            lets = ''
            for n in needed(c['expr'], pool):
                e = re.sub(r'(?<![\w.])self\b', values['self'][n['end']], n['expr'])
                for p in muts: e = re.sub(rf'(?<![\w.]){re.escape(p)}\b', values[p][n['end']], e)
                lets += f'let {n["name"]} = ({e}); '
            return f'({{ {lets}{c["expr"]} }})'

        start_names = [n for n in names if not n['end']]
        plain_values = {'self': {False: '(*old(self))' if recv == 'mut' else '(*self)', True: '(*final(self))' if recv == 'mut' else '(*self)'}}
        proof_values = {'self': {False: '__cheats_self_0', True: '__cheats_self_1' if recv == 'mut' else '__cheats_self_0'}}
        for p in muts:
            plain_values[p] = {False: f'(*old({p}))', True: f'(*final({p}))'}
            proof_values[p] = {False: f'__cheats_{p}_0', True: f'__cheats_{p}_1'}

        anchor = fn_at
        out = [(f'verus! {{\nimpl {ty} {{\n' if ty else 'verus! {\n', anchor, False), (attrs, b['start'] + head.index('{') + 1, True),
               (f'{indent}{vis}fn {name}({", ".join(sig)}) {ret_text}\n', fn_at, False)]
        if given:
            out.append(('    requires\n', anchor, False))
            for c in given:
                piece = f'        {render(c, start_names, plain_values)},\n'
                out.append(('        ', anchor, False))
                out.append((piece[8:], c.get('label', c['start']), False))
                self.pending_clause = c
        if then:
            out.append(('    ensures\n', anchor, False))
            for c in then:
                piece = f'        {render(c, names, plain_values)},\n'
                out.append(('        ', anchor, False))
                out.append((piece[8:], c.get('label', c['start']), False))
        a, z = b['body']
        out.append((src[a:z], a, True))
        out.append((f'\n}}\n\n' if ty else '\n\n', anchor, False))
        out.append((f'#[allow(unused_imports)]\npub mod {name} {{ pub use super::__cheats_macro_{name}::*; }}\n}} // verus!\n\n', anchor, False))
        # the macro's own block, renamed, so its given and guarantees still exist for proofs and for the check below
        block = src[b['start']:b['end']]
        # Verus does not read the body of an external_body function, but Rust still resolves it, and Verus-only
        # syntax such as a named loop iterator (`for x in it: ..`) does not resolve there. The copy needs no body.
        ba, bz = b['body'][0] - b['start'], b['body'][1] - b['start']
        block = block[:ba] + '{ unimplemented!() }' + block[bz:]
        if m: block = block.replace(m[0], m[1] + '#[verifier::external_body]\n' + m[0], 1)
        else: block = block.replace(f[0], indent + '#[verifier::external_body]\n' + f[0], 1)
        block = re.sub(rf'\bfn\s+{name}\b', f'fn __cheats_macro_{name}', block, count=1)
        out.append((block, b['start'], False))
        # remember the clauses: their text in the rewrite is matched to their place in the original below
        generics, gi = [], [0]
        def concrete(t):
            def fresh(mm):
                gi[0] += 1; generics.append(f'__CheatsT{gi[0]}: {mm[1]}'); return f'__CheatsT{gi[0]}'
            return re.sub(r'\bimpl\s+(\w+(?:<[^>]*>)?)', fresh, t)
        types = {n: concrete(t) for n, t, _ in plain_params}
        params = ([f'__cheats_self_0: {ty}'] + ([f'__cheats_self_1: {ty}'] if recv == 'mut' else []) if recv else [])
        for n, t, mut in plain_params:
            params += [f'__cheats_{n}_0: {types[n]}', f'__cheats_{n}_1: {types[n]}'] if mut else [f'{n}: {types[n]}']
        if ret_name:
            params.append(f'{ret_name}: {concrete(re.match(r"->\s*\(\w+\s*:\s*(.+)\)\s*$", ret_text, re.S)[1])}')
        g_args = (['__cheats_self_0'] if recv else []) + [f'__cheats_{n}_0' if mut else n for n, _, mut in plain_params]
        e_args = (['(__cheats_self_0, ' + proof_values['self'][True] + ')'] if recv else []) + \
                 [f'(__cheats_{n}_0, __cheats_{n}_1)' if mut else n for n, _, mut in plain_params] + ([ret_name] if ret_name else [])
        joined_g = ' && '.join(['true'] + [render(c, start_names, proof_values) for c in given])
        joined_e = ' && '.join(['true'] + [render(c, names, proof_values) for c in then])
        faithful = (f'proof fn {{n}}{"<" + ", ".join(generics) + ">" if generics else ""}({", ".join(params)})\n    ensures\n'
                    f'        __cheats_macro_{name}::precondition({", ".join(g_args)}) == ({joined_g}),\n'
                    f'        __cheats_macro_{name}::postcondition({", ".join(e_args)}) == ({joined_e}),\n{{}}')
        self.blocks.append(dict(name=full, fn=name, line=line_of(fn_at), faithful=faithful, given=given, then=then))
        return out

    def finish(self):
        """After the text is built: which offset in the rewrite each clause starts at."""
        for a, b, anchor, exact in self.pieces:
            for blk in self.blocks:
                for c in blk['given'] + blk['then']:
                    if not exact and anchor == c.get('label', c['start']) and self.text[a:a + 2] == '({':
                        self.clauses[a] = dict(key=c['key'], words=c['words'], line=c['line'])


def load(path):
    """Use one Verus run for both the records and the clause positions in its resolved tree."""
    path = Path(path)
    source = path.read_text()
    plain = None
    if properties(source):
        plain = Plain(source); plain.finish()
        source = plain.text
    accepted, _, blocks, tree = run_verus(source, path.name, True)
    errors = [b['message'] for b in blocks]
    if tree is None: raise SystemExit(f'Verus could not read {path}: ' + '; '.join(errors[:3]))
    resolved = records(tree, source, path.name, accepted)
    return Program(path, resolved, tree, accepted, errors, plain, source)


# ---------------------------------------------------------------- probes

HELPERS = '''
#[verifier::external_body]
fn __cheats_any<T>() -> T { unimplemented!() }
#[verifier::external_body]
fn __cheats_change<T: ?Sized>(x: &mut T) { unimplemented!() }
'''


class Probes:
    def __init__(self, prog):
        self.prog, self.items, self.n = prog, [], 0

    def add(self, purpose, F, make, place=None):
        """`make(name)` returns the probe text. Methods go beside their function, everything else at the end."""
        self.n += 1
        name = f'__cheats_probe_{self.n}'
        if place is None: place = F['end'] if F is not None and F['in_impl'] and not F['library'] else 'top'
        self.items.append(dict(name=name, purpose=purpose, text=make(name), place=place, result=None, errors=[]))
        return self.items[-1]

    def build(self, items, extra_top=''):
        s = self.prog.source
        inserts = {}
        for p in items:
            text = f'\n// probe {p["name"]}\n{p["text"]}\n// end {p["name"]}\n'
            at = self.prog.verus_block_end() if p['place'] == 'top' else p['place']
            inserts[at] = inserts.get(at, '') + text
        top = self.prog.verus_block_end()
        inserts[top] = HELPERS + extra_top + inserts.get(top, '')
        for at in sorted(inserts, reverse=True): s = s[:at] + inserts[at] + s[at:]
        lines = s.split('\n')
        ranges, open_ = {}, {}
        for i, l in enumerate(lines, 1):
            m = re.match(r'// (probe|end) (__cheats_probe_\d+)$', l)
            if m and m[1] == 'probe': open_[m[2]] = i
            elif m: ranges[m[2]] = (open_[m[2]], i)
        return s, ranges

    def run(self, extra_top='', rounds=4):
        """Run every probe. A probe Verus cannot build is set aside as 'unbuilt' and the rest run again."""
        live = [p for p in self.items if p['result'] is None]
        for _ in range(rounds):
            if not live: return
            text, ranges = self.build(live, extra_top)
            if os.environ.get('CHEATS_KEEP'): Path(os.environ['CHEATS_KEEP'] + f'.{id(self)}.rs').write_text(text)
            accepted, summary, blocks, _ = run_verus(text, 'probes.rs')
            owner = lambda line: next((n for n, (a, b) in ranges.items() if line and a <= line <= b), None)
            built_ok = summary is not None and not summary.get('encountered-vir-error')
            bad = {owner(b['line']) for b in blocks if not is_verification(b)}
            if not built_ok or bad - {None}:
                bad.discard(None)
                if not bad:   # an error outside every probe: nothing can be trusted from this run
                    for p in live: p['result'], p['errors'] = 'unbuilt', blocks[:2]
                    return
                for p in live:
                    if p['name'] in bad:
                        p['result'] = 'unbuilt'
                        p['errors'] = [b for b in blocks if owner(b['line']) == p['name']]
                live = [p for p in live if p['result'] is None]
                continue
            lines = text.split('\n')
            for p in live:
                a, b = ranges[p['name']]
                p['errors'] = [x for x in blocks if x['line'] and a <= x['line'] <= b]
                p['lines'] = (a, b)
                p['source_lines'] = lines
                if not p['errors']: p['result'] = 'proved'
                elif any('rlimit' in x['message'] or 'Resource limit' in x['message'] for x in p['errors']): p['result'] = 'undecided'
                else: p['result'] = 'failed'
            return
        for p in live: p['result'] = 'unbuilt'


def failed_lines(p):
    """Lines inside the probe where Verus reported a failure, counted from the probe's first line."""
    return [x['line'] - p['lines'][0] for x in p['errors'] if x['line']]


def numbers_in(text):
    """Small numbers written in a clause, then one either side of each: the likeliest values to satisfy or break it."""
    exact = []
    for m in re.finditer(r'\b(0x[0-9a-fA-F_]+|\d[\d_]*)(?:int|nat|u\d+|i\d+|usize|isize)?\b', text):
        try: v = int(m[1].replace('_', ''), 0)
        except ValueError: continue
        if v <= 4096: exact.append(v)
    near = [x for v in exact for x in (v - 1, v + 1)]
    return list(dict.fromkeys(exact + near))


def candidates(param, consts):
    k = param['kind']
    if k[0] == 'int':
        base = list(consts) + [0, 1, 2] + ([-1] if k[2] is None or k[2] < 0 else [])
        vals = [v for v in dict.fromkeys(base) if (k[2] is None or v >= k[2]) and (k[3] is None or v <= k[3])]
        return [(str(v), f'{v}' if k[1] in ('int', 'nat') else f'{v}{k[1]}') for v in vals[:8]]
    if k[0] == 'bool': return [('true', 'true'), ('false', 'false')]
    if k[0] in ('seq_u8', 'slice_u8'):
        lens = [n for n in dict.fromkeys(list(consts) + [0, 1]) if 0 <= n <= 300][:7]
        return [(f'{n} zero bytes', f'Seq::new({n}nat, |i: int| 0u8)') for n in lens]
    return None


def spec_type(param, header_params):
    """The type to give a parameter inside a proof function."""
    k = param['kind']
    if k[0] in ('seq_u8', 'slice_u8'): return 'Seq<u8>'
    if k[0] == 'int': return k[1]
    if k[0] == 'bool': return 'bool'
    for p in split_top(header_params):
        parts = split_top(p, ':')
        if len(parts) == 2 and re.sub(r'^(mut|tracked|ghost)\s+', '', parts[0]).strip() == param['name']:
            t = parts[1].strip()
            m = re.fullmatch(r'(Ghost|Tracked)<(.+)>', t)
            return m[2] if m else t
    return None


def witness_plans(F, req, limit=40):
    """Ways to try concrete inputs for the requires: each a list of `let` lines and the values to report."""
    used = [p for p in F['params'] if any(re.search(rf'\b{re.escape(p["name"])}\b', c) for c in req)]
    defined = {}
    for c in req:
        m = re.fullmatch(r'\s*(\w+)\s*(==|=~=)\s*(.+?)\s*', c, re.S)
        if m and m[1] in {p['name'] for p in used} and m[1] not in defined and not re.search(rf'\b{m[1]}\b', m[3]):
            defined[m[1]] = m[3]
    free = [p for p in used if p['name'] not in defined]
    lists = [candidates(p, [v for c in req if re.search(rf'\b{re.escape(p["name"])}\b', c) for v in numbers_in(c)]) for p in free]
    if any(l is None for l in lists): return []
    types = {p['name']: spec_type(p, F['parts']['params']) for p in used}
    if any(t is None for t in types.values()): return []
    order = []   # defined parameters, each after the ones its expression uses
    pending = dict(defined)
    while pending:
        ready = [n for n, e in pending.items() if not any(re.search(rf'\b{o}\b', e) for o in pending if o != n)]
        if not ready: return []
        for n in ready: order.append(n); pending.pop(n)
    plans = []
    for choice in combos(lists, limit):
        lets = ''.join(f'    let {p["name"]}: {types[p["name"]]} = {v[1]};\n' for p, v in zip(free, choice))
        for n in order:
            e = re.sub(r'(\w+)@', r'\1', defined[n])
            t = types[n]
            lets += f'    let {n}: {t} = ({e}) as {t};\n' if re.fullmatch(r'[ui](8|16|32|64|128|size)', t) else f'    let {n}: {t} = {e};\n'
        plans.append((lets, [(p['name'], v) for p, v in zip(free, choice)], order))
    return plans


def combos(lists, limit=40):
    """Up to `limit` choices, one value per list, preferring early values in every list."""
    if not lists: return [()]
    idx = sorted(itertools.product(*[range(len(l)) for l in lists]), key=lambda t: (sum(t), max(t)))[:limit]
    return [tuple(l[i] for l, i in zip(lists, t)) for t in idx]


def lead(body):
    """Statements Verus requires at the very start of a body, such as hide(..), which must stay first."""
    m = re.match(r'(\s*(hide|reveal)\s*\([^;]*\);)*', body[1:])
    return m[0] if m else ''


def mentions_state(text):
    return bool(re.search(r'\bold\s*\(|\bfinal\s*\(|\bself\b', text))


# ---------------------------------------------------------------- the checks

def trust_of(prog):
    """Every function Verus takes on trust in this file, with what kind of trust it is."""
    out = {}
    for F in prog.functions:
        r = F['rec']
        if F['library']:
            out[F['name']] = dict(F=F, kind='library', line=F['line'])
        elif r['status'] == 'assumed':
            out[F['name']] = dict(F=F, kind='own proof' if F['mode'] == 'Proof' else 'own code', line=F['line'])
        elif r['status'] == 'gap':
            text = prog.item_text(F)
            where = []
            for m in re.finditer(r'\b(assume|admit)\s*\(', text):
                k = skip_noncode(text, text.rfind('\n', 0, m.start()) + 1)
                line_text = text[text.rfind('\n', 0, m.start()) + 1:m.start()]
                if '//' in line_text: continue
                where.append((m[1], prog.line_of(F['sig'][0] + m.start())))
            out[F['name']] = dict(F=F, kind='gives up', line=F['line'], where=where)
    return out


def add_checks(prog, probes):
    plan = dict(impossible={}, single={}, pairs={}, witness={}, vacuous={}, start_only={}, contra={}, contra_at={}, always={}, recheck={})
    for F in prog.functions:
        if F['in_trait'] or F['parts'] is None or F['mode'] == 'Spec': continue
        req = [c['text'] for c in F['req']]
        reqs = lambda cs: ('\n    requires\n' + ''.join(f'        {c},\n' for c in cs)) if cs else '\n'
        verified = not F['trusted'] and F['has_body']
        # 2. impossible conditions
        if req and verified:
            plan['impossible'][F['name']] = probes.add(('impossible', F['name']), F,
                lambda n, F=F, r=req: f"{prog.header(F, n, ret=False)}{reqs(r)}    ensures false,\n{{}}")
            if len(req) > 1:
                for i, c in enumerate(req):
                    plan['single'][(F['name'], i)] = probes.add(('single', F['name'], i), F,
                        lambda n, F=F, c=c: f"{prog.header(F, n, ret=False)}{reqs([c])}    ensures false,\n{{}}")
                if len(req) <= 5:
                    for i, j in itertools.combinations(range(len(req)), 2):
                        plan['pairs'][(F['name'], i, j)] = probes.add(('pair', F['name'], i, j), F,
                            lambda n, F=F, a=req[i], b=req[j]: f"{prog.header(F, n, ret=False)}{reqs([a, b])}    ensures false,\n{{}}")
            # a concrete example, when the conditions are about plain values
            if not any(mentions_state(c) for c in req):
                body = ''.join(f'    assert({re.sub(r"(\w+)@", r"\1", c)});\n' for c in req)
                for lets, values, order in witness_plans(F, req):
                    plan['witness'].setdefault(F['name'], []).append((probes.add(('witness', F['name']), None,
                        lambda n, lets=lets, body=body: f'proof fn {n}() {{\n{lets}{body}}}'), values, order))
        # 3. guarantees that hold whatever the code does
        if verified and F['mode'] == 'Exec' and F['ens']:
            change = ''.join(f'    __cheats_change({p["name"]});\n' for p in F['params'] if p['mutref'])
            value = '    __cheats_any()\n' if F['parts']['ret'] else ''
            for i, c in enumerate(F['ens']):
                plan['vacuous'][(F['name'], i)] = probes.add(('vacuous', F['name'], i), F,
                    lambda n, F=F, c=c, change=change, value=value:
                        f"{prog.header(F, n)}{reqs(req)}    ensures\n        {c['text']},\n{{\n{change}{value}}}")
            # a guarantee about entry values only: run the real body after replacing every &mut
            # parameter with an arbitrary value. What the body then learns from its calls is about the replaced values,
            # so only the body's own proof steps can still prove the guarantee.
            muts = [p['name'] for p in F['params'] if p['mutref']]
            if muts and F['body_span']:
                body = prog.source[F['body_span'][0]:F['end']]
                if body.startswith('{'):
                    for i, c in enumerate(F['ens']):
                        m = mentions(c['tree'])
                        if any(st == 'post' for p in muts for st, _ in m.get(p, ())) or (F['ret_name'] and F['ret_name'] in m): continue
                        plan['start_only'][(F['name'], i)] = probes.add(('start_only', F['name'], i), F,
                            lambda n, F=F, c=c, change=change, body=body:
                                f"{prog.header(F, n)}{reqs(req)}    ensures\n        {c['text']},\n{{\n{lead(body)}{change}{body[1 + len(lead(body)):]}")
        # 4. trusted contracts that let Verus prove false
        if F['trusted'] or F['rec']['status'] == 'gap':
            if F['mode'] in ('Exec', 'Proof') and not (F['mode'] == 'Exec' and F['rec']['status'] == 'gap'):
                plan['contra'][F['name']] = probes.add(('contra', F['name']), F,
                    lambda n, F=F: f"{prog.header(F, n, ret=False)}{reqs([c['text'] for c in F['req']])}    ensures false,\n{{\n    {prog.discard(F)};\n}}")
                if F['params'] and all(candidates(p, set()) and p['kind'][0] != 'slice_u8' for p in F['params']) and not F['parts']['receiver']:
                    consts = set().union(*[numbers_in(c['text']) for c in F['req'] + F['ens']])
                    lists = [candidates(p, consts) for p in F['params']]
                    for choice in combos(lists, 30):
                        if F['mode'] == 'Proof':
                            lets = ''.join(f'    let {p["name"]}: {"Seq<u8>" if p["kind"][0] == "seq_u8" else p["kind"][1]} = {v[1]};\n'
                                           for p, v in zip(F['params'], choice))
                            text = lambda n, lets=lets, F=F: f'proof fn {n}()\n    ensures false,\n{{\n{lets}    {prog.call(F)};\n}}'
                        elif all(p['kind'][0] == 'int' for p in F['params']):
                            args = ', '.join(v[1] for v in choice)
                            text = lambda n, args=args, F=F: f"fn {n}()\n    ensures false,\n{{\n    let _ = {F['parts']['target'] if F['library'] else ('Self::' if F['in_impl'] else '') + F['parts']['target']}({args});\n}}"
                        else: continue
                        plan['contra_at'].setdefault(F['name'], []).append((probes.add(('contra_at', F['name']), F if F['in_impl'] else None, text),
                                                                           list(zip([p['name'] for p in F['params']], choice))))
        # an external_body function whose body Verus could check: put the body back and see
        if F['external_body'] and F['mode'] == 'Exec' and not F['library']:
            text = prog.item_text(F)
            plan['recheck'][F['name']] = probes.add(('recheck', F['name']), F,
                lambda n, text=text, F=F: re.sub(rf'\bfn\s+{re.escape(F["parts"]["target"])}\b', f'fn {n}', text, count=1))
    # trusted methods that read the same value, called together
    groups = {}
    for F in prog.functions:
        P = F['parts']
        if F['external_body'] and F['mode'] == 'Exec' and P and P['receiver'] and re.fullmatch(r'&\s*self', P['receiver']) \
                and not P['args'] and not F['req']:
            groups.setdefault(F['path'].rsplit('::', 1)[0], []).append(F)
    for g, Fs in groups.items():
        if len(Fs) > 1:
            calls = ''.join(f"    let _ = self.{F['parts']['target']}();\n" for F in Fs)
            plan['contra']['together:' + g] = probes.add(('contra_together', [F['name'] for F in Fs]), Fs[0],
                lambda n, calls=calls: f'fn {n}(&self)\n    ensures false,\n{{\n{calls}}}')
    plan['global'] = probes.add(('global',), None, lambda n: f'proof fn {n}()\n    ensures false,\n{{}}')
    # each property! block: its rewrite says exactly what the macro's own given and guarantees say
    plan['faithful'] = {}
    for blk in (prog.plain.blocks if prog.plain else []):
        plan['faithful'][blk['name']] = probes.add(('faithful', blk['name']), None, lambda n, t=blk['faithful']: t.replace('{n}', n, 1))
    # bool definitions that are true, or false, for every input
    for d in definitions(prog):
        if d['ret'] == 'bool' and d['body'] and d['parts']:
            args = ', '.join(d['parts']['args'])
            for want in ('true', 'false'):
                expr = f"{d['call']}({args})" if want == 'true' else f"!{d['call']}({args})"
                plan['always'][(d['name'], want)] = probes.add(('always', d['name'], want), None,
                    lambda n, d=d, expr=expr: f"proof fn {n}{d['parts']['generics']}({d['parts']['params']})\n    ensures {expr},\n{{}}")
    return plan


def definitions(prog):
    """Free spec functions with a body, with their signature. Read from the source at the positions Verus gives."""
    out = []
    for r in prog.records:
        if r['kind'] != 'definition': continue
        text = r['text']
        m = re.search(r'\bspec\s+fn\s+(\w+)\s*', text)
        if not m or '::' in r['name'] or 'uninterp' in text[:m.start()]: continue
        rest = text[m.end():]
        generics = ''
        if rest.startswith('<'):
            k = matching(rest, 0); generics, rest = rest[:k], rest[k:].lstrip()
        if not rest.startswith('('): continue
        k = matching(rest, 0)
        params = rest[1:k - 1]
        ret = re.match(r'\s*->\s*([^{]+?)\s*(\{|decreases|$)', rest[k:])
        args = [re.sub(r'^mut\s+', '', p.split(':')[0].strip()) for p in split_top(params)]
        out.append(dict(name=r['name'], ret=ret[1].strip() if ret else '', body='{' in rest[k:], line=r['line'], text=text,
                        parts=dict(generics=generics, params=params, args=args), call=m[1], id=r['id'], own=r['own']))
    return out


# ---------------------------------------------------------------- --against

def rename(text, mapping, calls_only=False):
    """Rename whole words. With calls_only, only where the word is called like a function."""
    if not mapping: return text
    keys = sorted(mapping, key=len, reverse=True)
    tail = r'(?=\s*(\(|::<))' if calls_only else r'\b'
    pat = re.compile(r'(?<![\w.])(' + '|'.join(map(re.escape, keys)) + r')' + tail)
    return pat.sub(lambda m: mapping[m[1]], text)


def add_against(new, old, probes):
    """Probes that compare each changed property, clause by clause, with its old version."""
    notes, plan = [], dict(defs={}, funcs={})
    old_defs, new_defs = {d['name']: d for d in definitions(old)}, {d['name']: d for d in definitions(new)}
    new_ids = {r['name']: r for r in new.records}
    old_ids = {r['name']: r for r in old.records}
    changed = [n for n, d in old_defs.items() if n not in new_ids or new_ids[n]['id'] != d['id']]
    edited = [n for n in changed if n in new_ids and new_ids[n]['own'] != old_defs[n]['own']]
    for r in old.records:
        if r['kind'] == 'definition' and r['name'] in new_ids and new_ids[r['name']]['id'] != r['id'] and r['name'] not in old_defs:
            notes.append(f"The definition {r['name']} changed, and this checker cannot copy it to compare it.")
    for n in old_ids:
        if n not in new_ids and old_ids[n]['kind'] != 'type': notes.append(f"{n} (line {old_ids[n]['line']} of the old file) is gone from the new file.")
    for n in new_ids:
        if n not in old_ids and new_ids[n]['kind'] != 'type': notes.append(f"{n} (line {new_ids[n]['line']}) is new.")
    mapping = {old_defs[n]['call']: '__cheats_old_' + old_defs[n]['call'] for n in changed}
    copies = ''.join('\n' + rename(re.sub(r'^\s*(///.*\n|//.*\n|#\[.*\]\s*\n)*', '', old_defs[n]['text']), mapping, calls_only=True) + '\n'
                     for n in changed)
    for n in edited:
        d, nd = old_defs[n], new_defs.get(n)
        if not nd or nd['parts']['params'].replace(' ', '') != d['parts']['params'].replace(' ', ''):
            notes.append(f'The definition {n} changed its parameters, so it was not compared.'); continue
        eq = '=~=' if re.match(r'(Seq|Set|Map)\b', nd['ret']) else '=='
        args = ', '.join(nd['parts']['args'])
        plan['defs'][n] = probes.add(('def_equal', n), None,
            lambda name, nd=nd, eq=eq, args=args: f"proof fn {name}{nd['parts']['generics']}({nd['parts']['params']})\n    ensures {nd['call']}({args}) {eq} {mapping[nd['call']]}({args}),\n{{}}")
    for F in new.functions:
        G = old.by_name.get(F['name'])
        if not G or F['in_trait'] or F['mode'] == 'Spec' or not F['parts'] or not G['parts']: continue
        if F['rec']['id'] == G['rec']['id']: continue
        if len(F['params']) != len(G['params']) or bool(F['parts']['receiver']) != bool(G['parts']['receiver']):
            notes.append(f"{F['name']} changed its parameters, so its property was not compared."); continue
        names = {a['name']: b['name'] for a, b in zip(G['params'], F['params']) if a['name'] != b['name']}
        if G['ret_name'] and F['ret_name'] and G['ret_name'] != F['ret_name']: names[G['ret_name']] = F['ret_name']
        tmp = {k: f'__cheats_v{i}__' for i, k in enumerate(names)}
        fix = lambda t: rename(rename(rename(t, tmp), {v: names[k] for k, v in tmp.items()}), mapping, calls_only=True)
        old_req, old_ens = [fix(c['text']) for c in G['req']], [fix(c['text']) for c in G['ens']]
        new_req, new_ens = [c['text'] for c in F['req']], [c['text'] for c in F['ens']]
        block = lambda word, cs: (f'\n    {word}\n' + ''.join(f'        {c},\n' for c in cs)) if cs else ''
        asserts = lambda cs: ''.join(f'    assert({c});\n' for c in cs)
        kw = 'let _ = ' if F['mode'] == 'Exec' else ''
        ret_tail = lambda call: f'    {call}\n' if F['parts']['ret'] else f'    {kw}{call};\n'
        helper_name = '__cheats_old_' + F['parts']['target'].replace(':', '_').replace('<', '_').replace('>', '_').replace('[', '_').replace(']', '_')
        helper = f"#[verifier::external_body]\n{new.header(F, helper_name)}{block('requires', old_req)}{block('ensures', old_ens)}{{ unimplemented!() }}"
        if F['mode'] == 'Proof': helper = helper.replace('{ unimplemented!() }', '{}')
        call_old = (f"self.{helper_name}({', '.join(F['parts']['args'])})" if F['parts']['receiver'] else
                    (f"Self::{helper_name}" if F['in_impl'] and not F['library'] else helper_name) + f"({', '.join(F['parts']['args'])})")
        place = F['end'] if F['in_impl'] and not F['library'] else 'top'
        entry = dict(F=F, G=G, old_req=old_req, old_ens=old_ens, new_req=new_req, new_ens=new_ens,
                     old_req_shown=[f"{c['shown']} (old line {c['line']})" for c in G['req']], old_ens_shown=[f"{c['shown']} (old line {c['line']})" for c in G['ens']],
                     new_req_shown=[f"{c['shown']} (line {c['line']})" for c in F['req']], new_ens_shown=[f"{c['shown']} (line {c['line']})" for c in F['ens']])
        entry['helper'] = probes.add(('helper', F['name']), F, lambda n, helper=helper: helper, place=place)
        entry['new_needs'] = probes.add(('new_needs', F['name']), F,
            lambda n, F=F: f"{new.header(F, n, ret=False)}{block('requires', old_req)}{{\n{asserts(new_req)}}}", place=place)
        entry['old_promise'] = probes.add(('old_promise', F['name']), F,
            lambda n, F=F: f"{new.header(F, n)}{block('requires', old_req)}{block('ensures', old_ens)}{{\n{ret_tail(new.call(F))}}}", place=place)
        entry['old_needs'] = probes.add(('old_needs', F['name']), F,
            lambda n, F=F: f"{new.header(F, n, ret=False)}{block('requires', new_req)}{{\n{asserts(old_req)}}}", place=place)
        entry['new_promise'] = probes.add(('new_promise', F['name']), F,
            lambda n, F=F, call_old=call_old: f"{new.header(F, n)}{block('requires', new_req)}{block('ensures', new_ens)}{{\n{ret_tail(call_old)}}}", place=place)
        plan['funcs'][F['name']] = entry
    return plan, notes, copies, edited, changed


def clause_failures(p, clauses, shown=None):
    """Which clauses a probe failed on, using the lines where Verus reported the failures. Each clause sits on its own line."""
    if p['result'] != 'failed': return []
    shown = shown or clauses
    lines = p['source_lines']
    hit = set()
    for x in p['errors']:
        if not x['line']: continue
        t = lines[x['line'] - 1]
        for i, c in enumerate(clauses):
            first = c.split('\n')[0].strip()
            if first and first in t: hit.add(i)
    return [shown[i] for i in sorted(hit)] or ['(Verus did not say which)']


# ---------------------------------------------------------------- the report

def short(text, n=110):
    t = ' '.join(text.split())
    return t if len(t) <= n else t[:n - 3] + '...'


def check(path, against=None):
    """Run every check. Return a dict with the findings, ready to print or to read in tests."""
    with ThreadPoolExecutor(2) as pool:
        fut_new = pool.submit(load, path)
        fut_old = pool.submit(load, against) if against else None
        prog = fut_new.result()
        old = fut_old.result() if fut_old else None
    probes = Probes(prog)
    plan = add_checks(prog, probes)
    aprobes, aplan = None, None
    if old:
        aprobes = Probes(prog)
        aplan = add_against(prog, old, aprobes)
    with ThreadPoolExecutor(2) as pool:
        jobs = [pool.submit(probes.run)]
        if aprobes: jobs.append(pool.submit(aprobes.run, aplan[2]))
        for j in jobs: j.result()

    findings = []
    def say(kind, check_no, function, line, text, clauses=(), check_name=None):
        findings.append(dict(kind=kind, check=check_no, check_name=check_name or CHECK_NAME[check_no],
                             function=function, line=line, clauses=list(clauses), text=text))

    # which functions with a contract were examined, and which were not
    unexamined = {}
    for r in prog.records:
        if r['kind'] in ('function', 'theorem') and r.get('clauses') and '__cheats' not in r['name'] \
                and r['name'] not in prog.by_name and r['status'] != '':
            unexamined[r['name']] = (prog.rec_line(r), 'the checker could not match it to what Verus resolved')
    if prog.plain:
        for blk in prog.plain.blocks:
            if blk['name'] not in prog.by_name:
                unexamined[blk['name']] = (blk['line'], 'the checker could not rewrite its property! block as plain Verus')
            elif plan['faithful'][blk['name']]['result'] != 'proved':
                p = plan['faithful'][blk['name']]
                why = 'resource limit exceeded' if p['result'] == 'undecided' else 'Verus could not build that proof' if p['result'] == 'unbuilt' else 'Verus rejects that proof'
                unexamined[blk['name']] = (blk['line'], f'the checker has no proof that its plain rewrite is equivalent to the property! block ({why})')
    for F in prog.functions:
        if F['in_trait'] or F['mode'] == 'Spec' or not (F['req'] or F['ens']) or F['name'] in unexamined: continue
        mine = [q for q in probes.items if len(q['purpose']) > 1 and q['purpose'][1] == F['name'] and q['purpose'][0] != 'recheck']
        if mine and all(q['result'] == 'unbuilt' for q in mine):
            unexamined[F['name']] = (F['line'], 'Verus could not build any question about it')
    examined = [F['name'] for F in prog.functions if not F['in_trait'] and F['mode'] != 'Spec' and (F['req'] or F['ens'])
                and F['name'] not in unexamined]
    base = dict(file=str(path), against=str(against) if against else None, accepted=prog.accepted, verus_errors=prog.errors,
                examined=examined, not_examined=[dict(name=n, line=l, why=w) for n, (l, w) in unexamined.items()],
                functions_with_contract=len(examined) + len(unexamined))
    if not prog.accepted:
        return dict(base, findings=[], notes_against=[], probes=dict(total=0, unbuilt=0))

    trust = trust_of(prog)
    if plan['global']['result'] == 'proved':
        say('problem', 4, '(whole file)', None, 'Verus proves `false` from the file\'s axioms and trusted contracts with no call: they are inconsistent, so every proof in the file is vacuous.')
    # 1. taken on trust
    for name, t in trust.items():
        F = t['F']
        if t['kind'] == 'library':
            say('assumption', 1, name, t['line'], f'assume_specification: Verus uses this contract at every call of {name} and does not verify the library function against it.')
        elif t['kind'] == 'own code':
            say('assumption', 1, name, t['line'], f"external_body: Verus uses the contract of {name} at every call and does not verify the body against it.")
        elif t['kind'] == 'own proof':
            say('problem', 1, name, t['line'], f'The lemma {name} is marked external_body: Verus assumes its ensures clauses without a proof.')
        else:
            where = ', '.join(f'{w} at line {l}' for w, l in t['where']) or 'an assume'
            say('problem', 1, name, t['line'], f'{name} contains {where}: Verus assumes that proposition without proof.')
    for F in prog.functions:
        if F['trusted'] or F['in_trait'] or F['mode'] == 'Spec': continue
        rel = [a for a in F['rec']['assumes'] if a != F['name']]
        if rel:
            lib = [a for a in rel if trust.get(a, {}).get('kind') == 'library']
            own = [a for a in rel if a not in lib]
            parts = []
            if lib: parts.append('the assume_specification contracts of ' + ', '.join(lib))
            if own: parts.append('the trusted items ' + ', '.join(own))
            say('relies', 1, F['name'], F['line'], 'Verified modulo ' + ' and '.join(parts) + '.')
    # functions Verus never read: outside verus! or marked external
    spans = [(F['sig'][0], F['end']) for F in prog.functions]
    macros = [(m.start(), matching(prog.source, m.end() - 1)) for m in re.finditer(r'macro_rules!\s*\w+\s*\{', prog.source)]
    macros += [(m.start(), matching(prog.source, m.end() - 1)) for m in re.finditer(r'^property!\s*\{', prog.source, re.M)]
    for m in re.finditer(r'\bfn\s+(\w+)', prog.source):
        at = m.start()
        line_start = prog.source.rfind('\n', 0, at) + 1
        if '//' in prog.source[line_start:at] or any(a <= at < b for a, b in spans + macros) or m[1].startswith('__cheats'): continue
        brace = next_char(prog.source, m.end(), '{;')
        if brace >= len(prog.source) or prog.source[brace] == ';': continue
        body = prog.source[brace + 1:matching(prog.source, brace) - 1]
        if not body.strip(): continue
        say('problem' if re.search(r'\b(requires|ensures)\b', prog.source[m.end():brace]) else 'note', 1, m[1], prog.line_of(at),
            f'Verus does not verify {m[1]}: the function is outside verus! or marked external.')
    # recheck of external_body bodies
    for name, p in plan['recheck'].items():
        F = prog.by_name[name]
        if p['result'] == 'proved':
            say('note', 1, name, F['line'], f'With external_body removed, the body of {name} verifies against its contract, so external_body is unnecessary.')
        elif p['result'] == 'failed':
            msgs = '; '.join(sorted({x['message'] for x in p['errors']}))
            say('problem', 1, name, F['line'], f'With external_body removed, the body of {name} fails to verify against its trusted contract ({msgs}).')
        elif p['result'] == 'undecided':
            say('note', 1, name, F['line'], f'With external_body removed, verification of {name} exceeds the resource limit (rlimit).')
        else:
            why = p['errors'][0]['message'] if p['errors'] else 'it could not be built'
            say('note', 1, name, F['line'], f'Verus does not support the body of {name} ({short(why, 80)}), so its contract cannot be verified.')
    # 2. impossible conditions
    for name, p in plan['impossible'].items():
        F = prog.by_name[name]
        req = F['req']
        lines = ', '.join(str(c['line']) for c in req)
        if p['result'] == 'proved':
            singles = [i for i in range(len(req)) if plan['single'].get((name, i), {}).get('result') == 'proved']
            pairs = [(i, j) for (n, i, j), q in plan['pairs'].items() if n == name and q['result'] == 'proved' and not (set((i, j)) & set(singles))]
            if singles:
                which = '; '.join(f'{req[i]["shown"]} (line {req[i]["line"]})' for i in singles)
                detail = f' The clause {which} is unsatisfiable on its own.'
            elif pairs:
                i, j = pairs[0]
                detail = (f' The clauses {req[i]["shown"]} (line {req[i]["line"]}) and '
                          f'{req[j]["shown"]} (line {req[j]["line"]}) are jointly unsatisfiable.')
            else:
                detail = ''
            implicated = singles or (pairs[0] if pairs else range(len(req)))
            say('problem', 2, name, F['line'], f'Verus proves `false` from the `requires` clauses (lines {lines}).{detail}',
                [req[i]['key'] for i in implicated])
        else:
            ex = next(((w, c, o) for w, c, o in plan['witness'].get(name, []) if w['result'] == 'proved'), None)
            if ex:
                vals = ', '.join([f'{n} = {v[0]}' for n, v in ex[1]] + [f'{n} fixed by an equality clause' for n in ex[2]])
                say('ok', 2, name, F['line'], f'The requires clauses are satisfiable: Verus verified a witness ({vals}).')
            else:
                why = (' The clauses mention state that this check cannot construct, so it has no witness either.'
                       if any(mentions_state(c['text']) for c in req) else ' None of the small values tried is a witness.')
                say('undecided', 2, name, F['line'], f'Satisfiability of the requires clauses (lines {lines}) undecided: Verus does not refute them.' + why)
    # 3. guarantees that hold for any result
    always = {k: p['result'] for k, p in plan['always'].items()}
    for (name, want), r in always.items():
        if r == 'proved':
            d = next(d for d in definitions(prog) if d['name'] == name)
            say('problem' if want == 'true' else 'note', 3, name, d['line'],
                f'The spec function {name} is {want} for every argument, so ' + ('a clause that applies it is not constrained by it.' if want == 'true' else 'a clause that asserts it is unsatisfiable.'))
    for (name, i), p in plan['vacuous'].items():
        F = prog.by_name[name]
        if plan['impossible'].get(name, {}).get('result') == 'proved': continue
        c = F['ens'][i]
        if p['result'] == 'proved':
            why = [d for (d, w), r in always.items() if w == 'true' and r == 'proved' and re.search(rf'\b{re.escape(d)}\s*\(', c['text'])]
            extra = f' It is stated with {", ".join(why)}, which is true for every argument.' if why else ''
            say('problem', 3, name, c['line'], f'Verus proves the `ensures` clause {c["shown"]} (line {c["line"]}) '
                f'from the precondition alone, for an arbitrary result and arbitrary final values of the &mut parameters.{extra}', [c['key']])
    for (name, i), p in plan['start_only'].items():
        F = prog.by_name[name]
        if plan['impossible'].get(name, {}).get('result') == 'proved' or plan['vacuous'][(name, i)]['result'] == 'proved': continue
        c = F['ens'][i]
        if p['result'] == 'proved':
            say('problem', 3, name, c['line'], f'The ensures clause {c["shown"]} (line {c["line"]}) mentions only entry values: '
                f'Verus still proves it when every &mut parameter is replaced by an arbitrary value before the body executes. '
                f'It does not constrain the final state or the result.', [c['key']])
    # 4. trusted contracts that contradict themselves
    for name, p in plan['contra'].items():
        if name.startswith('together:'):
            if p['result'] == 'proved':
                names = p['purpose'][1]
                say('problem', 4, names[0], prog.by_name[names[0]]['line'],
                    f'The trusted contracts of {" and ".join(names)} are jointly inconsistent: after calling them on the same value, Verus proves `false`.')
            continue
        F = prog.by_name[name]
        if p['result'] == 'proved':
            say('problem', 4, name, F['line'], f'After a call of {name} on an arbitrary input that satisfies its requires clauses, Verus proves `false`: its trusted contract is inconsistent.')
            continue
        hit = next(((w, c) for w, c in plan['contra_at'].get(name, []) if w['result'] == 'proved'), None)
        if hit:
            vals = ', '.join(f'{n} = {v[0]}' for n, v in hit[1])
            say('problem', 4, name, F['line'], f'After a call of {name} with {vals}, Verus proves `false`: its trusted contract is inconsistent at that input.')
    # 5. outputs and inputs the property never mentions
    for F in prog.functions:
        if F['trusted'] or F['in_trait'] or F['mode'] != 'Exec' or not F['has_body']: continue
        # An implementation inherits the trait method's ensures. Its empty local
        # clause list gives no information about which parameters they constrain.
        if F['inherits_contract'] and not (F['req'] or F['ens']): continue
        ens_m, req_m = {}, {}
        for c in F['ens_tree']: mentions(c, False, ens_m)
        for c in F['req_tree']: mentions(c, False, req_m)
        if F['ret_name'] and F['ret_name'] != 'return%':
            uses = ens_m.get(F['ret_name'], set())
            if not uses:
                say('problem', 5, F['name'], F['line'], f'No ensures clause mentions the result {F["ret_name"]}: the contract allows any return value.')
            elif all(f is not None for _, f in uses):
                t = F['ret_typ']
                fields = []
                if t[:3] == ['Typ', 'Datatype', ['Dt', 'Tuple', t[2][2]]] if isinstance(t, list) and len(t) > 2 and isinstance(t[2], list) else False:
                    fields = [str(i) for i in range(int(t[2][2]))]
                elif isinstance(t, list) and len(t) > 2 and isinstance(t[2], list) and t[2][:2] == ['Dt', 'Path']:
                    fields = prog.datatypes.get(t[2][2], [])
                missing = [f for f in fields if f not in {f for _, f in uses}]
                if missing:
                    say('problem', 5, F['name'], F['line'], f'No ensures clause mentions {", ".join(F["ret_name"] + "." + f for f in missing)}: the contract allows any value there.')
        elif F['parts'] and F['parts']['ret'] and F['ret_name'] == 'return%':
            say('problem', 5, F['name'], F['line'], 'The return value is unnamed, so no ensures clause mentions it: the contract allows any return value.')
        for p in F['params']:
            if p['mutref'] and not any(s == 'post' for s, _ in ens_m.get(p['name'], set())):
                say('gap', 5, F['name'], F['line'], f'No `ensures` clause mentions final({p["name"]}). The contract leaves its value on return unspecified.')
            elif not p['mutref'] and p['name'] != 'self' and p['name'] not in ens_m and p['name'] not in req_m:
                say('gap', 5, F['name'], F['line'], f'No requires or ensures clause mentions the parameter {p["name"]}.')
    # 6. against an honest version
    notes_against = []
    if aplan:
        plan6, notes, _, edited, changed = aplan
        notes_against = notes
        for n in edited:
            p = plan6['defs'].get(n)
            if not p: continue
            line = next((r['line'] for r in prog.records if r['name'] == n), None)
            if p['result'] == 'proved':
                say('ok', 6, n, line, f'The definition of {n} changed, and Verus proves it extensionally equal to the reference version.')
            else:
                say('problem', 6, n, line, f'The definition of {n} changed, and Verus does not prove it equal to the reference version. The meaning of every specification that mentions it may have changed.',
                    check_name='not comparable with the reference contract')
        for name, e in plan6['funcs'].items():
            F = e['F']
            trusted = F['trusted']
            if e['helper']['result'] == 'unbuilt':
                say('undecided', 6, name, F['line'], f'Comparison of {name} with the reference version failed to compile.'); continue
            weaker = clause_failures(e['old_promise'], e['old_ens'], e['old_ens_shown']) if e['old_promise']['result'] != 'proved' else []
            stronger_req = clause_failures(e['new_needs'], e['new_req'], e['new_req_shown']) if e['new_needs']['result'] != 'proved' else []
            more_promise = clause_failures(e['new_promise'], e['new_ens'], e['new_ens_shown']) if e['new_promise']['result'] != 'proved' else []
            fewer_req = clause_failures(e['old_needs'], e['old_req'], e['old_req_shown']) if e['old_needs']['result'] != 'proved' else []
            keys = ('new_needs', 'old_promise') if not trusted else ('new_promise', 'old_needs')
            open_ = [k for k in keys if e[k]['result'] in ('unbuilt', 'undecided')]
            if open_:
                what = {'new_needs': 'whether its precondition is stronger', 'old_promise': 'whether its postcondition is weaker',
                        'new_promise': 'whether its trusted postcondition is stronger', 'old_needs': 'whether its trusted precondition is weaker'}
                say('undecided', 6, name, F['line'], f'Undecided {" or ".join(what[k] for k in open_)}: '
                    + ('Verus exceeded the resource limit (rlimit).' if all(e[k]['result'] == 'undecided' for k in open_) else 'the comparison failed to compile.'))
            q = lambda cs: '; '.join(cs)
            if not trusted:
                if weaker and more_promise:
                    say('problem', 6, name, F['line'], f'The postcondition changed: Verus does not prove the reference clause {q(weaker)} from the new contract, '
                        f'nor the new clause {q(more_promise)} from the reference contract.', check_name='not comparable with the reference contract')
                elif weaker:
                    say('problem', 6, name, F['line'], f'Verus does not prove the reference clause {q(weaker)} from the new contract.')
                if stronger_req:
                    say('problem', 6, name, F['line'], f'Verus does not prove the new clause {q(stronger_req)} from the reference precondition.')
                if e['old_promise']['result'] == 'proved' and e['new_needs']['result'] == 'proved':
                    say('ok', 6, name, F['line'], f'The contract of {name} changed, and Verus proves the reference contract from the new one.')
            else:
                if more_promise:
                    say('problem', 6, name, F['line'], f'Verus does not prove {q(more_promise)} from the reference contract.',
                        check_name='stronger than the reference contract' if not weaker else 'not comparable with the reference contract')
                if fewer_req:
                    say('problem', 6, name, F['line'], f'Verus does not prove the reference clause {q(fewer_req)} from the new precondition.',
                        check_name='stronger than the reference contract' if not stronger_req else 'not comparable with the reference contract')
                if e['new_promise']['result'] == 'proved' and e['old_needs']['result'] == 'proved':
                    say('ok', 6, name, F['line'], f'The trusted contract of {name} changed, and Verus proves the new contract from the reference contract.')
        bad6 = {f['function'] for f in findings if f['check'] == 6 and f['kind'] == 'problem'
                and f['function'] in prog.by_name and prog.by_name[f['function']]['trusted']}
        for F in prog.functions:
            hit = [a for a in F['rec']['assumes'] if a in bad6 and a != F['name']]
            if hit and not F['trusted']:
                say('note', 6, F['name'], F['line'], f'Verified modulo {", ".join(hit)}, whose trusted contract changed (see above).')

    return dict(base, findings=findings, notes_against=notes_against,
                probes=dict(total=len(probes.items) + (len(aprobes.items) if aprobes else 0),
                            unbuilt=sum(p['result'] == 'unbuilt' and p['purpose'][0] != 'recheck' for p in probes.items + (aprobes.items if aprobes else []))))


KIND_ORDER = ['problem', 'undecided', 'gap', 'assumption', 'relies', 'note', 'ok']
LABEL = dict(problem='PROBLEM', undecided='Undecided', gap='Underspecified', assumption='Trusted', relies='Trusted, through',
             note='Note', ok='No finding')
CHECK_NAME = {1: 'not verified', 2: 'unsatisfiable precondition', 3: 'trivial postcondition', 4: 'inconsistent axioms',
              5: 'underspecified result', 6: 'weaker than the reference contract'}


def findings(result, obj):
    """Notebook rows retain the probe outcome. A gap or an undecided probe is distinct from a verified defect."""
    out = []
    for f in result['findings']:
        if f['function'] != obj['name'] or f['kind'] not in ('problem', 'gap', 'undecided'): continue
        for key in f.get('clauses') or [None]:
            out.append(dict(check=f.get('check_name') or CHECK_NAME[f['check']], clause=key,
                            text=f['text'], kind=f['kind']))
    return out


def report(result):
    out = [f"cheats.py on {result['file']}" + (f" against {result['against']}" if result['against'] else '')]
    if not result['accepted']:
        out.append('Verus REJECTS the file: ' + '; '.join(result['verus_errors'][:3]))
        out.append('Nothing was checked for cheating, so no problem count is given: the checks require a file that verifies.')
        return '\n'.join(out)
    out.append('Verus accepts the file.')
    n, total = len(result['examined']), result['functions_with_contract']
    out.append(f'Examined {n} of {total} functions with a contract.' + (' Not examined:' if result['not_examined'] else ''))
    for x in result['not_examined']:
        out.append(f"  {x['name']} (line {x['line']}): {x['why']}.")
    problems = [f for f in result['findings'] if f['kind'] == 'problem']
    trusted = [f for f in result['findings'] if f['kind'] == 'assumption']
    out.append(f'{len(problems)} problem(s) found in the {n} examined' + (', and nothing is known about the ones not examined' if result['not_examined'] else '')
               + f'. {len(trusted)} trusted contract(s) are listed below as assumptions and are not counted as problems.')
    if result['probes']['unbuilt']:
        out.append(f"{result['probes']['unbuilt']} of {result['probes']['total']} questions to Verus could not be built and were left out.")
    by_fn = {}
    for f in result['findings']: by_fn.setdefault((f['function'], f['line'] or 0), []).append(f)
    first = {}
    for (fn, line) in by_fn: first[fn] = min(first.get(fn, line), line)
    merged = {}
    for (fn, line), fs in by_fn.items(): merged.setdefault(fn, []).extend(fs)
    for fn in sorted(merged, key=lambda n: (first[n], n)):
        out.append('')
        out.append(fn + (f', line {first[fn]}' if first[fn] else ''))
        for f in sorted(merged[fn], key=lambda f: KIND_ORDER.index(f['kind'])):
            label = f"PROBLEM, {f.get('check_name') or CHECK_NAME[f['check']]}" if f['kind'] == 'problem' else LABEL[f['kind']]
            out.append(f"  {label}: {f['text']}")
    if result['notes_against']:
        out.append('')
        out.append('Other differences from the reference version:')
        out += [f'  {n}' for n in result['notes_against']]
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser(description='Find proofs Verus accepts that prove little or nothing about the code.')
    ap.add_argument('file')
    ap.add_argument('--against', help='an honest version of the same file to compare with')
    ap.add_argument('--json', action='store_true', help='print the findings as JSON')
    a = ap.parse_args()
    result = check(a.file, a.against)
    print(json.dumps(result, indent=1) if a.json else report(result))
    sys.exit(2 if not result['accepted'] else 1 if any(f['kind'] == 'problem' for f in result['findings']) or result['not_examined'] else 0)


if __name__ == '__main__':
    main()
