"""Read a Verus file through Verus's own resolved form (--log vir) and return one record per function and type.

`id` hashes the resolved statement and its dependencies, including spec bodies. The alias definition and trait header
use source tokens because VIR has erased those details. `own` stops at referenced names. Positions, comments,
local variable names and proof or program bodies do not enter the statement digest. The separate check key includes
the body, verifier attributes and dependencies visible to the prover.

`assumes` follows statements and code through the trusted base. `attrs` distinguishes explicit trusted marks
from constructs such as an external_body type for which Verus may allow the mark to be omitted.
"""
import functools, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

CRATE = 'subject'
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')


def parse(text):
    stack, top = [], []
    for t in TOKEN.findall(text):
        if t == '(': stack.append(top); top = []
        elif t == ')': done, top = top, stack.pop(); top.append(done)
        else: top.append(t)
    assert not stack, 'unbalanced Verus output'
    return top


def gives_up(node, lines, span=''):
    """Does this body contain assume() or admit()? Verus adds assumes of its own to say a mutable borrow has ended; those don't count."""
    if isinstance(node, str): return False
    if node[:1] in (['@'], ['@@']): span = node[1]
    if 'AssertAssume' in node[:2] and field(node, ':is_assume') == 'true':
        at = position(span)
        typed = at and at[0] <= len(lines) and re.match(r'(assume|admit)\b', lines[at[0] - 1][at[1] - 1:])
        expr = field(node, ':expr')
        if isinstance(expr, list) and expr[:1] == ['@@']: expr = expr[2]
        if typed or not (isinstance(expr, list) and expr[:2] == ['>', 'UnaryOpr']
                         and expr[2][:2] == ['UnaryOpr', 'HasResolved']): return True
    return any(gives_up(x, lines, span) for x in node)


def field(node, key):
    return node[node.index(key) + 1] if key in node else None


def rust_string(s):
    """Decode a VIR debug string, including Rust's braced Unicode escapes and literal backslashes."""
    def convert(m):
        if m[1] or m[2]: return json.dumps(chr(int(m[1] or m[2], 16)))[1:-1]
        return {r"\'": "'", r"\0": r"\u0000"}.get(m[0], m[0])
    return json.loads(re.sub(r'\\(?:u\{([0-9a-fA-F]+)\}|x([0-9a-fA-F]{2})|.)', convert, s))


def note(node):
    """The English label a macro put on this clause, if any."""
    e = node[2] if len(node) > 2 and isinstance(node[2], list) else []
    if e[:2] == ['>', 'UnaryOpr'] and e[2][:2] == ['UnaryOpr', 'ProofNote']: return rust_string(field(e[2][2], ':text'))


def clean(node, names):
    """Drop positions and serial numbers, and number the variables in order of first appearance."""
    if isinstance(node, str): return node
    if node and node[0] == '@': return clean(node[2], names)
    if node and node[0] == '@@' and note(node): return clean(node[2][3], names)  # an English label is not part of the meaning
    if node and node[0] == '@@': return [clean(x, names) for x in node[2:]]
    if node and node[0] == 'VarIdent':
        key = json.dumps(node)
        return ['var', str(names.setdefault(key, len(names)))]
    out, i = [], 0
    while i < len(node):
        if node[i] in (':id', ':preliminary_kind'): i += 2; continue
        out.append(clean(node[i], names)); i += 1
    return out


def position(span):
    m = re.search(r':(\d+):(\d+): (\d+):(\d+)', span)
    return tuple(map(int, m.groups())) if m else None


def ending(source, start):
    """Where the contract of an item without a checked body stops: at its ; or at the brace that opens its body."""
    depth, i = 0, start
    while i < len(source):
        c = source[i]
        if source.startswith('//', i): i = source.index('\n', i); continue
        if c == '{' and not depth and source[start:i].rstrip()[-1:] in (',', ')', '}'): return i
        if c == ';' and not depth: return i + 1
        depth += (c in '([{') - (c in ')]}')
        i += 1
    return i


def display(path, line, lines):
    """The name a reader would use: Type::method, and the library function's own name for an assumed contract."""
    if m := re.search(r'assume_specification(?:<[^\[]*>)?\s*\[\s*(.+?)\s*\]\s*\(', lines[line - 1]): return m[1]
    path = re.sub(r'\bt%', '', path.removeprefix(CRATE + '::'))
    if 'impl&%' not in path: return path
    margin = len(lines[line - 1]) - len(lines[line - 1].lstrip())
    for l in reversed(lines[:line]):
        m = re.match(r'(\s*)(?:\w+!\s*[({]\s*)?(?:unsafe\s+)?impl(?:<.*?>)?\s+(?:.*\sfor\s+)?([A-Za-z_]\w*)', l)
        if m and (len(m[1]) < margin or l is lines[line - 1]): return re.sub(r'impl&%\d+', m[2], path)
    return path


@functools.lru_cache(4)
def code_only(source):
    """The same text with every comment, string and character literal blanked out, so brackets and words in them don't count."""
    out, i = list(source), 0
    skip = re.compile(r'//[^\n]*|/\*|\bb?r(#*)".*?"\1|"(?:[^"\\]|\\.)*"|\'(?:[^\'\\\n]|\\[^\n][^\'\n]*)\'', re.S)
    while m := skip.search(source, i):
        i = m.end()
        if m[0] == '/*':  # these nest
            depth = 1
            while depth and (c := re.compile(r'/\*|\*/').search(source, i)): depth += 1 if c[0] == '/*' else -1; i = c.end()
            if depth: i = len(source)
        out[m.start():i] = [c if c == '\n' else ' ' for c in source[m.start():i]]
    return ''.join(out)


def closing(source, at):
    """The end of the bracketed group that opens at `at`."""
    code, depth, i = code_only(source), 0, at
    while i < len(code):
        depth += (code[i] in '([{') - (code[i] in ')]}')
        i += 1
        if not depth: return i
    return i


def properties(source):
    """Every `property! { .. }` block in the text: its name, its clauses and its body. Verus reports places inside the macro for these."""
    out = {}
    for m in re.finditer(r'^property! \{', code_only(source), re.M):
        end = closing(source, m.end() - 1)
        head = re.compile(r'^\s*(?:impl\s+(\w+)\s+)?(?:pub(?:\([^)]*\))?\s+)?(?:proof\s+)?fn\s+(\w+)', re.M).search(source, m.end(), end)
        if not head: continue
        name = '::'.join(x for x in head.groups() if x)
        body, clauses = None, []
        for part in re.finditer(r'^    (on entry|on return|requires|ensures|implementation)\s*\{', source[m.start():end], re.M):
            a = m.start() + part.end() - 1; b = closing(source, a)
            if part[1] == 'implementation': body = [a, b]; continue
            role = {'requires': 'given', 'ensures': 'then'}.get(part[1], 'name')
            i = a + 1
            while c := re.compile(r'"((?:[^"\\]|\\.)*)"\s*=>\s*\[').search(source, i, b):
                i = closing(source, c.end() - 1); key, _, words = c[1].partition(':')
                clauses.append(dict(role=role, key=key, words=words.strip(), start=c.end(), end=i - 1, label=c.start()))
        out[name] = dict(start=m.start(), end=end, body=body, clauses=clauses)
    return out


def run(source_file, verus, *extra, started=None, logs=None):
    """One fresh Verus process. Returns its exit code, its report, its diagnostics and its resolved form of the file."""
    with tempfile.TemporaryDirectory() as tmp:
        process = subprocess.Popen([verus, '--crate-type', 'lib', '--crate-name', CRATE, '--output-json', '--log-dir', tmp, '--log', 'vir',
                                    *extra, str(Path(source_file).resolve())],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, cwd=tmp, start_new_session=True)
        if started: started(process)
        out, err = process.communicate(timeout=1800)
        if logs: logs(Path(tmp))
        vir = Path(tmp) / 'crate.vir'
        # Stopped or crashed, it may have written only part of the file: that says nothing about what is in the text.
        whole = process.returncode in (0, 1) and vir.exists()
        return process.returncode, out, err, parse(vir.read_text()) if whole else None


def read(source_file, verus):
    source = Path(source_file).read_text()
    code, out, err, tree = run(source_file, verus)
    if tree is None: raise SystemExit(f'Verus could not read {source_file}:\n{err}')
    accepted = code == 0 and json.loads(out)['verification-results']['success']
    errors = [] if accepted else [l for l in err.split('\n') if l.startswith('error')]
    return records(tree, source, Path(source_file).name, accepted), errors, 'Verus'


def _conditions(node):
    """The outer expressions of each condition, without descending into their subexpressions."""
    if not isinstance(node, list): return
    if node[:1] == ['@@']:
        yield node
    else:
        for child in node: yield from _conditions(child)


def _declarations(source):
    """Recover source details erased by lowering to VIR.

    In this VIR, aliases are already substituted, traits are bare paths, and impl
    groups have no span. Split only at item depth, skipping balanced expressions,
    attributes and macro definitions, so a bound like `impl Compress` in a
    parameter list is never mistaken for a new impl.
    """
    code = code_only(source)
    tokens = list(re.finditer(r'\w+|::|[^\s]', code))
    pairs, stack = {}, []
    for j, t in enumerate(tokens):
        if t[0] in ('(', '[', '{'): stack.append(j)
        if t[0] in (')', ']', '}') and stack: pairs[stack.pop()] = j

    def items(i, limit, prefix=''):
        while i < limit:
            if tokens[i][0] == '#':
                group = i + 1
                if group < limit and tokens[group][0] == '!': group += 1
                if group in pairs:
                    i = pairs[group] + 1
                    continue
            first = i
            if tokens[i][0] == 'pub':
                i += 1
                if i < limit and tokens[i][0] == '(' and i in pairs: i = pairs[i] + 1
            if i < limit and tokens[i][0] == 'unsafe': i += 1
            if i == limit: break
            keyword, start = tokens[i][0], tokens[i].start()
            a = tokens[first].start()
            i += 1
            name = tokens[i][0] if i < limit else ''
            while i < limit and tokens[i][0] not in (';', '{'):
                i = pairs.get(i, i) + 1
            if i == limit: break
            stop = pairs.get(i, i)
            b = tokens[stop].end()
            if keyword == 'type' and '=' in code[start:b]:
                yield 'type', prefix + name, a, b, b, ''
            if tokens[i][0] == '{' and stop > i:
                if keyword in ('trait', 'impl') and '$' not in code[start:tokens[i].start()]:
                    yield keyword, prefix + name, a, tokens[i].end(), b, source[start:tokens[i].start()].rstrip()
                elif keyword in ('mod', 'verus'):
                    yield from items(i + 1, stop, prefix + name + '::' if keyword == 'mod' else prefix)
            i = stop + 1

    yield from items(0, len(tokens))


def _leading(source, at):
    """Include mode keywords before the VIR span, documentation and attributes, but no surrounding impl."""
    row = source.rfind('\n', 0, at) + 1
    code = code_only(source)
    floor = max(code.rfind(k, row, at) for k in '{};') + 1
    if floor > row:
        return floor + len(code[floor:at]) - len(code[floor:at].lstrip())
    while row:
        prev = source.rfind('\n', 0, row - 1) + 1
        prefix = source[prev:row].lstrip()
        if not (prefix.startswith('//') or (prefix.startswith('#[') and code[prev:row].rstrip().endswith(']'))): break
        row = prev
    return row


def _visibility(source, vir=None):
    # VIR's restricted_to at the root module cannot distinguish private from pub(crate).
    if vir and field(field(vir, ':visibility'), ':restricted_to') == 'None': return 'pub'
    m = re.match(r'\s*(?:#\[[^\]]+\]\s*)*(pub\b(?:\s*\([^)]*\))?)', source)
    return ''.join(m[1].split()) if m else ''


def _attributes(vir, header):
    attrs = []
    if vir[0] == 'Datatype':
        if field(vir, ':proxy') != 'None': attrs.append('external_type_specification')
        if field(vir, ':transparency')[1] == 'Never': attrs.append('external_body')
    else:
        flags = field(vir, ':attrs')
        for key, label in (('spinoff_prover', 'spinoff_prover'), ('is_type_invariant_fn', 'type_invariant'),
                           ('broadcast_forall', 'broadcast'), ('no_cheating_trusted', 'trusted'),
                           ('memoize', 'memoize'), ('bit_vector', 'bit_vector'), ('nonlinear', 'nonlinear_arith')):
            if field(flags, ':' + key) == 'true': attrs.append(label)
        if field(flags, ':is_external_body') == 'true':
            attrs.append('uninterp' if field(vir, ':mode') == 'Spec' and 'uninterp' in header.split() else 'external_body')
        if (field(vir, ':mode') == 'Spec' and field(vir, ':body') != 'None'
                and field(vir, ':opaqueness')[1] == 'Opaque'): attrs.append('opaque')
    # Datatypes lack FunctionAttrs. Preserve explicit trusted marks there too.
    if 'trusted' not in attrs and re.search(r'#\s*\[\s*verus\s*::\s*trusted\b', header): attrs.append('trusted')
    return attrs


def _trust(item, attrs, gives_up):
    if item == 'assume_specification': return 'assume_specification'
    if 'uninterp' in attrs: return 'uninterp spec fn'
    if 'external_body' in attrs: return 'external_body type' if item in ('struct', 'enum') else 'external_body fn'
    if gives_up: return 'assume/admit in body'
    if 'trusted' in attrs: return 'trusted closure'


def _without_constructor_names(node, structs):
    """Rust stores a struct's name twice, in its type path and in its sole constructor."""
    if not isinstance(node, list): return node
    if node[:2] == ['>', 'Ctor'] and node[2][2] in structs:
        node[3] = '<constructor>'
    if node[:1] == ['FieldOpr'] and field(node, ':datatype')[2] in structs:
        node[node.index(':variant') + 1] = '<constructor>'
    for child in node: _without_constructor_names(child, structs)
    return node


def records(tree, source, file_name, accepted=True):
    """One record per source item. All ranges are absolute character offsets before display dedenting."""
    lines, parts, info, bodies, trusted = source.split('\n'), {}, {}, {}, {}
    offset = [0]
    for l in lines: offset.append(offset[-1] + len(l) + 1)
    def indexes(span):
        l0, c0, l1, c1 = span
        return [offset[l0 - 1] + c0 - 1, offset[l1 - 1] + c1 - 1]

    masked = code_only(source)
    blocks, layouts = properties(source), list(_declarations(source))
    glue, whole, structs = {}, {}, set()
    for item in tree:
        if item[:1] != ['@'] or item[2][0] not in ('Function', 'Datatype'): continue
        span, body = position(item[1]), item[2]
        path, proxy = field(body, ':name')[2], field(body, ':proxy')
        if not path.startswith(CRATE + '::') and not (proxy != 'None' and CRATE + '::' in str(proxy)): continue
        at, end = indexes(span)
        sig_end = end
        start, checked = _leading(source, at), None
        owner = None
        name = display(path, span[0], lines)
        mode, gap = None, False
        if body[0] == 'Datatype':
            if proxy != 'None': name = display(proxy[2], span[0], lines)
            kind = 'type'
            # A one-variant enum and a struct have the same VIR representation.
            what = 'enum' if len(field(body, ':variants')) != 1 or 'enum' in masked[at:end].split() else 'struct'
            meaning = [what, field(body, ':typ_params'), field(body, ':typ_bounds'), field(body, ':variants')]
            if what == 'struct': structs.add(path)
        else:
            mode, code = field(body, ':mode').lower(), field(body, ':body')
            what = 'assume_specification' if proxy != 'None' else {'Const': 'const', 'Static': 'static'}.get(field(body, ':item_kind')[1], 'fn')
            keys = [':typ_params', ':typ_bounds', ':params', ':outer_ret']
            keys += [':body', ':decrease'] if mode == 'spec' else [':require', ':ensure', ':returns', ':unwind_spec', ':mask_spec']
            meaning = [mode, what] + [field(body, k) for k in keys]
            if mode == 'spec' and field(body, ':require'):
                meaning.append(field(body, ':require'))  # recommendations on the specification's domain
            if isinstance(code, list):
                bounds = position(code[1])
                first, last = indexes(bounds)
                end = last if mode == 'spec' else first
                if mode != 'spec': checked = bounds
                # The expression's VIR span omits the semicolon of a constant.
                if what in ('const', 'static') and (semi := re.match(r'\s*;', masked[last:])):
                    if checked: checked = (*bounds[:3], bounds[3] + semi.end())
                    else: end += semi.end()
            elif masked[end - 1:end] != ';':
                # VIR omits external_body stubs and the trailing ';' of declarations.
                # Start at the signature end, skipping any nested expression in a contract.
                last = end
                for clause in _conditions([field(body, ':require'), field(body, ':ensure')]):
                    last = max(last, indexes(position(clause[1]))[1])
                delim = re.compile(r'[;{]').search(masked, last)
                if delim: end = closing(source, delim.start()) if delim[0] == '{' else delim.end()
            if mode != 'spec':
                # An implementation promises the trait method's contract under this implementation's definitions.
                if (role := field(body, ':kind'))[1:2] == ['TraitMethodImpl']: meaning.append(role)
                bodies[path] = code
                gap = gives_up(code, lines)
            kind = {'spec': 'definition', 'proof': 'theorem', 'exec': 'function'}[mode]
            for tag, label, _, opening, close, header in layouts:
                if tag not in ('impl', 'trait') or not opening <= at < close: continue
                # The impl's ordinal in a VIR path is not its type name.
                trait = None
                if tag == 'trait':
                    member_of, trait = label, label
                else:
                    head = re.sub(r'^impl\s*(?:<[^>]*>\s*)?', '', header)
                    if ' for ' in head: trait, head = head.rsplit(' for ', 1)
                    member_of = head.split('<', 1)[0].strip()
                    module = label.rpartition('::')[0]
                    if module and '::' not in member_of: member_of = module + '::' + member_of
                    if module and trait and '::' not in trait: trait = module + '::' + trait
                name = member_of + '::' + name.split('::')[-1]
                owner = dict(path=member_of, header=header, trait=trait)
                break
        header = masked[start:sig_end]
        attrs = _attributes(body, header)
        trusted[path] = _trust(what, attrs, gap)
        parts[path] = clean(meaning, {})
        if what == 'struct':
            variant = parts[path][-1][0]
            variant[variant.index(':name') + 1] = '<constructor>'
        glue[path] = [field(body, k) for k in (':opaqueness', ':attrs')] if body[0] == 'Function' else []
        whole[path] = (body, checked)
        indent = len(re.match(' *', source[start:])[0]) if owner else 0
        info[path] = dict(name=name, kind=kind, start=start, end=end, line=span[0], owner=owner, indent=indent,
                          mode=mode, item=what, attrs=attrs, visibility=_visibility(header, body), trusted=trusted[path])

    for p in parts: _without_constructor_names(parts[p], structs)

    # Verus names a trait, or the implementation of one that a call passes in, as a whole. Each stands for its methods: code that
    # hands over a `Compressor` relies on `Compressor::call`, though it never says so.
    whole_of = {i[1]: [p for p in parts if p.startswith(i[1] + '::') and '::' not in p[len(i[1]) + 2:]]
                for i in tree if i[:1] in (['trait'], ['trait_impl']) and i[1].startswith(CRATE + '::')}

    for tag, name, a, b, limit, _ in layouts:
        if tag == 'impl': continue
        path = CRATE + '::' + '::'.join('t%' + p for p in name.split('::'))
        if tag == 'trait' and path not in whole_of: continue
        # Alias syntax is the only surviving record of its definition. VIR consumers
        # already see the substituted type. Omit the declaration name from the key.
        words = re.findall(r'\w+|::|[^\s]', masked[a:b])
        parts[path] = [tag, words[words.index(tag) + 2:], whole_of.get(path, [])]
        whole[path], glue[path] = (None, None), []
        start = _leading(source, a)
        if tag == 'trait' and not masked[b:limit - 1].strip(): b = limit
        info[path] = dict(name=name, kind='type', item=tag, mode=None, owner=None, indent=0,
                          start=start, end=b, line=source.count('\n', 0, a) + 1,
                          attrs=[], visibility=_visibility(masked[start:b]), trusted=None)
        if b != limit: info[path]['container_end'] = limit

    def mentioned(node):
        if isinstance(node, str): return [node] if node in parts else whole_of.get(node, [])
        return [x for n in node for x in mentioned(n)]

    uses = {p: [q for q in dict.fromkeys(mentioned(parts[p])) if q != p] for p in parts}
    calls = {p: list(dict.fromkeys(mentioned(bodies.get(p, [])))) for p in parts}

    def assumed(path):
        # Trust is transitive through both the specification and the executed/proof body.
        seen, todo = {path}, [path]
        while todo:
            p = todo.pop()
            for q in uses[p] + calls[p]:
                if q not in seen:
                    todo.append(q)
                    seen.add(q)
        return [p for p in info if p in seen and trusted.get(p) and (p != path or trusted[p] == 'assume/admit in body')]

    memo = {}
    def digest(path, deep, trail=()):
        """Return the fingerprint and the still-open names it passed through, so recursion is cached only when complete."""
        if path in memo and deep: return memo[path], set()
        opened = set()
        def fill(node):
            if isinstance(node, list): return [fill(x) for x in node]
            if node in whole_of and node not in parts: return [fill(p) for p in whole_of[node]]
            if node not in parts: return node
            if node == path: return '<itself>'
            if not deep: return node
            if node in trail: opened.add(node); return f'<{len(trail) - trail.index(node)} up>'
            h, inner = digest(node, True, trail + (path,)); opened.update(inner - {path}); return h
        h = hashlib.sha256(json.dumps(fill(parts[path])).encode()).hexdigest()[:24]
        if deep and not opened: memo[path] = h
        return h, opened

    made = {}  # given(..) and guarantees(..), which the macro writes for proofs to use, belong to the property they restate
    for p in info:
        name = info[p]['name'].split('::')
        owner = next((b for b in blocks if b.split('::')[-1] == name[-2]), None) if len(name) > 1 and name[-1] in ('precondition', 'postcondition') else None
        if owner: made[p] = owner
        elif mine := next((b for b in blocks if b.split('::')[-1] == name[-1] and (len(name) == 1 or name[0].startswith('impl&%'))), None): info[p]['name'] = mine
    called = lambda p: made.get(p, info[p]['name'])
    closed = {}
    def seen_by_prover(path, trail=()):
        """What another item's check can see of this one: its meaning, and whether its definition is hidden."""
        if path not in closed:
            below = [p for p in uses[path] if p not in trail]
            h = [digest(path, True)[0], glue[path], sorted(seen_by_prover(p, trail + (path,)) for p in below)]
            h = hashlib.sha256(json.dumps(h).encode()).hexdigest()[:24]
            if trail: return h
            closed[path] = h
        return closed[path]

    def check_key(path):
        """Everything the check of this item depends on. The same key means the same question to the prover."""
        body = whole[path][0]
        inside = clean([field(body, k) for k in (':body', ':decrease', ':decrease_when', ':decrease_by')], {}) if body and body[0] == 'Function' else []
        used = sorted({seen_by_prover(p) for p in mentioned(inside) + [path] if p in parts})
        return hashlib.sha256(json.dumps([inside, used, glue[path]]).encode()).hexdigest()[:24]

    def clauses(path, block):
        body = whole[path][0]
        if not body or body[0] != 'Function': return []
        names = lambda paths: list(dict.fromkeys(called(p) for p in paths if p != path))
        roles = {'given': 'requires', 'then': 'ensures', 'name': 'let'}
        if not block:
            out = []
            for old, key in (('given', ':require'), ('then', ':ensure')):
                role = roles[old]
                for n, node in enumerate(_conditions(field(body, key)), 1):
                    label, _, words = (note(node) or '').partition(':')
                    expr = node[2][3] if note(node) else node
                    a, b = indexes(position(expr[1]))
                    out.append(dict(role=role, role_was=old, key=label or f'{role} {n}', words=words.strip(),
                                    start=a, end=b, expr=[a, b], uses=names(mentioned(expr))))
            return out

        # A property! clause expands to a block containing all of its let bindings.
        # Attribute each call to the expression in which it is written, not every
        # generated copy of the binding in subsequent postconditions.
        out = [dict(c, role=roles[c['role']], role_was=c['role'], expr=[c['start'], c['end']], uses=[])
               for c in block['clauses']]
        def collect(node):
            if not isinstance(node, list): return
            if node[:1] == ['@@'] and (span := position(node[1])) and span[2] <= len(lines):
                a, b = indexes(span)
                for c in out:
                    if c['start'] <= a < b <= c['end']:
                        c['uses'].extend(names(mentioned(node)))
                        return
            for child in node: collect(child)
        collect(field(body, ':require'))
        collect(field(body, ':ensure'))
        for c in out:
            c['uses'] = list(dict.fromkeys(c['uses']))
            if c['role'] == 'let' and (binding := re.match(r'\s*let\s+\w+\s*=\s*', masked[c['start']:c['end']])):
                c['expr'][0] += binding.end()
        return out

    records = []
    for path, r in info.items():
        if path in made: continue
        status = 'accepted' if accepted else 'rejected'
        if trusted.get(path) in ('assume_specification', 'external_body fn'): status = 'assumed'
        if trusted.get(path) == 'assume/admit in body': status = 'gap'
        block = blocks.get(r['name'])
        r['body'] = indexes(whole[path][1]) if whole[path][1] else None
        if block:
            r.update(start=block['start'], end=block['body'][0] if block['body'] else block['end'], body=block['body'],
                     container_end=block['end'], line=source.count('\n', 0, block['start']) + 1, indent=0, owner=None)
        records.append(dict(r, id=digest(path, True)[0], own=digest(path, False)[0], text=source[r['start']:r['end']].rstrip(),
                            path=path, clauses=clauses(path, block), check=check_key(path),
                            calls=[c for c in dict.fromkeys(called(p) for p in calls[path]) if c != r['name']],
                            uses=list(dict.fromkeys(called(p) for p in uses[path])), assumes=[called(p) for p in assumed(path)],
                            status=status if r['kind'] in ('theorem', 'function') else ''))
    records.sort(key=lambda r: r['start'])
    import vir_nodes
    vir_nodes.enrich(records, source, whole, made, Path(file_name).name)
    aliases = {r['name'] for r in records if r['item'] == 'type'}
    for r in records:
        for ref in r['refs']:
            if ref['kind'] == 'type' and ref['object'] in aliases:
                links = r['calls'] if r['body'] and r['body'][0] <= ref['start'] else r['uses']
                if ref['object'] not in links: links.append(ref['object'])
    return records
