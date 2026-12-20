"""Source projections of Verus's crate.vir.

All offsets here are absolute, half-open character offsets. Only the store knows
cell ids, indentation and presentation coordinates. VIR spans often cover an
entire invocation, point at a macro definition, or point at a keyword alone.
Use the resolved target to locate a token *within* its span. Never resolve a
call by searching other cells for the same name.
"""
import re
from verus_reader import closing, code_only, field, note, position, rust_string


def children(node):
    """Direct spanned children, skipping VIR's unspanned tuples, fields, etc."""
    if isinstance(node, list):
        if node[:1] in (['@'], ['@@']):
            yield node
        else:
            for part in node:
                yield from children(part)


def descendants(node):
    for part in children(node):
        yield part
        yield from descendants(part[2])


def name_of(ident):
    if isinstance(ident, list) and ident[:1] == ['VarIdent']:
        return rust_string(ident[1])
    return ''


def typename(t):
    if not isinstance(t, list) or len(t) < 2: return '?'
    k = t[1]
    if k == 'Int': return ''.join(t[2][1:]).lower()
    if k == 'Bool': return 'bool'
    if k == 'MutRef': return '&mut ' + typename(t[2])
    if k == 'Decorate':
        tag, inner = t[2][1], typename(t[-1])
        return '&' + inner if tag == 'Ref' else f'{tag}<{inner}>'
    if k == 'Primitive':
        args = list(map(typename, t[3]))
        if t[2][1] in ('Array', 'Slice'): return '[' + '; '.join(args) + ']'
        return t[2][1]
    if k == 'Datatype':
        args = ', '.join(map(typename, t[3]))
        if t[2][1] == 'Tuple': return '(' + args + ')'
        name = t[2][-1].split('::')[-1].removeprefix('t%')
        return name + ('<' + args + '>' if args else '')
    if k in ('TypParam', 'ConstInt'): return t[2].strip('"')
    return k


SYMBOL = dict(And='&&', Or='||', Implies='==>', Eq='==', Ne='!=', ExtEq='=~=',
              Ge='>=', Le='<=', Gt='>', Lt='<', Not='!', BitNot='!', Add='+',
              Sub='-', Mul='*', EuclideanMod='%', EuclideanDiv='/', Shr='>>',
              Shl='<<', BitAnd='&', BitOr='|', BitXor='^', Clip='as',
              MutRefFuture='final', Trigger='trigger')


def symbol(op):
    k = op[1]
    if k in ('Inequality', 'Arith', 'Bitwise'): k = op[2][1]
    return SYMBOL.get(k, k)


def target(x):
    """Use the concrete impl if resolved, otherwise the trait."""
    if x[1] == 'Call':
        t = field(x, ':target')
        if not t or t[1] != 'Fun': return
        return field(field(t[2], ':resolved') or t[3], ':path')
    if x[1] in ('StaticVar', 'ConstVar', 'Fuel'): return field(x[2], ':path')
    if x[1] == 'Ctor' and x[2][1] == 'Path': return x[2][2]


def enrich(records, source, whole, made, file_name=None):
    """Join resolved expressions with their source clauses before Store.resolve."""
    paths = {r['path']: r for r in records}
    names = {r['name']: r for r in records}
    for path, owner in made.items():
        if owner in names: paths[path] = names[owner]
    offsets = [0] + [m.end() for m in re.finditer('\n', source)]
    code = code_only(source)
    types = {r['name']:r for r in records if r['kind'] == 'type'}
    for r in records:
        body = whole.get(r['path'], (None,))[0]
        Item(r, source, code, offsets, paths, names, types, made, file_name).read(body)


class Item:
    def __init__(self, r, source, code, offsets, paths, names, types, made, file_name):
        self.r, self.source, self.code, self.offsets = r, source, code, offsets
        self.paths, self.names, self.types, self.made = paths, names, types, made
        self.file_name = file_name
        self.start, self.end = r['start'], (r['body'] or [0, r['end']])[1]
        self.refs, self.scope, self.ghost, self.params = {}, [], set(), {}

    def span(self, node, bounds=None):
        if not isinstance(node, list) or not node: return
        # A macro invocation can point inside another crate on the same line.
        if self.file_name and not node[1].rsplit('/',1)[-1].lstrip('"').startswith(self.file_name + ':'): return
        p = position(node[1])
        if not p or max(p[0], p[2]) > len(self.offsets): return
        a, b = self.offsets[p[0]-1] + p[1]-1, self.offsets[p[2]-1] + p[3]-1
        low, high = bounds or (self.start, self.end)
        if low <= a < b <= high: return a, b

    def ref(self, bounds, word, kind, obj=None, last=False):
        if not bounds or not word: return
        a, b = bounds
        hits = list(re.finditer(r'(?<!\w)' + re.escape(word) + r'(?!\w)', self.code[a:b]))
        if not hits: return
        m = hits[-1] if last else hits[0]
        u, v = a + m.start(), a + m.end()
        clause = next((c['key'] for c in self.r['clauses'] if c['start'] <= u < c['end']), None)
        self.refs.setdefault((u, v), dict(start=u, end=v, object=obj, clause=clause, kind=kind))

    def binding(self, node, kind, lo, hi, mode=None):
        """The outer parameter span of a property can be the macro definition."""
        decl = node[2]
        name, t = name_of(field(decl, ':name')), field(decl, ':typ')
        if not name or '%' in name: return
        if kind in ('param', 'result'): self.params[name] = field(decl, ':name')
        bounds = self.span(node)
        if kind in ('param', 'result'):
            head = self.code[self.start:self.r['end']]
            key = r'\b' + re.escape(name) + r'\b(?=\s*(?:[:,)]|$))'
            m = re.search(key, head)
            if m: bounds = (self.start + m.start(), self.start + m.end())
        if not bounds: return
        if field(decl, ':unwrapped_info') not in (None, 'None'):
            mode = 'ghost'
            if t[1] == 'Decorate': t = t[-1]
        typ = typename(t)
        mode = mode or field(decl, ':mode').lower()
        a, b = bounds
        if kind == 'local':
            m = re.search(r'\b' + re.escape(name) + r'\b', self.code[a:b])
            if not m: return
            a, b = a + m.start(), a + m.end()
        if 'impl%' in typ:
            written = re.match(r'\s*:\s*([^,)]+)', self.code[b:self.r['end']])
            if written and 'impl ' in written[1]: typ = written[1].strip()
        if mode == 'spec': mode = 'ghost'
        if kind == 'result': lo = hi = a
        binding = dict(kind=kind, start=a, end=b, lo=lo, hi=hi, name=name, type=typ, mode=mode)
        if binding not in self.scope: self.scope.append(binding)
        self.ref((a,b), name, 'param' if kind == 'result' else kind)

    def reference(self, x, bounds):
        """Expression references are selected by path or VarIdent, not spelling."""
        k, path = x[1], target(x)
        if k in ('Local', 'Var', 'VarAt') and x[0] != 'Pattern':
            name = name_of(x[2])
            if name == 'receiver' and 'self' in self.params: name = 'self'
            param = self.params.get(name) == x[2]
            self.ref(bounds, name, 'param' if param else 'local')
        elif k == 'Field':
            self.ref(bounds, field(x[2], ':field').strip('"'), 'field', last=True)
        elif path in self.paths:
            r = self.paths[path]
            kind = {'proof':'proof fn', 'spec':'spec fn'}.get(r.get('mode'), 'function')
            if r['kind'] == 'type' or k == 'Ctor': kind = 'type'
            if k in ('ConstVar', 'StaticVar'): kind = 'const'
            word = r['name'].split('::')[-1]
            a, b = bounds
            if k == 'Fuel' and self.code.startswith('reveal', a):
                opening = self.code.find('(', a, b+1)
                if opening >= 0: b = min(self.end, closing(self.source, opening))
            if k == 'Call':
                # Exclude the receiver of a method and any arguments (a.f().f(x.f())).
                children_ = list(children(field(x, ':args')))
                if children_ and (receiver := self.span(children_[0], bounds)) and receiver[0] == a:
                    a = receiver[1]
                if path in self.made: kind = 'spec fn'
            self.ref((a, b), word, kind, r['name'])

    def types_in_source(self, body):
        # VIR retains types but routinely erases aliases. Restrict source
        # lookup to explicit type positions, corroborated by a resolved path
        # or impl header where possible, excluding a shadowing type parameter.
        if not self.types: return
        params = field(body or [], ':typ_params') or []
        parameters = {p.strip('"') for p in params if isinstance(p,str)}
        known = {name.split('::')[0] for name in self.r['uses'] + self.r['calls']}
        for path in self.r['calls']:
            owner = self.names.get(path, {}).get('owner')
            if owner: known.update(re.findall(r'\b\w+\b', owner['header']))
        for m in re.finditer(r'\b\w+\b', self.code[self.start:self.end]):
            word = m[0]
            if word not in self.types or word == self.r['name'] or word in parameters: continue
            if word not in known and self.types[word]['item'] != 'type' and body: continue
            a, b = self.start + m.start(), self.start + m.end()
            if (a, b) in self.refs: continue
            left = self.code[self.start:a].rstrip()
            right = self.code[b:self.end].lstrip()
            if (right.startswith('::') or re.search(r'(?:->|(?<!:):|\bimpl|\bas|\bfor|<)\s*(?:&\s*(?:mut)?)?$', left)
                    or (left.endswith(',') and left.rfind('<') > left.rfind('>') and right.startswith('>'))):
                self.ref((a, b), word, 'type', word)

    def read(self, body):
        if body and body[0] == 'Function':
            for p in field(body, ':params'): self.binding(p, 'param', self.start, self.end)
            self.binding(field(body, ':inner_ret'), 'result', self.start, self.end)
            self.clauses(body)
            for hidden in field(body, ':hidden') or []:
                # VIR stores hide(f) as a resolved path without a span.
                if r := self.paths.get(field(hidden, ':path')):
                    word = r['name'].split('::')[-1]
                    pattern = r'\bhide\s*\(\s*(?:\w+::)*(' + re.escape(word) + r')\s*\)'
                    for m in re.finditer(pattern, self.code[self.start:self.end]):
                        self.ref((self.start+m.start(1),self.start+m.end(1)), word, 'spec fn', r['name'])
                        self.ghost.add((self.start+m.start(), self.semi(self.start+m.end()), 'hide'))
            self.ghost_clause('decreases', field(body, ':decrease') or [], self.start, self.r['end'])
            expr = field(body, ':body')
            if isinstance(expr, list) and field(body, ':mode') == 'Spec':
                self.r['ast'] = self.ast(expr, (self.start, self.end))
            for n in descendants([expr, field(body, ':decrease')]):
                if n[0] == '@@' and (bounds := self.span(n)): self.reference(n[2], bounds)
            if self.r['body'] and isinstance(expr, list):
                self.visit(expr, self.r['body'][1], field(body, ':mode') == 'Proof')
        self.types_in_source(body)
        refs = [self.refs[k] for k in sorted(self.refs)]
        for c in self.r['clauses']:
            extras = [x['object'] for x in refs if x['clause'] == c['key'] and x['object']]
            c['uses'] = list(dict.fromkeys(c.get('uses', []) + extras))
        self.r.update(refs=refs, ghost=[list(entry) for entry in sorted(self.ghost)], scope=self.scope)

    def clauses(self, body):
        clauses = self.r['clauses']
        if not clauses: return
        # Verus repeats the macro's let bindings in each postcondition. Match
        # declarations by their *source span*, never by their label alone.
        roots = list(children([field(body, ':require'), field(body, ':ensure')]))
        bindings = {}
        for n in descendants(roots):
            if n[2][:2] == ['Stmt', 'Decl'] and (span := self.span(n)):
                bindings[span] = field(n[2], ':init')
        by_label = {(note(n) or '').partition(':')[0]:n for n in roots if note(n)}
        for c in clauses:
            a, b = c['start'], c['end']
            bounds = tuple(c.get('expr', (a,b)))
            if c['role'] in ('name', 'let'):
                node = next((value for (u,v),value in bindings.items() if a <= u < v <= b), None)
                if not isinstance(node, list): continue
                if node[2][:2] == ['Place', 'Temporary']: node = node[2][2]
                if node[2][:2] == ['>', 'Block'] and not self.span(node, bounds): node = node[2][-1]
                if m := re.match(r'\s*let\s+(\w+)\s*=\s*', self.code[a:b]):
                    bounds = (a + m.end(), b)
                    self.ref((a, a+m.end()), m[1], 'local')
            else:
                node = by_label.get(c['key']) or next((n for n in roots if self.span(n, (a,b))), None)
                if node and note(node):
                    node = node[2][-1]
                    if node[2][:2] == ['>', 'Block']: node = node[2][-1]
            if isinstance(node, list) and node:
                c['ast'] = self.ast(node, bounds)

    def ast(self, node, bounds):
        x, typ = node[2], typename(node[3]) if len(node) > 3 else '()'
        k, op = x[1], x[1].lower()
        span = self.span(node, bounds)
        a, b = span or bounds
        # For a macro-only node, the enclosing written expression is the most
        # precise available source region. Mark it instead of fabricating a span.
        meta = {} if span else dict(expanded=True)
        kids = list(children(x))
        self.reference(x, (a,b))
        if k in ('ReadPlace', 'Temporary', 'DerefMut', 'Ghost') and kids:
            out = self.ast(kids[0], (a,b))
            out['type'] = typ
            return out
        if k == 'Block' and len(kids) == 1 and not x[2]:
            return self.ast(kids[0], (a,b))
        if k in ('Local', 'Var', 'VarAt') and x[0] != 'Pattern':
            op = 'name'
            meta['name'] = name_of(x[2])
            if meta['name'] == 'receiver' and 'self' in self.params: meta['name'] = 'self'
        elif k == 'Field':
            meta['name'] = field(x[2], ':field').strip('"')
            if not span and meta['name'] in ('0','1') and re.search(r'\bself\b', self.code[a:b]):
                # property! rewrites self to receiver.0 or receiver.1.
                m = re.search(r'\bself\b', self.code[a:b])
                a, b = a + m.start(), a + m.end()
                op, kids, meta = 'name', [], dict(name='self')
                self.ref((a,b), 'self', 'param')
        elif k == 'Const': meta['value'] = x[2][-1]
        elif k in ('Binary','Logical','Unary','BinaryOpr','UnaryOpr'): op = symbol(x[2])
        elif k == 'Multi' and x[2][1] == 'Chained':
            op, meta['ops'] = 'chain', [symbol(o) for o in x[2][2]]
        elif k in ('Call','ConstVar','StaticVar','Ctor'):
            path = target(x)
            if path:
                meta['name'] = path.split('::')[-1].removeprefix('t%')
                if path in self.paths: meta['object'] = self.paths[path]['name']
                else: meta['path'] = path
            if k in ('StaticVar','ConstVar'): op = 'name'
        elif k == 'Decl':
            op = 'let'
            pattern = field(x, ':pattern')
            if pattern[2][1] == 'Var': meta['name'] = name_of(field(pattern[2][2], ':name'))
            kids = list(children(field(x, ':init')))
            # The Decl span covers just the pattern. Include the initializer.
            if kids and (init := self.span(kids[0], bounds)): b = init[1]
        elif k in ('Quant','Closure'):
            if k == 'Quant': op = x[2][0].lower()
            meta['binders'] = [dict(name=name_of(i[1]), type=typename(i[2]), kind='local') for i in x[-2]]
            for binder in meta['binders']: self.ref((a,b),binder['name'],'local')
            inner = x[-1]
            triggers = []
            if inner[2][1] == 'WithTriggers':
                triggers = [[self.ast(e, (a,b)) for e in group] for group in field(inner[2], ':triggers')]
                inner = field(inner[2], ':body')
            if k == 'Quant':
                groups = {}
                for tr in self.trigger_terms(inner):
                    group = tr[2][2][2][-1]
                    groups.setdefault(str(group), []).append(self.ast(tr[2][-1], (a,b)))
                meta['triggers'] = triggers + list(groups.values())
            meta['body'] = self.ast(inner, (a,b))
            kids = []
        if kids: meta['args'] = [self.ast(n, (a,b)) for n in kids]
        return dict(op=op, type=typ, start=a, end=b, **meta)

    def trigger_terms(self, expr):
        if expr[2][1] == 'Quant': return
        if expr[2][:2] == ['>', 'Unary'] and expr[2][2][1] == 'Trigger': yield expr
        for n in children(expr[2]): yield from self.trigger_terms(n)

    def semi(self, end):
        m = re.match(r'\s*;', self.code[end:self.end])
        return end + m.end() if m else end

    def statement_end(self, start, limit):
        """A VIR let span stops at the pattern. Skip nested blocks, array
        lengths and erased casts until the statement's own semicolon."""
        i = start
        while i < limit:
            c = self.code[i]
            if c == ';': return i + 1
            if c in ')]}': break
            i = closing(self.source, i) if c in '([{' else i+1
        return start

    def fact(self, kind, bounds, lo, hi, **kwargs):
        if bounds and lo < hi:
            self.scope.append(dict(kind=kind, start=bounds[0], end=bounds[1], lo=lo, hi=hi, **kwargs))

    def ghost_clause(self, kind, terms, a, b):
        """Fold the keyword and separators too. Otherwise e.g. an erased
        invariant list would leave 'invariant , , ,' in executable code."""
        if not terms: return a
        key = r'\b' + kind + r'(?:_except_break)?\b'
        header = re.search(key, self.code[a:b])
        if not header: return a
        end = a + header.end()
        spans = [bounds for n in terms if (bounds := self.span(n, (end,b)))]
        if not spans: return a
        end = max(v for _,v in spans)
        if comma := re.match(r'\s*,', self.code[end:b]): end += comma.end()
        self.ghost.add((a+header.start(),end,kind))
        return end

    def assertion(self, x, a, b, hi):
        # VIR frequently reports just the six letters 'assert'. Recover the
        # surrounding group and optional by (...) { ... } from this anchor.
        m = re.match(r'assert\b\s*(?!\!)', self.code[a:self.end])
        if not m or self.code[a:a+7] == 'assert!': return
        at = a + m.end()
        if self.code[at:at+1] == '(':
            end = closing(self.source, at)
            expr = (at+1, end-1)
        elif x[1] == 'AssertBy' and (proof := self.span(field(x, ':proof'))):
            end = proof[1]
            expr = (at, self.code.rfind('by', at, proof[0]))
            if expr[1] <= at: return
        else: return
        if by := re.match(r'\s*by\s*', self.code[end:self.end]):
            end += by.end()
            if self.code[end:end+1] == '(': end = closing(self.source, end)
            if re.match(r'\s*requires\b', self.code[end:self.end]):
                end = self.statement_end(end, hi)
            elif block := re.match(r'\s*\{', self.code[end:self.end]):
                end = closing(self.source, end + block.end()-1)
        end = self.semi(end)
        if end > self.end: return
        self.ghost.add((a, end, 'assert'))
        self.fact('assert', expr, end, hi)

    def declare(self, x, span, hi, proof):
        init = field(x, ':init')
        pat = field(x, ':pattern')
        mode = field(x, ':mode')[1].lower()
        if proof or mode == 'spec': mode = 'ghost'
        a, b = span
        if not re.match(r'(?:mut\s+)?[\w\[(]', self.code[a:b]): return
        if prefix := re.search(r'\blet\s+(?:(?:ghost|tracked)\s+)?$', self.code[max(self.start,a-100):a]):
            start = a - len(prefix[0])
            end = self.statement_end(b, hi)
            if end == b: return
            if re.search(r'\b(?:ghost|tracked)\b', prefix[0]):
                mode = 'ghost'
            if mode != 'exec': self.ghost.add((start,end,'ghost let'))
        elif re.search(r'\bfor\s+$', self.code[max(self.start,a-24):a]): end = b
        else: return
        for p in descendants(pat):
            if p[2][:2] != ['Pattern', 'Var']: continue
            decl = p[2][2]
            name = name_of(field(decl, ':name'))
            if name and self.span(p) and name in self.code[a:b] and end < hi:
                self.binding(['@', p[1], decl], 'local', end, hi, mode)
        if isinstance(init, list):
            # A call nested in an argument is not the value of this binding.
            result = name_of(field(pat[2][2], ':name')) if pat[2][1] == 'Var' else None
            self.visit(init, hi, proof, result or None)

    def loop(self, x, a, b):
        # A while node ends at its condition, a for node spans the whole loop.
        if extent := self.span(field(x, ':body')):
            b = max(b, extent[1])
            self.fact('if', self.span(field(x, ':cond')), *extent)
        written = self.code[a:b]
        header = re.search(r'\b(?:invariant(?:_except_break)?|decreases)\b', written)
        if not header: return
        invs = [field(i, ':inv') for i in field(x, ':invs') or []]
        end = max(self.ghost_clause('invariant', invs, a, b),
                  self.ghost_clause('decreases', field(x, ':decrease'), a, b))
        for i in invs:
            self.fact('loop invariant', self.span(i, (a + header.end(), end)), end, b)

    def visit(self, node, hi, proof, result=None):
        """Use lexical block ends for scope. A branch's facts expire at its
        closing brace. Ignore any synthetic checks inserted for borrow ends."""
        x, bounds = node[2], self.span(node, self.r['body'])
        k = x[1]
        if bounds:
            a,b = bounds
            if k == 'Block' and self.code[a] == '{': hi = min(hi, b)
            elif k == 'Decl':
                if re.match(r'let\s+(ghost|tracked)\b', self.code[a:b]):
                    self.ghost.add((a,self.semi(b),'ghost let'))
                else:
                    self.declare(x, bounds, hi, proof)
                    # Declarations introduced during loop lowering can contain
                    # the entire loop. Descend even without a source-level let.
                    if re.search(r'\blet\s+(?:(?:ghost|tracked)\s+)?$', self.code[max(self.start,a-100):a]):
                        return
            elif k == 'Ghost' and self.code[a] == '{':
                if prefix := re.search(r'\bproof\s*$', self.code[max(self.start,a-80):a]):
                    self.ghost.add((a-len(prefix[0]),self.semi(b),'proof block'))
                    proof = True
            elif k in ('AssertAssume','AssertCompute','AssertBy','AssertQuery') and field(x, ':is_assume') != 'true':
                self.assertion(x,a,b,hi)
            elif k == 'Fuel' and self.code.startswith('reveal',a):
                end = self.code.find('(', a,b+1)
                if end >= 0: self.ghost.add((a,self.semi(closing(self.source,end)),'reveal'))
            elif k == 'Call' and (r := self.paths.get(target(x))):
                if r.get('mode') == 'proof': self.ghost.add((a,self.semi(b),'lemma call'))
                if r.get('mode') != 'spec':
                    args = [self.span(arg, bounds) for arg in field(x, ':args') or []]
                    if all(args):
                        self.fact('call', bounds, self.semi(b), hi, object=r['name'],
                                  args=[self.source[u:v] for u,v in args], result=result)
            elif k == 'If' and self.code[a:a+2] == 'if':
                for kind, branch in zip(('if','else'), x[3:5]):
                    if extent := self.span(branch, bounds):
                        self.fact(kind,self.span(x[2], bounds),*extent)
            elif k == 'Loop':
                self.loop(x,a,b)
                if extent := self.span(field(x, ':body')): hi = min(hi,extent[1])
        for child in children(x):
            self.visit(child, hi, proof, result if k in ('Temporary', 'ReadPlace') else None)
