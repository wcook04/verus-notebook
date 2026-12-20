"""Evaluate Verus's specification expressions over concrete values, in Python.

Covers the part of the language the SHA-256 contracts use: mathematical integers, booleans, `Seq` and its methods,
`seq![..]`, closures, `forall`/`exists` over a range the expression itself bounds, `==>`, `<==>`, `&&&` bullets,
chained comparisons, `let`, `if`, `as` casts, `@`, `is Ok`, `->Ok_0`, and the file's own `spec fn` definitions,
read from the text being checked. Anything else raises `Unsupported`, naming what it could not read. A value Verus
leaves unspecified (an index past the end, `take` beyond the length) raises `Undefined`.

Integers are Python ints, so `+` never wraps; `/` and `%` are Euclidean, as Verus defines them on `int`.
A cast to a machine type (`as u8`) wraps modulo its size; the contracts here only cast values already in range.
"""
import re

import sys
sys.setrecursionlimit(10000)


class Unsupported(Exception):
    """The expression uses something this evaluator cannot read or run."""


class Undefined(Exception):
    """Verus leaves this value unspecified, so no input can show the clause holds there."""


class Seq(tuple):
    """A Verus `Seq`. `byte` marks a sequence of u8, so examples print it as hex."""
    byte = False

    @staticmethod
    def of(items, byte=False):
        s = Seq(items)
        s.byte = byte
        return s


class Obj:
    """A value with spec methods, such as the buffer (`data()`) or the recorder (`seen()`)."""

    def __init__(self, kind, **methods):
        self.kind, self.methods = kind, methods

    def __eq__(self, other):
        return isinstance(other, Obj) and self.kind == other.kind and self.methods == other.methods

    def __repr__(self):
        return f'{self.kind}{self.methods}'


class Closure:
    def __init__(self, params, body, env, ev):
        self.params, self.body, self.env, self.ev = params, body, env, ev

    def __call__(self, *args):
        env = dict(self.env)
        env.update(zip(self.params, args))
        return self.ev(self.body, env)


class Struct(dict):
    """A value written `Name { field: value, .. }`."""
    def __hash__(self): return hash(tuple(self.items()))


class Result:
    def __init__(self, variant, value):
        self.variant, self.value = variant, value

    def __eq__(self, other):
        return isinstance(other, Result) and (self.variant, self.value) == (other.variant, other.value)


class Pure:
    """A Rust closure that was run: its results by argument. `call_ensures(f, (i,), r)` reads as `r == f(i)`, exact for a
    closure that keeps no changing state."""

    def __init__(self, results):
        self.results = results


# ---------------------------------------------------------------------------------------------------- tokens

TOKEN = re.compile(r'''
    (?P<space>\s+|//[^\n]*)
  | (?P<attr>\#!?\[[^\]]*\])
  | (?P<num>0x[0-9a-fA-F_]+(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|isize|int|nat)?
           |\d[\d_]*(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|isize|int|nat)?)
  | (?P<id>[A-Za-z_]\w*)
  | (?P<op><==>|==>|<==|=~~=|=~=|&&&|\|\|\||::|->|=>|==|!=|<=|>=|&&|\|\||<<|>>|[-+*/%<>=!&|^@.,;:()\[\]{}?\#'])
''', re.X)
SUFFIX = re.compile(r'(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|isize|int|nat)$')
BITS = {'u8': 8, 'u16': 16, 'u32': 32, 'u64': 64, 'u128': 128, 'usize': 64, 'i8': 8, 'i16': 16, 'i32': 32, 'i64': 64,
        'isize': 64}


def tokens(text):
    out, i = [], 0
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m: raise Unsupported(f'cannot read {text[i:i + 20]!r}')
        i = m.end()
        if m.lastgroup in ('space', 'attr'): continue
        out.append((m.lastgroup, m.group(), m.start(), m.end()))
    return out


# ---------------------------------------------------------------------------------------------------- parser
# Nodes are tuples: (kind, ..., (start, end)) with the source span last, so an example can quote the text.

BINARY = [  # loosest first
    ({'<==>'}, 'left'), ({'==>', '<=='}, 'right'), ({'||'}, 'left'), ({'&&'}, 'left'),
    ({'==', '!=', '<', '<=', '>', '>=', '=~=', '=~~='}, 'chain'), ({'|'}, 'left'), ({'^'}, 'left'), ({'&'}, 'left'),
    ({'<<', '>>'}, 'left'), ({'+', '-'}, 'left'), ({'*', '/', '%'}, 'left'),
]


class Parser:
    def __init__(self, text):
        self.text, self.toks, self.i = text, tokens(text), 0

    def peek(self, k=0):
        j = self.i + k
        return self.toks[j][1] if j < len(self.toks) else None

    def kind(self, k=0):
        j = self.i + k
        return self.toks[j][0] if j < len(self.toks) else None

    def at(self):
        return self.toks[self.i][2] if self.i < len(self.toks) else len(self.text)

    def last_end(self):
        return self.toks[self.i - 1][3] if self.i else 0

    def take(self, want=None):
        if self.i >= len(self.toks): raise Unsupported('the expression ends early')
        t = self.toks[self.i][1]
        if want is not None and t != want: raise Unsupported(f'expected {want!r}, found {t!r}')
        self.i += 1
        return t

    def done(self):
        return self.i >= len(self.toks)

    # types are read and dropped, except where a cast needs the size
    def type_(self):
        depth, parts = 0, []
        while not self.done():
            t = self.peek()
            if depth == 0 and t in (',', ')', '|', '{', '}', ']', ';', '=', '==>', '&&', '||', '==', '!=', '<=', '>=', '+', '-', '*', '/', '%'): break
            if t in ('<', '(', '['): depth += 1
            elif t in ('>', ')', ']'):
                if depth == 0: break
                depth -= 1
            elif t == '>>':
                if depth <= 1: break
                depth -= 2
            parts.append(self.take())
        return ' '.join(parts)

    def expr(self, stop=frozenset()):
        stop = set(stop)
        if self.peek() in ('&&&', '|||'):  # bullets: each one runs to the next bullet
            op, start, items = self.peek(), self.at(), []
            while self.peek() == op:
                self.take()
                items.append(self.binary(0, stop | {op}))
            node = items[0]
            for x in items[1:]: node = ('bin', '&&' if op == '&&&' else '||', node, x, (start, self.last_end()))
            return node
        return self.binary(0, set(stop))

    def binary(self, level, stop):
        if level == len(BINARY): return self.unary(stop)
        ops, assoc = BINARY[level]
        start = self.at()
        left = self.binary(level + 1, stop)
        if assoc == 'chain':
            links = []
            while self.peek() in ops and self.peek() not in stop:
                op = self.take()
                links.append((op, self.binary(level + 1, stop)))
            return ('chain', left, links, (start, self.last_end())) if links else left
        while self.peek() in ops and self.peek() not in stop:
            op = self.take()
            right = self.binary(level if assoc == 'right' else level + 1, stop)
            left = ('bin', op, left, right, (start, self.last_end()))
            if assoc == 'right': break
        return left

    def unary(self, stop):
        start = self.at()
        t = self.peek()
        if t in ('!', '-'):
            self.take()
            return ('un', t, self.unary(stop), (start, self.last_end()))
        if t in ('&', '*'):  # references and dereferences change nothing in a specification
            self.take()
            if self.peek() == 'mut': self.take()
            return self.unary(stop)
        node = self.postfix(self.primary(stop), start)
        while self.peek() in ('as', 'is'):
            if self.take() == 'as':
                node = ('cast', node, self.type_(), (start, self.last_end()))
            else:
                node = ('is', node, self.take(), (start, self.last_end()))
        return node

    def postfix(self, node, start):
        while True:
            t = self.peek()
            if t == '.':
                self.take()
                name = self.take()
                if self.peek() == '::':  # turbofish
                    self.take(); self.take('<'); self.type_(); self.take('>')
                if self.peek() == '(':
                    node = ('method', node, name, self.args(), (start, self.last_end()))
                else:
                    node = ('field', node, name, (start, self.last_end()))
            elif t == '[':
                self.take()
                index = self.expr()
                self.take(']')
                node = ('index', node, index, (start, self.last_end()))
            elif t == '@':
                self.take()
                node = ('view', node, (start, self.last_end()))
            elif t == '->':
                self.take()
                node = ('field', node, self.take(), (start, self.last_end()))
            else:
                return node

    def args(self):
        self.take('(')
        out = []
        while self.peek() != ')':
            out.append(self.expr())
            if self.peek() == ',': self.take()
            elif self.peek() != ')': raise Unsupported(f'expected , or ) but found {self.peek()!r}')
        self.take(')')
        return out

    def params(self, close):
        names = []
        while self.peek() != close:
            names.append(self.take())
            if self.peek() == ':':
                self.take()
                names[-1] = (names[-1], self.type_())
            else:
                names[-1] = (names[-1], '')
            if self.peek() == ',': self.take()
        self.take(close)
        return names

    def block(self):
        """`{ let a = e; ... e }`: a chain of lets ending in one expression."""
        start = self.at()
        self.take('{')
        lets = []
        while self.peek() == 'let':
            self.take()
            name = self.take()
            if self.peek() == ':': self.take(); self.type_()
            self.take('=')
            lets.append((name, self.expr()))
            self.take(';')
        body = self.expr()
        if self.peek() == ';': raise Unsupported('a block with statements after its value')
        self.take('}')
        node = body
        for name, value in reversed(lets): node = ('let', name, value, node, (start, self.last_end()))
        return node

    def primary(self, stop):
        start, t, k = self.at(), self.peek(), self.kind()
        if t is None: raise Unsupported('the expression ends early')
        if k == 'num':
            self.take()
            digits = SUFFIX.sub('', t).replace('_', '')
            return ('num', int(digits, 16) if digits.startswith('0x') else int(digits), (start, self.last_end()))
        if t in ('true', 'false'):
            self.take()
            return ('num', t == 'true', (start, self.last_end()))
        if t in ('forall', 'exists'):
            self.take()
            self.take('|')
            names = self.params('|')
            body = self.expr(stop)
            return ('quant', t, names, body, (start, self.last_end()))
        if t == '|':
            self.take()
            names = self.params('|')
            if self.peek() == '->':  # a closure with a named result
                self.take(); self.take('('); self.take(); self.take(':'); self.type_(); self.take(')')
            body = self.expr(stop)
            return ('closure', [n for n, _ in names], body, (start, self.last_end()))
        if t == '(':
            self.take()
            if self.peek() == ')':
                self.take()
                return ('tuple', [], (start, self.last_end()))
            items = [self.expr()]
            while self.peek() == ',':
                self.take()
                if self.peek() == ')': items.append(None); break
                items.append(self.expr())
            self.take(')')
            if len(items) == 1: return items[0]
            return ('tuple', [x for x in items if x is not None], (start, self.last_end()))
        if t == '{':
            return self.block()
        if t == 'if':
            self.take()
            cond = self.expr({'{'})
            yes = self.block()
            self.take('else')
            no = self.primary(stop) if self.peek() == 'if' else self.block()
            return ('if', cond, yes, no, (start, self.last_end()))
        if k == 'id':
            path = [self.take()]
            while self.peek() == '::':
                self.take()
                if self.peek() == '<': self.take(); self.type_(); self.take('>'); continue
                path.append(self.take())
            if self.peek() == '!':  # a macro: seq![..]
                self.take()
                close = {'[': ']', '(': ')'}[self.take()]
                items = []
                while self.peek() != close:
                    items.append(self.expr())
                    if self.peek() == ',': self.take()
                self.take(close)
                return ('macro', '::'.join(path), items, (start, self.last_end()))
            if self.peek() == '(':
                return ('call', '::'.join(path), self.args(), (start, self.last_end()))
            if self.peek() == '{' and '{' not in stop and self.kind(1) == 'id' and self.peek(2) == ':':  # Vars { a: .., b: .. }
                self.take()
                fields = []
                while self.peek() != '}':
                    name = self.take(); self.take(':')
                    fields.append((name, self.expr()))
                    if self.peek() == ',': self.take()
                self.take('}')
                return ('struct', '::'.join(path), fields, (start, self.last_end()))
            return ('name', '::'.join(path), (start, self.last_end()))
        raise Unsupported(f'cannot read {t!r}')


def parse(text):
    p = Parser(text)
    if p.peek() == 'let':  # a name: `let x = e`
        p.take()
        name = p.take()
        p.take('=')
        node = ('name_def', name, p.expr(), (0, len(text)))
    else:
        node = p.expr()
    if not p.done(): raise Unsupported(f'unexpected {p.peek()!r}')
    return node


def span(node):
    return node[-1]


# ---------------------------------------------------------------------------------------------------- spec functions

SPEC_FN = re.compile(r'(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+(\w+)\s*(<[^(]*>)?\s*\(')


def spec_functions(source, code):
    """Every `spec fn` with a body in the text: name -> (parameter names, body text, return type). `code` is the text with comments
    blanked, so a brace in a comment never counts."""
    out = {}
    for m in SPEC_FN.finditer(code):
        i, depth = m.end() - 1, 0
        while True:
            depth += (code[i] in '([{') - (code[i] in ')]}')
            i += 1
            if not depth: break
        params = [p.split(':')[0].strip() for p in split_top(code[m.end():i - 1]) if p.strip()]
        j = i
        while j < len(code) and code[j] not in '{;': j += 1
        if j >= len(code) or code[j] == ';': continue  # no body: uninterpreted or a trait method
        k, depth = j, 0
        while True:
            depth += (code[k] in '([{') - (code[k] in ')]}')
            k += 1
            if not depth: break
        if '$' in source[j:k]: continue  # inside a macro definition
        out[m.group(1)] = ([p.removeprefix('mut ').strip() for p in params], source[j:k], code[i:j].split('decreases')[0].replace('->', '').strip())
    return out


def split_top(text):
    parts, depth, cur = [], 0, ''
    for c in text:
        if c in '([{<': depth += 1
        elif c in ')]}>': depth -= 1
        if c == ',' and depth == 0: parts.append(cur); cur = ''
        else: cur += c
    if cur.strip(): parts.append(cur)
    return parts


# ---------------------------------------------------------------------------------------------------- evaluator

def euclid_div(a, b):
    if b == 0: raise Undefined('division by zero')
    q = a // b
    if a - q * b < 0: q += 1  # b negative
    return q


def euclid_mod(a, b):
    if b == 0: raise Undefined('division by zero')
    return a - euclid_div(a, b) * b


def wrap(value, ty):
    ty = ty.strip()
    if ty in ('int', 'nat'): return value
    if ty in BITS:
        bits = BITS[ty]
        v = value % (1 << bits)
        if ty.startswith('i') and v >= 1 << (bits - 1): v -= 1 << bits
        return v
    if ty in ('char', 'bool'): return value
    raise Unsupported(f'a cast to {ty}')


class Evaluator:
    """Evaluates parsed expressions. `functions` are the file's spec functions; parsed bodies are cached."""

    def __init__(self, source='', code=None):
        from_text = spec_functions(source, code if code is not None else source) if source else {}
        self.functions = from_text
        self.parsed = {}
        self.cache = {}
        self.memo = {}

    def function(self, name):
        if name not in self.parsed:
            params, text, _ = self.functions[name]
            try: self.parsed[name] = (params, Parser(text).block())
            except Unsupported as e: raise Unsupported(f'in spec fn {name}: {e}')
        return self.parsed[name]

    def compile(self, text):
        if text not in self.cache: self.cache[text] = parse(text)
        return self.cache[text]

    def ev(self, node, env):
        kind = node[0]
        return getattr(self, 'e_' + kind)(node, env)

    def truth(self, node, env):
        v = self.ev(node, env)
        if not isinstance(v, bool): raise Unsupported('a clause that is not true or false')
        return v

    def e_num(self, node, env):
        return node[1]

    def e_name(self, node, env):
        name = node[1]
        if name in env: return env[name]
        if name in self.functions and not self.functions[name][0]: return self.call_spec(name, [])
        raise Unsupported(f'the name {name!r}')

    def e_name_def(self, node, env):
        return self.ev(node[2], env)

    def e_let(self, node, env):
        inner = dict(env)
        inner[node[1]] = self.ev(node[2], env)
        return self.ev(node[3], inner)

    def e_if(self, node, env):
        return self.ev(node[2] if self.truth(node[1], env) else node[3], env)

    def e_tuple(self, node, env):
        return tuple(self.ev(x, env) for x in node[1])

    def e_un(self, node, env):
        v = self.ev(node[2], env)
        return -v if node[1] == '-' else (not v) if isinstance(v, bool) else ~v

    def e_cast(self, node, env):
        v = self.ev(node[1], env)
        if isinstance(v, bool): v = int(v)
        if not isinstance(v, int): raise Unsupported(f'a cast of a non-number to {node[2]}')
        return wrap(v, node[2])

    def e_is(self, node, env):
        v = self.ev(node[1], env)
        if not isinstance(v, Result): raise Unsupported(f'`is {node[2]}` on something that is not a Result')
        return v.variant == node[2]

    def e_view(self, node, env):
        v = self.ev(node[1], env)
        if isinstance(v, Seq): return v
        raise Unsupported('`@` on something that is not a sequence or array')

    def e_struct(self, node, env):
        return Struct((name, self.ev(x, env)) for name, x in node[2])

    def e_field(self, node, env):
        v, name = self.ev(node[1], env), node[2]
        if isinstance(v, Struct) and name in v: return v[name]
        if isinstance(v, tuple) and not isinstance(v, Seq) and name.isdigit(): return v[int(name)]
        if isinstance(v, Result) and name in ('Ok_0', 'Err_0'):
            if v.variant != name[:-2]: raise Undefined(f'{name} of a result that is {v.variant}')
            return v.value
        raise Unsupported(f'the field .{name}')

    def e_index(self, node, env):
        s, i = self.ev(node[1], env), self.ev(node[2], env)
        if not isinstance(s, Seq): raise Unsupported('indexing something that is not a sequence')
        if not 0 <= i < len(s): raise Undefined(f'item {i} of a sequence of {len(s)}')
        return s[i]

    def e_bin(self, node, env):
        op = node[1]
        if op == '&&': return self.truth(node[2], env) and self.truth(node[3], env)
        if op == '||': return self.truth(node[2], env) or self.truth(node[3], env)
        if op == '==>': return (not self.truth(node[2], env)) or self.truth(node[3], env)
        if op == '<==': return self.truth(node[2], env) or not self.truth(node[3], env)
        if op == '<==>': return self.truth(node[2], env) == self.truth(node[3], env)
        a, b = self.ev(node[2], env), self.ev(node[3], env)
        return arith(op, a, b)

    def e_chain(self, node, env):
        left = self.ev(node[1], env)
        for op, right_node in node[2]:
            right = self.ev(right_node, env)
            if not compare(op, left, right): return False
            left = right
        return True

    def e_closure(self, node, env):
        return Closure(node[1], node[2], env, self.ev)

    def e_macro(self, node, env):
        if node[1] != 'seq': raise Unsupported(f'the macro {node[1]}!')
        return Seq.of([self.ev(x, env) for x in node[2]])

    def e_quant(self, node, env):
        kind, names, body = node[1], node[2], node[3]
        found = None
        for binding in self.ranges(names, body, env):
            inner = dict(env); inner.update(binding)
            if self.truth(body, inner) != (kind == 'forall'):
                found = binding
                break
        return (found is None) if kind == 'forall' else (found is not None)

    def witness(self, node, env):
        """The first values at which a forall fails (or None)."""
        for binding in self.ranges(node[2], node[3], env):
            inner = dict(env); inner.update(binding)
            if not self.truth(node[3], inner): return binding
        return None

    def ranges(self, names, body, env):
        """Every combination of bound values, read from the premise: `lo <= i < hi ==> ...` and the like."""
        bounds = []
        for name, ty in names:
            lo, hi = TYPE_RANGE.get(ty.strip(), (None, None))
            for op, a, b in links(premise(body)):
                for side, other, flip in ((a, b, False), (b, a, True)):
                    if side[0] == 'name' and side[1] == name and name not in names_in(other):
                        try: v = self.ev(other, env)
                        except Undefined: continue
                        o = FLIP[op] if flip else op  # read as: name o v
                        if o == '<': hi = v if hi is None else min(hi, v)
                        elif o == '<=': hi = v + 1 if hi is None else min(hi, v + 1)
                        elif o == '>': lo = v + 1 if lo is None else max(lo, v + 1)
                        elif o == '>=': lo = v if lo is None else max(lo, v)
                        elif o == '==': lo, hi = (v if lo is None else max(lo, v)), (v + 1 if hi is None else min(hi, v + 1))
            if lo is None or hi is None:
                raise Unsupported(f'`{name}` in a forall or exists has no bounds the runner can read')
            if hi - lo > 1 << 20: raise Unsupported(f'`{name}` ranges over {hi - lo} values, too many to try')
            bounds.append((name, lo, hi))

        def go(k, acc):
            if k == len(bounds):
                yield dict(acc)
                return
            name, lo, hi = bounds[k]
            for v in range(lo, max(lo, hi)):
                acc[name] = v
                yield from go(k + 1, acc)
        return go(0, {})

    def e_call(self, node, env):
        name, args = node[1], node[2]
        short = name.split('::')[-1]
        if name in ('old', 'final'):
            if args[0][0] != 'name': raise Unsupported(f'{name}(..) of an expression')
            key = f'{name}:{args[0][1]}'
            if key not in env: raise Unsupported(f'{name}({args[0][1]}) has no value here')
            return env[key]
        if name in self.functions: return self.call_spec(name, [self.ev(a, env) for a in args])
        if name in env and callable(env[name]): return env[name](*[self.ev(a, env) for a in args])
        vals = [self.ev(a, env) for a in args]
        if name in ('Seq::empty',): return Seq.of([])
        if name == 'Seq::new':
            n, f = vals
            return Seq.of([f(i) for i in range(n)])
        if short == 'cloned':  # for a Copy type such as u8, a clone is equal to the original
            return vals[0] == vals[1]
        if short == 'call_requires':
            if not isinstance(vals[0], Pure): raise Unsupported('call_requires of a closure the runner did not run')
            return True
        if short == 'call_ensures':
            f, a, r = vals
            if not isinstance(f, Pure): raise Unsupported('call_ensures of a closure the runner did not run')
            if a not in f.results: raise Unsupported(f'the closure was not run on {a}')
            return f.results[a] == r
        raise Unsupported(f'the function {name}')

    def call_spec(self, name, vals):
        # Keep the recursive schedule and round results for this source only. With
        # naive recursion even a single block takes millions of repeated calls.
        if name in ('K', 'W', 'rounds', 'hash_block', 'hash_blocks'):
            key = (name, *vals)
            if key not in self.memo:
                value = self.evaluate_body(name, vals)
                if len(self.memo) >= 4096:
                    self.memo.clear()
                self.memo[key] = value
            return self.memo[key]
        return self.evaluate_body(name, vals)

    def evaluate_body(self, name, vals):
        params, body = self.function(name)
        if len(params) != len(vals): raise Unsupported(f'{name} called with {len(vals)} arguments')
        v, returns = self.ev(body, dict(zip(params, vals))), self.functions[name][2]
        # A word has 32 bits: what `<<` pushes past the top is dropped, and `!x` has no sign.
        return wrap(v, returns) if returns in ('u8', 'u32', 'u64') and isinstance(v, int) and not isinstance(v, bool) else v

    def e_method(self, node, env):
        obj, name = self.ev(node[1], env), node[2]
        args = [self.ev(a, env) for a in node[3]]
        if isinstance(obj, Obj) or isinstance(obj, Struct) and hasattr(obj, 'methods'):
            if name in obj.methods: return obj.methods[name]
            raise Unsupported(f'{type(obj).__name__}.{name}()')
        if isinstance(obj, Seq):
            return seq_method(obj, name, args)
        if isinstance(obj, int) and name in INT_METHODS: return INT_METHODS[name](obj, *args)
        raise Unsupported(f'.{name}() on {type(obj).__name__}')


TYPE_RANGE = {'nat': (0, None), 'usize': (0, 1 << 64), 'u8': (0, 256), 'u16': (0, 1 << 16), 'u32': (0, 1 << 32),
              'u64': (0, 1 << 64)}
FLIP = {'<': '>', '<=': '>=', '>': '<', '>=': '<=', '==': '=='}
INT_METHODS = {}


def premise(body):
    """The left side of `A ==> B`, or the whole body (for exists: A && B)."""
    if body[0] == 'bin' and body[1] in ('==>', '&&'): return body[2]
    return body


def links(node):
    """Every comparison inside a conjunction: (op, left, right)."""
    if node[0] == 'bin' and node[1] == '&&': return links(node[2]) + links(node[3])
    if node[0] == 'chain':
        out, left = [], node[1]
        for op, right in node[2]:
            out.append((op, left, right))
            left = right
        return out
    return []


def names_in(node):
    if isinstance(node, tuple):
        if node and node[0] == 'name': return {node[1]}
        return set().union(*[names_in(x) for x in node]) if node else set()
    if isinstance(node, list): return set().union(*[names_in(x) for x in node]) if node else set()
    return set()


def compare(op, a, b):
    if op in ('==', '=~=', '=~~='): return equal(a, b)
    if op == '!=': return not equal(a, b)
    if not (isinstance(a, int) and isinstance(b, int)): raise Unsupported(f'{op} between values that are not numbers')
    return {'<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b}[op]


def equal(a, b):
    if isinstance(a, Seq) and isinstance(b, Seq): return len(a) == len(b) and all(equal(x, y) for x, y in zip(a, b))
    return a == b


def arith(op, a, b):
    if op in ('==', '!=', '<', '<=', '>', '>=', '=~=', '=~~='): return compare(op, a, b)
    if op == '+' and isinstance(a, Seq) and isinstance(b, Seq): return Seq.of(tuple(a) + tuple(b), a.byte and b.byte or (a.byte and not b) or (b.byte and not a))
    if not (isinstance(a, int) and isinstance(b, int)): raise Unsupported(f'{op} between values that are not numbers')
    if op == '+': return a + b
    if op == '-': return a - b
    if op == '*': return a * b
    if op == '/': return euclid_div(a, b)
    if op == '%': return euclid_mod(a, b)
    if op == '&': return a & b
    if op == '|': return a | b
    if op == '^': return a ^ b
    if op == '<<': return a << b
    if op == '>>': return a >> b
    raise Unsupported(f'the operator {op}')


def seq_method(s, name, args):
    n = len(s)
    if name == 'len': return n
    if name == 'take':
        k = args[0]
        if not 0 <= k <= n: raise Undefined(f'take({k}) of a sequence of {n}')
        return Seq.of(s[:k], s.byte)
    if name == 'skip':
        k = args[0]
        if not 0 <= k <= n: raise Undefined(f'skip({k}) of a sequence of {n}')
        return Seq.of(s[k:], s.byte)
    if name == 'subrange':
        a, b = args
        if not 0 <= a <= b <= n: raise Undefined(f'subrange({a}, {b}) of a sequence of {n}')
        return Seq.of(s[a:b], s.byte)
    if name == 'push': return Seq.of(tuple(s) + (args[0],), s.byte)
    if name == 'add': return arith('+', s, args[0])
    if name == 'drop_last':
        if not n: raise Undefined('drop_last of an empty sequence')
        return Seq.of(s[:-1], s.byte)
    if name == 'drop_first':
        if not n: raise Undefined('drop_first of an empty sequence')
        return Seq.of(s[1:], s.byte)
    if name in ('last', 'first'):
        if not n: raise Undefined(f'{name} of an empty sequence')
        return s[-1] if name == 'last' else s[0]
    if name == 'index':
        if not 0 <= args[0] < n: raise Undefined(f'item {args[0]} of a sequence of {n}')
        return s[args[0]]
    if name == 'update':
        i, v = args
        if not 0 <= i < n: raise Undefined(f'update({i}) of a sequence of {n}')
        return Seq.of(s[:i] + (v,) + s[i + 1:], s.byte)
    if name == 'map_values': return Seq.of([args[0](x) for x in s])
    if name == 'map': return Seq.of([args[0](i, x) for i, x in enumerate(s)])
    if name == 'contains': return any(equal(x, args[0]) for x in s)
    if name == 'view': return s
    raise Unsupported(f'Seq::{name}')
