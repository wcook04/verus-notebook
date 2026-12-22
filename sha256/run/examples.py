#!/usr/bin/env python3
"""Try a verified function's contract on real examples, the way a property test does, and explain a failure with one
small concrete example.

    python3 examples.py tried FILE NAME [--tries N] [--json]     e.g. tried padding.rs BlockBuffer::digest_pad
    python3 examples.py assumptions FILE [--json]

Examples can refute a clause. They never prove one. The report counts inputs that met the preconditions
and how many of those produced a counterexample, even if several clauses failed on the same input.

`tried` compiles the function's body, as it stands in FILE, into a small Rust program against the published
block-buffer 0.12.0 in vendor/, runs it on many inputs and evaluates every `requires` and `ensures` clause, as written in
FILE, over what went in and what came out. The clauses and the spec functions they use (`joined`, `big_endian`, ...) are
read from FILE too, so an edited clause or definition is what gets tested (spec_eval.py evaluates them).

`assumptions` does the same for every contract FILE takes on trust (`assume_specification`, `external_body`), running
the real published code: Rust's core library and block-buffer's own `get_pos`, `get_data` and `reset`.

The compact implementation and finalization use the driver in sha_harness.py. For the constructor, the ghost field
initializer and its view are evaluated separately by spec_eval from the same source.

The buffer driver makes these changes (reported with every answer in CHANGES):
  - Verus's ghost code is erased, as Verus itself erases it: `proof { }` blocks, `let ghost`, `hide(..)`, `Ghost(..)`
    arguments and ghost parameters.
  - `BlockBuffer` is block-buffer's own `EagerBuffer<U64>`. The functions FILE marks `external_body` run the published
    code; the functions with a body in FILE run that body. A buffer state is reached only through the public
    `digest_blocks`, starting from `Default::default()`.
  - FILE's `[u8; 64]` is block-buffer's `Array<u8, U64>`, and FILE's `Array::<u8, BS>` and `BS` are the published
    `hybrid_array::Array` and `typenum::U64`.
  - The `compress` callback is FILE's recorder object (`Compress::call`), as in examples/rustcrypto/build.py CHANGES:
    a recorder that keeps every block, so `compress.seen()` is the list of blocks it was given.
  - `self.data()` has no definition in FILE (Verus treats it as unknown). At the start of a call it is the bytes fed in
    after the last whole block, as block-buffer documents; after the call it is what the published `get_data` returns.
"""
import argparse, functools, hashlib, json, os, random, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent.parent))
import spec_eval as E  # noqa: E402
import sha_harness  # noqa: E402
import verus_reader as R  # noqa: E402

TARGET = HERE / 'target'
RUNNERS = TARGET / 'runners'
CARGO = shutil.which('cargo') or '/opt/homebrew/bin/cargo'
RUSTC = shutil.which('rustc') or '/opt/homebrew/bin/rustc'
SAY = 'Examples can refute a clause. They never prove one.'
CHANGES = [
    'Verus ghost code erased as Verus erases it: proof blocks, `let ghost`, `hide(..)`, `Ghost(..)` and ghost parameters',
    "BlockBuffer is the published block_buffer::EagerBuffer<U64>, reached only through its public `digest_blocks`; "
    'the `external_body` functions run the published code',
    "`[u8; 64]` and `Array::<u8, BS>` are the published `hybrid_array::Array<u8, U64>`",
    '`compress` is a recorder object (`Compress::call`) in place of the published closure, as in examples/rustcrypto/build.py',
    '`self.data()` is read as the bytes fed in after the last whole block (at the start) and from the published `get_data` (after)',
]


# ================================================================================================ building

def deps():
    """Build the published crates once (vendor/, offline). Returns rustc's arguments for linking against them."""
    # Cargo has kept built libraries in debug/deps, and from 1.100 in a folder for each crate under debug/build.
    debug = TARGET / 'debug'
    libs = lambda name: [*debug.glob(f'deps/{name}'), *debug.glob(f'build/*/*/out/{name}')]
    found = lambda: sorted(libs('libblock_buffer-*.rlib'), key=lambda f: f.stat().st_mtime)
    if not found():
        subprocess.run([CARGO, 'build', '--offline', '--quiet', '--manifest-path', str(HERE / 'harness' / 'Cargo.toml'),
                        '--target-dir', str(TARGET)], check=True, cwd=HERE)
    folders = sorted({f.parent for f in libs('lib*.rlib')})
    return ['--extern', f'block_buffer={found()[-1]}', *(a for d in folders for a in ('-L', f'dependency={d}'))]


def compiled(program):
    """The runner for this Rust text, compiled once and kept by its hash (the newest 16 are kept)."""
    RUNNERS.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha256(program.encode()).hexdigest()[:16]
    exe = RUNNERS / key
    if exe.exists():
        os.utime(exe)
        return exe, None
    src = RUNNERS / f'{key}.rs'
    src.write_text(program)
    p = subprocess.run([RUSTC, '--edition', '2024', '-C', 'opt-level=1', '-C', 'debuginfo=0', '-C', 'debug-assertions=on',
                        '-A', 'warnings', *deps(), '-o', str(exe), str(src)], capture_output=True, text=True, cwd=RUNNERS)
    if p.returncode:
        src.unlink(missing_ok=True)
        errors = [l for l in p.stderr.split('\n') if l.startswith('error')]
        return None, (errors[0] if errors else p.stderr.strip()[:300]) + '\n' + p.stderr[:3000]
    src.unlink(missing_ok=True)
    kept = sorted((x for x in RUNNERS.iterdir() if not x.suffix), key=lambda x: x.stat().st_mtime)
    for old in kept[:-16]: old.unlink(missing_ok=True)
    return exe, None


def run(exe, lines):
    p = subprocess.run([str(exe)], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=60)
    out = [json.loads(l) for l in p.stdout.split('\n') if l.strip()]
    if len(out) != len(lines): raise RuntimeError(f'the runner stopped after {len(out)} of {len(lines)} inputs: {p.stderr[-500:]}')
    return out


RUST_COMMON = r'''
#![allow(unused, dead_code, non_snake_case)]
use block_buffer::array::{Array, typenum::{U64 as BS, Unsigned}};
use std::io::BufRead;
use std::cell::RefCell;

thread_local! { static PANIC: RefCell<String> = RefCell::new(String::new()); }

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}
fn hex(v: &[u8]) -> String { v.iter().map(|b| format!("{:02x}", b)).collect() }
fn bytes_json(v: &[u8]) -> String { format!("{{\"b\":\"{}\"}}", hex(v)) }
fn blocks_json(v: &[Vec<u8>]) -> String {
    format!("[{}]", v.iter().map(|b| bytes_json(b)).collect::<Vec<_>>().join(","))
}
fn quote(s: &str) -> String { format!("{:?}", s) }
fn hush() {
    std::panic::set_hook(Box::new(|info| {
        let msg = match info.payload().downcast_ref::<&str>() {
            Some(s) => s.to_string(),
            None => match info.payload().downcast_ref::<String>() { Some(s) => s.clone(), None => "panic".into() },
        };
        PANIC.with(|p| *p.borrow_mut() = msg);
    }));
}
fn panic_message() -> String { PANIC.with(|p| p.borrow().clone()) }

trait Show { fn show(&self) -> String; }
impl Show for () { fn show(&self) -> String { "null".into() } }
impl Show for bool { fn show(&self) -> String { self.to_string() } }
impl Show for u8 { fn show(&self) -> String { self.to_string() } }
impl Show for u16 { fn show(&self) -> String { self.to_string() } }
impl Show for u32 { fn show(&self) -> String { self.to_string() } }
impl Show for u64 { fn show(&self) -> String { self.to_string() } }
impl Show for usize { fn show(&self) -> String { self.to_string() } }
impl Show for Array<u8, BS> { fn show(&self) -> String { bytes_json(&self[..]) } }
impl<const N: usize> Show for [u8; N] { fn show(&self) -> String { bytes_json(&self[..]) } }
impl<const N: usize> Show for [u32; N] {
    fn show(&self) -> String { format!("[{}]", self.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")) }
}
impl Show for Vec<u8> { fn show(&self) -> String { bytes_json(self) } }
impl Show for &[u8] { fn show(&self) -> String { bytes_json(self) } }
'''


# ================================================================================================ reading the text

@functools.lru_cache(8)
def reading(source):
    """Everything the runner reads from one text: its properties, the evaluator over its spec functions, the code."""
    code = R.code_only(source)
    return R.properties(source), E.Evaluator(source, code), code


def header(source, prop):
    """The function's owner, name, parameters and named result, from the property's header."""
    text = source[prop['start']:prop['body'][0] if prop['body'] else prop['end']]
    m = re.search(r'^\s*(?:impl\s+(\w+)\s+)?((?:pub(?:\([^)]*\))?\s+)?fn\s+(\w+)\s*)\(', text, re.M)
    if not m: raise ValueError('no function header')
    open_ = prop['start'] + m.end() - 1
    close = R.closing(source, open_)
    params = []
    for part in E.split_top(source[open_ + 1:close - 1]):
        part = ' '.join(part.split())
        if not part: continue
        if part in ('&mut self', '&self', 'self'):
            params.append(dict(kind='self', name='self', text=part, mut=part == '&mut self'))
            continue
        ghost = part.startswith('ghost ')
        name, _, ty = part.removeprefix('ghost ').partition(':')
        params.append(dict(kind='ghost' if ghost else 'value', name=name.strip().removeprefix('mut '), type=ty.strip(), text=part))
    rest = source[close:close + 200]
    r = re.match(r'\s*->\s*\(\s*(\w+)\s*:\s*([^)]*?)\)\s*$', rest.split('\n')[0])
    ret = dict(name=r[1], type=r[2].strip()) if r else None
    return dict(owner=m[1], name=m[3], params=params, ret=ret)


def sections(source, prop):
    """Offsets where `on return` starts, so a name clause can be read at the start or at the end of the call."""
    m = re.search(r'^\s*on return\s*\{', source[prop['start']:prop['end']], re.M)
    return prop['start'] + m.end() if m else prop['end']


# ================================================================================================ erasing ghost code

def erase(body):
    """The body with Verus's ghost code taken out, as Verus erases it before compiling. Returns (text, what was erased)."""
    code = R.code_only(body)
    cuts = []

    def until_semicolon(i):
        depth = 0
        while i < len(code):
            c = code[i]
            depth += (c in '([{') - (c in ')]}')
            if c == ';' and depth == 0: return i + 1
            if depth < 0: return i
            i += 1
        return i

    for m in re.finditer(r'\bproof\s*\{', code):
        cuts.append((m.start(), R.closing(body, m.end() - 1)))
    for m in re.finditer(r'\blet\s+(ghost|tracked)\b', code):
        cuts.append((m.start(), until_semicolon(m.end())))
    for m in re.finditer(r'(?<![\w.!])(hide|reveal|reveal_with_fuel|assert|assume)\s*\(', code):
        end = R.closing(body, m.end() - 1)
        tail = re.match(r'\s*by\s*(\([^)]*\))?\s*\{', code[end:])
        if tail: end = R.closing(body, end + tail.end() - 1)
        semi = re.match(r'\s*;', code[end:])
        cuts.append((m.start(), end + (semi.end() if semi else 0)))
    for m in re.finditer(r'(,\s*)?\b(Ghost|Tracked)\s*\(', code):
        cuts.append((m.start(), R.closing(body, m.end() - 1)))
    whole = []
    for a, b in sorted(cuts):  # a cut that fills its lines takes the lines with it
        line = body.rfind('\n', 0, a) + 1
        after = re.match(r'[ \t]*\n', body[b:])
        if not body[line:a].strip() and after: a, b = line, b + after.end()
        whole.append((a, b))
    kept, erased, at = [], [], 0
    for a, b in whole:
        if a < at: continue
        kept.append(body[at:a])
        erased.append(' '.join(body[a:b].split())[:60])
        at = b
    kept.append(body[at:])
    return ''.join(kept), erased


# ================================================================================================ the runner program

RUST_TYPE = {'[u8; 64]': 'Array<u8, BS>'}


def method_text(source, prop, info):
    """One function as Rust: its parameters without ghost ones, its body erased."""
    params = [p['text'] for p in info['params'] if p['kind'] != 'ghost']
    ret = f" -> {RUST_TYPE.get(info['ret']['type'], info['ret']['type'])}" if info['ret'] else ''
    text = source[prop['body'][0]:prop['body'][1]]
    if info['owner'] == 'Compressor':
        text = re.sub(r',\s*arrays:\s*Ghost\([^()]*\)', '', text)
    body, erased = erase(text)
    return f"    fn {info['name']}({', '.join(params)}){ret} {body}\n", erased


def plain_methods(source, code, owner):
    """The functions written directly in `impl Owner { }` blocks (outside property!): trusted ones delegate to the
    published code, the others keep their body."""
    out, trusted = [], []
    for m in re.finditer(r'^\s*impl\s+' + owner + r'\s*\{', code, re.M):
        end = R.closing(source, m.end() - 1)
        i = m.end()
        while f := re.compile(r'((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?(?:(?:open|closed|uninterp)\s+)?(spec\s+|proof\s+)?fn\s+(\w+)\s*\(').search(code, i, end):
            close = R.closing(source, f.end() - 1)
            j = close
            while j < end and code[j] not in '{;': j += 1
            stop = R.closing(source, j) if code[j] == '{' else j + 1
            i = stop
            if f[2]: continue  # spec and proof functions are not compiled
            params = source[f.end():close - 1]
            ret = re.match(r'\s*->\s*\(\s*\w+\s*:\s*([^)]*?)\)', source[close:j])
            rtype = RUST_TYPE.get(ret[1].strip(), ret[1].strip()) if ret else None
            head = f"    fn {f[3]}({' '.join(params.split())})" + (f' -> {rtype}' if rtype else '')
            if 'external_body' in f[1]:
                args = ', '.join(p.split(':')[0].strip() for p in E.split_top(params) if p.strip() and 'self' not in p)
                out.append(f'{head} {{ self.0.{f[3]}({args}) }}  // the published code\n')
                trusted.append(f'{owner}::{f[3]}')
            else:
                body, _ = erase(source[j:stop])
                out.append(f'{head} {body}\n')
    return ''.join(out), trusted


def program(source, name):
    """The Rust runner for one property: FILE's functions of the same owner, and a main that reads inputs and prints
    what went in and what came out. Returns (program, what was erased from the body under test, info)."""
    props, _, code = reading(source)
    prop = props[name]
    info = header(source, prop)
    owner = info['owner']
    if name in sha_harness.NAMES:
        info['sha'] = True
        info['body'] = prop['body']
        methods, _ = plain_methods(source, code, 'BlockBuffer')
        rust, cuts = sha_harness.program(source, props, methods, lambda p: method_text(source, p, header(source, p)), erase)
        return RUST_COMMON + rust, cuts[name], info
    if owner != 'BlockBuffer':
        raise E.Unsupported(f'the runner has no driver for {name}')
    plain, _ = plain_methods(source, code, owner)
    methods, erased = [], []
    for other, p in props.items():
        if not p['body'] or not other.startswith(owner + '::'): continue
        text, cut = method_text(source, p, header(source, p))
        methods.append(text)
        if other == name: erased = cut
    rust = [RUST_COMMON, '''
pub trait Compress { fn call(&mut self, block: &Array<u8, BS>); }
pub struct Recorder { pub seen: Vec<Vec<u8>> }
impl Compress for Recorder { fn call(&mut self, block: &Array<u8, BS>) { self.seen.push(block.to_vec()); } }
pub struct BlockBuffer(block_buffer::EagerBuffer<BS>);
impl BlockBuffer {
''', plain, ''.join(methods), '}\n']
    read, args, k = [], [], 1
    for p in info['params']:
        if p['kind'] == 'self':
            args.append(None)
            continue
        if p['kind'] == 'ghost': continue
        ty = p['type']
        if re.fullmatch(r'&mut impl Compress', ty): args.append('&mut rec'); continue
        if ty in ('u8', 'u16', 'u32', 'u64', 'usize'):
            read.append(f'        let {p["name"]}: {ty} = f[{k}].parse().unwrap();')
            args.append(p['name'])
        elif ty == '&[u8]':
            read.append(f'        let {p["name"]}: Vec<u8> = unhex(f[{k}]);')
            args.append('&' + p['name'])
        else:
            raise E.Unsupported(f'a parameter of type {ty}')
        k += 1
    call = f"buf.{info['name']}({', '.join(a for a in args if a)})"
    rust.append(f'''
fn main() {{
    hush();
    for line in std::io::stdin().lock().lines() {{
        let line = line.unwrap();
        let f: Vec<&str> = line.split(';').collect();
        let fed = unhex(f[0]);
        let mut rec = Recorder {{ seen: Vec::new() }};
        let mut buf = BlockBuffer(Default::default());
        buf.0.digest_blocks(&fed, |blocks| for b in blocks {{ rec.seen.push(b.to_vec()) }});
        let seen0 = rec.seen.clone();
        let pos0 = buf.0.get_pos();
{chr(10).join(read)}
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {call}));
        let result = match &out {{ Ok(r) => format!("\\"ret\\":{{}}", r.show()), Err(_) => format!("\\"panic\\":{{}}", quote(&panic_message())) }};
        println!("{{{{{{}},\\"pos0\\":{{}},\\"seen0\\":{{}},\\"seen\\":{{}},\\"data\\":{{}}}}}}", result, pos0, blocks_json(&seen0), blocks_json(&rec.seen), bytes_json(buf.0.get_data()));
    }}
}}
''')
    return ''.join(rust), erased, info


# ================================================================================================ inputs

def waiting(fed):
    """The bytes block-buffer keeps after `digest_blocks(fed)`: those after the last whole block (Eager: fewer than 64)."""
    return fed[len(fed) // 64 * 64:]


LARGE = [2, 3, 1000, (1 << 20) + 1, (1 << 55) - 2]  # ghost counts of earlier blocks, up to the largest a u64 bit length allows


def derived(info, recipe):
    """Values a function's caller supplies, computed from the recipe so a shrunk input stays one SHA-256 would make.
    sha2's block_api.rs finalize: `bit_len = 8 * (pos + 64 * block_len)`, then `len64_padding_be(bit_len, ..)`."""
    names = {p['name'] for p in info['params']}
    if info.get('sha'): return recipe
    out = dict(recipe)
    t = len(waiting(recipe['fed']))
    if 'earlier_blocks' in names and 'earlier_blocks' not in out: out['earlier_blocks'] = len(recipe['fed']) // 64
    if 'data_len' in names:
        blocks = out['earlier_blocks'] if 'earlier_blocks' in names else len(recipe['fed']) // 64
        out['data_len'] = 8 * (64 * blocks + t) % (1 << 64)
    return out


def recipes(info, tries, seed=1):
    """Inputs that reach the edges first: every number of waiting bytes 0 to 63 after 0, 1 and 2 whole blocks fed
    through `digest_blocks`, large ghost block counts, edge byte values; then random ones."""
    if info.get('sha'): return list(sha_harness.recipes(info['name'], tries, seed))
    rng = random.Random(seed)
    names = {p['name']: p for p in info['params']}
    edges8 = [0x80, 0x00, 0xff, 0x01]

    def one(fb, t, k):
        r = dict(fed=bytes(rng.randrange(256) for _ in range(64 * fb + t)))
        for p in info['params']:
            if p['kind'] == 'self' or p['name'] in ('data_len',): continue
            ty = p['type']
            if p['name'] == 'earlier_blocks':
                r['earlier_blocks'] = fb if k % 3 else rng.choice(LARGE)
            elif p['name'] == 'suffix':  # len64_padding_be hands digest_pad the eight length bytes
                r['suffix'] = rng.randbytes(8) if k % 2 else (8 * (64 * fb + t)).to_bytes(8, 'big')
            elif ty == 'u8':
                r[p['name']] = edges8[k % 4] if k < 200 else rng.randrange(256)
            elif ty in ('u16', 'u32', 'u64', 'usize'):
                bits = {'u16': 16, 'u32': 32, 'u64': 64, 'usize': 64}[ty]
                r[p['name']] = rng.choice([0, 1, (1 << bits) - 1, rng.randrange(1 << bits)])
            elif ty == '&[u8]':
                r[p['name']] = rng.randbytes(rng.randrange(17))
        return r

    out, k = [], 0
    for fb in (0, 1, 2):
        for t in range(64):
            out.append(one(fb, t, k)); k += 1
    while len(out) < tries:
        out.append(one(rng.choice([0, 0, 1, 3]), rng.choice([0, 1, 54, 55, 56, 57, 62, 63, rng.randrange(64)]), k)); k += 1
    return out[:tries] if tries >= 192 else out[::max(1, len(out) // tries)][:tries]


def line_for(info, values):
    if info.get('sha'): return sha_harness.line(info['name'], values)
    fields = [values['fed'].hex()]
    for p in info['params']:
        if p['kind'] != 'value' or 'Compress' in p['type']: continue
        v = values[p['name']]
        fields.append(v.hex() if isinstance(v, (bytes, bytearray)) else str(v))
    return ';'.join(fields)


def value_of(x):
    """A runner value as a spec value."""
    if isinstance(x, dict) and 'b' in x: return E.Seq.of(bytes.fromhex(x['b']))
    if isinstance(x, list): return E.Seq.of([value_of(v) for v in x])
    return x


# ================================================================================================ evaluating clauses

class Bad:
    """A named value that could not be computed: undefined here (`unsupported` False) or beyond the evaluator."""
    def __init__(self, why, unsupported=False): self.why, self.unsupported = why, unsupported


class Env(dict):
    def __getitem__(self, k):
        v = dict.__getitem__(self, k)
        if isinstance(v, Bad): raise (E.Unsupported if v.unsupported else E.Undefined)(v.why)
        return v


def clause_nodes(source, prop, ev):
    """Each clause's parsed expression, or the reason it can't be read."""
    out = []
    end_at = sections(source, prop)
    for c in prop['clauses']:
        text = source[c['start']:c['end']]
        try: node, err = ev.compile(text), None
        except E.Unsupported as e: node, err = None, f'cannot read it: {e}'
        out.append(dict(c, text=' '.join(text.split()), raw=text, node=node, error=err, at_end=c['start'] > end_at))
    return out


def environments(info, values, result, ev, clauses, source):
    """The values a clause can name: parameters, `self` and `&mut` parameters at the start and end, the result, and
    the named values in the order they are written."""
    if info.get('sha'):
        before, after = sha_harness.environments(info, values, result, ev, source, value_of)
        start, end = Env(before), Env(after)
    else:
        start = Env()
        for p in info['params']:
            if p['kind'] == 'self': continue
            if 'Compress' in p.get('type', ''): continue
            v = values[p['name']]
            start[p['name']] = E.Seq.of(v) if isinstance(v, (bytes, bytearray)) else v
        me0 = E.Obj('BlockBuffer', data=E.Seq.of(waiting(values['fed'])))
        me1 = E.Obj('BlockBuffer', data=value_of(result['data']))
        c0 = E.Obj('Compress', seen=value_of(result['seen0']))
        c1 = E.Obj('Compress', seen=value_of(result['seen']))
        comp = next((p['name'] for p in info['params'] if 'Compress' in p.get('type', '')), None)
        start['self'] = me0
        if comp: start[comp] = c0
        end = Env(start)
        end['self'] = me1
        if comp: end[comp] = c1
        if info['ret'] and 'ret' in result: end[info['ret']['name']] = value_of(result['ret'])
    named = {}
    for c in clauses:
        if c['role'] != 'name' or c['node'] is None: continue
        env = Env(end if c['at_end'] else start)
        env.update(named)
        try: named[c['node'][1]] = ev.ev(c['node'][2], env)
        except E.Undefined as e: named[c['node'][1]] = Bad(f"{c['node'][1]} is undefined: {e}")
        except E.Unsupported as e: named[c['node'][1]] = Bad(f"the name {c['node'][1]} cannot be evaluated: {e}", True)
    start.update(named); end.update(named)
    for p in info['params']:
        k = p['name']
        if k in start and k in end:
            start[f'old:{k}'] = end[f'old:{k}'] = start[k]
            start[f'final:{k}'] = end[f'final:{k}'] = end[k]
    return start, end


def verdict(ev, node, env):
    """True, False, or ('undefined', why)."""
    try: return ev.truth(node, env)
    except E.Undefined as e: return ('undefined', str(e))


# ================================================================================================ explaining a failure

def fmt(v, hexy=False):
    if isinstance(v, bool): return 'true' if v else 'false'
    if isinstance(v, int): return f'0x{v:02x}' if hexy and 0 <= v else str(v)
    if isinstance(v, E.Seq):
        if all(isinstance(x, int) and not isinstance(x, bool) and 0 <= x < 256 for x in v) and (hexy or len(v) <= 64):
            if not v: return '0 bytes'
            if len(v) <= 16: return ' '.join(f'{x:02x}' for x in v)
            odd = [(i, x) for i, x in enumerate(v) if x]
            if len(odd) <= 3: return f'{len(v)} bytes, all 00' + (' except ' + ', '.join(f'byte {i} ({x:02x})' for i, x in odd) if odd else '')
            return f'{len(v)} bytes ({" ".join(f"{x:02x}" for x in v[:6])} … {" ".join(f"{x:02x}" for x in v[-6:])})'
        if all(isinstance(x, E.Seq) for x in v): return f'{len(v)} sequence{"s" if len(v) != 1 else ""}'
        return '[' + ', '.join(fmt(x, hexy) for x in v[:12]) + (', …' if len(v) > 12 else '') + ']'
    if isinstance(v, E.Result): return f'{v.variant}({fmt(v.value, hexy)})' if v.value is not None else v.variant
    if isinstance(v, tuple): return '(' + ', '.join(fmt(x, hexy) for x in v) + ')'
    return str(v)


def text_of(source_text, node, binding):
    """The expression as written, with a forall's variables replaced by their values."""
    a, b = E.span(node)
    t = ' '.join(source_text[a:b].split())
    for name, v in binding.items(): t = re.sub(rf'\b{name}\b', str(v), t)
    return t


def named(ev, source_text, node, env, binding):
    """Like text_of, but an index is shown by its value: `padded[64]` for `padded[message_len + 9]`."""
    if node[0] == 'index' and node[2][0] != 'num':
        try: return f'{text_of(source_text, node[1], binding)}[{ev.ev(node[2], env)}]'
        except (E.Undefined, E.Unsupported): pass
    return text_of(source_text, node, binding)


def is_hex_literal(source_text, node):
    a, b = E.span(node)
    return node[0] == 'num' and source_text[a:b].strip().startswith('0x')


def explain(ev, node, env, text, binding=None):
    """Why `node` is false here: a list of facts, each {text, value, op, other_text, other_value, literal, binding}.
    It follows &&, ==>, forall and the file's own boolean spec functions down to the comparison that fails."""
    binding = binding or {}
    kind = node[0]
    try:
        if kind == 'bin' and node[1] == '&&':
            first = node[2] if not ev.truth(node[2], env) else node[3]
            return explain(ev, first, env, text, binding)
        if kind == 'bin' and node[1] == '==>':
            return explain(ev, node[3], env, text, binding)
        if kind == 'let':
            inner = Env(env); inner[node[1]] = ev.ev(node[2], env)
            return explain(ev, node[3], inner, text, binding)
        if kind == 'quant' and node[1] == 'forall':
            w = ev.witness(node, env)
            if w is not None:
                inner = Env(env); inner.update(w)
                return explain(ev, node[3], inner, text, {**binding, **w})
        if kind == 'call' and node[1] in ev.functions:
            params, body = ev.function(node[1])
            vals = [ev.ev(a, env) for a in node[2]]
            inner = Env(dict(zip(params, vals)))
            facts = explain(ev, body, inner, ev.functions[node[1]][1].__str__(), {})
            # write the facts in the clause's own terms: each parameter of the spec function replaced by its argument
            args = {p: text_of(text, a, binding) for p, a in zip(params, node[2])}
            at = lambda t: re.sub(r'(?<![\w.])(' + '|'.join(map(re.escape, args)) + r')\b(?!\s*\()', lambda m: args[m[0]] if re.fullmatch(r'[\w@.()\[\], ]+', args[m[0]]) else f'({args[m[0]]})', t) if args else t
            return [dict(f, text=at(f['text']), **(dict(other_text=at(f['other_text'])) if 'other_text' in f else {})) for f in facts]
        if kind == 'chain':
            left = ev.ev(node[1], env)
            l_node = node[1]
            for op, r_node in node[2]:
                right = ev.ev(r_node, env)
                if not E.compare(op, left, right):
                    hexy = is_hex_literal(text, r_node) or is_hex_literal(text, l_node)
                    return [dict(text=named(ev, text, l_node, env, binding), value=left, op=op, other_text=named(ev, text, r_node, env, binding),
                                 other_value=right, literal=r_node[0] == 'num', literal_text=text_of(text, r_node, {}),
                                 hexy=hexy or l_node[0] == 'index', binding=binding)]
                left, l_node = right, r_node
        if kind == 'un' and node[1] == '!':
            return [dict(text=text_of(text, node[2], binding), value=True, binding=binding)]
        return [dict(text=text_of(text, node, binding), value=ev.ev(node, env), binding=binding)]
    except E.Undefined as e:
        return [dict(text=text_of(text, node, binding), undefined=str(e), binding=binding)]


def evaluated(f):
    """A fact as evaluated terms, each written `term = value`."""
    if 'undefined' in f: return [f"{f['text']} is undefined: {f['undefined']}"]
    hexy = f.get('hexy')
    if 'op' not in f: return [f"{f['text']} = {fmt(f['value'], hexy)}"]
    a, b = f['value'], f['other_value']
    if f['op'] in ('==', '=~=') and isinstance(a, E.Seq) and isinstance(b, E.Seq):
        if len(a) != len(b): return [f"{f['text']}.len() = {len(a)}", f"{f['other_text']}.len() = {len(b)}"]
        if len(a) > 16:
            i = next(i for i in range(len(a)) if not E.equal(a[i], b[i]))
            return [f"{f['text']}[{i}] = {fmt(a[i], True)}", f"{f['other_text']}[{i}] = {fmt(b[i], True)}"]
    return [f"{f['text']} = {fmt(a, hexy)}"] + ([] if f.get('literal') else [f"{f['other_text']} = {fmt(b, hexy)}"])


def counterexample(inputs, facts):
    """The inputs, then the terms of the clause that make it false, all as evaluated."""
    said = list(dict.fromkeys(inputs + [t for f in facts[:2] for t in evaluated(f)]))
    return 'Counterexample: ' + ', '.join(f'`{t}`' for t in said) + '.'


# ================================================================================================ shrinking

def size(recipe):
    ints = sum(v for v in recipe.values() if isinstance(v, int))
    data = [v for v in recipe.values() if isinstance(v, (bytes, bytearray))]
    return (ints, sum(map(len, data)), sum(1 for d in data for x in d if x), sum(x for d in data for x in d))


def smaller(recipe):
    """Candidates one step smaller than the recipe: numbers toward 0, byte strings shorter, bytes toward 0."""
    out = []
    for k, v in recipe.items():
        if isinstance(v, bool): continue
        if isinstance(v, int) and v > 0:
            for w in dict.fromkeys([0, v // 2, v - 1, 1 if v > 1 else 0]):
                if w < v: out.append({**recipe, k: w})
        if isinstance(v, (bytes, bytearray)) and v:
            for w in (v[:-1], v[1:], v[len(v) // 64 * 64:], v[64:], v[:len(v) // 2], bytes(len(v))):  # whole blocks go first: they leave the waiting bytes as they are
                out.append({**recipe, k: bytes(w)})
            step = len(v) // 2
            while step >= 2:  # zero a whole run of bytes at once, so long inputs shrink in few rounds
                for a in range(0, len(v), step):
                    if any(v[a:a + step]): out.append({**recipe, k: v[:a] + bytes(len(v[a:a + step])) + v[a + step:]})
                step //= 2
            for i, x in enumerate(v):
                if x: out.append({**recipe, k: v[:i] + bytes([0]) + v[i + 1:]})
            first = next((i for i, x in enumerate(v) if x > 1), None)
            if first is not None: out.append({**recipe, k: v[:first] + bytes([v[first] // 2]) + v[first + 1:]})
    return [c for c in out if size(c) < size(recipe)]


def shrink(recipe, fails, rounds=100):
    """The smallest recipe reachable step by step from `recipe` on which `fails` (a function over a list of recipes,
    returning a list of booleans) still holds."""
    for _ in range(rounds):
        cands = sorted(smaller(recipe), key=size)
        if not cands: break
        ok = [c for c, f in zip(cands, fails(cands)) if f]
        if not ok: break
        recipe = min(ok, key=size)
    return recipe


# ================================================================================================ tried

def shown_inputs(info, values):
    out = {'bytes passed to digest_blocks before the call': fmt(E.Seq.of(values['fed']), True), 'self.data() on entry': fmt(E.Seq.of(waiting(values['fed'])), True)}
    for p in info['params']:
        if p['kind'] == 'self' or 'Compress' in p.get('type', ''): continue
        v = values.get(p['name'])
        out[p['name'] + (' (ghost)' if p['kind'] == 'ghost' else '')] = fmt(E.Seq.of(v), True) if isinstance(v, (bytes, bytearray)) else v
    return out


def shown_names(clauses, env, used):
    out = {}
    for c in clauses:
        if c['role'] != 'name' or c['node'] is None: continue
        n = c['node'][1]
        if n not in used: continue
        try: out[n] = fmt(env[n], isinstance(env[n], E.Seq))  # bytes in hex, lengths and counts as ordinary numbers
        except E.Undefined as e: out[n] = f'undefined ({e})'
    return out


def tried(source, name, tries=400, seed=1):
    """Run `name` with the body it has in `source` on many inputs and evaluate every `requires` and `ensures` clause as
    written in `source`. Examples can refute a clause; they never prove one.

    Returns {function, tries, runs, counterexamples, changes, erased, clauses: [{key, role, words, text, held, failed, skipped, status,
    reason, example}], seconds}. `status` is 'held' (on every input that met the givens), 'failed' (with the smallest
    example found by the buffer driver, or the first found by the SHA driver) or 'not evaluated' (with the reason)."""
    t0 = time.time()
    props, ev, _ = reading(source)
    if name not in props:
        short = [k for k in props if k.split('::')[-1] == name]
        if len(short) != 1: raise SystemExit(f'no property named {name}; there are: {", ".join(props)}')
        name = short[0]
    prop = props[name]
    clauses = clause_nodes(source, prop, ev)
    result = dict(function=name, tries=0, said=SAY, changes=CHANGES, erased=[], clauses=[])
    checked = [c for c in clauses if c['role'] in ('given', 'then')]
    try:
        rust, erased, info = program(source, name)
    except (E.Unsupported, ValueError) as e:
        result['clauses'] = [dict(key=c['key'], role=c['role'], words=c['words'], text=c['text'], status='not evaluated',
                                  reason=f'the function cannot be run: {e}', held=0, failed=0, skipped=0) for c in checked]
        return result
    if info.get('sha'): result['changes'] = sha_harness.CHANGES
    result['erased'] = erased
    exe, error = compiled(rust)
    if error:
        first = error.split('\n')[0]
        result['clauses'] = [dict(key=c['key'], role=c['role'], words=c['words'], text=c['text'], status='not evaluated',
                                  reason=f'the body does not compile: {first}', held=0, failed=0, skipped=0) for c in checked]
        result['compile_error'] = error
        return result

    def outcomes(batch):
        vals = [derived(info, r) for r in batch]
        return vals, run(exe, [line_for(info, v) for v in vals])

    givens = [c for c in checked if c['role'] == 'given']
    thens = [c for c in checked if c['role'] == 'then']
    returns = dict(key='returns', role='then', words='the call returns without panicking',
                   text='(no panic)', node=None, error=None, implicit=True)

    memo = {}

    def judge(values, out, c):
        """'held', 'failed', 'undefined', or 'skipped' (a given failed or the call panicked, so guarantees are not asked)."""
        key = id(out)
        if key not in memo:
            start, end = environments(info, values, out, ev, clauses, source)
            met = True
            for g in givens:
                if g['error']: raise E.Unsupported(g['error'])
                try: met = met and verdict(ev, g['node'], start) is True
                except E.Unsupported as e: raise E.Unsupported(f"the given {g['key']} cannot be evaluated: {e}")
            memo[key] = (start, end, met, out)  # out is kept so its id stays unique
        start, end, met, _ = memo[key]
        if c['role'] == 'given': return judged(verdict(ev, c['node'], start))
        if not met: return 'skipped'
        if c is returns: return 'failed' if 'panic' in out else 'held'
        if 'panic' in out: return 'skipped'
        return judged(verdict(ev, c['node'], end))

    batch = recipes(info, tries, seed)
    values, outs = outcomes(batch)
    result['tries'] = len(batch)
    rows, failures, excluded = [], set(), set()
    for c in givens + [returns] + thens:
        row = dict(key=c['key'], role=c['role'], words=c['words'], text=c['text'], held=0, failed=0, skipped=0)
        if c.get('implicit'): row['implicit'] = True
        rows.append(row)
        if c['error']:
            row.update(status='not evaluated', reason=c['error'])
            continue
        failing, reason = [], None
        for index, (r, v, o) in enumerate(zip(batch, values, outs)):
            try:
                j = judge(v, o, c)
            except E.Unsupported as e:
                reason = f'cannot evaluate it: {e}'
                break
            if j == 'held': row['held'] += 1
            elif j == 'skipped': row['skipped'] += 1
            else:
                row['failed'] += 1
                failing.append(r)
                (failures if c['role'] == 'then' else excluded).add(index)
        if reason:
            row.update(status='not evaluated', reason=reason, held=0, failed=0, skipped=0)
            continue
        if not failing:
            row['status'] = 'held' if row['held'] else 'not evaluated'
            if not row['held']: row['reason'] = 'no input tried satisfies the requires clauses and returns, so the clause was not evaluated'
            continue
        row['status'] = 'failed'

        def still(cands, c=c):
            vs, os_ = outcomes(cands)
            return [judge(v, o, c) not in ('held', 'skipped') for v, o in zip(vs, os_)]

        small = failing[0] if info.get('sha') else shrink(min(failing, key=size), still)
        (v,), (o,) = outcomes([small])
        row['example'] = example(info, clauses, c, v, o, ev, source)
    result['clauses'] = rows
    result['runs'] = len(batch) - len(excluded)
    result['counterexamples'] = len(failures - excluded)
    result['seconds'] = round(time.time() - t0, 2)
    return result


def judged(v):
    if v is True: return 'held'
    if v is False: return 'failed'
    return 'undefined'


def example(info, clauses, c, values, out, ev, source):
    start, end = environments(info, values, out, ev, clauses, source)
    entry = [f"self.data().len() = {len(waiting(values['fed']))}"]
    if info.get('sha'):
        inputs = dict(data=values['fed'].hex(), state=out['state'])
        entry = [f"input length = {len(values['fed'])}"]
    else:
        inputs = shown_inputs(info, values)
    ex = dict(inputs=inputs)
    if c.get('implicit'):
        ex['sentence'] = f"Counterexample: on entry `{entry[0]}`. The call panics: {out['panic']}."
        return ex
    env = start if c['role'] == 'given' else end
    text = c['raw']
    facts = explain(ev, c['node'], env, text)
    used = E.names_in(c['node'])
    ex['values'] = shown_names(clauses, env, used)
    if 'ret' in out and info['ret']: ex['values'][info['ret']['name']] = fmt(value_of(out['ret']), True)
    ex['facts'] = [t for f in facts for t in evaluated(f)]
    numbers = [f'{n} = {env[n]}' for n in ex['values'] if isinstance(env.get(n), int)]  # the clause's own integer names, which say which case this is
    ex['sentence'] = counterexample(numbers or entry, facts)
    return ex


# ================================================================================================ assumptions

PROBES = r'''
fn main() {
    hush();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(';').collect();
        let out = std::panic::catch_unwind(|| -> String { match f[0] {
            "to_be_bytes_u64" => { let x: u64 = f[1].parse().unwrap(); format!("\"ret\":{}", x.to_be_bytes().show()) }
            "to_be_bytes_u32" => { let x: u32 = f[1].parse().unwrap(); format!("\"ret\":{}", x.to_be_bytes().show()) }
            "from_be_bytes_u32" => { let b: [u8; 4] = unhex(f[1]).try_into().unwrap(); format!("\"ret\":{}", u32::from_be_bytes(b).show()) }
            "fill" => {
                let mut s = unhex(f[1]); let value: u8 = f[2].parse().unwrap();
                s.fill(value);
                format!("\"final\":{}", bytes_json(&s))
            }
            "try_from" => {
                let s = unhex(f[1]);
                match <[u8; 4]>::try_from(&s[..]) { Ok(a) => format!("\"ok\":{}", a.show()), Err(_) => "\"err\":null".into() }
            }
            "from_fn" => {
                let seed: u32 = f[1].parse().unwrap();
                let g = move |i: usize| -> u32 { (i as u32).wrapping_mul(seed) ^ 0x5bd1_e995 };
                let r: [u32; 16] = core::array::from_fn(g);
                let each: Vec<u32> = (0..16).map(|i| g(i)).collect();
                format!("\"ret\":{},\"each\":{:?}", r.show(), each)
            }
            buffer => {
                let fed = unhex(f[1]);
                let mut b = block_buffer::EagerBuffer::<BS>::default();
                b.digest_blocks(&fed, |_| {});
                let before = bytes_json(b.get_data());
                let r = match buffer {
                    "get_pos" => b.get_pos().to_string(),
                    "get_data" => bytes_json(b.get_data()),
                    "reset" => { b.reset(); "null".into() }
                    _ => panic!("no probe {}", buffer),
                };
                format!("\"ret\":{},\"data0\":{},\"data\":{}", r, before, bytes_json(b.get_data()))
            }
        }});
        match out { Ok(s) => println!("{{{}}}", s), Err(_) => println!("{{\"panic\":{}}}", quote(&panic_message())) }
    }
}
'''

# How each trusted library function is run: (probe, inputs, the contract's parameters as the runner fills them).
# The type parameters are fixed to the ones the SHA-256 files use: T = u8 for fill and try_from (N = 4), T = u32 and
# N = 16 for from_fn.
KNOWN = [
    (r'u64::to_be_bytes', 'to_be_bytes_u64'), (r'u32::to_be_bytes', 'to_be_bytes_u32'),
    (r'u32::from_be_bytes', 'from_be_bytes_u32'), (r'<\[T\]>::fill', 'fill'), (r'TryFrom<.*>>::try_from', 'try_from'),
    (r'(core::)?array::from_fn', 'from_fn'), (r'BlockBuffer::get_pos', 'get_pos'), (r'BlockBuffer::get_data', 'get_data'),
    (r'BlockBuffer::reset', 'reset'),
]
CONSTS = {'try_from': {'N': 4}, 'from_fn': {'N': 16}}


def probe_recipes(kind, tries, rng):
    if kind == 'to_be_bytes_u64':
        xs = [0, 1, 0xff, 0x100, 1 << 32, (1 << 63), (1 << 64) - 1, 0x0102030405060708] + [rng.randrange(1 << 64) for _ in range(tries)]
        return [dict(x=x) for x in xs[:tries]]
    if kind == 'to_be_bytes_u32':
        xs = [0, 1, 0xff, 0x100, 1 << 31, (1 << 32) - 1, 0x01020304] + [rng.randrange(1 << 32) for _ in range(tries)]
        return [dict(x=x) for x in xs[:tries]]
    if kind == 'from_be_bytes_u32':
        return [dict(bytes=b) for b in ([bytes(4), b'\x01\x02\x03\x04', b'\xff' * 4] + [rng.randbytes(4) for _ in range(tries)])[:tries]]
    if kind == 'fill':
        return [dict(slice=rng.randbytes(n % 9), value=rng.choice([0, 1, 0xff, rng.randrange(256)])) for n in range(tries)]
    if kind == 'try_from':
        return [dict(slice=rng.randbytes(n % 9)) for n in range(tries)]
    if kind == 'from_fn':
        return [dict(seed=s) for s in ([0, 1, 0x9e3779b9] + [rng.randrange(1 << 32) for _ in range(tries)])[:tries]]
    # the buffer: every number of waiting bytes after 0 to 3 whole blocks
    return [dict(fed=rng.randbytes(64 * (n // 64 % 4) + n % 64)) for n in range(max(tries, 256))]


def probe_line(kind, r):
    if kind.startswith('to_be_bytes'): return f'{kind};{r["x"]}'
    if kind == 'from_be_bytes_u32': return f'{kind};{bytes(r["bytes"]).hex()}'
    if kind == 'fill': return f'{kind};{r["slice"].hex()};{r["value"]}'
    if kind == 'try_from': return f'{kind};{r["slice"].hex()}'
    if kind == 'from_fn': return f'{kind};{r["seed"]}'
    return f'{kind};{r["fed"].hex()}'


def trusted_items(source):
    """Every contract the text takes on trust: assume_specification and external_body functions. Each with its
    display name, parameter names, result name and clauses (role, text, start offset)."""
    code = R.code_only(source)
    items = []
    for m in re.finditer(r'assume_specification\s*(<[^\[]*>)?\s*\[', code):
        close = R.closing(source, m.end() - 1)
        path = ' '.join(source[m.end():close - 1].split())
        p_open = code.index('(', close)
        p_close = R.closing(source, p_open)
        end = R.ending(source, p_close)
        items.append(dict(name=path, params=param_names(source[p_open + 1:p_close - 1]), **contract(source, code, p_close, end)))
    for m in re.finditer(r'#\[verifier::external_body\]\s*(?:#\[verus::trusted(?:\(spec\))?\]\s*)?(?:pub(?:\([^)]*\))?\s+)?fn\s+(\w+)\s*\(', code):
        p_open = m.end() - 1
        p_close = R.closing(source, p_open)
        j = p_close
        while code[j] not in '{;': j += 1
        owner = re.findall(r'^\s*impl\s+(\w+)', code[:m.start()], re.M)
        items.append(dict(name=f'{owner[-1]}::{m[1]}' if owner else m[1], params=param_names(source[p_open + 1:p_close - 1]),
                          **contract(source, code, p_close, j)))
    return items


def param_names(text):
    out = []
    for p in E.split_top(text):
        p = p.strip()
        if not p: continue
        if p in ('&self', '&mut self', 'self'): out.append('self'); continue
        out.append(p.split(':')[0].strip().removeprefix('mut '))
    return out


def contract(source, code, after, end):
    head = source[after:end]
    ret = re.match(r'\s*->\s*\(\s*(\w+)\s*:', head)
    clauses = []
    for role in ('requires', 'ensures'):
        m = re.search(rf'\b{role}\b', code[after:end])
        if not m: continue
        a = after + m.end()
        nxt = re.search(r'\b(requires|ensures|returns|decreases)\b', code[a:end])
        b = a + nxt.start() if nxt else end
        for part, at in split_clauses(source, a, b):
            clauses.append(dict(role='given' if role == 'requires' else 'then', text=part, start=at))
    return dict(ret=ret[1] if ret else None, clauses=clauses)


def split_clauses(source, a, b):
    """The comma-separated clauses of a requires or ensures list, with their offsets. Commas inside brackets or
    between a quantifier's bars do not split."""
    text = source[a:b].rstrip().rstrip(';').rstrip()
    out, depth, start, bars, i = [], 0, 0, False, 0
    code = R.code_only(text)
    while i < len(code):
        c = code[i]
        if c == '|' and not bars and re.search(r'(forall|exists)\s*$', code[:i]): bars = True
        elif c == '|' and bars: bars = False
        elif c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ',' and depth == 0 and not bars:
            out.append((text[start:i], a + start)); start = i + 1
        i += 1
    out.append((text[start:], a + start))
    return [(' '.join(t.split()), at + (len(t) - len(t.lstrip()))) for t, at in out if t.strip()]


def probe_env(kind, item, r, out):
    """The contract's parameters and result, filled from one run of the real code."""
    p = item['params']
    env = Env(CONSTS.get(kind, {}))
    ret = item['ret']
    if kind.startswith('to_be_bytes'):
        env[p[0]] = r['x']; env[ret] = value_of(out['ret'])
    elif kind == 'from_be_bytes_u32':
        env[p[0]] = E.Seq.of(r['bytes']); env[ret] = out['ret']
    elif kind == 'fill':
        env[p[0]] = env[f'old:{p[0]}'] = E.Seq.of(r['slice']); env[f'final:{p[0]}'] = value_of(out['final']); env[p[1]] = r['value']
    elif kind == 'try_from':
        env[p[0]] = E.Seq.of(r['slice'])
        env[ret] = E.Result('Ok', value_of(out['ok'])) if 'ok' in out else E.Result('Err', None)
    elif kind == 'from_fn':
        env[p[0]] = E.Pure({(i,): v for i, v in enumerate(out['each'])}); env[ret] = E.Seq.of(out['ret'])
    else:
        me0 = E.Obj('BlockBuffer', data=E.Seq.of(waiting(r['fed'])))
        me1 = E.Obj('BlockBuffer', data=value_of(out['data']))
        env['self'] = env['old:self'] = me0; env['final:self'] = me1
        if ret: env[ret] = value_of(out['ret'])
    return env


def probe_inputs(r, text):
    if 'fed' in r: return [f"{'old(self)' if 'final(self)' in text else 'self'}.data().len() = {len(waiting(r['fed']))}"]
    return [f'{k} = {fmt(E.Seq.of(v), True) if isinstance(v, (bytes, bytearray)) else v}' for k, v in r.items()]


def assumptions(source, tries=400, seed=1):
    """Every trusted contract in `source`, evaluated as written in `source` against the published code.
    Examples can refute a contract; they never prove one."""
    t0 = time.time()
    _, ev, _ = reading(source)
    exe, error = compiled(RUST_COMMON + PROBES)
    if error: raise RuntimeError(error)
    rng = random.Random(seed)
    report = dict(said=SAY, contracts=[])
    for item in trusted_items(source):
        kind = next((k for pat, k in KNOWN if re.search(pat + r'$', item['name'].replace(' ', ''))), None)
        entry = dict(name=item['name'], clauses=[])
        report['contracts'].append(entry)
        if not kind:
            entry['clauses'] = [dict(text=c['text'], role=c['role'], status='not evaluated',
                                     reason='the runner has no way to call this function', held=0, failed=0) for c in item['clauses']]
            continue
        batch = probe_recipes(kind, tries, rng)
        outs = run(exe, [probe_line(kind, r) for r in batch])
        entry['tries'] = len(batch)
        failures, excluded = set(), set()
        for c in item['clauses']:
            row = dict(text=c['text'], role=c['role'], held=0, failed=0, skipped=0)
            entry['clauses'].append(row)
            try:
                node = ev.compile(c['text'])
                requires = [ev.compile(g['text']) for g in item['clauses']
                            if c['role'] == 'then' and g['role'] == 'given']
            except E.Unsupported as e:
                row.update(status='not evaluated', reason=f'cannot read it: {e}')
                continue

            def judge(r, o, node=node):
                if 'panic' in o: return 'failed'
                env = probe_env(kind, item, r, o)
                if any(verdict(ev, g, env) is not True for g in requires): return 'skipped'
                return judged(verdict(ev, node, env))

            failing, reason = [], None
            for index, (r, o) in enumerate(zip(batch, outs)):
                try: j = judge(r, o)
                except E.Unsupported as e: reason = str(e); break
                if j == 'held': row['held'] += 1
                elif j == 'skipped': row['skipped'] += 1
                else:
                    row['failed'] += 1
                    failing.append(r)
                    (failures if c['role'] == 'then' else excluded).add(index)
            if reason:
                row.update(status='not evaluated', reason=f'cannot evaluate it: {reason}', held=0, failed=0)
                continue
            if row['skipped'] == len(batch):
                row.update(status='not evaluated', reason='No input met the precondition.')
                continue
            row['status'] = 'failed' if failing else 'held'
            if not failing: continue
            small = shrink(min(failing, key=size), lambda cs, judge=judge: [judge(r, o) not in ('held', 'skipped') for r, o in zip(cs, run(exe, [probe_line(kind, x) for x in cs]))])
            (o,) = run(exe, [probe_line(kind, small)])
            env = probe_env(kind, item, small, o)
            facts = explain(ev, node, env, c['text'])
            given = probe_inputs(small, c['text'])
            row['example'] = dict(inputs={'bytes passed to digest_blocks before the call' if k == 'fed' else k: fmt(E.Seq.of(v), True) if isinstance(v, (bytes, bytearray)) else v for k, v in small.items()},
                                  facts=[t for f in facts for t in evaluated(f)],
                                  sentence=counterexample(given, facts) if 'panic' not in o else
                                  'Counterexample: ' + ', '.join(f'`{t}`' for t in given) + f'. The published code panics: {o["panic"]}.')
        entry['runs'] = len(batch) - len(excluded)
        entry['counterexamples'] = len(failures - excluded)
        entry['changes'] = ['The runner calls the published implementation.',
                            'Generic parameters are instantiated by the runner, as listed in sha256/run/examples.py.']
    report['seconds'] = round(time.time() - t0, 2)
    return report


# ================================================================================================ command line

def show_result(c):
    role = {'given': 'requires', 'then': 'ensures'}[c['role']]
    if c['status'] == 'not evaluated': result = 'Not evaluated'
    elif role == 'requires': result = f"Precondition met on {c['held']} of {c['held'] + c['failed']} inputs"
    elif c['failed']: result = f"{c['failed']} counterexamples in {c['held'] + c['failed']} runs"
    else: result = f"No counterexample in {c['held']} runs"
    if c.get('skipped'): result += f", {c['skipped']} skipped"
    if c.get('reason'): result += ' (' + c['reason'] + ')'
    print(f"  {role} {c.get('key') or c['text']}    {result}")


def show_tried(r):
    print(f"{r['function']}: {r['tries']} inputs, {r.get('seconds', '?')} s. {r['said']}")
    if r['erased']: print('  Erased before running\n    ' + '\n    '.join(r['erased']))
    for c in r['clauses']:
        show_result(c)
        if c.get('example'):
            print(f"         {c['example']['sentence']}")
            for k, v in c['example'].get('values', {}).items(): print(f'           {k} = {v}')


def show_assumptions(r):
    print(f"Axiomatic specifications run against the published code ({r['seconds']} s). {r['said']}")
    for e in r['contracts']:
        print(f"  {e['name']}" + (f" ({e['tries']} inputs)" if 'tries' in e else ''))
        for c in e['clauses']:
            show_result(c)
            if c.get('example'): print(f"           {c['example']['sentence']}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    sub = ap.add_subparsers(dest='what', required=True)
    t = sub.add_parser('tried', help="evaluate one function's requires and ensures clauses on inputs")
    t.add_argument('file'); t.add_argument('name'); t.add_argument('--tries', type=int, default=400)
    t.add_argument('--json', action='store_true')
    a = sub.add_parser('assumptions', help='evaluate every axiomatic specification against the published code')
    a.add_argument('file'); a.add_argument('--json', action='store_true')
    args = ap.parse_args()
    source = Path(args.file).read_text()
    if args.what == 'tried':
        r = tried(source, args.name, args.tries)
        print(json.dumps(r, indent=1)) if args.json else show_tried(r)
    else:
        r = assumptions(source)
        print(json.dumps(r, indent=1)) if args.json else show_assumptions(r)


if __name__ == '__main__':
    main()
