"""Exercise the SHA-256 properties outside BlockBuffer on the file's compact implementation.

The Rust driver calls the very bodies selected from the notebook. The expected values come
from spec_eval reading the clauses, including all of their transitive specification functions.
"""
import random
import re

import spec_eval as E
import verus_reader as R


NAMES = ('to_u32s', 'compress_u32', 'compress', 'Sha256VarCore::message_length_in_bits',
         'Compressor::new', 'Sha256VarCore::finalize')

CHANGES = [
    'Proof blocks, loop invariants, ghost parameters and ghost locals are erased.',
    'The tuple field of the published hybrid_array::Array<u8, U64> supplies the 64-byte array to compress.',
    'BlockBuffer is block_buffer::EagerBuffer<U64>. Its get_pos, get_data and reset methods run the published code.',
    'Complete message blocks are processed by the compact implementation to prepare the state on entry.',
    'For Compressor::new, the runner evaluates the ghost initializer and seen() from the file after the call.',
]


def erase_contracts(body):
    """Remove loop specifications and the annotated return of the from_fn closure."""
    body = re.sub(r'\bin it: blocks\.iter\(\)', 'in blocks.iter()', body)
    body = re.sub(r'\binvariant\b.*?,\s*\{(?=\s*(?:let |compress_u32\(|out\[))', '{', body, flags=re.S)
    return re.sub(r'->\s*\(w: u32\)\s*requires\b.*?ensures\b.*?,\s*\{', '-> u32 {', body, flags=re.S)


def program(source, props, plain, method, erase):
    """One executable for the six properties. Fail closed if a required item has moved."""
    code = R.code_only(source)
    if not all(name in props for name in NAMES):
        raise E.Unsupported('the source does not contain the compact SHA-256 contracts')
    constants = []
    for name, var, kind in [('K32', 'k', 'static'), ('H256_256', 'h', 'const')]:
        m = re.search(rf'\b{kind} {name}:.*?\blet {var}\s*=\s*(\[.*?\]);', code, re.S)
        if not m: raise E.Unsupported(f'cannot read {name}')
        constants.append(f'{kind} {name}: [u32; {64 if name == "K32" else 8}] = {m[1]};')
    call = re.search(r'impl Compress for Compressor\s*\{.*?\bfn call\(.*?\)\s*\{', code, re.S)
    if not call: raise E.Unsupported('cannot read Compressor::call')
    at = call.end() - 1
    text = source[at:R.closing(source, at)]
    body, _ = erase(re.sub(r',\s*arrays:\s*Ghost\(arrays\)', '', text))
    body = body.replace('let one = [*block];', 'let one = [block.0];')
    groups = {'': [], 'BlockBuffer': [plain], 'Compressor': [], 'Sha256VarCore': []}
    cuts = {}
    for name, prop in props.items():
        if name not in NAMES and not name.startswith('BlockBuffer::'): continue
        text, cuts[name] = method(prop)
        groups[name.rpartition('::')[0]].append(erase_contracts(text))
    return '\n'.join(constants + [
        'trait Compress { fn call(&mut self, block: &Array<u8, BS>); }',
        'struct BlockBuffer(block_buffer::EagerBuffer<BS>);',
        'struct Compressor { state: [u32; 8] }',
        'struct Sha256VarCore { state: [u32; 8], block_len: u64 }',
        'impl Compress for Compressor { fn call(&mut self, block: &Array<u8, BS>) ' + body + '}',
        *['impl ' + owner + ' {\n' + ''.join(fns) + '\n}' if owner else ''.join(fns) for owner, fns in groups.items()],
        DRIVER,
    ]), cuts


DRIVER = r"""
fn words<const N: usize>(b: &[u8]) -> [u32; N] {
    std::array::from_fn(|i| u32::from_be_bytes(b[i*4..i*4+4].try_into().unwrap()))
}

fn main() {
    hush();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(';').collect();
        let data = unhex(f[1]);
        let mut state: [u32; 8] = words(&unhex(f[2]));
        let blocks: Vec<[u8; 64]> = data.chunks_exact(64).map(|b| b.try_into().unwrap()).collect();
        let mut buf = BlockBuffer(Default::default());
        buf.0.digest_blocks(&data, |_| {});
        if matches!(f[0], "new" | "finalize") {
            state = H256_256;
            compress(&mut state, &blocks);
        }
        let mut core = Sha256VarCore { state, block_len: blocks.len() as u64 };
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match f[0] {
            "to_u32s" => to_u32s(&blocks[0]).show(),
            "compress_u32" => { compress_u32(&mut core.state, words(&data)); core.state.show() }
            "compress" => { compress(&mut core.state, &blocks); core.state.show() }
            "new" => Compressor::new(state).state.show(),
            "message_length_in_bits" => core.message_length_in_bits(&buf).show(),
            "finalize" => {
                let mut out = [0u8; 32];
                core.finalize(&mut buf, &mut out);
                out.show()
            },
            _ => unreachable!(),
        }));
        let answer = match result {
            Ok(r) => format!("\"ret\":{}", r),
            Err(_) => format!("\"panic\":{}", quote(&panic_message())),
        };
        println!("{{{},\"state\":{},\"final_state\":{},\"data\":{}}}",
                 answer, state.show(), core.state.show(), bytes_json(buf.0.get_data()));
    }
}
"""


def recipes(name, tries, seed):
    rng = random.Random(seed)
    for n in range(tries):
        if name in ('to_u32s', 'compress_u32'): length = 64
        elif name in ('compress', 'new'): length = 64 * (n % 4)
        else: length = n if n < 192 else rng.randrange(256)
        data = (bytes(length) if n == 0 else b'\xff' * length if n == 1 else rng.randbytes(length))
        yield dict(fed=data, state=rng.randbytes(32))


def line(name, values):
    return f"{name};{values['fed'].hex()};{values['state'].hex()}"


def environments(info, values, result, ev, source, value_of):
    name, data = info['name'], values['fed']
    blocks = E.Seq.of(E.Seq.of(data[i:i + 64], True) for i in range(0, len(data) - 63, 64))
    state = value_of(result['state'])
    before, after = {}, {}
    if name == 'to_u32s':
        before['block'] = blocks[0]
    elif name in ('compress', 'compress_u32'):
        before['state'] = state
        after['state'] = value_of(result['final_state'])
        if name == 'compress': before['blocks'] = blocks
        else: before['block'] = E.Seq.of(int.from_bytes(data[i:i + 4], 'big') for i in range(0, 64, 4))
    elif name == 'new':
        before.update(state=state, earlier=blocks)
        if 'ret' in result:
            # The actual executable contains no ghost field. Evaluate the initializer
            # separately so an edited initializer cannot pass just by construction.
            body = source[slice(*info['body'])]
            m = re.search(r'\barrays:\s*Ghost\(', R.code_only(body))
            if not m: raise E.Unsupported('cannot evaluate the ghost array initializer')
            expr = body[m.end():R.closing(body, m.end() - 1) - 1]
            arrays = ev.ev(ev.compile(expr), before)
            c = E.Struct(state=value_of(result['ret']), arrays=arrays)
            c.methods = {'seen': ev.ev(ev.function('seen')[1], {'self': c})}
            after[info['ret']['name']] = c
    else:
        before.update(self=E.Struct(state=state, block_len=len(blocks)),
                      buffer=E.Obj('BlockBuffer', data=E.Seq.of(data[64 * len(blocks):], True)))
        if name == 'finalize':
            before.update(earlier=blocks, out=E.Seq.of(bytes(32), True))
            after.update(self=E.Struct(state=value_of(result['final_state']), block_len=len(blocks)),
                         buffer=E.Obj('BlockBuffer', data=value_of(result['data'])))
            if 'ret' in result: after['out'] = value_of(result['ret'])
    if info['ret'] and 'ret' in result and name != 'new':
        after[info['ret']['name']] = value_of(result['ret'])
    return before, {**before, **after}
