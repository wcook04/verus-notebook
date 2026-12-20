#!/usr/bin/env python3
"""Put RustCrypto's published SHA-256 compression function under the FIPS 180-4 contracts in template.rs.

  build.py           write compress.rs from ../upstream (sha2 0.11.0), ../fips.txt and the padding template
  build.py --check   also run Verus ($VERUS, default `verus` on the PATH) on compress.rs

Nobody retypes upstream code. The function bodies and constants are cut out of the published files, the short
CHANGES list below is applied (each with its reason), proof hints are inserted at anchors, and the result is written.
Verus erases proof hints, so the compiled code is RustCrypto's apart from CHANGES.
"""
import os, re, subprocess, sys, tempfile, textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
UP = HERE.parent / 'upstream'
FIPS = HERE.parent / 'fips.txt'
if str(HERE.parent) not in sys.path: sys.path.append(str(HERE.parent))
from padding_build import template_text  # noqa: E402
VERUS = os.environ.get('VERUS', 'verus')

# Every change to RustCrypto's executable code, per function, with the reason. template.rs also wraps the K32 and
# H256_256 array literals as an `exec static` / `exec const` with an ensures clause, writes its own signatures
# (with contracts; `compress` is `pub` instead of `pub(in super::super)`), and puts the two finalizer statements in a
# method of a modelled Sha256VarCore. NOTES.md lists all of these.
CHANGES = {
    'to_u32s': [
        ('core::array::from_fn(|i| {', '<FROM_FN_HEAD>',
         'proof syntax only: the closure gets a type for i, a name for its result, and requires/ensures; '
         'Verus needs these to reason about the closure, and they compile to the same code'),
        ('let chunk = block[4 * i..][..4].try_into().unwrap();',
         'let chunk = <[u8; 4]>::try_from(&block[4 * i..][..4]).unwrap();',
         'try_into calls try_from (the standard blanket impl); this Verus release cannot connect the '
         'blanket try_into to a contract on try_from, so the call names try_from directly'),
    ],
    'compress': [
        ('super::to_u32s(block)', 'to_u32s(block)', 'one file instead of a module tree, so no super:: path'),
    ],
    'finalize_bits': [
        ('Self::BlockSize::U64', 'BS::U64',
         'the typenum constant 64 behind the associated type BlockSize, which this file does not model'),
    ],
    'K32': [],
    'H256_256': [],
}
FROM_FN_HEAD = """core::array::from_fn(|i: usize| -> (w: u32)
        requires i < 16,
        ensures w == word(block@.subrange(4 * i as int, 4 * i + 4)),
    {"""

# Proof hints: (anchor, text, where). 'before' puts the hint on its own lines before the line holding the anchor,
# 'after' on its own lines after that line, 'inline' straight after the anchor text, 'end' before the closing brace.
PROOF = {
    'to_u32s': [
        ('u32::from_be_bytes(chunk)', 'proof { assert(chunk@ =~= block@.subrange(4 * i as int, 4 * i + 4)); }', 'before'),
    ],
    'compress_u32': [
        ('let [mut a,', 'hide(K);\nhide(W);\nhide(round);\nhide(rounds);\nhide(hash_block);\nlet ghost H = state@;\nlet ghost M = block@;', 'before'),
        ('for i in 0..64', """
    invariant
        state@ == H,
        (Vars { a, b, c, d, e, f, g, h }) == rounds(start(H), M, i as int),
        forall|t: int| i <= t < 16 ==> #[trigger] block[t] == M[t],
        forall|t: int| 0 <= t < i && i <= t + 16 ==> #[trigger] W(M, t) == block[t % 16],""", 'inline'),
        ('for i in 0..64', 'proof { rounds_none(start(H), M); }', 'before'),
        ('let w = if i < 16', 'let ghost block0 = block;', 'before'),
        ('block[i]\n', 'proof { schedule_start(M, i as int); }', 'before'),
        ('block[i % 16] = new_w;', 'proof { schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2); }', 'before'),
        ('let s1 = e.rotate_right(6)', """proof {
    assert(w == W(M, i as int));
    assert forall|t: int| 0 <= t < i + 1 && i + 1 <= t + 16 implies #[trigger] W(M, t) == block[t % 16] by {
        if t < i { assert(W(M, t) == block0[t % 16]); }
    }
    code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
    rounds_step(start(H), M, i as int);
}""", 'before'),
        (None, """proof {
    last_step(H, M, Vars { a, b, c, d, e, f, g, h });
    assert(state@ =~= hash_block(H, M));
}""", 'end'),
    ],
    'compress': [
        ('for block in', 'let ghost H = state@;', 'before'),
        ('for block in ', 'it: ', 'inline'),
        ('blocks.iter()', """
        invariant state@ == hash_blocks(H, words(blocks@.take(it.index@ as int))),
   """, 'inline'),
        ('compress_u32(', """proof {
    assert(words(blocks@.take(it.index@ + 1)).drop_last() =~= words(blocks@.take(it.index@ as int)));
}""", 'before'),
        (None, 'proof { assert(blocks@.take(blocks@.len() as int) =~= blocks@); }', 'end'),
    ],
}


def block_at(source, at):
    """The text from the '{' at or after `at` to its matching '}'."""
    at = source.index('{', at); depth = 0
    for i in range(at, len(source)):
        depth += (source[i] == '{') - (source[i] == '}')
        if not depth: return source[at:i + 1]


def bracket_at(source, at):
    at = source.index('[', at); depth = 0
    for i in range(at, len(source)):
        depth += (source[i] == '[') - (source[i] == ']')
        if not depth: return source[at:i + 1]


def upstream():
    """The pieces of RustCrypto's code this file uses, exactly as published."""
    compact = (UP / 'compact.rs').read_text()
    soft = (UP / 'soft.rs').read_text()
    consts = (UP / 'consts.rs').read_text()
    api = (UP / 'block_api.rs').read_text()
    fin = api.index('fn finalize_variable_core(')   # the first one in the file is SHA-256's
    fin = block_at(api, fin)
    lines = [l.strip() for l in fin.splitlines()[1:3]]
    assert lines[0].startswith('let bs =') and lines[1].startswith('let bit_len ='), lines
    return {
        'to_u32s': block_at(soft, soft.index('fn to_u32s(')),
        'compress_u32': block_at(compact, compact.index('fn compress_u32(')),
        'compress': block_at(compact, compact.index('fn compress(')),
        'K32': bracket_at(consts, consts.index('= [', consts.index('static K32: [u32; 64]'))),
        'H256_256': bracket_at(consts, consts.index('= [', consts.index('const H256_256: State256'))),
        'finalize_bits': textwrap.indent('\n'.join(lines), ' ' * 8),
    }


def fips_constants():
    """K (section 4.2.2) and H(0) (section 5.3.3), read from the text of the standard."""
    text = FIPS.read_text()
    start = text.index('4.2.2 SHA-224 and SHA-256 Constants\n')
    k = re.findall(r'\b[0-9a-f]{8}\b', text[start:text.index('4.2.3', start)])
    assert len(k) == 64, len(k)
    start = text.index('5.3.3 SHA-256\n')
    h = re.findall(r'=\s*([0-9a-f]{8})\b', text[start:text.index('5.3.4', start)])
    assert len(h) == 8, len(h)
    rows = lambda ws: ',\n        '.join(', '.join(f'0x{w}u32' for w in ws[i:i + 8]) for i in range(0, len(ws), 8))
    return f'seq![\n        {rows(k)},\n    ]', f'seq![\n        {rows(h)},\n    ]'


def padding_specs():
    """The padding definitions from the finished padding proof, copied word for word with their comments."""
    text = template_text(); out = []
    for name in ['message_bits', 'big_endian', 'fips_padded', 'fewest_zeros', 'zeros', 'joined']:
        at = text.index(f'pub open spec fn {name}(')
        begin = at
        while text.rfind('\n', 0, begin - 1) >= 0 and text[text.rfind('\n', 0, begin - 1) + 1:begin].startswith(('///', '#[')):
            begin = text.rfind('\n', 0, begin - 1) + 1
        out.append(text[begin:text.index('{', at) + len(block_at(text, at))])
    return '\n\n'.join(out)


def place(text, before, hint, where):
    if where == 'end':
        at = text.rindex('\n', 0, text.rindex('}')) + 1
        return text[:at] + textwrap.indent(hint, ' ' * 4) + '\n' + text[at:]
    assert text.count(before) == 1, (text.count(before), before)
    i = text.index(before)
    if where == 'inline':
        return text[:i + len(before)] + hint + text[i + len(before):]
    line_start = text.rindex('\n', 0, i) + 1
    indent = re.match(r' *', text[line_start:])[0]
    if where == 'before':
        return text[:line_start] + textwrap.indent(hint, indent) + '\n' + text[line_start:]
    line_end = text.index('\n', i) + 1
    return text[:line_end] + textwrap.indent(hint, indent) + '\n' + text[line_end:]


def apply_changes(name, text):
    for a, b, _why in CHANGES.get(name, []):
        if a == b: continue
        b = FROM_FN_HEAD if b == '<FROM_FN_HEAD>' else b
        assert text.count(a) == 1, (name, a)
        text = text.replace(a, b)
    return text


WITH_ABC = '--no-abc' not in sys.argv
ABC_DIGEST = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]


def abc_hints():
    """Intermediate values for NIST's "abc" example. Verus checks every one of them by evaluating the definitions in
    compress.rs, so a mistake here can only make the proof fail. This is just a way to break the evaluation into
    small steps, because Verus's evaluator cannot do 64 rounds in one go."""
    k, h0 = [[int(x, 16) for x in re.findall(r'0x([0-9a-f]{8})u32', t)] for t in fips_constants()]
    rotr = lambda n, x: ((x >> n) | (x << (32 - n))) & 0xffffffff
    s0 = lambda x: rotr(7, x) ^ rotr(18, x) ^ (x >> 3)
    s1 = lambda x: rotr(17, x) ^ rotr(19, x) ^ (x >> 10)
    S0 = lambda x: rotr(2, x) ^ rotr(13, x) ^ rotr(22, x)
    S1 = lambda x: rotr(6, x) ^ rotr(11, x) ^ rotr(25, x)
    padded = b'abc' + b'\x80' + bytes(52) + (24).to_bytes(8, 'big')
    M = [int.from_bytes(padded[4 * t:4 * t + 4], 'big') for t in range(16)]
    W = M[:]
    for t in range(16, 64):
        W.append((s1(W[t - 2]) + W[t - 7] + s0(W[t - 15]) + W[t - 16]) & 0xffffffff)
    v = [h0[:]]
    for t in range(64):
        a, b, c, d, e, f, g, h = v[-1]
        T1 = (h + S1(e) + ((e & f) ^ (~e & g)) + k[t] + W[t]) & 0xffffffff
        T2 = (S0(a) + ((a & b) ^ (a & c) ^ (b & c))) & 0xffffffff
        v.append([(T1 + T2) & 0xffffffff, a, b, c, (d + T1) & 0xffffffff, e, f, g])
    digest = [(x + y) & 0xffffffff for x, y in zip(v[-1], h0)]
    assert digest == ABC_DIGEST, 'the Python helper disagrees with NIST; fix the helper'
    hx = lambda x: f'0x{x:08x}'
    words = lambda ws: ', '.join(hx(w) + ('u32' if i == 0 else '') for i, w in enumerate(ws))
    vars_ = lambda ws: '(Vars { ' + ', '.join(f'{n}: {hx(x)}' for n, x in zip('abcdefgh', ws)) + ' })'
    m = f'seq![{words(M)}]'
    known = lambda ts: [f'W(M, {t}) == {hx(W[t])}' for t in ts]
    lemmas, main = [], ['    hide(W);', '    hide(rounds);', '    hide(K);', f'    let M = {m};',
                        f'    assert(blocks_of(fips_padded(seq![0x61u8, 0x62, 0x63], 24)) == seq![M]) by (compute);']
    for t in range(16):
        main.append(f'    schedule_start(M, {t});')
    for j, lo in enumerate(range(16, 64, 12)):
        ts = range(lo, lo + 12)
        body = [f'    assert(W(M, {t}) == {hx(W[t])}) by {{ assert(add(add(add(sigma1({hx(W[t-2])}), {hx(W[t-7])}), '
                f'sigma0({hx(W[t-15])})), {hx(W[t-16])}) == {hx(W[t])}) by (compute); }}' for t in ts]
        lemmas.append(f'proof fn abc_schedule_{j}(M: Seq<u32>)\n    requires\n        '
                      + ',\n        '.join(known(range(lo))) + ',\n    ensures\n        '
                      + ',\n        '.join(known(ts)) + ',\n{\n' + '\n'.join(body) + '\n}\n')
        main.append(f'    abc_schedule_{j}(M);')
    main.append(f'    assert(start(H0()) == {vars_(v[0])}) by (compute);')
    main.append('    rounds_none(start(H0()), M);')
    for j, lo in enumerate(range(0, 64, 8)):
        ts = range(lo, lo + 8)
        body = ['    hide(W);', '    hide(rounds);']
        for t in ts:
            body += [f'    rounds_step(start(H0()), M, {t});',
                     f'    assert(K({t}) == {hx(k[t])}) by (compute);',
                     f'    assert(step({vars_(v[t])}, {hx(k[t])}, {hx(W[t])}) == {vars_(v[t + 1])}) by (compute);',
                     f'    assert(rounds(start(H0()), M, {t + 1}) == {vars_(v[t + 1])});']
        lemmas.append(f'proof fn abc_rounds_{j}(M: Seq<u32>)\n    requires\n        '
                      + ',\n        '.join(known(ts) + [f'rounds(start(H0()), M, {lo}) == {vars_(v[lo])}'])
                      + ',\n    ensures rounds(start(H0()), M, ' + str(lo + 8) + f') == {vars_(v[lo + 8])},\n{{\n'
                      + '\n'.join(body) + '\n}\n')
        main.append(f'    abc_rounds_{j}(M);')
    main.append(f'    assert(seq![{words(digest)}] =~= hash_block(H0(), M)) by {{')
    main.append(f'        assert(H0() == seq![{words(h0)}]) by (compute);')
    main.append(f'        assert(seq![{words(digest)}] == seq![{", ".join(f"add({hx(x)}, {hx(y)})" for x, y in zip(v[64], h0))}]) by (compute);')
    main.append('    }')
    return '\n'.join(lemmas), '\n'.join(main)


NIST_ABC = """// ===================== NIST's "abc" example, checked against the definitions alone =====================

/// Round t of section 6.2.2, with K t and W t given as k and w.
pub open spec fn step(v: Vars, k: u32, w: u32) -> Vars {
    let T1 = add(add(add(add(v.h, Sigma1(v.e)), Ch(v.e, v.f, v.g)), k), w);
    let T2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    Vars { h: v.g, g: v.f, f: v.e, e: add(v.d, T1), d: v.c, c: v.b, b: v.a, a: add(T1, T2) }
}

@ABC_LEMMAS@
/// NIST's worked example for the one-block message "abc" (the bytes 0x61 0x62 0x63). Its published digest is
/// ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad. This checks the definitions above,
/// without RustCrypto's code. The asserts walk Verus's evaluator through the schedule and the 64 rounds one at a time.
pub proof fn nist_abc()
    ensures sha256(seq![0x61u8, 0x62, 0x63]) == seq![0xba7816bfu32, 0x8f01cfea, 0x414140de, 0x5dae2223,
                                                     0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad],
{
@ABC_STEPS@
    assert(seq![M].drop_last() =~= seq![]);
    assert(hash_blocks(H0(), seq![M]) == hash_block(hash_blocks(H0(), seq![]), M));
    assert(sha256(seq![0x61u8, 0x62, 0x63]) == hash_block(H0(), M));
}
"""


def build(pieces=None):
    pieces = pieces or upstream()
    k, h0 = fips_constants()
    out = (HERE / 'template.rs').read_text()
    out = out.replace('@FIPS_K@', k).replace('@FIPS_H0@', h0).replace('@PADDING_SPECS@', padding_specs())
    out = out.replace('@NIST_ABC@', NIST_ABC.replace('@ABC_LEMMAS@', abc_hints()[0]).replace('@ABC_STEPS@', abc_hints()[1]) if WITH_ABC else '')
    for name, text in pieces.items():
        text = apply_changes(name, text)
        for before, hint, where in PROOF.get(name, []):
            text = place(text, before, hint, where)
        assert f'@{name}@' in out, name
        out = out.replace(f'@{name}@', text)
    assert not re.search(r'@[A-Za-z_0-9]+@', out), 'unfilled placeholder'
    return out


def verus(text, name='compress.rs'):
    """Run Verus on the text; return (verified, errors, output)."""
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, name).write_text(text)
        run = subprocess.run([VERUS, '--crate-type', 'lib', name], cwd=tmp, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = re.search(r'verification results:: (\d+) verified, (\d+) errors', out)
    return (int(found[1]), int(found[2]), out) if found else (None, None, out)


def main():
    text = build()
    (HERE / 'compress.rs').write_text(text)
    print('wrote compress.rs')
    if '--check' in sys.argv:
        ok, errors, out = verus(text)
        print(out if errors != 0 else f'Verus: {ok} verified, {errors} errors')


if __name__ == '__main__':
    main()
