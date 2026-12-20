#!/usr/bin/env python3
"""Put RustCrypto's default soft backend, unroll.rs from sha2 0.11.0, under the same FIPS 180-4 contracts.

  build_unroll.py           write unroll.rs
  build_unroll.py --check   also run Verus on it

unroll.rs is compress.rs as build.py makes it (same FIPS definitions, same lemmas, same K32, to_u32s and trusted
contracts; without the "abc" example, which does not involve code), with compact.rs's two functions replaced by
unroll.rs's three. Nobody retypes upstream code: the bodies are cut from ../upstream/unroll.rs, the CHANGES below are
applied, the repeat64! macro is expanded by this script exactly as macro_rules would expand it, and proof hints are
inserted at anchors.
"""
import os, re, sys, textwrap
import build

# The 64 expanded rounds nest 64 let-scopes deep; Verus's threads need a bigger stack than the default to parse them.
os.environ.setdefault('RUST_MIN_STACK', str(512 * 1024 * 1024))

UNROLL = build.UP / 'unroll.rs'

# Every change to RustCrypto's executable code in unroll.rs, with the reason.
CHANGES = {
    'rk': [
        (None, '{\n    K32[i]\n}',
         'the body reads K32[i] through a raw pointer (core::ptr::read or read_volatile, chosen by cfg_if!). Verus '
         'cannot follow a raw pointer into a static, so the body is replaced by the same read written as K32[i]. '
         'Upstream says the pointer read is only there to steer code generation.'),
    ],
    'compress_block': [
        ('super::to_u32s(block)', 'to_u32s(block)', 'one file instead of a module tree, so no super:: path'),
    ],
    'compress': [
        ('for block in blocks {', 'for block in blocks.iter() {',
         '`for x in slice` calls IntoIterator for &[T], which is slice.iter(); this Verus release supports the '
         'loop over .iter() only'),
    ],
}

# Proof hints in the body of repeat64!: inserted once into the macro's block, so every one of the 64 copies has them.
ROUND_HINTS = [
    ('block[i]\n', 'proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }', 'before'),
    ('let w15 =', 'proof { window_parts(M, block@, i as int); }', 'before'),
    ('block[i % 16] = block[i % 16]', """proof {
    schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
    window_next(M, block@, i as int);
}""", 'before'),
    ('let s1 = e.rotate_right(6)', """proof {
    assert(w == W(M, i as int));
    code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
    rounds_step(start(H), M, i as int);
}""", 'before'),
]

# Proof helpers used only by unroll.rs. They add no definition of SHA-256; `window` names what the 16-word buffer
# holds before round i, so that 64 copies of the round do not each carry their own quantified facts.
HELPERS = """// ===================== Facts used by the unrolled proof =====================

/// Before round i, the 16-word buffer holds W t for the last 16 values of t, and the block words not yet reached.
pub open spec fn window(M: Seq<u32>, block: Seq<u32>, i: int) -> bool {
    &&& block.len() == 16
    &&& forall|t: int| i <= t < 16 ==> #[trigger] block[t] == M[t]
    &&& forall|t: int| 0 <= t < i && i <= t + 16 ==> #[trigger] W(M, t) == block[t % 16]
}

proof fn window_start(M: Seq<u32>)
    requires M.len() == 16,
    ensures window(M, M, 0),
{
}

proof fn window_word(M: Seq<u32>, block: Seq<u32>, i: int)
    requires window(M, block, i), 0 <= i < 16,
    ensures block[i] == W(M, i),
{
    schedule_start(M, i);
}

proof fn window_parts(M: Seq<u32>, block: Seq<u32>, i: int)
    requires window(M, block, i), 16 <= i < 64,
    ensures
        block[(i - 16) % 16] == W(M, i - 16), block[(i - 15) % 16] == W(M, i - 15),
        block[(i - 7) % 16] == W(M, i - 7), block[(i - 2) % 16] == W(M, i - 2),
{
}

proof fn window_keep(M: Seq<u32>, block: Seq<u32>, i: int)
    requires window(M, block, i), 0 <= i < 16,
    ensures window(M, block, i + 1),
{
    schedule_start(M, i);
    assert forall|t: int| 0 <= t < i + 1 && i + 1 <= t + 16 implies #[trigger] W(M, t) == block[t % 16] by {
        if t < i { assert(W(M, t) == block[t % 16]); }
    }
}

proof fn window_next(M: Seq<u32>, before: Seq<u32>, i: int)
    requires window(M, before, i), 16 <= i < 64,
    ensures window(M, before.update(i % 16, W(M, i)), i + 1),
{
    let after = before.update(i % 16, W(M, i));
    assert forall|t: int| 0 <= t < i + 1 && i + 1 <= t + 16 implies #[trigger] W(M, t) == after[t % 16] by {
        if t < i { assert(W(M, t) == before[t % 16]); }
    }
}

"""

PROOF = {
    'compress_block': [
        ('let mut block =', 'hide(std32::wrapping_add);\nhide(std32::rotate_right);\nhide(window);\nhide(K);\nhide(W);\nhide(round);\nhide(rounds);\nhide(hash_block);\nlet ghost H = state@;', 'before'),
        ('let [mut a,', """let ghost M = block@;
proof {
    rounds_none(start(H), M);
    window_start(M);
}""", 'after'),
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
        ('compress_block(', """proof {
    assert(words(blocks@.take(it.index@ + 1)).drop_last() =~= words(blocks@.take(it.index@ as int)));
}""", 'before'),
        (None, 'proof { assert(blocks@.take(blocks@.len() as int) =~= blocks@); }', 'end'),
    ],
}

SIGNATURES = {
    'rk': """/// unroll.rs: read round constant K i.
fn rk(i: usize) -> (k: u32)
    requires i < 64,
    ensures k == K(i as int),
""",
    'compress_block': """/// unroll.rs: one block through section 6.2.2, steps 1 to 4. The 64 unrolled rounds make one large proof
/// obligation: it needs about 1 to 2 times Verus's default resource limit, so it gets 3 times the default.
#[verifier::rlimit(30)]
fn compress_block(state: &mut [u32; 8], block: &[u8; 64])
    ensures final(state)@ == hash_block(old(state)@, parse(block@)),
""",
    'compress': """/// unroll.rs: the blocks through section 6.2.2 in order.
pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]])
    ensures final(state)@ == hash_blocks(old(state)@, words(blocks@)),
""",
}


def expand_repeat64(body, macro):
    """Expand `repeat64!(i, { ... });` as macro_rules does: `let i = N; { ... };` for N = 0 to 63."""
    lets = re.findall(r'let \$i = (\d+); \$b;', macro)
    assert lets == [str(n) for n in range(64)], lets
    at = body.index('repeat64!(i, ')
    block = build.block_at(body, at)
    end = body.index(block, at) + len(block)
    assert body[end:end + 2] == ');', body[end:end + 10]
    for before, hint, where in ROUND_HINTS:
        block = build.place(block, before, textwrap.dedent(hint), where)
    copies = ''.join(f'    let i = {n}; {block};\n' for n in range(64))
    return body[:at] + copies.lstrip() + body[end + 2:]


def pieces(source=None):
    source = source or UNROLL.read_text()
    macro = build.block_at(source, source.index('macro_rules! repeat64'))
    out = {}
    for name in SIGNATURES:
        body = build.block_at(source, source.index(f'fn {name}('))
        for a, b, _why in CHANGES.get(name, []):
            if a is None: body = b; continue
            assert body.count(a) == 1, (name, a)
            body = body.replace(a, b)
        if name == 'compress_block': body = expand_repeat64(body, macro)
        for before, hint, where in PROOF.get(name, []):
            body = build.place(body, before, hint, where)
        out[name] = SIGNATURES[name] + body
    return out


def make(source=None):
    build.WITH_ABC = False
    text = build.build()
    start = text.rindex('\n\n', 0, text.index('fn compress_u32(')) + 2
    end = text.index('// ===================== The finalizer')
    code = HELPERS + '\n\n'.join(pieces(source).values())
    text = text[:start] + code + '\n\n' + text[end:]
    text = text.replace("// RustCrypto's SHA-256 compression function, from sha2 0.11.0",
                        "// RustCrypto's default soft SHA-256 backend, unroll.rs from sha2 0.11.0", 1)
    text = text.replace("Every change to RustCrypto's code is listed in build.py and NOTES.md.",
                        "Every change to RustCrypto's code is listed in build.py, build_unroll.py and NOTES.md.\n"
                        "// The FIPS definitions and lemmas are the ones in compress.rs, character for character.", 1)
    return text


def main():
    text = make()
    (build.HERE / 'unroll.rs').write_text(text)
    print('wrote unroll.rs')
    if '--check' in sys.argv:
        ok, errors, out = build.verus(text, 'unroll.rs')
        print(out if errors != 0 else f'Verus: {ok} verified, {errors} errors')
        sys.exit(1 if errors != 0 else 0)


if __name__ == '__main__':
    main()
