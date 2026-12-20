// RustCrypto's default soft SHA-256 backend, unroll.rs from sha2 0.11.0 (MIT or Apache-2.0), checked against FIPS 180-4.
// build.py copies the function bodies and constants from the published crate and the FIPS constants from the
// text of the standard. Nobody retyped them. Every change to RustCrypto's code is listed in build.py, build_unroll.py and NOTES.md.
// The FIPS definitions and lemmas are the ones in compress.rs, character for character.
#![allow(non_snake_case, non_upper_case_globals, unused_mut, unused_variables, dead_code)]
use vstd::prelude::*;
use vstd::wrapping::u32_specs as std32;

verus! {

// ===================== FIPS 180-4, to read beside the standard =====================

/// Section 3.2, operation 2, with w = 32: addition modulo 2^32, `Z = (X + Y) mod 2^32`.
pub open spec fn add(x: u32, y: u32) -> u32 {
    ((x + y) % 0x1_0000_0000) as u32
}

/// Section 3.2, operation 4: the rotate right (circular right shift) operation `ROTR^n(x)`. Used here for 0 < n < 32.
pub open spec fn ROTR(n: u32, x: u32) -> u32 {
    (x >> n) | (x << (32 - n) as u32)
}

/// Section 3.2, operation 3: the right shift operation `SHR^n(x) = x >> n`.
pub open spec fn SHR(n: u32, x: u32) -> u32 {
    x >> n
}

/// Equation (4.2), `Ch`. Bitwise: the bit of y where x has 1, the bit of z where x has 0.
pub open spec fn Ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

/// Equation 4.3: the bitwise majority of x, y and z.
pub open spec fn Maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// Equation 4.4: Σ0{256}(x).
pub open spec fn Sigma0(x: u32) -> u32 {
    ROTR(2, x) ^ ROTR(13, x) ^ ROTR(22, x)
}

/// Equation 4.5: Σ1{256}(x).
pub open spec fn Sigma1(x: u32) -> u32 {
    ROTR(6, x) ^ ROTR(11, x) ^ ROTR(25, x)
}

/// Equation 4.6: σ0{256}(x).
pub open spec fn sigma0(x: u32) -> u32 {
    ROTR(7, x) ^ ROTR(18, x) ^ SHR(3, x)
}

/// Equation 4.7: σ1{256}(x).
pub open spec fn sigma1(x: u32) -> u32 {
    ROTR(17, x) ^ ROTR(19, x) ^ SHR(10, x)
}

/// Section 4.2.2: the constant 32-bit word `K_t`, 0 <= t <= 63. build.py extracts the sixty-four values from the text
/// of the standard. Outside 0..63 the value is unspecified.
pub open spec fn K(t: int) -> u32 {
    seq![
        0x428a2f98u32, 0x71374491u32, 0xb5c0fbcfu32, 0xe9b5dba5u32, 0x3956c25bu32, 0x59f111f1u32, 0x923f82a4u32, 0xab1c5ed5u32,
        0xd807aa98u32, 0x12835b01u32, 0x243185beu32, 0x550c7dc3u32, 0x72be5d74u32, 0x80deb1feu32, 0x9bdc06a7u32, 0xc19bf174u32,
        0xe49b69c1u32, 0xefbe4786u32, 0x0fc19dc6u32, 0x240ca1ccu32, 0x2de92c6fu32, 0x4a7484aau32, 0x5cb0a9dcu32, 0x76f988dau32,
        0x983e5152u32, 0xa831c66du32, 0xb00327c8u32, 0xbf597fc7u32, 0xc6e00bf3u32, 0xd5a79147u32, 0x06ca6351u32, 0x14292967u32,
        0x27b70a85u32, 0x2e1b2138u32, 0x4d2c6dfcu32, 0x53380d13u32, 0x650a7354u32, 0x766a0abbu32, 0x81c2c92eu32, 0x92722c85u32,
        0xa2bfe8a1u32, 0xa81a664bu32, 0xc24b8b70u32, 0xc76c51a3u32, 0xd192e819u32, 0xd6990624u32, 0xf40e3585u32, 0x106aa070u32,
        0x19a4c116u32, 0x1e376c08u32, 0x2748774cu32, 0x34b0bcb5u32, 0x391c0cb3u32, 0x4ed8aa4au32, 0x5b9cca4fu32, 0x682e6ff3u32,
        0x748f82eeu32, 0x78a5636fu32, 0x84c87814u32, 0x8cc70208u32, 0x90befffau32, 0xa4506cebu32, 0xbef9a3f7u32, 0xc67178f2u32,
    ][t]
}

/// Section 5.3.3: the initial hash value H(0). build.py extracts the values from the text of the standard.
pub open spec fn H0() -> Seq<u32> {
    seq![
        0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32, 0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32,
    ]
}

/// `spec fn` in the trusted closure of `u32::from_be_bytes`. Section 3.1. The 32-bit word whose big-endian encoding is
/// the given 4 bytes.
#[verus::trusted(spec)]
pub open spec fn word(bytes: Seq<u8>) -> u32 {
    (bytes[0] * 0x100_0000 + bytes[1] * 0x1_0000 + bytes[2] * 0x100 + bytes[3]) as u32
}

/// Section 5.2.1: one message block `M(i)`, 64 bytes, parsed into its sixteen 32-bit words `M_0(i)` to `M_15(i)`.
pub open spec fn parse(block: Seq<u8>) -> Seq<u32> {
    Seq::new(16, |t: int| word(block.subrange(4 * t, 4 * t + 4)))
}

/// Section 6.2.2, step 1: the word `W_t` of the message schedule of message block M, 0 <= t <= 63.
#[verifier::memoize]
pub open spec fn W(M: Seq<u32>, t: int) -> u32
    decreases t,
{
    if t < 16 {
        M[t]
    } else {
        add(add(add(sigma1(W(M, t - 2)), W(M, t - 7)), sigma0(W(M, t - 15))), W(M, t - 16))
    }
}

/// Section 6.2: the eight working variables a, b, c, d, e, f, g and h.
pub struct Vars {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    pub e: u32,
    pub f: u32,
    pub g: u32,
    pub h: u32,
}

/// Section 6.2.2, step 2: the working variables initialized with the hash value `H(i-1)`, here H.
pub open spec fn start(H: Seq<u32>) -> Vars {
    Vars { a: H[0], b: H[1], c: H[2], d: H[3], e: H[4], f: H[5], g: H[6], h: H[7] }
}

/// Section 6.2.2, step 3, for one t: the temporary words T1 and T2, then the new working variables. The literature
/// calls this round t.
pub open spec fn round(v: Vars, M: Seq<u32>, t: int) -> Vars {
    let T1 = add(add(add(add(v.h, Sigma1(v.e)), Ch(v.e, v.f, v.g)), K(t)), W(M, t));
    let T2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    Vars { h: v.g, g: v.f, f: v.e, e: add(v.d, T1), d: v.c, c: v.b, b: v.a, a: add(T1, T2) }
}

/// Section 6.2.2, step 3, for t = 0 to n - 1: the working variables after n rounds.
pub open spec fn rounds(v: Vars, M: Seq<u32>, n: int) -> Vars
    decreases n,
{
    if n <= 0 { v } else { round(rounds(v, M, n - 1), M, n - 1) }
}

/// Section 6.2.2, steps 1 to 4, for one message block: the hash value `H(i)` from `H(i-1)` = H and `M(i)` = M. The
/// literature calls this the SHA-256 compression function.
pub open spec fn hash_block(H: Seq<u32>, M: Seq<u32>) -> Seq<u32> {
    let v = rounds(start(H), M, 64);
    seq![add(v.a, H[0]), add(v.b, H[1]), add(v.c, H[2]), add(v.d, H[3]),
         add(v.e, H[4]), add(v.f, H[5]), add(v.g, H[6]), add(v.h, H[7])]
}

/// Section 6.2.2, "For i = 1 to N": the left fold of `hash_block` over `blocks` from the hash value H. Each message
/// block is processed in order.
pub open spec fn hash_blocks(H: Seq<u32>, blocks: Seq<Seq<u32>>) -> Seq<u32>
    decreases blocks.len(),
{
    if blocks.len() == 0 { H } else { hash_block(hash_blocks(H, blocks.drop_last()), blocks.last()) }
}

/// Section 5.2.1: the padded message parsed into N message blocks `M(1)` to `M(N)`, each as sixteen 32-bit words. N is
/// `padded.len() / 64`.
pub open spec fn blocks_of(padded: Seq<u8>) -> Seq<Seq<u32>> {
    Seq::new(padded.len() / 64, |i: int| parse(padded.subrange(64 * i, 64 * i + 64)))
}

/// Section 6.2: the final hash value `H(N)` of a message of whole bytes. The standard restricts SHA-256 to ℓ < 2^64;
/// this function is total, and beyond that bound the length block holds ℓ mod 2^64.
pub open spec fn sha256(message: Seq<u8>) -> Seq<u32> {
    hash_blocks(H0(), blocks_of(fips_padded(message, 8 * message.len() as int)))
}

// The padding definitions below are copied by build.py from ../../examples/rustcrypto/template.rs,
// so the padding proof there and this file state the same thing.

/// ℓ, the message length in bits (section 5.1.1): 512 for each message block already processed plus 8 for each
/// buffered byte.
pub open spec fn message_bits(earlier_blocks: int, tail_bytes: int) -> int {
    512 * earlier_blocks + 8 * tail_bytes
}

/// `spec fn` in the trusted closure of `u64::to_be_bytes`. Section 5.1.1: "the 64-bit block that is equal to the
/// number ℓ", as 8 bytes in the big-endian convention. n is reduced modulo 2^64.
#[verus::trusted(spec)]
pub open spec fn big_endian(n: int) -> Seq<u8> {
    seq![
        ((n / 0x0100_0000_0000_0000int) % 256) as u8,
        ((n / 0x0001_0000_0000_0000int) % 256) as u8,
        ((n / 0x0000_0100_0000_0000int) % 256) as u8,
        ((n / 0x0000_0001_0000_0000int) % 256) as u8,
        ((n / 0x0000_0000_0100_0000int) % 256) as u8,
        ((n / 0x0000_0000_0001_0000int) % 256) as u8,
        ((n / 0x0000_0000_0000_0100int) % 256) as u8,
        (n % 256) as u8,
    ]
}

/// Section 5.1.1 for a message of whole bytes: `tail`, the byte 0x80, `fewest_zeros` zero bytes, then `bits` as a
/// 64-bit block. `tail` is the message or its final incomplete block, and `bits` is ℓ.
pub open spec fn fips_padded(tail: Seq<u8>, bits: int) -> Seq<u8> {
    tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + big_endian(bits)
}

/// Section 5.1.1 in bytes: `(64 - (tail_bytes + 1 + 8) % 64) % 64`, the number z of zero bytes after 0x80. Lemma
/// `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`.
pub open spec fn fewest_zeros(tail_bytes: int) -> int {
    (64 - (tail_bytes + 1 + 8) % 64) % 64
}

/// For n >= 0, n bytes, each 0x00.
pub open spec fn zeros(n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| 0u8)
}

/// The concatenation of a sequence of byte sequences, in order.
pub open spec fn joined(blocks: Seq<Seq<u8>>) -> Seq<u8>
    decreases blocks.len(),
{
    if blocks.len() == 0 { Seq::empty() } else { joined(blocks.drop_last()) + blocks.last() }
}

// ===================== Facts used by the proofs =====================

/// `parse` applied to each 64-byte array: each message block as sixteen 32-bit words (section 5.2.1).
pub open spec fn words(blocks: Seq<[u8; 64]>) -> Seq<Seq<u32>> {
    blocks.map_values(|b: [u8; 64]| parse(b@))
}

/// Nested addition modulo 2^32 of four words equals their integer sum reduced modulo 2^32.
proof fn add4(p: u32, q: u32, r: u32, s: u32)
    ensures add(add(add(p, q), r), s) == (p + q + r + s) % 0x1_0000_0000,
{
}

/// Nested addition modulo 2^32 of five words equals their integer sum reduced modulo 2^32.
proof fn add5(p: u32, q: u32, r: u32, s: u32, u: u32)
    ensures add(add(add(add(p, q), r), s), u) == (p + q + r + s + u) % 0x1_0000_0000,
{
}

/// vstd's specification of u32::rotate_right, std32::rotate_right, equals ROTR for 0 < n < 32.
proof fn rotate_right_is_ROTR(x: u32, n: u32)
    requires 0 < n < 32,
    ensures std32::rotate_right(x, n) == ROTR(n, x),
{
}

/// vstd's specification of u32::wrapping_add, std32::wrapping_add, equals addition modulo 2^32.
proof fn wrapping_add_is_add(x: u32, y: u32)
    ensures std32::wrapping_add(x, y) == add(x, y),
{
}

/// For 0 <= t < 16, `W(M, t) == M[t]`.
proof fn schedule_start(M: Seq<u32>, t: int)
    requires t < 16,
    ensures W(M, t) == M[t],
{
}

/// RustCrypto's schedule expression for t >= 16 equals `W_t`, by associativity and commutativity of addition modulo
/// 2^32.
proof fn schedule_word(M: Seq<u32>, t: int, w16: u32, w15: u32, w7: u32, w2: u32)
    requires
        16 <= t,
        w16 == W(M, t - 16), w15 == W(M, t - 15), w7 == W(M, t - 7), w2 == W(M, t - 2),
    ensures
        std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(w16,
            std32::rotate_right(w15, 7) ^ std32::rotate_right(w15, 18) ^ (w15 >> 3)), w7),
            std32::rotate_right(w2, 17) ^ std32::rotate_right(w2, 19) ^ (w2 >> 10)) == W(M, t),
{
    rotate_right_is_ROTR(w15, 7);
    rotate_right_is_ROTR(w15, 18);
    rotate_right_is_ROTR(w2, 17);
    rotate_right_is_ROTR(w2, 19);
    let s0 = sigma0(w15);
    let s1 = sigma1(w2);
    wrapping_add_is_add(w16, s0);
    wrapping_add_is_add(add(w16, s0), w7);
    wrapping_add_is_add(add(add(w16, s0), w7), s1);
    add4(w16, s0, w7, s1);
    add4(s1, w7, s0, w16);
}

/// RustCrypto's round expression equals round t (section 6.2.2, step 3, for one t), by associativity and commutativity
/// of addition modulo 2^32.
proof fn code_round(v: Vars, M: Seq<u32>, t: int, w: u32)
    requires w == W(M, t),
    ensures ({
        let s1 = std32::rotate_right(v.e, 6) ^ std32::rotate_right(v.e, 11) ^ std32::rotate_right(v.e, 25);
        let ch = (v.e & v.f) ^ ((!v.e) & v.g);
        let t1 = std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(s1, ch), K(t)), w), v.h);
        let s0 = std32::rotate_right(v.a, 2) ^ std32::rotate_right(v.a, 13) ^ std32::rotate_right(v.a, 22);
        let maj = (v.a & v.b) ^ (v.a & v.c) ^ (v.b & v.c);
        let t2 = std32::wrapping_add(s0, maj);
        round(v, M, t) == Vars { h: v.g, g: v.f, f: v.e, e: std32::wrapping_add(v.d, t1), d: v.c, c: v.b, b: v.a,
                                 a: std32::wrapping_add(t1, t2) }
    }),
{
    hide(K);
    hide(W);
    rotate_right_is_ROTR(v.e, 6);
    rotate_right_is_ROTR(v.e, 11);
    rotate_right_is_ROTR(v.e, 25);
    rotate_right_is_ROTR(v.a, 2);
    rotate_right_is_ROTR(v.a, 13);
    rotate_right_is_ROTR(v.a, 22);
    let s1 = Sigma1(v.e);
    let ch = Ch(v.e, v.f, v.g);
    let k = K(t);
    wrapping_add_is_add(s1, ch);
    wrapping_add_is_add(add(s1, ch), k);
    wrapping_add_is_add(add(add(s1, ch), k), w);
    wrapping_add_is_add(add(add(add(s1, ch), k), w), v.h);
    add5(s1, ch, k, w, v.h);
    add5(v.h, s1, ch, k, w);
    let t1 = add(add(add(add(v.h, s1), ch), k), w);
    let t2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    wrapping_add_is_add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    wrapping_add_is_add(v.d, t1);
    wrapping_add_is_add(t1, t2);
}

/// Base case of `rounds`: `rounds(v, M, 0) == v`.
proof fn rounds_none(v: Vars, M: Seq<u32>)
    ensures rounds(v, M, 0) == v,
{
}

/// Step case of `rounds`: `rounds(v, M, n + 1) == round(rounds(v, M, n), M, n)` for n >= 0.
proof fn rounds_step(v: Vars, M: Seq<u32>, n: int)
    requires 0 <= n,
    ensures rounds(v, M, n + 1) == round(rounds(v, M, n), M, n),
{
}

/// Section 6.2.2, step 4, with the operands of each addition in RustCrypto's order, by commutativity of addition
/// modulo 2^32.
proof fn last_step(H: Seq<u32>, M: Seq<u32>, v: Vars)
    requires v == rounds(start(H), M, 64),
    ensures hash_block(H, M) == seq![
        std32::wrapping_add(H[0], v.a), std32::wrapping_add(H[1], v.b), std32::wrapping_add(H[2], v.c),
        std32::wrapping_add(H[3], v.d), std32::wrapping_add(H[4], v.e), std32::wrapping_add(H[5], v.f),
        std32::wrapping_add(H[6], v.g), std32::wrapping_add(H[7], v.h)],
{
    hide(rounds);
    assert(hash_block(H, M) =~= seq![
        std32::wrapping_add(H[0], v.a), std32::wrapping_add(H[1], v.b), std32::wrapping_add(H[2], v.c),
        std32::wrapping_add(H[3], v.d), std32::wrapping_add(H[4], v.e), std32::wrapping_add(H[5], v.f),
        std32::wrapping_add(H[6], v.g), std32::wrapping_add(H[7], v.h)]);
}

/// Parsing after concatenation: for 64-byte blocks, `joined` has 64 bytes per block and `blocks_of(joined(..))` is
/// `parse` applied to each block.
proof fn blocks_of_joined(blocks: Seq<[u8; 64]>)
    ensures
        joined(blocks.map_values(|b: [u8; 64]| b@)).len() == 64 * blocks.len(),
        blocks_of(joined(blocks.map_values(|b: [u8; 64]| b@))) == words(blocks),
    decreases blocks.len(),
{
    hide(parse);
    let bytes = blocks.map_values(|b: [u8; 64]| b@);
    if blocks.len() == 0 {
        assert(blocks_of(joined(bytes)) =~= words(blocks));
    } else {
        let rest = blocks.drop_last();
        blocks_of_joined(rest);
        assert(bytes.drop_last() =~= rest.map_values(|b: [u8; 64]| b@));
        let x = joined(bytes.drop_last());
        let y = bytes.last();
        assert(joined(bytes) == x + y);
        assert forall|i: int| 0 <= i < blocks.len() implies
            #[trigger] blocks_of(x + y)[i] == words(blocks)[i] by {
            if i < blocks.len() - 1 {
                assert((x + y).subrange(64 * i, 64 * i + 64) =~= x.subrange(64 * i, 64 * i + 64));
                assert(blocks_of(x)[i] == words(rest)[i]);
            } else {
                assert((x + y).subrange(64 * i, 64 * i + 64) =~= y);
            }
        }
        assert(blocks_of(joined(bytes)) =~= words(blocks));
    }
}

// ===================== RustCrypto's code, with contracts =====================

/// sha2 consts.rs, `K32`: the sixty-four constant words. `K32[t] == K(t)` for 0 <= t < 64, proved by computation.
pub(crate) exec static K32: [u32; 64]
    ensures forall|t: int| #![trigger K32[t]] #![trigger K(t)] 0 <= t < 64 ==> K32[t] == K(t),
{
    let k = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
    proof { assert forall|t: int| 0 <= t < 64 implies #[trigger] k[t] == K(t) by { assert(k@ =~= Seq::new(64, |t: int| K(t))) by (compute); } }
    k
}

/// Section 6.2. A SHA-256 hash value consists of eight 32-bit words.
pub(crate) type State256 = [u32; 8];

/// consts.rs: the initial hash value. It equals H(0) of section 5.3.3.
pub(crate) exec const H256_256: State256
    ensures H256_256@ == H0(),
{
    let h = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
    proof { assert(h@ =~= H0()); }
    h
}

/// `assume_specification` for `u32::from_be_bytes`: the result is the 32-bit word whose big-endian encoding is the 4
/// bytes.
#[verus::trusted]
pub assume_specification[ u32::from_be_bytes ](bytes: [u8; 4]) -> (r: u32)
    ensures r == word(bytes@);

/// `external_type_specification` for `core::array::TryFromSliceError`, with `external_body`: Verus knows the type and
/// none of its fields.
#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTryFromSliceError(core::array::TryFromSliceError);

/// `assume_specification` for `<[T; N]>::try_from(&[T])`: the result is `Ok` if and only if the slice has length N,
/// and then the array has the elements of the slice.
#[verus::trusted]
pub assume_specification<'a, T: Copy, const N: usize>[ <[T; N] as core::convert::TryFrom<&'a [T]>>::try_from ](slice: &[T]) -> (r: Result<[T; N], core::array::TryFromSliceError>)
    ensures
        r is Ok <==> slice@.len() == N,
        r is Ok ==> r->Ok_0@ == slice@;

/// `assume_specification` for `core::array::from_fn`: requires the precondition of f at every i < N (`call_requires`);
/// ensures element i of the result satisfies the postcondition of f at i (`call_ensures`). It does not state the order
/// of the calls.
#[verus::trusted]
pub assume_specification<T, const N: usize, F: FnMut(usize) -> T>[ core::array::from_fn ](f: F) -> (r: [T; N])
    requires forall|i: usize| i < N ==> call_requires(f, (i,)),
    ensures forall|i: usize| i < N ==> call_ensures(f, (i,), #[trigger] r[i as int]);

/// sha2 soft.rs. Parses a 64-byte message block into the sixteen words of section 5.2.1.
fn to_u32s(block: &[u8; 64]) -> (words: [u32; 16])
    ensures words@ == parse(block@),
{
    core::array::from_fn(|i: usize| -> (w: u32)
        requires i < 16,
        ensures w == word(block@.subrange(4 * i as int, 4 * i + 4)),
    {
        let chunk = <[u8; 4]>::try_from(&block[4 * i..][..4]).unwrap();
        proof { assert(chunk@ =~= block@.subrange(4 * i as int, 4 * i + 4)); }
        u32::from_be_bytes(chunk)
    })
}

// ===================== Facts used by the unrolled proof =====================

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

/// unroll.rs: read round constant K i.
fn rk(i: usize) -> (k: u32)
    requires i < 64,
    ensures k == K(i as int),
{
    K32[i]
}

/// unroll.rs: one block through section 6.2.2, steps 1 to 4. The 64 unrolled rounds make one large proof
/// obligation: it needs about 1 to 2 times Verus's default resource limit, so it gets 3 times the default.
#[verifier::rlimit(30)]
fn compress_block(state: &mut [u32; 8], block: &[u8; 64])
    ensures final(state)@ == hash_block(old(state)@, parse(block@)),
{
    hide(std32::wrapping_add);
    hide(std32::rotate_right);
    hide(window);
    hide(K);
    hide(W);
    hide(round);
    hide(rounds);
    hide(hash_block);
    let ghost H = state@;
    let mut block = to_u32s(block);
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    let ghost M = block@;
    proof {
        rounds_none(start(H), M);
        window_start(M);
    }

    let i = 0; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 1; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 2; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 3; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 4; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 5; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 6; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 7; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 8; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 9; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 10; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 11; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 12; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 13; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 14; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 15; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 16; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 17; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 18; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 19; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 20; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 21; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 22; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 23; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 24; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 25; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 26; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 27; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 28; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 29; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 30; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 31; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 32; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 33; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 34; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 35; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 36; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 37; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 38; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 39; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 40; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 41; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 42; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 43; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 44; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 45; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 46; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 47; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 48; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 49; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 50; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 51; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 52; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 53; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 54; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 55; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 56; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 57; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 58; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 59; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 60; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 61; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 62; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };
    let i = 63; {
        let w = if i < 16 {
            proof { window_word(M, block@, i as int); window_keep(M, block@, i as int); }
            block[i]
        } else {
            proof { window_parts(M, block@, i as int); }
            let w15 = block[(i - 15) % 16];
            let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
            let w2 = block[(i - 2) % 16];
            let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
            proof {
                schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2);
                window_next(M, block@, i as int);
            }
            block[i % 16] = block[i % 16]
                .wrapping_add(s0)
                .wrapping_add(block[(i - 7) % 16])
                .wrapping_add(s1);
            block[i % 16]
        };

        proof {
            assert(w == W(M, i as int));
            code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
            rounds_step(start(H), M, i as int);
        }
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = s1
            .wrapping_add(ch)
            .wrapping_add(rk(i))
            .wrapping_add(w)
            .wrapping_add(h);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    };


    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
    proof {
        last_step(H, M, Vars { a, b, c, d, e, f, g, h });
        assert(state@ =~= hash_block(H, M));
    }
}

/// unroll.rs: the blocks through section 6.2.2 in order.
pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]])
    ensures final(state)@ == hash_blocks(old(state)@, words(blocks@)),
{
    let ghost H = state@;
    for block in it: blocks.iter()
        invariant state@ == hash_blocks(H, words(blocks@.take(it.index@ as int))),
    {
        proof {
            assert(words(blocks@.take(it.index@ + 1)).drop_last() =~= words(blocks@.take(it.index@ as int)));
        }
        compress_block(state, block);
    }
    proof { assert(blocks@.take(blocks@.len() as int) =~= blocks@); }
}

// ===================== The finalizer and the whole hash =====================

/// The typenum constant RustCrypto reads as `Self::BlockSize::U64`: 64 bytes in a block.
pub struct BS;
impl BS {
    /// Section 5.2.1. A 512-bit message block occupies 64 bytes, as a `u64`.
    pub const U64: u64 = 64;
}

/// `external_body` type. This model retains only the buffer contents and their length.
#[verifier::external_body]
pub struct Buffer { bytes: [u8; 64], position: usize }

impl Buffer {
    /// `uninterp spec fn`. The bytes received since the last complete message block.
    #[verus::trusted]
    pub uninterp spec fn data(&self) -> Seq<u8>;

    /// `external_body`: block-buffer's `get_pos` returns the number of buffered bytes, which is less than 64. The body is
    /// not verified.
    #[verus::trusted]
    #[verifier::external_body]
    fn get_pos(&self) -> (position: usize)
        ensures position == self.data().len(), position < 64,
    { self.position }
}

/// The hash value after processing `block_len` complete message blocks, and the count of those blocks.
pub struct Sha256VarCore {
    state: State256,
    block_len: u64,
}

impl Sha256VarCore {
    /// block_api.rs, the first two statements of finalize_variable_core: the message length in bits.
    /// It is right for every message shorter than 2^64 bits, which is every message FIPS 180-4 allows.
    fn message_length_in_bits(&mut self, buffer: &mut Buffer) -> (bit_len: u64)
        requires message_bits(old(self).block_len as int, buffer.data().len() as int) < 0x1_0000_0000_0000_0000,
        ensures bit_len == message_bits(old(self).block_len as int, old(buffer).data().len() as int),
    {
        let bs = BS::U64;
        let bit_len = 8 * (buffer.get_pos() as u64 + bs * self.block_len);
        bit_len
    }
}

/// If the concatenation of `blocks` is `message` padded as section 5.1.1 specifies, then processing `blocks` in order
/// from the initial hash value `H(0)` gives the final hash value `H(N)` of `message`.
pub proof fn hash_of_padded_blocks_is_sha256(message: Seq<u8>, blocks: Seq<[u8; 64]>)
    requires joined(blocks.map_values(|b: [u8; 64]| b@)) == fips_padded(message, 8 * message.len() as int),
    ensures hash_blocks(H0(), words(blocks)) == sha256(message),
{
    hide(hash_block);
    hide(parse);
    blocks_of_joined(blocks);
}

/// `hash_blocks` over `A + B` equals `hash_blocks` over B from the hash value of A.
proof fn hash_blocks_append(H: Seq<u32>, A: Seq<Seq<u32>>, B: Seq<Seq<u32>>)
    ensures hash_blocks(hash_blocks(H, A), B) == hash_blocks(H, A + B),
    decreases B.len(),
{
    hide(hash_block);
    if B.len() == 0 {
        assert(A + B =~= A);
    } else {
        hash_blocks_append(H, A, B.drop_last());
        assert((A + B).drop_last() =~= A + B.drop_last());
        assert((A + B).last() == B.last());
    }
}

/// `joined` distributes over concatenation: `joined(A + B) == joined(A) + joined(B)`.
proof fn joined_append(A: Seq<Seq<u8>>, B: Seq<Seq<u8>>)
    ensures joined(A + B) == joined(A) + joined(B),
    decreases B.len(),
{
    if B.len() == 0 {
        assert(A + B =~= A);
        assert(joined(A) + joined(B) =~= joined(A));
    } else {
        joined_append(A, B.drop_last());
        assert((A + B).drop_last() =~= A + B.drop_last());
        assert((A + B).last() == B.last());
        assert(joined(A) + joined(B.drop_last()) + B.last() =~= joined(A) + (joined(B.drop_last()) + B.last()));
    }
}

/// Prepending whole 64-byte blocks does not change the padding bytes, for a fixed bit length.
proof fn padding_after_whole_blocks(earlier: Seq<u8>, tail: Seq<u8>, bits: int)
    requires earlier.len() % 64 == 0,
    ensures earlier + fips_padded(tail, bits) == fips_padded(earlier + tail, bits),
{
    assert(fewest_zeros(tail.len() as int) == fewest_zeros((earlier + tail).len() as int));
    assert(earlier + fips_padded(tail, bits) =~= fips_padded(earlier + tail, bits));
}

/// `earlier` is the message blocks processed before finalization, and `last` the blocks `len64_padding_be` passes to
/// `compress`. If the concatenation of `last` is `tail` padded as section 5.1.1 specifies with ℓ the length of the
/// whole message, then processing `earlier` and then `last` from `H(0)` gives the final hash value `H(N)` of the
/// message `earlier` followed by `tail`.
pub proof fn hash_of_earlier_and_last_is_sha256(earlier: Seq<[u8; 64]>, tail: Seq<u8>, last: Seq<[u8; 64]>)
    requires
        joined(last.map_values(|b: [u8; 64]| b@)) == fips_padded(tail, message_bits(earlier.len() as int, tail.len() as int)),
    ensures
        hash_blocks(hash_blocks(H0(), words(earlier)), words(last))
            == sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail),
{
    hide(hash_block);
    hide(parse);
    let E = earlier.map_values(|b: [u8; 64]| b@);
    let L = last.map_values(|b: [u8; 64]| b@);
    let message = joined(E) + tail;
    blocks_of_joined(earlier);
    let bits = message_bits(earlier.len() as int, tail.len() as int);
    assert(bits == 8 * message.len() as int);
    padding_after_whole_blocks(joined(E), tail, bits);
    joined_append(E, L);
    assert((earlier + last).map_values(|b: [u8; 64]| b@) =~= E + L);
    hash_of_padded_blocks_is_sha256(message, earlier + last);
    assert(words(earlier + last) =~= words(earlier) + words(last));
    hash_blocks_append(H0(), words(earlier), words(last));
}


} // verus!
