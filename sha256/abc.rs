// NIST's worked example for the message "abc", checked against the definitions of FIPS 180-4 in sha256.rs.
// Written by build.py. The definitions below are the same text as the first part of sha256.rs, written by the same
// script from the same items, and build.py checks that they are identical. RustCrypto's code is not used here.
#![allow(non_snake_case, non_upper_case_globals, unused_variables, dead_code)]
use vstd::prelude::*;

verus! {

// ===================== Section 3.1: bit strings and integers =====================

/// `spec fn` in the trusted closure of `u32::from_be_bytes`. Section 3.1. The 32-bit word whose big-endian encoding is
/// the given 4 bytes.
#[verus::trusted(spec)]
pub open spec fn word(bytes: Seq<u8>) -> u32 {
    (bytes[0] * 0x100_0000 + bytes[1] * 0x1_0000 + bytes[2] * 0x100 + bytes[3]) as u32
}

/// `spec fn` in the trusted closure of `u32::to_be_bytes`. Section 3.1. The 4-byte big-endian encoding of a 32-bit
/// word.
#[verus::trusted(spec)]
pub open spec fn bytes_of(x: u32) -> Seq<u8> {
    seq![(x / 0x100_0000) as u8, ((x / 0x1_0000) % 256) as u8, ((x / 0x100) % 256) as u8, (x % 256) as u8]
}

// ===================== Section 3.2: operations on words =====================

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

// ===================== Section 4.1.2: the SHA-256 functions =====================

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

// ===================== Section 4.2.2: the SHA-256 constants =====================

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

// ===================== Section 5.1.1: padding the message =====================

/// For n >= 0, n bytes, each 0x00.
pub open spec fn zeros(n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| 0u8)
}

/// Section 5.1.1 in bytes: `(64 - (tail_bytes + 1 + 8) % 64) % 64`, the number z of zero bytes after 0x80. Lemma
/// `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`.
pub open spec fn fewest_zeros(tail_bytes: int) -> int {
    (64 - (tail_bytes + 1 + 8) % 64) % 64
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

/// Section 5.1.1 for whole bytes. The value z of `fewest_zeros(n)` is the least non-negative
/// number of zero bytes for which n + 1 + z + 8 is a multiple of 64.
pub proof fn fewest_zeros_is_least(n: int)
    ensures
        0 <= fewest_zeros(n) < 64,
        (n + 1 + fewest_zeros(n) + 8) % 64 == 0,
        forall|j: int| 0 <= j < fewest_zeros(n) ==> #[trigger] ((n + 1 + j + 8) % 64) != 0,
{
}

/// Section 5.1.1. The residue of 448 − (ℓ + 1) modulo 512 is the number k of zero bits.
/// Lemma `fewest_zero_bits_is_least` proves minimality.
pub open spec fn fewest_zero_bits(ell: int) -> int {
    (448 - (ell + 1)) % 512
}

/// Section 5.1.1. The value k of `fewest_zero_bits(ell)` is the least non-negative solution
/// of ℓ + 1 + k ≡ 448 (mod 512).
pub proof fn fewest_zero_bits_is_least(ell: int)
    ensures
        0 <= fewest_zero_bits(ell) < 512,
        (ell + 1 + fewest_zero_bits(ell)) % 512 == 448,
        forall|j: int| 0 <= j < fewest_zero_bits(ell) ==> #[trigger] ((ell + 1 + j) % 512) != 448,
{
}

/// Section 3.1. The bits of a byte sequence in order, most significant bit first in each byte.
pub open spec fn bits(t: Seq<u8>) -> Seq<bool> {
    Seq::new(8 * t.len(), |i: int| ((t[i / 8] >> ((7 - i % 8) as u8)) & 1u8) == 1u8)
}

/// Section 5.1.1. Append one bit set to 1, k zero bits and the 64-bit big-endian
/// representation of the message length ℓ modulo 2^64. Section 6.2 requires ℓ < 2^64.
pub open spec fn fips_padded_bits(m: Seq<bool>) -> Seq<bool> {
    let ell = m.len() as int;
    let k = fewest_zero_bits(ell);
    m + seq![true] + Seq::new(k as nat, |i: int| false) + bits(big_endian(ell))
}

/// Section 5.1.1. The length of the padded message in bits is a multiple of 512.
pub proof fn fips_padded_bits_length(m: Seq<bool>)
    ensures
        fips_padded_bits(m).len() == m.len() + 1 + fewest_zero_bits(m.len() as int) + 64,
        fips_padded_bits(m).len() % 512 == 0,
{
    fewest_zero_bits_is_least(m.len() as int);
}

/// Concatenating two byte sequences concatenates their bits in the order of section 3.1.
proof fn bits_append(a: Seq<u8>, b: Seq<u8>)
    ensures bits(a + b) == bits(a) + bits(b),
{
    assert forall|i: int| 0 <= i < 8 * (a.len() + b.len())
        implies #[trigger] bits(a + b)[i] == (bits(a) + bits(b))[i] by {
        if i >= 8 * a.len() {
            let j = i - 8 * a.len();
            assert(j / 8 == i / 8 - a.len());
            assert(j % 8 == i % 8);
        }
    }
    assert(bits(a + b) =~= bits(a) + bits(b));
}

/// Section 5.1.1 for a message t of whole bytes. The bits of the padded byte sequence
/// equal the padded bit sequence. There are seven zero bits in 0x80 and eight per zero byte.
pub proof fn fips_padded_is_fips_padded_bits(t: Seq<u8>)
    ensures
        fewest_zero_bits(8 * t.len() as int) == 7 + 8 * fewest_zeros(t.len() as int),
        bits(fips_padded(t, 8 * t.len() as int)) == fips_padded_bits(bits(t)),
{
    hide(big_endian);
    let n = t.len() as int;
    let z = fewest_zeros(n);
    let k = fewest_zero_bits(8 * n);
    let marker = seq![0x80u8];
    let pad = marker + zeros(z);
    let length = big_endian(8 * n);
    fewest_zeros_is_least(n);
    fewest_zero_bits_is_least(8 * n);
    assert(k == 7 + 8 * z);
    let target = seq![true] + Seq::new(k as nat, |i: int| false);
    assert forall|i: int| 0 <= i < 1 + k implies #[trigger] bits(pad)[i] == target[i] by {
        let shift = (7 - i % 8) as u8;
        if i == 0 {
            assert(shift == 7);
            assert((0x80u8 >> 7u8) & 1u8 == 1u8) by (bit_vector);
        } else if i < 8 {
            assert(shift < 7);
            assert((0x80u8 >> shift) & 1u8 == 0u8) by (bit_vector)
                requires shift < 7;
        } else {
            assert(pad[i / 8] == 0u8);
            assert((0u8 >> shift) & 1u8 == 0u8) by (bit_vector);
        }
    }
    assert(bits(pad) =~= target);
    assert(fips_padded(t, 8 * n) =~= (t + pad) + length);
    bits_append(t, pad);
    bits_append(t + pad, length);
    assert(bits(fips_padded(t, 8 * n)) =~= fips_padded_bits(bits(t)));
}

// ===================== Section 5.2.1: parsing the message =====================

/// Section 5.2.1: one message block `M(i)`, 64 bytes, parsed into its sixteen 32-bit words `M_0(i)` to `M_15(i)`.
pub open spec fn parse(block: Seq<u8>) -> Seq<u32> {
    Seq::new(16, |t: int| word(block.subrange(4 * t, 4 * t + 4)))
}

/// Section 5.2.1: the padded message parsed into N message blocks `M(1)` to `M(N)`, each as sixteen 32-bit words. N is
/// `padded.len() / 64`.
pub open spec fn blocks_of(padded: Seq<u8>) -> Seq<Seq<u32>> {
    Seq::new(padded.len() / 64, |i: int| parse(padded.subrange(64 * i, 64 * i + 64)))
}

// ===================== Section 5.3.3: the initial hash value =====================

/// Section 5.3.3: the initial hash value H(0). build.py extracts the values from the text of the standard.
pub open spec fn H0() -> Seq<u32> {
    seq![
        0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32, 0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32,
    ]
}

// ===================== Section 6.2: the SHA-256 hash computation =====================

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

/// Section 6.2: the final hash value `H(N)` of a message of whole bytes. The standard restricts SHA-256 to ℓ < 2^64;
/// this function is total, and beyond that bound the length block holds ℓ mod 2^64.
pub open spec fn sha256(message: Seq<u8>) -> Seq<u32> {
    hash_blocks(H0(), blocks_of(fips_padded(message, 8 * message.len() as int)))
}

/// Section 6.2.2, after the last block: the 256-bit message digest `H_0(N) || H_1(N) || … || H_7(N)`, each word as 4
/// bytes in the big-endian convention of section 3.1.
pub open spec fn digest(message: Seq<u8>) -> Seq<u8> {
    let H = sha256(message);
    bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
        + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7])
}

} // verus!

verus! {

/// For 0 <= t < 16, `W(M, t) == M[t]`.
proof fn schedule_start(M: Seq<u32>, t: int)
    requires t < 16,
    ensures W(M, t) == M[t],
{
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

// ===================== NIST's "abc" example, checked against the definitions alone =====================

/// Round t of section 6.2.2, with K t and W t given as k and w.
pub open spec fn step(v: Vars, k: u32, w: u32) -> Vars {
    let T1 = add(add(add(add(v.h, Sigma1(v.e)), Ch(v.e, v.f, v.g)), k), w);
    let T2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    Vars { h: v.g, g: v.f, f: v.e, e: add(v.d, T1), d: v.c, c: v.b, b: v.a, a: add(T1, T2) }
}

proof fn abc_schedule_0(M: Seq<u32>)
    requires
        W(M, 0) == 0x61626380,
        W(M, 1) == 0x00000000,
        W(M, 2) == 0x00000000,
        W(M, 3) == 0x00000000,
        W(M, 4) == 0x00000000,
        W(M, 5) == 0x00000000,
        W(M, 6) == 0x00000000,
        W(M, 7) == 0x00000000,
        W(M, 8) == 0x00000000,
        W(M, 9) == 0x00000000,
        W(M, 10) == 0x00000000,
        W(M, 11) == 0x00000000,
        W(M, 12) == 0x00000000,
        W(M, 13) == 0x00000000,
        W(M, 14) == 0x00000000,
        W(M, 15) == 0x00000018,
    ensures
        W(M, 16) == 0x61626380,
        W(M, 17) == 0x000f0000,
        W(M, 18) == 0x7da86405,
        W(M, 19) == 0x600003c6,
        W(M, 20) == 0x3e9d7b78,
        W(M, 21) == 0x0183fc00,
        W(M, 22) == 0x12dcbfdb,
        W(M, 23) == 0xe2e2c38e,
        W(M, 24) == 0xc8215c1a,
        W(M, 25) == 0xb73679a2,
        W(M, 26) == 0xe5bc3909,
        W(M, 27) == 0x32663c5b,
{
    assert(W(M, 16) == 0x61626380) by { assert(add(add(add(sigma1(0x00000000), 0x00000000), sigma0(0x00000000)), 0x61626380) == 0x61626380) by (compute); }
    assert(W(M, 17) == 0x000f0000) by { assert(add(add(add(sigma1(0x00000018), 0x00000000), sigma0(0x00000000)), 0x00000000) == 0x000f0000) by (compute); }
    assert(W(M, 18) == 0x7da86405) by { assert(add(add(add(sigma1(0x61626380), 0x00000000), sigma0(0x00000000)), 0x00000000) == 0x7da86405) by (compute); }
    assert(W(M, 19) == 0x600003c6) by { assert(add(add(add(sigma1(0x000f0000), 0x00000000), sigma0(0x00000000)), 0x00000000) == 0x600003c6) by (compute); }
    assert(W(M, 20) == 0x3e9d7b78) by { assert(add(add(add(sigma1(0x7da86405), 0x00000000), sigma0(0x00000000)), 0x00000000) == 0x3e9d7b78) by (compute); }
    assert(W(M, 21) == 0x0183fc00) by { assert(add(add(add(sigma1(0x600003c6), 0x00000000), sigma0(0x00000000)), 0x00000000) == 0x0183fc00) by (compute); }
    assert(W(M, 22) == 0x12dcbfdb) by { assert(add(add(add(sigma1(0x3e9d7b78), 0x00000018), sigma0(0x00000000)), 0x00000000) == 0x12dcbfdb) by (compute); }
    assert(W(M, 23) == 0xe2e2c38e) by { assert(add(add(add(sigma1(0x0183fc00), 0x61626380), sigma0(0x00000000)), 0x00000000) == 0xe2e2c38e) by (compute); }
    assert(W(M, 24) == 0xc8215c1a) by { assert(add(add(add(sigma1(0x12dcbfdb), 0x000f0000), sigma0(0x00000000)), 0x00000000) == 0xc8215c1a) by (compute); }
    assert(W(M, 25) == 0xb73679a2) by { assert(add(add(add(sigma1(0xe2e2c38e), 0x7da86405), sigma0(0x00000000)), 0x00000000) == 0xb73679a2) by (compute); }
    assert(W(M, 26) == 0xe5bc3909) by { assert(add(add(add(sigma1(0xc8215c1a), 0x600003c6), sigma0(0x00000000)), 0x00000000) == 0xe5bc3909) by (compute); }
    assert(W(M, 27) == 0x32663c5b) by { assert(add(add(add(sigma1(0xb73679a2), 0x3e9d7b78), sigma0(0x00000000)), 0x00000000) == 0x32663c5b) by (compute); }
}

proof fn abc_schedule_1(M: Seq<u32>)
    requires
        W(M, 0) == 0x61626380,
        W(M, 1) == 0x00000000,
        W(M, 2) == 0x00000000,
        W(M, 3) == 0x00000000,
        W(M, 4) == 0x00000000,
        W(M, 5) == 0x00000000,
        W(M, 6) == 0x00000000,
        W(M, 7) == 0x00000000,
        W(M, 8) == 0x00000000,
        W(M, 9) == 0x00000000,
        W(M, 10) == 0x00000000,
        W(M, 11) == 0x00000000,
        W(M, 12) == 0x00000000,
        W(M, 13) == 0x00000000,
        W(M, 14) == 0x00000000,
        W(M, 15) == 0x00000018,
        W(M, 16) == 0x61626380,
        W(M, 17) == 0x000f0000,
        W(M, 18) == 0x7da86405,
        W(M, 19) == 0x600003c6,
        W(M, 20) == 0x3e9d7b78,
        W(M, 21) == 0x0183fc00,
        W(M, 22) == 0x12dcbfdb,
        W(M, 23) == 0xe2e2c38e,
        W(M, 24) == 0xc8215c1a,
        W(M, 25) == 0xb73679a2,
        W(M, 26) == 0xe5bc3909,
        W(M, 27) == 0x32663c5b,
    ensures
        W(M, 28) == 0x9d209d67,
        W(M, 29) == 0xec8726cb,
        W(M, 30) == 0x702138a4,
        W(M, 31) == 0xd3b7973b,
        W(M, 32) == 0x93f5997f,
        W(M, 33) == 0x3b68ba73,
        W(M, 34) == 0xaff4ffc1,
        W(M, 35) == 0xf10a5c62,
        W(M, 36) == 0x0a8b3996,
        W(M, 37) == 0x72af830a,
        W(M, 38) == 0x9409e33e,
        W(M, 39) == 0x24641522,
{
    assert(W(M, 28) == 0x9d209d67) by { assert(add(add(add(sigma1(0xe5bc3909), 0x0183fc00), sigma0(0x00000000)), 0x00000000) == 0x9d209d67) by (compute); }
    assert(W(M, 29) == 0xec8726cb) by { assert(add(add(add(sigma1(0x32663c5b), 0x12dcbfdb), sigma0(0x00000000)), 0x00000000) == 0xec8726cb) by (compute); }
    assert(W(M, 30) == 0x702138a4) by { assert(add(add(add(sigma1(0x9d209d67), 0xe2e2c38e), sigma0(0x00000018)), 0x00000000) == 0x702138a4) by (compute); }
    assert(W(M, 31) == 0xd3b7973b) by { assert(add(add(add(sigma1(0xec8726cb), 0xc8215c1a), sigma0(0x61626380)), 0x00000018) == 0xd3b7973b) by (compute); }
    assert(W(M, 32) == 0x93f5997f) by { assert(add(add(add(sigma1(0x702138a4), 0xb73679a2), sigma0(0x000f0000)), 0x61626380) == 0x93f5997f) by (compute); }
    assert(W(M, 33) == 0x3b68ba73) by { assert(add(add(add(sigma1(0xd3b7973b), 0xe5bc3909), sigma0(0x7da86405)), 0x000f0000) == 0x3b68ba73) by (compute); }
    assert(W(M, 34) == 0xaff4ffc1) by { assert(add(add(add(sigma1(0x93f5997f), 0x32663c5b), sigma0(0x600003c6)), 0x7da86405) == 0xaff4ffc1) by (compute); }
    assert(W(M, 35) == 0xf10a5c62) by { assert(add(add(add(sigma1(0x3b68ba73), 0x9d209d67), sigma0(0x3e9d7b78)), 0x600003c6) == 0xf10a5c62) by (compute); }
    assert(W(M, 36) == 0x0a8b3996) by { assert(add(add(add(sigma1(0xaff4ffc1), 0xec8726cb), sigma0(0x0183fc00)), 0x3e9d7b78) == 0x0a8b3996) by (compute); }
    assert(W(M, 37) == 0x72af830a) by { assert(add(add(add(sigma1(0xf10a5c62), 0x702138a4), sigma0(0x12dcbfdb)), 0x0183fc00) == 0x72af830a) by (compute); }
    assert(W(M, 38) == 0x9409e33e) by { assert(add(add(add(sigma1(0x0a8b3996), 0xd3b7973b), sigma0(0xe2e2c38e)), 0x12dcbfdb) == 0x9409e33e) by (compute); }
    assert(W(M, 39) == 0x24641522) by { assert(add(add(add(sigma1(0x72af830a), 0x93f5997f), sigma0(0xc8215c1a)), 0xe2e2c38e) == 0x24641522) by (compute); }
}

proof fn abc_schedule_2(M: Seq<u32>)
    requires
        W(M, 0) == 0x61626380,
        W(M, 1) == 0x00000000,
        W(M, 2) == 0x00000000,
        W(M, 3) == 0x00000000,
        W(M, 4) == 0x00000000,
        W(M, 5) == 0x00000000,
        W(M, 6) == 0x00000000,
        W(M, 7) == 0x00000000,
        W(M, 8) == 0x00000000,
        W(M, 9) == 0x00000000,
        W(M, 10) == 0x00000000,
        W(M, 11) == 0x00000000,
        W(M, 12) == 0x00000000,
        W(M, 13) == 0x00000000,
        W(M, 14) == 0x00000000,
        W(M, 15) == 0x00000018,
        W(M, 16) == 0x61626380,
        W(M, 17) == 0x000f0000,
        W(M, 18) == 0x7da86405,
        W(M, 19) == 0x600003c6,
        W(M, 20) == 0x3e9d7b78,
        W(M, 21) == 0x0183fc00,
        W(M, 22) == 0x12dcbfdb,
        W(M, 23) == 0xe2e2c38e,
        W(M, 24) == 0xc8215c1a,
        W(M, 25) == 0xb73679a2,
        W(M, 26) == 0xe5bc3909,
        W(M, 27) == 0x32663c5b,
        W(M, 28) == 0x9d209d67,
        W(M, 29) == 0xec8726cb,
        W(M, 30) == 0x702138a4,
        W(M, 31) == 0xd3b7973b,
        W(M, 32) == 0x93f5997f,
        W(M, 33) == 0x3b68ba73,
        W(M, 34) == 0xaff4ffc1,
        W(M, 35) == 0xf10a5c62,
        W(M, 36) == 0x0a8b3996,
        W(M, 37) == 0x72af830a,
        W(M, 38) == 0x9409e33e,
        W(M, 39) == 0x24641522,
    ensures
        W(M, 40) == 0x9f47bf94,
        W(M, 41) == 0xf0a64f5a,
        W(M, 42) == 0x3e246a79,
        W(M, 43) == 0x27333ba3,
        W(M, 44) == 0x0c4763f2,
        W(M, 45) == 0x840abf27,
        W(M, 46) == 0x7a290d5d,
        W(M, 47) == 0x065c43da,
        W(M, 48) == 0xfb3e89cb,
        W(M, 49) == 0xcc7617db,
        W(M, 50) == 0xb9e66c34,
        W(M, 51) == 0xa9993667,
{
    assert(W(M, 40) == 0x9f47bf94) by { assert(add(add(add(sigma1(0x9409e33e), 0x3b68ba73), sigma0(0xb73679a2)), 0xc8215c1a) == 0x9f47bf94) by (compute); }
    assert(W(M, 41) == 0xf0a64f5a) by { assert(add(add(add(sigma1(0x24641522), 0xaff4ffc1), sigma0(0xe5bc3909)), 0xb73679a2) == 0xf0a64f5a) by (compute); }
    assert(W(M, 42) == 0x3e246a79) by { assert(add(add(add(sigma1(0x9f47bf94), 0xf10a5c62), sigma0(0x32663c5b)), 0xe5bc3909) == 0x3e246a79) by (compute); }
    assert(W(M, 43) == 0x27333ba3) by { assert(add(add(add(sigma1(0xf0a64f5a), 0x0a8b3996), sigma0(0x9d209d67)), 0x32663c5b) == 0x27333ba3) by (compute); }
    assert(W(M, 44) == 0x0c4763f2) by { assert(add(add(add(sigma1(0x3e246a79), 0x72af830a), sigma0(0xec8726cb)), 0x9d209d67) == 0x0c4763f2) by (compute); }
    assert(W(M, 45) == 0x840abf27) by { assert(add(add(add(sigma1(0x27333ba3), 0x9409e33e), sigma0(0x702138a4)), 0xec8726cb) == 0x840abf27) by (compute); }
    assert(W(M, 46) == 0x7a290d5d) by { assert(add(add(add(sigma1(0x0c4763f2), 0x24641522), sigma0(0xd3b7973b)), 0x702138a4) == 0x7a290d5d) by (compute); }
    assert(W(M, 47) == 0x065c43da) by { assert(add(add(add(sigma1(0x840abf27), 0x9f47bf94), sigma0(0x93f5997f)), 0xd3b7973b) == 0x065c43da) by (compute); }
    assert(W(M, 48) == 0xfb3e89cb) by { assert(add(add(add(sigma1(0x7a290d5d), 0xf0a64f5a), sigma0(0x3b68ba73)), 0x93f5997f) == 0xfb3e89cb) by (compute); }
    assert(W(M, 49) == 0xcc7617db) by { assert(add(add(add(sigma1(0x065c43da), 0x3e246a79), sigma0(0xaff4ffc1)), 0x3b68ba73) == 0xcc7617db) by (compute); }
    assert(W(M, 50) == 0xb9e66c34) by { assert(add(add(add(sigma1(0xfb3e89cb), 0x27333ba3), sigma0(0xf10a5c62)), 0xaff4ffc1) == 0xb9e66c34) by (compute); }
    assert(W(M, 51) == 0xa9993667) by { assert(add(add(add(sigma1(0xcc7617db), 0x0c4763f2), sigma0(0x0a8b3996)), 0xf10a5c62) == 0xa9993667) by (compute); }
}

proof fn abc_schedule_3(M: Seq<u32>)
    requires
        W(M, 0) == 0x61626380,
        W(M, 1) == 0x00000000,
        W(M, 2) == 0x00000000,
        W(M, 3) == 0x00000000,
        W(M, 4) == 0x00000000,
        W(M, 5) == 0x00000000,
        W(M, 6) == 0x00000000,
        W(M, 7) == 0x00000000,
        W(M, 8) == 0x00000000,
        W(M, 9) == 0x00000000,
        W(M, 10) == 0x00000000,
        W(M, 11) == 0x00000000,
        W(M, 12) == 0x00000000,
        W(M, 13) == 0x00000000,
        W(M, 14) == 0x00000000,
        W(M, 15) == 0x00000018,
        W(M, 16) == 0x61626380,
        W(M, 17) == 0x000f0000,
        W(M, 18) == 0x7da86405,
        W(M, 19) == 0x600003c6,
        W(M, 20) == 0x3e9d7b78,
        W(M, 21) == 0x0183fc00,
        W(M, 22) == 0x12dcbfdb,
        W(M, 23) == 0xe2e2c38e,
        W(M, 24) == 0xc8215c1a,
        W(M, 25) == 0xb73679a2,
        W(M, 26) == 0xe5bc3909,
        W(M, 27) == 0x32663c5b,
        W(M, 28) == 0x9d209d67,
        W(M, 29) == 0xec8726cb,
        W(M, 30) == 0x702138a4,
        W(M, 31) == 0xd3b7973b,
        W(M, 32) == 0x93f5997f,
        W(M, 33) == 0x3b68ba73,
        W(M, 34) == 0xaff4ffc1,
        W(M, 35) == 0xf10a5c62,
        W(M, 36) == 0x0a8b3996,
        W(M, 37) == 0x72af830a,
        W(M, 38) == 0x9409e33e,
        W(M, 39) == 0x24641522,
        W(M, 40) == 0x9f47bf94,
        W(M, 41) == 0xf0a64f5a,
        W(M, 42) == 0x3e246a79,
        W(M, 43) == 0x27333ba3,
        W(M, 44) == 0x0c4763f2,
        W(M, 45) == 0x840abf27,
        W(M, 46) == 0x7a290d5d,
        W(M, 47) == 0x065c43da,
        W(M, 48) == 0xfb3e89cb,
        W(M, 49) == 0xcc7617db,
        W(M, 50) == 0xb9e66c34,
        W(M, 51) == 0xa9993667,
    ensures
        W(M, 52) == 0x84badedd,
        W(M, 53) == 0xc21462bc,
        W(M, 54) == 0x1487472c,
        W(M, 55) == 0xb20f7a99,
        W(M, 56) == 0xef57b9cd,
        W(M, 57) == 0xebe6b238,
        W(M, 58) == 0x9fe3095e,
        W(M, 59) == 0x78bc8d4b,
        W(M, 60) == 0xa43fcf15,
        W(M, 61) == 0x668b2ff8,
        W(M, 62) == 0xeeaba2cc,
        W(M, 63) == 0x12b1edeb,
{
    assert(W(M, 52) == 0x84badedd) by { assert(add(add(add(sigma1(0xb9e66c34), 0x840abf27), sigma0(0x72af830a)), 0x0a8b3996) == 0x84badedd) by (compute); }
    assert(W(M, 53) == 0xc21462bc) by { assert(add(add(add(sigma1(0xa9993667), 0x7a290d5d), sigma0(0x9409e33e)), 0x72af830a) == 0xc21462bc) by (compute); }
    assert(W(M, 54) == 0x1487472c) by { assert(add(add(add(sigma1(0x84badedd), 0x065c43da), sigma0(0x24641522)), 0x9409e33e) == 0x1487472c) by (compute); }
    assert(W(M, 55) == 0xb20f7a99) by { assert(add(add(add(sigma1(0xc21462bc), 0xfb3e89cb), sigma0(0x9f47bf94)), 0x24641522) == 0xb20f7a99) by (compute); }
    assert(W(M, 56) == 0xef57b9cd) by { assert(add(add(add(sigma1(0x1487472c), 0xcc7617db), sigma0(0xf0a64f5a)), 0x9f47bf94) == 0xef57b9cd) by (compute); }
    assert(W(M, 57) == 0xebe6b238) by { assert(add(add(add(sigma1(0xb20f7a99), 0xb9e66c34), sigma0(0x3e246a79)), 0xf0a64f5a) == 0xebe6b238) by (compute); }
    assert(W(M, 58) == 0x9fe3095e) by { assert(add(add(add(sigma1(0xef57b9cd), 0xa9993667), sigma0(0x27333ba3)), 0x3e246a79) == 0x9fe3095e) by (compute); }
    assert(W(M, 59) == 0x78bc8d4b) by { assert(add(add(add(sigma1(0xebe6b238), 0x84badedd), sigma0(0x0c4763f2)), 0x27333ba3) == 0x78bc8d4b) by (compute); }
    assert(W(M, 60) == 0xa43fcf15) by { assert(add(add(add(sigma1(0x9fe3095e), 0xc21462bc), sigma0(0x840abf27)), 0x0c4763f2) == 0xa43fcf15) by (compute); }
    assert(W(M, 61) == 0x668b2ff8) by { assert(add(add(add(sigma1(0x78bc8d4b), 0x1487472c), sigma0(0x7a290d5d)), 0x840abf27) == 0x668b2ff8) by (compute); }
    assert(W(M, 62) == 0xeeaba2cc) by { assert(add(add(add(sigma1(0xa43fcf15), 0xb20f7a99), sigma0(0x065c43da)), 0x7a290d5d) == 0xeeaba2cc) by (compute); }
    assert(W(M, 63) == 0x12b1edeb) by { assert(add(add(add(sigma1(0x668b2ff8), 0xef57b9cd), sigma0(0xfb3e89cb)), 0x065c43da) == 0x12b1edeb) by (compute); }
}

proof fn abc_rounds_0(M: Seq<u32>)
    requires
        W(M, 0) == 0x61626380,
        W(M, 1) == 0x00000000,
        W(M, 2) == 0x00000000,
        W(M, 3) == 0x00000000,
        W(M, 4) == 0x00000000,
        W(M, 5) == 0x00000000,
        W(M, 6) == 0x00000000,
        W(M, 7) == 0x00000000,
        rounds(start(H0()), M, 0) == (Vars { a: 0x6a09e667, b: 0xbb67ae85, c: 0x3c6ef372, d: 0xa54ff53a, e: 0x510e527f, f: 0x9b05688c, g: 0x1f83d9ab, h: 0x5be0cd19 }),
    ensures rounds(start(H0()), M, 8) == (Vars { a: 0x85a07b5f, b: 0xe5030380, c: 0x2b4209f5, d: 0x04409a6a, e: 0x0c657a79, f: 0x9b27a401, g: 0x714260ad, h: 0x43ada245 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 0);
    assert(K(0) == 0x428a2f98) by (compute);
    assert(step((Vars { a: 0x6a09e667, b: 0xbb67ae85, c: 0x3c6ef372, d: 0xa54ff53a, e: 0x510e527f, f: 0x9b05688c, g: 0x1f83d9ab, h: 0x5be0cd19 }), 0x428a2f98, 0x61626380) == (Vars { a: 0x5d6aebcd, b: 0x6a09e667, c: 0xbb67ae85, d: 0x3c6ef372, e: 0xfa2a4622, f: 0x510e527f, g: 0x9b05688c, h: 0x1f83d9ab })) by (compute);
    assert(rounds(start(H0()), M, 1) == (Vars { a: 0x5d6aebcd, b: 0x6a09e667, c: 0xbb67ae85, d: 0x3c6ef372, e: 0xfa2a4622, f: 0x510e527f, g: 0x9b05688c, h: 0x1f83d9ab }));
    rounds_step(start(H0()), M, 1);
    assert(K(1) == 0x71374491) by (compute);
    assert(step((Vars { a: 0x5d6aebcd, b: 0x6a09e667, c: 0xbb67ae85, d: 0x3c6ef372, e: 0xfa2a4622, f: 0x510e527f, g: 0x9b05688c, h: 0x1f83d9ab }), 0x71374491, 0x00000000) == (Vars { a: 0x5a6ad9ad, b: 0x5d6aebcd, c: 0x6a09e667, d: 0xbb67ae85, e: 0x78ce7989, f: 0xfa2a4622, g: 0x510e527f, h: 0x9b05688c })) by (compute);
    assert(rounds(start(H0()), M, 2) == (Vars { a: 0x5a6ad9ad, b: 0x5d6aebcd, c: 0x6a09e667, d: 0xbb67ae85, e: 0x78ce7989, f: 0xfa2a4622, g: 0x510e527f, h: 0x9b05688c }));
    rounds_step(start(H0()), M, 2);
    assert(K(2) == 0xb5c0fbcf) by (compute);
    assert(step((Vars { a: 0x5a6ad9ad, b: 0x5d6aebcd, c: 0x6a09e667, d: 0xbb67ae85, e: 0x78ce7989, f: 0xfa2a4622, g: 0x510e527f, h: 0x9b05688c }), 0xb5c0fbcf, 0x00000000) == (Vars { a: 0xc8c347a7, b: 0x5a6ad9ad, c: 0x5d6aebcd, d: 0x6a09e667, e: 0xf92939eb, f: 0x78ce7989, g: 0xfa2a4622, h: 0x510e527f })) by (compute);
    assert(rounds(start(H0()), M, 3) == (Vars { a: 0xc8c347a7, b: 0x5a6ad9ad, c: 0x5d6aebcd, d: 0x6a09e667, e: 0xf92939eb, f: 0x78ce7989, g: 0xfa2a4622, h: 0x510e527f }));
    rounds_step(start(H0()), M, 3);
    assert(K(3) == 0xe9b5dba5) by (compute);
    assert(step((Vars { a: 0xc8c347a7, b: 0x5a6ad9ad, c: 0x5d6aebcd, d: 0x6a09e667, e: 0xf92939eb, f: 0x78ce7989, g: 0xfa2a4622, h: 0x510e527f }), 0xe9b5dba5, 0x00000000) == (Vars { a: 0xd550f666, b: 0xc8c347a7, c: 0x5a6ad9ad, d: 0x5d6aebcd, e: 0x24e00850, f: 0xf92939eb, g: 0x78ce7989, h: 0xfa2a4622 })) by (compute);
    assert(rounds(start(H0()), M, 4) == (Vars { a: 0xd550f666, b: 0xc8c347a7, c: 0x5a6ad9ad, d: 0x5d6aebcd, e: 0x24e00850, f: 0xf92939eb, g: 0x78ce7989, h: 0xfa2a4622 }));
    rounds_step(start(H0()), M, 4);
    assert(K(4) == 0x3956c25b) by (compute);
    assert(step((Vars { a: 0xd550f666, b: 0xc8c347a7, c: 0x5a6ad9ad, d: 0x5d6aebcd, e: 0x24e00850, f: 0xf92939eb, g: 0x78ce7989, h: 0xfa2a4622 }), 0x3956c25b, 0x00000000) == (Vars { a: 0x04409a6a, b: 0xd550f666, c: 0xc8c347a7, d: 0x5a6ad9ad, e: 0x43ada245, f: 0x24e00850, g: 0xf92939eb, h: 0x78ce7989 })) by (compute);
    assert(rounds(start(H0()), M, 5) == (Vars { a: 0x04409a6a, b: 0xd550f666, c: 0xc8c347a7, d: 0x5a6ad9ad, e: 0x43ada245, f: 0x24e00850, g: 0xf92939eb, h: 0x78ce7989 }));
    rounds_step(start(H0()), M, 5);
    assert(K(5) == 0x59f111f1) by (compute);
    assert(step((Vars { a: 0x04409a6a, b: 0xd550f666, c: 0xc8c347a7, d: 0x5a6ad9ad, e: 0x43ada245, f: 0x24e00850, g: 0xf92939eb, h: 0x78ce7989 }), 0x59f111f1, 0x00000000) == (Vars { a: 0x2b4209f5, b: 0x04409a6a, c: 0xd550f666, d: 0xc8c347a7, e: 0x714260ad, f: 0x43ada245, g: 0x24e00850, h: 0xf92939eb })) by (compute);
    assert(rounds(start(H0()), M, 6) == (Vars { a: 0x2b4209f5, b: 0x04409a6a, c: 0xd550f666, d: 0xc8c347a7, e: 0x714260ad, f: 0x43ada245, g: 0x24e00850, h: 0xf92939eb }));
    rounds_step(start(H0()), M, 6);
    assert(K(6) == 0x923f82a4) by (compute);
    assert(step((Vars { a: 0x2b4209f5, b: 0x04409a6a, c: 0xd550f666, d: 0xc8c347a7, e: 0x714260ad, f: 0x43ada245, g: 0x24e00850, h: 0xf92939eb }), 0x923f82a4, 0x00000000) == (Vars { a: 0xe5030380, b: 0x2b4209f5, c: 0x04409a6a, d: 0xd550f666, e: 0x9b27a401, f: 0x714260ad, g: 0x43ada245, h: 0x24e00850 })) by (compute);
    assert(rounds(start(H0()), M, 7) == (Vars { a: 0xe5030380, b: 0x2b4209f5, c: 0x04409a6a, d: 0xd550f666, e: 0x9b27a401, f: 0x714260ad, g: 0x43ada245, h: 0x24e00850 }));
    rounds_step(start(H0()), M, 7);
    assert(K(7) == 0xab1c5ed5) by (compute);
    assert(step((Vars { a: 0xe5030380, b: 0x2b4209f5, c: 0x04409a6a, d: 0xd550f666, e: 0x9b27a401, f: 0x714260ad, g: 0x43ada245, h: 0x24e00850 }), 0xab1c5ed5, 0x00000000) == (Vars { a: 0x85a07b5f, b: 0xe5030380, c: 0x2b4209f5, d: 0x04409a6a, e: 0x0c657a79, f: 0x9b27a401, g: 0x714260ad, h: 0x43ada245 })) by (compute);
    assert(rounds(start(H0()), M, 8) == (Vars { a: 0x85a07b5f, b: 0xe5030380, c: 0x2b4209f5, d: 0x04409a6a, e: 0x0c657a79, f: 0x9b27a401, g: 0x714260ad, h: 0x43ada245 }));
}

proof fn abc_rounds_1(M: Seq<u32>)
    requires
        W(M, 8) == 0x00000000,
        W(M, 9) == 0x00000000,
        W(M, 10) == 0x00000000,
        W(M, 11) == 0x00000000,
        W(M, 12) == 0x00000000,
        W(M, 13) == 0x00000000,
        W(M, 14) == 0x00000000,
        W(M, 15) == 0x00000018,
        rounds(start(H0()), M, 8) == (Vars { a: 0x85a07b5f, b: 0xe5030380, c: 0x2b4209f5, d: 0x04409a6a, e: 0x0c657a79, f: 0x9b27a401, g: 0x714260ad, h: 0x43ada245 }),
    ensures rounds(start(H0()), M, 16) == (Vars { a: 0xb0fa238e, b: 0xc0645fde, c: 0xd932eb16, d: 0x87912990, e: 0x07590dcd, f: 0x0b92f20c, g: 0x745a48de, h: 0x1e578218 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 8);
    assert(K(8) == 0xd807aa98) by (compute);
    assert(step((Vars { a: 0x85a07b5f, b: 0xe5030380, c: 0x2b4209f5, d: 0x04409a6a, e: 0x0c657a79, f: 0x9b27a401, g: 0x714260ad, h: 0x43ada245 }), 0xd807aa98, 0x00000000) == (Vars { a: 0x8e04ecb9, b: 0x85a07b5f, c: 0xe5030380, d: 0x2b4209f5, e: 0x32ca2d8c, f: 0x0c657a79, g: 0x9b27a401, h: 0x714260ad })) by (compute);
    assert(rounds(start(H0()), M, 9) == (Vars { a: 0x8e04ecb9, b: 0x85a07b5f, c: 0xe5030380, d: 0x2b4209f5, e: 0x32ca2d8c, f: 0x0c657a79, g: 0x9b27a401, h: 0x714260ad }));
    rounds_step(start(H0()), M, 9);
    assert(K(9) == 0x12835b01) by (compute);
    assert(step((Vars { a: 0x8e04ecb9, b: 0x85a07b5f, c: 0xe5030380, d: 0x2b4209f5, e: 0x32ca2d8c, f: 0x0c657a79, g: 0x9b27a401, h: 0x714260ad }), 0x12835b01, 0x00000000) == (Vars { a: 0x8c87346b, b: 0x8e04ecb9, c: 0x85a07b5f, d: 0xe5030380, e: 0x1cc92596, f: 0x32ca2d8c, g: 0x0c657a79, h: 0x9b27a401 })) by (compute);
    assert(rounds(start(H0()), M, 10) == (Vars { a: 0x8c87346b, b: 0x8e04ecb9, c: 0x85a07b5f, d: 0xe5030380, e: 0x1cc92596, f: 0x32ca2d8c, g: 0x0c657a79, h: 0x9b27a401 }));
    rounds_step(start(H0()), M, 10);
    assert(K(10) == 0x243185be) by (compute);
    assert(step((Vars { a: 0x8c87346b, b: 0x8e04ecb9, c: 0x85a07b5f, d: 0xe5030380, e: 0x1cc92596, f: 0x32ca2d8c, g: 0x0c657a79, h: 0x9b27a401 }), 0x243185be, 0x00000000) == (Vars { a: 0x4798a3f4, b: 0x8c87346b, c: 0x8e04ecb9, d: 0x85a07b5f, e: 0x436b23e8, f: 0x1cc92596, g: 0x32ca2d8c, h: 0x0c657a79 })) by (compute);
    assert(rounds(start(H0()), M, 11) == (Vars { a: 0x4798a3f4, b: 0x8c87346b, c: 0x8e04ecb9, d: 0x85a07b5f, e: 0x436b23e8, f: 0x1cc92596, g: 0x32ca2d8c, h: 0x0c657a79 }));
    rounds_step(start(H0()), M, 11);
    assert(K(11) == 0x550c7dc3) by (compute);
    assert(step((Vars { a: 0x4798a3f4, b: 0x8c87346b, c: 0x8e04ecb9, d: 0x85a07b5f, e: 0x436b23e8, f: 0x1cc92596, g: 0x32ca2d8c, h: 0x0c657a79 }), 0x550c7dc3, 0x00000000) == (Vars { a: 0xf71fc5a9, b: 0x4798a3f4, c: 0x8c87346b, d: 0x8e04ecb9, e: 0x816fd6e9, f: 0x436b23e8, g: 0x1cc92596, h: 0x32ca2d8c })) by (compute);
    assert(rounds(start(H0()), M, 12) == (Vars { a: 0xf71fc5a9, b: 0x4798a3f4, c: 0x8c87346b, d: 0x8e04ecb9, e: 0x816fd6e9, f: 0x436b23e8, g: 0x1cc92596, h: 0x32ca2d8c }));
    rounds_step(start(H0()), M, 12);
    assert(K(12) == 0x72be5d74) by (compute);
    assert(step((Vars { a: 0xf71fc5a9, b: 0x4798a3f4, c: 0x8c87346b, d: 0x8e04ecb9, e: 0x816fd6e9, f: 0x436b23e8, g: 0x1cc92596, h: 0x32ca2d8c }), 0x72be5d74, 0x00000000) == (Vars { a: 0x87912990, b: 0xf71fc5a9, c: 0x4798a3f4, d: 0x8c87346b, e: 0x1e578218, f: 0x816fd6e9, g: 0x436b23e8, h: 0x1cc92596 })) by (compute);
    assert(rounds(start(H0()), M, 13) == (Vars { a: 0x87912990, b: 0xf71fc5a9, c: 0x4798a3f4, d: 0x8c87346b, e: 0x1e578218, f: 0x816fd6e9, g: 0x436b23e8, h: 0x1cc92596 }));
    rounds_step(start(H0()), M, 13);
    assert(K(13) == 0x80deb1fe) by (compute);
    assert(step((Vars { a: 0x87912990, b: 0xf71fc5a9, c: 0x4798a3f4, d: 0x8c87346b, e: 0x1e578218, f: 0x816fd6e9, g: 0x436b23e8, h: 0x1cc92596 }), 0x80deb1fe, 0x00000000) == (Vars { a: 0xd932eb16, b: 0x87912990, c: 0xf71fc5a9, d: 0x4798a3f4, e: 0x745a48de, f: 0x1e578218, g: 0x816fd6e9, h: 0x436b23e8 })) by (compute);
    assert(rounds(start(H0()), M, 14) == (Vars { a: 0xd932eb16, b: 0x87912990, c: 0xf71fc5a9, d: 0x4798a3f4, e: 0x745a48de, f: 0x1e578218, g: 0x816fd6e9, h: 0x436b23e8 }));
    rounds_step(start(H0()), M, 14);
    assert(K(14) == 0x9bdc06a7) by (compute);
    assert(step((Vars { a: 0xd932eb16, b: 0x87912990, c: 0xf71fc5a9, d: 0x4798a3f4, e: 0x745a48de, f: 0x1e578218, g: 0x816fd6e9, h: 0x436b23e8 }), 0x9bdc06a7, 0x00000000) == (Vars { a: 0xc0645fde, b: 0xd932eb16, c: 0x87912990, d: 0xf71fc5a9, e: 0x0b92f20c, f: 0x745a48de, g: 0x1e578218, h: 0x816fd6e9 })) by (compute);
    assert(rounds(start(H0()), M, 15) == (Vars { a: 0xc0645fde, b: 0xd932eb16, c: 0x87912990, d: 0xf71fc5a9, e: 0x0b92f20c, f: 0x745a48de, g: 0x1e578218, h: 0x816fd6e9 }));
    rounds_step(start(H0()), M, 15);
    assert(K(15) == 0xc19bf174) by (compute);
    assert(step((Vars { a: 0xc0645fde, b: 0xd932eb16, c: 0x87912990, d: 0xf71fc5a9, e: 0x0b92f20c, f: 0x745a48de, g: 0x1e578218, h: 0x816fd6e9 }), 0xc19bf174, 0x00000018) == (Vars { a: 0xb0fa238e, b: 0xc0645fde, c: 0xd932eb16, d: 0x87912990, e: 0x07590dcd, f: 0x0b92f20c, g: 0x745a48de, h: 0x1e578218 })) by (compute);
    assert(rounds(start(H0()), M, 16) == (Vars { a: 0xb0fa238e, b: 0xc0645fde, c: 0xd932eb16, d: 0x87912990, e: 0x07590dcd, f: 0x0b92f20c, g: 0x745a48de, h: 0x1e578218 }));
}

proof fn abc_rounds_2(M: Seq<u32>)
    requires
        W(M, 16) == 0x61626380,
        W(M, 17) == 0x000f0000,
        W(M, 18) == 0x7da86405,
        W(M, 19) == 0x600003c6,
        W(M, 20) == 0x3e9d7b78,
        W(M, 21) == 0x0183fc00,
        W(M, 22) == 0x12dcbfdb,
        W(M, 23) == 0xe2e2c38e,
        rounds(start(H0()), M, 16) == (Vars { a: 0xb0fa238e, b: 0xc0645fde, c: 0xd932eb16, d: 0x87912990, e: 0x07590dcd, f: 0x0b92f20c, g: 0x745a48de, h: 0x1e578218 }),
    ensures rounds(start(H0()), M, 24) == (Vars { a: 0xc5d53d8d, b: 0xa7a3623f, c: 0xc2606d6d, d: 0x9dc68b63, e: 0xaa47c347, f: 0x49f5114a, g: 0xe1257970, h: 0x8ada8930 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 16);
    assert(K(16) == 0xe49b69c1) by (compute);
    assert(step((Vars { a: 0xb0fa238e, b: 0xc0645fde, c: 0xd932eb16, d: 0x87912990, e: 0x07590dcd, f: 0x0b92f20c, g: 0x745a48de, h: 0x1e578218 }), 0xe49b69c1, 0x61626380) == (Vars { a: 0x21da9a9b, b: 0xb0fa238e, c: 0xc0645fde, d: 0xd932eb16, e: 0x8034229c, f: 0x07590dcd, g: 0x0b92f20c, h: 0x745a48de })) by (compute);
    assert(rounds(start(H0()), M, 17) == (Vars { a: 0x21da9a9b, b: 0xb0fa238e, c: 0xc0645fde, d: 0xd932eb16, e: 0x8034229c, f: 0x07590dcd, g: 0x0b92f20c, h: 0x745a48de }));
    rounds_step(start(H0()), M, 17);
    assert(K(17) == 0xefbe4786) by (compute);
    assert(step((Vars { a: 0x21da9a9b, b: 0xb0fa238e, c: 0xc0645fde, d: 0xd932eb16, e: 0x8034229c, f: 0x07590dcd, g: 0x0b92f20c, h: 0x745a48de }), 0xefbe4786, 0x000f0000) == (Vars { a: 0xc2fbd9d1, b: 0x21da9a9b, c: 0xb0fa238e, d: 0xc0645fde, e: 0x846ee454, f: 0x8034229c, g: 0x07590dcd, h: 0x0b92f20c })) by (compute);
    assert(rounds(start(H0()), M, 18) == (Vars { a: 0xc2fbd9d1, b: 0x21da9a9b, c: 0xb0fa238e, d: 0xc0645fde, e: 0x846ee454, f: 0x8034229c, g: 0x07590dcd, h: 0x0b92f20c }));
    rounds_step(start(H0()), M, 18);
    assert(K(18) == 0x0fc19dc6) by (compute);
    assert(step((Vars { a: 0xc2fbd9d1, b: 0x21da9a9b, c: 0xb0fa238e, d: 0xc0645fde, e: 0x846ee454, f: 0x8034229c, g: 0x07590dcd, h: 0x0b92f20c }), 0x0fc19dc6, 0x7da86405) == (Vars { a: 0xfe777bbf, b: 0xc2fbd9d1, c: 0x21da9a9b, d: 0xb0fa238e, e: 0xcc899961, f: 0x846ee454, g: 0x8034229c, h: 0x07590dcd })) by (compute);
    assert(rounds(start(H0()), M, 19) == (Vars { a: 0xfe777bbf, b: 0xc2fbd9d1, c: 0x21da9a9b, d: 0xb0fa238e, e: 0xcc899961, f: 0x846ee454, g: 0x8034229c, h: 0x07590dcd }));
    rounds_step(start(H0()), M, 19);
    assert(K(19) == 0x240ca1cc) by (compute);
    assert(step((Vars { a: 0xfe777bbf, b: 0xc2fbd9d1, c: 0x21da9a9b, d: 0xb0fa238e, e: 0xcc899961, f: 0x846ee454, g: 0x8034229c, h: 0x07590dcd }), 0x240ca1cc, 0x600003c6) == (Vars { a: 0xe1f20c33, b: 0xfe777bbf, c: 0xc2fbd9d1, d: 0x21da9a9b, e: 0xb0638179, f: 0xcc899961, g: 0x846ee454, h: 0x8034229c })) by (compute);
    assert(rounds(start(H0()), M, 20) == (Vars { a: 0xe1f20c33, b: 0xfe777bbf, c: 0xc2fbd9d1, d: 0x21da9a9b, e: 0xb0638179, f: 0xcc899961, g: 0x846ee454, h: 0x8034229c }));
    rounds_step(start(H0()), M, 20);
    assert(K(20) == 0x2de92c6f) by (compute);
    assert(step((Vars { a: 0xe1f20c33, b: 0xfe777bbf, c: 0xc2fbd9d1, d: 0x21da9a9b, e: 0xb0638179, f: 0xcc899961, g: 0x846ee454, h: 0x8034229c }), 0x2de92c6f, 0x3e9d7b78) == (Vars { a: 0x9dc68b63, b: 0xe1f20c33, c: 0xfe777bbf, d: 0xc2fbd9d1, e: 0x8ada8930, f: 0xb0638179, g: 0xcc899961, h: 0x846ee454 })) by (compute);
    assert(rounds(start(H0()), M, 21) == (Vars { a: 0x9dc68b63, b: 0xe1f20c33, c: 0xfe777bbf, d: 0xc2fbd9d1, e: 0x8ada8930, f: 0xb0638179, g: 0xcc899961, h: 0x846ee454 }));
    rounds_step(start(H0()), M, 21);
    assert(K(21) == 0x4a7484aa) by (compute);
    assert(step((Vars { a: 0x9dc68b63, b: 0xe1f20c33, c: 0xfe777bbf, d: 0xc2fbd9d1, e: 0x8ada8930, f: 0xb0638179, g: 0xcc899961, h: 0x846ee454 }), 0x4a7484aa, 0x0183fc00) == (Vars { a: 0xc2606d6d, b: 0x9dc68b63, c: 0xe1f20c33, d: 0xfe777bbf, e: 0xe1257970, f: 0x8ada8930, g: 0xb0638179, h: 0xcc899961 })) by (compute);
    assert(rounds(start(H0()), M, 22) == (Vars { a: 0xc2606d6d, b: 0x9dc68b63, c: 0xe1f20c33, d: 0xfe777bbf, e: 0xe1257970, f: 0x8ada8930, g: 0xb0638179, h: 0xcc899961 }));
    rounds_step(start(H0()), M, 22);
    assert(K(22) == 0x5cb0a9dc) by (compute);
    assert(step((Vars { a: 0xc2606d6d, b: 0x9dc68b63, c: 0xe1f20c33, d: 0xfe777bbf, e: 0xe1257970, f: 0x8ada8930, g: 0xb0638179, h: 0xcc899961 }), 0x5cb0a9dc, 0x12dcbfdb) == (Vars { a: 0xa7a3623f, b: 0xc2606d6d, c: 0x9dc68b63, d: 0xe1f20c33, e: 0x49f5114a, f: 0xe1257970, g: 0x8ada8930, h: 0xb0638179 })) by (compute);
    assert(rounds(start(H0()), M, 23) == (Vars { a: 0xa7a3623f, b: 0xc2606d6d, c: 0x9dc68b63, d: 0xe1f20c33, e: 0x49f5114a, f: 0xe1257970, g: 0x8ada8930, h: 0xb0638179 }));
    rounds_step(start(H0()), M, 23);
    assert(K(23) == 0x76f988da) by (compute);
    assert(step((Vars { a: 0xa7a3623f, b: 0xc2606d6d, c: 0x9dc68b63, d: 0xe1f20c33, e: 0x49f5114a, f: 0xe1257970, g: 0x8ada8930, h: 0xb0638179 }), 0x76f988da, 0xe2e2c38e) == (Vars { a: 0xc5d53d8d, b: 0xa7a3623f, c: 0xc2606d6d, d: 0x9dc68b63, e: 0xaa47c347, f: 0x49f5114a, g: 0xe1257970, h: 0x8ada8930 })) by (compute);
    assert(rounds(start(H0()), M, 24) == (Vars { a: 0xc5d53d8d, b: 0xa7a3623f, c: 0xc2606d6d, d: 0x9dc68b63, e: 0xaa47c347, f: 0x49f5114a, g: 0xe1257970, h: 0x8ada8930 }));
}

proof fn abc_rounds_3(M: Seq<u32>)
    requires
        W(M, 24) == 0xc8215c1a,
        W(M, 25) == 0xb73679a2,
        W(M, 26) == 0xe5bc3909,
        W(M, 27) == 0x32663c5b,
        W(M, 28) == 0x9d209d67,
        W(M, 29) == 0xec8726cb,
        W(M, 30) == 0x702138a4,
        W(M, 31) == 0xd3b7973b,
        rounds(start(H0()), M, 24) == (Vars { a: 0xc5d53d8d, b: 0xa7a3623f, c: 0xc2606d6d, d: 0x9dc68b63, e: 0xaa47c347, f: 0x49f5114a, g: 0xe1257970, h: 0x8ada8930 }),
    ensures rounds(start(H0()), M, 32) == (Vars { a: 0x73b33bf5, b: 0xea992a22, c: 0xa0060b30, d: 0x363482c9, e: 0xba591112, f: 0x0109ab3a, g: 0xade79437, h: 0x6112a3b7 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 24);
    assert(K(24) == 0x983e5152) by (compute);
    assert(step((Vars { a: 0xc5d53d8d, b: 0xa7a3623f, c: 0xc2606d6d, d: 0x9dc68b63, e: 0xaa47c347, f: 0x49f5114a, g: 0xe1257970, h: 0x8ada8930 }), 0x983e5152, 0xc8215c1a) == (Vars { a: 0x1c2c2838, b: 0xc5d53d8d, c: 0xa7a3623f, d: 0xc2606d6d, e: 0x2823ef91, f: 0xaa47c347, g: 0x49f5114a, h: 0xe1257970 })) by (compute);
    assert(rounds(start(H0()), M, 25) == (Vars { a: 0x1c2c2838, b: 0xc5d53d8d, c: 0xa7a3623f, d: 0xc2606d6d, e: 0x2823ef91, f: 0xaa47c347, g: 0x49f5114a, h: 0xe1257970 }));
    rounds_step(start(H0()), M, 25);
    assert(K(25) == 0xa831c66d) by (compute);
    assert(step((Vars { a: 0x1c2c2838, b: 0xc5d53d8d, c: 0xa7a3623f, d: 0xc2606d6d, e: 0x2823ef91, f: 0xaa47c347, g: 0x49f5114a, h: 0xe1257970 }), 0xa831c66d, 0xb73679a2) == (Vars { a: 0xcde8037d, b: 0x1c2c2838, c: 0xc5d53d8d, d: 0xa7a3623f, e: 0x14383d8e, f: 0x2823ef91, g: 0xaa47c347, h: 0x49f5114a })) by (compute);
    assert(rounds(start(H0()), M, 26) == (Vars { a: 0xcde8037d, b: 0x1c2c2838, c: 0xc5d53d8d, d: 0xa7a3623f, e: 0x14383d8e, f: 0x2823ef91, g: 0xaa47c347, h: 0x49f5114a }));
    rounds_step(start(H0()), M, 26);
    assert(K(26) == 0xb00327c8) by (compute);
    assert(step((Vars { a: 0xcde8037d, b: 0x1c2c2838, c: 0xc5d53d8d, d: 0xa7a3623f, e: 0x14383d8e, f: 0x2823ef91, g: 0xaa47c347, h: 0x49f5114a }), 0xb00327c8, 0xe5bc3909) == (Vars { a: 0xb62ec4bc, b: 0xcde8037d, c: 0x1c2c2838, d: 0xc5d53d8d, e: 0xc74c6516, f: 0x14383d8e, g: 0x2823ef91, h: 0xaa47c347 })) by (compute);
    assert(rounds(start(H0()), M, 27) == (Vars { a: 0xb62ec4bc, b: 0xcde8037d, c: 0x1c2c2838, d: 0xc5d53d8d, e: 0xc74c6516, f: 0x14383d8e, g: 0x2823ef91, h: 0xaa47c347 }));
    rounds_step(start(H0()), M, 27);
    assert(K(27) == 0xbf597fc7) by (compute);
    assert(step((Vars { a: 0xb62ec4bc, b: 0xcde8037d, c: 0x1c2c2838, d: 0xc5d53d8d, e: 0xc74c6516, f: 0x14383d8e, g: 0x2823ef91, h: 0xaa47c347 }), 0xbf597fc7, 0x32663c5b) == (Vars { a: 0x77d37528, b: 0xb62ec4bc, c: 0xcde8037d, d: 0x1c2c2838, e: 0xedffbff8, f: 0xc74c6516, g: 0x14383d8e, h: 0x2823ef91 })) by (compute);
    assert(rounds(start(H0()), M, 28) == (Vars { a: 0x77d37528, b: 0xb62ec4bc, c: 0xcde8037d, d: 0x1c2c2838, e: 0xedffbff8, f: 0xc74c6516, g: 0x14383d8e, h: 0x2823ef91 }));
    rounds_step(start(H0()), M, 28);
    assert(K(28) == 0xc6e00bf3) by (compute);
    assert(step((Vars { a: 0x77d37528, b: 0xb62ec4bc, c: 0xcde8037d, d: 0x1c2c2838, e: 0xedffbff8, f: 0xc74c6516, g: 0x14383d8e, h: 0x2823ef91 }), 0xc6e00bf3, 0x9d209d67) == (Vars { a: 0x363482c9, b: 0x77d37528, c: 0xb62ec4bc, d: 0xcde8037d, e: 0x6112a3b7, f: 0xedffbff8, g: 0xc74c6516, h: 0x14383d8e })) by (compute);
    assert(rounds(start(H0()), M, 29) == (Vars { a: 0x363482c9, b: 0x77d37528, c: 0xb62ec4bc, d: 0xcde8037d, e: 0x6112a3b7, f: 0xedffbff8, g: 0xc74c6516, h: 0x14383d8e }));
    rounds_step(start(H0()), M, 29);
    assert(K(29) == 0xd5a79147) by (compute);
    assert(step((Vars { a: 0x363482c9, b: 0x77d37528, c: 0xb62ec4bc, d: 0xcde8037d, e: 0x6112a3b7, f: 0xedffbff8, g: 0xc74c6516, h: 0x14383d8e }), 0xd5a79147, 0xec8726cb) == (Vars { a: 0xa0060b30, b: 0x363482c9, c: 0x77d37528, d: 0xb62ec4bc, e: 0xade79437, f: 0x6112a3b7, g: 0xedffbff8, h: 0xc74c6516 })) by (compute);
    assert(rounds(start(H0()), M, 30) == (Vars { a: 0xa0060b30, b: 0x363482c9, c: 0x77d37528, d: 0xb62ec4bc, e: 0xade79437, f: 0x6112a3b7, g: 0xedffbff8, h: 0xc74c6516 }));
    rounds_step(start(H0()), M, 30);
    assert(K(30) == 0x06ca6351) by (compute);
    assert(step((Vars { a: 0xa0060b30, b: 0x363482c9, c: 0x77d37528, d: 0xb62ec4bc, e: 0xade79437, f: 0x6112a3b7, g: 0xedffbff8, h: 0xc74c6516 }), 0x06ca6351, 0x702138a4) == (Vars { a: 0xea992a22, b: 0xa0060b30, c: 0x363482c9, d: 0x77d37528, e: 0x0109ab3a, f: 0xade79437, g: 0x6112a3b7, h: 0xedffbff8 })) by (compute);
    assert(rounds(start(H0()), M, 31) == (Vars { a: 0xea992a22, b: 0xa0060b30, c: 0x363482c9, d: 0x77d37528, e: 0x0109ab3a, f: 0xade79437, g: 0x6112a3b7, h: 0xedffbff8 }));
    rounds_step(start(H0()), M, 31);
    assert(K(31) == 0x14292967) by (compute);
    assert(step((Vars { a: 0xea992a22, b: 0xa0060b30, c: 0x363482c9, d: 0x77d37528, e: 0x0109ab3a, f: 0xade79437, g: 0x6112a3b7, h: 0xedffbff8 }), 0x14292967, 0xd3b7973b) == (Vars { a: 0x73b33bf5, b: 0xea992a22, c: 0xa0060b30, d: 0x363482c9, e: 0xba591112, f: 0x0109ab3a, g: 0xade79437, h: 0x6112a3b7 })) by (compute);
    assert(rounds(start(H0()), M, 32) == (Vars { a: 0x73b33bf5, b: 0xea992a22, c: 0xa0060b30, d: 0x363482c9, e: 0xba591112, f: 0x0109ab3a, g: 0xade79437, h: 0x6112a3b7 }));
}

proof fn abc_rounds_4(M: Seq<u32>)
    requires
        W(M, 32) == 0x93f5997f,
        W(M, 33) == 0x3b68ba73,
        W(M, 34) == 0xaff4ffc1,
        W(M, 35) == 0xf10a5c62,
        W(M, 36) == 0x0a8b3996,
        W(M, 37) == 0x72af830a,
        W(M, 38) == 0x9409e33e,
        W(M, 39) == 0x24641522,
        rounds(start(H0()), M, 32) == (Vars { a: 0x73b33bf5, b: 0xea992a22, c: 0xa0060b30, d: 0x363482c9, e: 0xba591112, f: 0x0109ab3a, g: 0xade79437, h: 0x6112a3b7 }),
    ensures rounds(start(H0()), M, 40) == (Vars { a: 0x79ea687a, b: 0x6dc57a8a, c: 0x34df1604, d: 0x41a65cb1, e: 0x1efbc0a0, f: 0xf0781bc8, g: 0xa507a53d, h: 0x0772a26b }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 32);
    assert(K(32) == 0x27b70a85) by (compute);
    assert(step((Vars { a: 0x73b33bf5, b: 0xea992a22, c: 0xa0060b30, d: 0x363482c9, e: 0xba591112, f: 0x0109ab3a, g: 0xade79437, h: 0x6112a3b7 }), 0x27b70a85, 0x93f5997f) == (Vars { a: 0x98e12507, b: 0x73b33bf5, c: 0xea992a22, d: 0xa0060b30, e: 0x9cd9f5f6, f: 0xba591112, g: 0x0109ab3a, h: 0xade79437 })) by (compute);
    assert(rounds(start(H0()), M, 33) == (Vars { a: 0x98e12507, b: 0x73b33bf5, c: 0xea992a22, d: 0xa0060b30, e: 0x9cd9f5f6, f: 0xba591112, g: 0x0109ab3a, h: 0xade79437 }));
    rounds_step(start(H0()), M, 33);
    assert(K(33) == 0x2e1b2138) by (compute);
    assert(step((Vars { a: 0x98e12507, b: 0x73b33bf5, c: 0xea992a22, d: 0xa0060b30, e: 0x9cd9f5f6, f: 0xba591112, g: 0x0109ab3a, h: 0xade79437 }), 0x2e1b2138, 0x3b68ba73) == (Vars { a: 0xfe604df5, b: 0x98e12507, c: 0x73b33bf5, d: 0xea992a22, e: 0x59249dd3, f: 0x9cd9f5f6, g: 0xba591112, h: 0x0109ab3a })) by (compute);
    assert(rounds(start(H0()), M, 34) == (Vars { a: 0xfe604df5, b: 0x98e12507, c: 0x73b33bf5, d: 0xea992a22, e: 0x59249dd3, f: 0x9cd9f5f6, g: 0xba591112, h: 0x0109ab3a }));
    rounds_step(start(H0()), M, 34);
    assert(K(34) == 0x4d2c6dfc) by (compute);
    assert(step((Vars { a: 0xfe604df5, b: 0x98e12507, c: 0x73b33bf5, d: 0xea992a22, e: 0x59249dd3, f: 0x9cd9f5f6, g: 0xba591112, h: 0x0109ab3a }), 0x4d2c6dfc, 0xaff4ffc1) == (Vars { a: 0xa9a7738c, b: 0xfe604df5, c: 0x98e12507, d: 0x73b33bf5, e: 0x085f3833, f: 0x59249dd3, g: 0x9cd9f5f6, h: 0xba591112 })) by (compute);
    assert(rounds(start(H0()), M, 35) == (Vars { a: 0xa9a7738c, b: 0xfe604df5, c: 0x98e12507, d: 0x73b33bf5, e: 0x085f3833, f: 0x59249dd3, g: 0x9cd9f5f6, h: 0xba591112 }));
    rounds_step(start(H0()), M, 35);
    assert(K(35) == 0x53380d13) by (compute);
    assert(step((Vars { a: 0xa9a7738c, b: 0xfe604df5, c: 0x98e12507, d: 0x73b33bf5, e: 0x085f3833, f: 0x59249dd3, g: 0x9cd9f5f6, h: 0xba591112 }), 0x53380d13, 0xf10a5c62) == (Vars { a: 0x65a0cfe4, b: 0xa9a7738c, c: 0xfe604df5, d: 0x98e12507, e: 0xf4b002d6, f: 0x085f3833, g: 0x59249dd3, h: 0x9cd9f5f6 })) by (compute);
    assert(rounds(start(H0()), M, 36) == (Vars { a: 0x65a0cfe4, b: 0xa9a7738c, c: 0xfe604df5, d: 0x98e12507, e: 0xf4b002d6, f: 0x085f3833, g: 0x59249dd3, h: 0x9cd9f5f6 }));
    rounds_step(start(H0()), M, 36);
    assert(K(36) == 0x650a7354) by (compute);
    assert(step((Vars { a: 0x65a0cfe4, b: 0xa9a7738c, c: 0xfe604df5, d: 0x98e12507, e: 0xf4b002d6, f: 0x085f3833, g: 0x59249dd3, h: 0x9cd9f5f6 }), 0x650a7354, 0x0a8b3996) == (Vars { a: 0x41a65cb1, b: 0x65a0cfe4, c: 0xa9a7738c, d: 0xfe604df5, e: 0x0772a26b, f: 0xf4b002d6, g: 0x085f3833, h: 0x59249dd3 })) by (compute);
    assert(rounds(start(H0()), M, 37) == (Vars { a: 0x41a65cb1, b: 0x65a0cfe4, c: 0xa9a7738c, d: 0xfe604df5, e: 0x0772a26b, f: 0xf4b002d6, g: 0x085f3833, h: 0x59249dd3 }));
    rounds_step(start(H0()), M, 37);
    assert(K(37) == 0x766a0abb) by (compute);
    assert(step((Vars { a: 0x41a65cb1, b: 0x65a0cfe4, c: 0xa9a7738c, d: 0xfe604df5, e: 0x0772a26b, f: 0xf4b002d6, g: 0x085f3833, h: 0x59249dd3 }), 0x766a0abb, 0x72af830a) == (Vars { a: 0x34df1604, b: 0x41a65cb1, c: 0x65a0cfe4, d: 0xa9a7738c, e: 0xa507a53d, f: 0x0772a26b, g: 0xf4b002d6, h: 0x085f3833 })) by (compute);
    assert(rounds(start(H0()), M, 38) == (Vars { a: 0x34df1604, b: 0x41a65cb1, c: 0x65a0cfe4, d: 0xa9a7738c, e: 0xa507a53d, f: 0x0772a26b, g: 0xf4b002d6, h: 0x085f3833 }));
    rounds_step(start(H0()), M, 38);
    assert(K(38) == 0x81c2c92e) by (compute);
    assert(step((Vars { a: 0x34df1604, b: 0x41a65cb1, c: 0x65a0cfe4, d: 0xa9a7738c, e: 0xa507a53d, f: 0x0772a26b, g: 0xf4b002d6, h: 0x085f3833 }), 0x81c2c92e, 0x9409e33e) == (Vars { a: 0x6dc57a8a, b: 0x34df1604, c: 0x41a65cb1, d: 0x65a0cfe4, e: 0xf0781bc8, f: 0xa507a53d, g: 0x0772a26b, h: 0xf4b002d6 })) by (compute);
    assert(rounds(start(H0()), M, 39) == (Vars { a: 0x6dc57a8a, b: 0x34df1604, c: 0x41a65cb1, d: 0x65a0cfe4, e: 0xf0781bc8, f: 0xa507a53d, g: 0x0772a26b, h: 0xf4b002d6 }));
    rounds_step(start(H0()), M, 39);
    assert(K(39) == 0x92722c85) by (compute);
    assert(step((Vars { a: 0x6dc57a8a, b: 0x34df1604, c: 0x41a65cb1, d: 0x65a0cfe4, e: 0xf0781bc8, f: 0xa507a53d, g: 0x0772a26b, h: 0xf4b002d6 }), 0x92722c85, 0x24641522) == (Vars { a: 0x79ea687a, b: 0x6dc57a8a, c: 0x34df1604, d: 0x41a65cb1, e: 0x1efbc0a0, f: 0xf0781bc8, g: 0xa507a53d, h: 0x0772a26b })) by (compute);
    assert(rounds(start(H0()), M, 40) == (Vars { a: 0x79ea687a, b: 0x6dc57a8a, c: 0x34df1604, d: 0x41a65cb1, e: 0x1efbc0a0, f: 0xf0781bc8, g: 0xa507a53d, h: 0x0772a26b }));
}

proof fn abc_rounds_5(M: Seq<u32>)
    requires
        W(M, 40) == 0x9f47bf94,
        W(M, 41) == 0xf0a64f5a,
        W(M, 42) == 0x3e246a79,
        W(M, 43) == 0x27333ba3,
        W(M, 44) == 0x0c4763f2,
        W(M, 45) == 0x840abf27,
        W(M, 46) == 0x7a290d5d,
        W(M, 47) == 0x065c43da,
        rounds(start(H0()), M, 40) == (Vars { a: 0x79ea687a, b: 0x6dc57a8a, c: 0x34df1604, d: 0x41a65cb1, e: 0x1efbc0a0, f: 0xf0781bc8, g: 0xa507a53d, h: 0x0772a26b }),
    ensures rounds(start(H0()), M, 48) == (Vars { a: 0x4172328d, b: 0xa14c14b0, c: 0x72ab4b91, d: 0x26628815, e: 0xfecf0bc6, f: 0xd57b94a9, g: 0xb7755da1, h: 0xa80f11f0 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 40);
    assert(K(40) == 0xa2bfe8a1) by (compute);
    assert(step((Vars { a: 0x79ea687a, b: 0x6dc57a8a, c: 0x34df1604, d: 0x41a65cb1, e: 0x1efbc0a0, f: 0xf0781bc8, g: 0xa507a53d, h: 0x0772a26b }), 0xa2bfe8a1, 0x9f47bf94) == (Vars { a: 0xd6670766, b: 0x79ea687a, c: 0x6dc57a8a, d: 0x34df1604, e: 0x26352d63, f: 0x1efbc0a0, g: 0xf0781bc8, h: 0xa507a53d })) by (compute);
    assert(rounds(start(H0()), M, 41) == (Vars { a: 0xd6670766, b: 0x79ea687a, c: 0x6dc57a8a, d: 0x34df1604, e: 0x26352d63, f: 0x1efbc0a0, g: 0xf0781bc8, h: 0xa507a53d }));
    rounds_step(start(H0()), M, 41);
    assert(K(41) == 0xa81a664b) by (compute);
    assert(step((Vars { a: 0xd6670766, b: 0x79ea687a, c: 0x6dc57a8a, d: 0x34df1604, e: 0x26352d63, f: 0x1efbc0a0, g: 0xf0781bc8, h: 0xa507a53d }), 0xa81a664b, 0xf0a64f5a) == (Vars { a: 0xdf46652f, b: 0xd6670766, c: 0x79ea687a, d: 0x6dc57a8a, e: 0x838b2711, f: 0x26352d63, g: 0x1efbc0a0, h: 0xf0781bc8 })) by (compute);
    assert(rounds(start(H0()), M, 42) == (Vars { a: 0xdf46652f, b: 0xd6670766, c: 0x79ea687a, d: 0x6dc57a8a, e: 0x838b2711, f: 0x26352d63, g: 0x1efbc0a0, h: 0xf0781bc8 }));
    rounds_step(start(H0()), M, 42);
    assert(K(42) == 0xc24b8b70) by (compute);
    assert(step((Vars { a: 0xdf46652f, b: 0xd6670766, c: 0x79ea687a, d: 0x6dc57a8a, e: 0x838b2711, f: 0x26352d63, g: 0x1efbc0a0, h: 0xf0781bc8 }), 0xc24b8b70, 0x3e246a79) == (Vars { a: 0x17aa0dfe, b: 0xdf46652f, c: 0xd6670766, d: 0x79ea687a, e: 0xdecd4715, f: 0x838b2711, g: 0x26352d63, h: 0x1efbc0a0 })) by (compute);
    assert(rounds(start(H0()), M, 43) == (Vars { a: 0x17aa0dfe, b: 0xdf46652f, c: 0xd6670766, d: 0x79ea687a, e: 0xdecd4715, f: 0x838b2711, g: 0x26352d63, h: 0x1efbc0a0 }));
    rounds_step(start(H0()), M, 43);
    assert(K(43) == 0xc76c51a3) by (compute);
    assert(step((Vars { a: 0x17aa0dfe, b: 0xdf46652f, c: 0xd6670766, d: 0x79ea687a, e: 0xdecd4715, f: 0x838b2711, g: 0x26352d63, h: 0x1efbc0a0 }), 0xc76c51a3, 0x27333ba3) == (Vars { a: 0x9d4baf93, b: 0x17aa0dfe, c: 0xdf46652f, d: 0xd6670766, e: 0xfda24c2e, f: 0xdecd4715, g: 0x838b2711, h: 0x26352d63 })) by (compute);
    assert(rounds(start(H0()), M, 44) == (Vars { a: 0x9d4baf93, b: 0x17aa0dfe, c: 0xdf46652f, d: 0xd6670766, e: 0xfda24c2e, f: 0xdecd4715, g: 0x838b2711, h: 0x26352d63 }));
    rounds_step(start(H0()), M, 44);
    assert(K(44) == 0xd192e819) by (compute);
    assert(step((Vars { a: 0x9d4baf93, b: 0x17aa0dfe, c: 0xdf46652f, d: 0xd6670766, e: 0xfda24c2e, f: 0xdecd4715, g: 0x838b2711, h: 0x26352d63 }), 0xd192e819, 0x0c4763f2) == (Vars { a: 0x26628815, b: 0x9d4baf93, c: 0x17aa0dfe, d: 0xdf46652f, e: 0xa80f11f0, f: 0xfda24c2e, g: 0xdecd4715, h: 0x838b2711 })) by (compute);
    assert(rounds(start(H0()), M, 45) == (Vars { a: 0x26628815, b: 0x9d4baf93, c: 0x17aa0dfe, d: 0xdf46652f, e: 0xa80f11f0, f: 0xfda24c2e, g: 0xdecd4715, h: 0x838b2711 }));
    rounds_step(start(H0()), M, 45);
    assert(K(45) == 0xd6990624) by (compute);
    assert(step((Vars { a: 0x26628815, b: 0x9d4baf93, c: 0x17aa0dfe, d: 0xdf46652f, e: 0xa80f11f0, f: 0xfda24c2e, g: 0xdecd4715, h: 0x838b2711 }), 0xd6990624, 0x840abf27) == (Vars { a: 0x72ab4b91, b: 0x26628815, c: 0x9d4baf93, d: 0x17aa0dfe, e: 0xb7755da1, f: 0xa80f11f0, g: 0xfda24c2e, h: 0xdecd4715 })) by (compute);
    assert(rounds(start(H0()), M, 46) == (Vars { a: 0x72ab4b91, b: 0x26628815, c: 0x9d4baf93, d: 0x17aa0dfe, e: 0xb7755da1, f: 0xa80f11f0, g: 0xfda24c2e, h: 0xdecd4715 }));
    rounds_step(start(H0()), M, 46);
    assert(K(46) == 0xf40e3585) by (compute);
    assert(step((Vars { a: 0x72ab4b91, b: 0x26628815, c: 0x9d4baf93, d: 0x17aa0dfe, e: 0xb7755da1, f: 0xa80f11f0, g: 0xfda24c2e, h: 0xdecd4715 }), 0xf40e3585, 0x7a290d5d) == (Vars { a: 0xa14c14b0, b: 0x72ab4b91, c: 0x26628815, d: 0x9d4baf93, e: 0xd57b94a9, f: 0xb7755da1, g: 0xa80f11f0, h: 0xfda24c2e })) by (compute);
    assert(rounds(start(H0()), M, 47) == (Vars { a: 0xa14c14b0, b: 0x72ab4b91, c: 0x26628815, d: 0x9d4baf93, e: 0xd57b94a9, f: 0xb7755da1, g: 0xa80f11f0, h: 0xfda24c2e }));
    rounds_step(start(H0()), M, 47);
    assert(K(47) == 0x106aa070) by (compute);
    assert(step((Vars { a: 0xa14c14b0, b: 0x72ab4b91, c: 0x26628815, d: 0x9d4baf93, e: 0xd57b94a9, f: 0xb7755da1, g: 0xa80f11f0, h: 0xfda24c2e }), 0x106aa070, 0x065c43da) == (Vars { a: 0x4172328d, b: 0xa14c14b0, c: 0x72ab4b91, d: 0x26628815, e: 0xfecf0bc6, f: 0xd57b94a9, g: 0xb7755da1, h: 0xa80f11f0 })) by (compute);
    assert(rounds(start(H0()), M, 48) == (Vars { a: 0x4172328d, b: 0xa14c14b0, c: 0x72ab4b91, d: 0x26628815, e: 0xfecf0bc6, f: 0xd57b94a9, g: 0xb7755da1, h: 0xa80f11f0 }));
}

proof fn abc_rounds_6(M: Seq<u32>)
    requires
        W(M, 48) == 0xfb3e89cb,
        W(M, 49) == 0xcc7617db,
        W(M, 50) == 0xb9e66c34,
        W(M, 51) == 0xa9993667,
        W(M, 52) == 0x84badedd,
        W(M, 53) == 0xc21462bc,
        W(M, 54) == 0x1487472c,
        W(M, 55) == 0xb20f7a99,
        rounds(start(H0()), M, 48) == (Vars { a: 0x4172328d, b: 0xa14c14b0, c: 0x72ab4b91, d: 0x26628815, e: 0xfecf0bc6, f: 0xd57b94a9, g: 0xb7755da1, h: 0xa80f11f0 }),
    ensures rounds(start(H0()), M, 56) == (Vars { a: 0x38cc9913, b: 0x3ec45cdb, c: 0xf5702fdb, d: 0x101fd28f, e: 0x54cb266b, f: 0xe50e1b4f, g: 0x9f4787c3, h: 0x529e7d00 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 48);
    assert(K(48) == 0x19a4c116) by (compute);
    assert(step((Vars { a: 0x4172328d, b: 0xa14c14b0, c: 0x72ab4b91, d: 0x26628815, e: 0xfecf0bc6, f: 0xd57b94a9, g: 0xb7755da1, h: 0xa80f11f0 }), 0x19a4c116, 0xfb3e89cb) == (Vars { a: 0x05757ceb, b: 0x4172328d, c: 0xa14c14b0, d: 0x72ab4b91, e: 0xbd714038, f: 0xfecf0bc6, g: 0xd57b94a9, h: 0xb7755da1 })) by (compute);
    assert(rounds(start(H0()), M, 49) == (Vars { a: 0x05757ceb, b: 0x4172328d, c: 0xa14c14b0, d: 0x72ab4b91, e: 0xbd714038, f: 0xfecf0bc6, g: 0xd57b94a9, h: 0xb7755da1 }));
    rounds_step(start(H0()), M, 49);
    assert(K(49) == 0x1e376c08) by (compute);
    assert(step((Vars { a: 0x05757ceb, b: 0x4172328d, c: 0xa14c14b0, d: 0x72ab4b91, e: 0xbd714038, f: 0xfecf0bc6, g: 0xd57b94a9, h: 0xb7755da1 }), 0x1e376c08, 0xcc7617db) == (Vars { a: 0xf11bfaa8, b: 0x05757ceb, c: 0x4172328d, d: 0xa14c14b0, e: 0x6e5c390c, f: 0xbd714038, g: 0xfecf0bc6, h: 0xd57b94a9 })) by (compute);
    assert(rounds(start(H0()), M, 50) == (Vars { a: 0xf11bfaa8, b: 0x05757ceb, c: 0x4172328d, d: 0xa14c14b0, e: 0x6e5c390c, f: 0xbd714038, g: 0xfecf0bc6, h: 0xd57b94a9 }));
    rounds_step(start(H0()), M, 50);
    assert(K(50) == 0x2748774c) by (compute);
    assert(step((Vars { a: 0xf11bfaa8, b: 0x05757ceb, c: 0x4172328d, d: 0xa14c14b0, e: 0x6e5c390c, f: 0xbd714038, g: 0xfecf0bc6, h: 0xd57b94a9 }), 0x2748774c, 0xb9e66c34) == (Vars { a: 0x7a0508a1, b: 0xf11bfaa8, c: 0x05757ceb, d: 0x4172328d, e: 0x52f1ccf7, f: 0x6e5c390c, g: 0xbd714038, h: 0xfecf0bc6 })) by (compute);
    assert(rounds(start(H0()), M, 51) == (Vars { a: 0x7a0508a1, b: 0xf11bfaa8, c: 0x05757ceb, d: 0x4172328d, e: 0x52f1ccf7, f: 0x6e5c390c, g: 0xbd714038, h: 0xfecf0bc6 }));
    rounds_step(start(H0()), M, 51);
    assert(K(51) == 0x34b0bcb5) by (compute);
    assert(step((Vars { a: 0x7a0508a1, b: 0xf11bfaa8, c: 0x05757ceb, d: 0x4172328d, e: 0x52f1ccf7, f: 0x6e5c390c, g: 0xbd714038, h: 0xfecf0bc6 }), 0x34b0bcb5, 0xa9993667) == (Vars { a: 0x886e7a22, b: 0x7a0508a1, c: 0xf11bfaa8, d: 0x05757ceb, e: 0x49231c1e, f: 0x52f1ccf7, g: 0x6e5c390c, h: 0xbd714038 })) by (compute);
    assert(rounds(start(H0()), M, 52) == (Vars { a: 0x886e7a22, b: 0x7a0508a1, c: 0xf11bfaa8, d: 0x05757ceb, e: 0x49231c1e, f: 0x52f1ccf7, g: 0x6e5c390c, h: 0xbd714038 }));
    rounds_step(start(H0()), M, 52);
    assert(K(52) == 0x391c0cb3) by (compute);
    assert(step((Vars { a: 0x886e7a22, b: 0x7a0508a1, c: 0xf11bfaa8, d: 0x05757ceb, e: 0x49231c1e, f: 0x52f1ccf7, g: 0x6e5c390c, h: 0xbd714038 }), 0x391c0cb3, 0x84badedd) == (Vars { a: 0x101fd28f, b: 0x886e7a22, c: 0x7a0508a1, d: 0xf11bfaa8, e: 0x529e7d00, f: 0x49231c1e, g: 0x52f1ccf7, h: 0x6e5c390c })) by (compute);
    assert(rounds(start(H0()), M, 53) == (Vars { a: 0x101fd28f, b: 0x886e7a22, c: 0x7a0508a1, d: 0xf11bfaa8, e: 0x529e7d00, f: 0x49231c1e, g: 0x52f1ccf7, h: 0x6e5c390c }));
    rounds_step(start(H0()), M, 53);
    assert(K(53) == 0x4ed8aa4a) by (compute);
    assert(step((Vars { a: 0x101fd28f, b: 0x886e7a22, c: 0x7a0508a1, d: 0xf11bfaa8, e: 0x529e7d00, f: 0x49231c1e, g: 0x52f1ccf7, h: 0x6e5c390c }), 0x4ed8aa4a, 0xc21462bc) == (Vars { a: 0xf5702fdb, b: 0x101fd28f, c: 0x886e7a22, d: 0x7a0508a1, e: 0x9f4787c3, f: 0x529e7d00, g: 0x49231c1e, h: 0x52f1ccf7 })) by (compute);
    assert(rounds(start(H0()), M, 54) == (Vars { a: 0xf5702fdb, b: 0x101fd28f, c: 0x886e7a22, d: 0x7a0508a1, e: 0x9f4787c3, f: 0x529e7d00, g: 0x49231c1e, h: 0x52f1ccf7 }));
    rounds_step(start(H0()), M, 54);
    assert(K(54) == 0x5b9cca4f) by (compute);
    assert(step((Vars { a: 0xf5702fdb, b: 0x101fd28f, c: 0x886e7a22, d: 0x7a0508a1, e: 0x9f4787c3, f: 0x529e7d00, g: 0x49231c1e, h: 0x52f1ccf7 }), 0x5b9cca4f, 0x1487472c) == (Vars { a: 0x3ec45cdb, b: 0xf5702fdb, c: 0x101fd28f, d: 0x886e7a22, e: 0xe50e1b4f, f: 0x9f4787c3, g: 0x529e7d00, h: 0x49231c1e })) by (compute);
    assert(rounds(start(H0()), M, 55) == (Vars { a: 0x3ec45cdb, b: 0xf5702fdb, c: 0x101fd28f, d: 0x886e7a22, e: 0xe50e1b4f, f: 0x9f4787c3, g: 0x529e7d00, h: 0x49231c1e }));
    rounds_step(start(H0()), M, 55);
    assert(K(55) == 0x682e6ff3) by (compute);
    assert(step((Vars { a: 0x3ec45cdb, b: 0xf5702fdb, c: 0x101fd28f, d: 0x886e7a22, e: 0xe50e1b4f, f: 0x9f4787c3, g: 0x529e7d00, h: 0x49231c1e }), 0x682e6ff3, 0xb20f7a99) == (Vars { a: 0x38cc9913, b: 0x3ec45cdb, c: 0xf5702fdb, d: 0x101fd28f, e: 0x54cb266b, f: 0xe50e1b4f, g: 0x9f4787c3, h: 0x529e7d00 })) by (compute);
    assert(rounds(start(H0()), M, 56) == (Vars { a: 0x38cc9913, b: 0x3ec45cdb, c: 0xf5702fdb, d: 0x101fd28f, e: 0x54cb266b, f: 0xe50e1b4f, g: 0x9f4787c3, h: 0x529e7d00 }));
}

proof fn abc_rounds_7(M: Seq<u32>)
    requires
        W(M, 56) == 0xef57b9cd,
        W(M, 57) == 0xebe6b238,
        W(M, 58) == 0x9fe3095e,
        W(M, 59) == 0x78bc8d4b,
        W(M, 60) == 0xa43fcf15,
        W(M, 61) == 0x668b2ff8,
        W(M, 62) == 0xeeaba2cc,
        W(M, 63) == 0x12b1edeb,
        rounds(start(H0()), M, 56) == (Vars { a: 0x38cc9913, b: 0x3ec45cdb, c: 0xf5702fdb, d: 0x101fd28f, e: 0x54cb266b, f: 0xe50e1b4f, g: 0x9f4787c3, h: 0x529e7d00 }),
    ensures rounds(start(H0()), M, 64) == (Vars { a: 0x506e3058, b: 0xd39a2165, c: 0x04d24d6c, d: 0xb85e2ce9, e: 0x5ef50f24, f: 0xfb121210, g: 0x948d25b6, h: 0x961f4894 }),
{
    hide(W);
    hide(rounds);
    rounds_step(start(H0()), M, 56);
    assert(K(56) == 0x748f82ee) by (compute);
    assert(step((Vars { a: 0x38cc9913, b: 0x3ec45cdb, c: 0xf5702fdb, d: 0x101fd28f, e: 0x54cb266b, f: 0xe50e1b4f, g: 0x9f4787c3, h: 0x529e7d00 }), 0x748f82ee, 0xef57b9cd) == (Vars { a: 0xfcd1887b, b: 0x38cc9913, c: 0x3ec45cdb, d: 0xf5702fdb, e: 0x9b5e906c, f: 0x54cb266b, g: 0xe50e1b4f, h: 0x9f4787c3 })) by (compute);
    assert(rounds(start(H0()), M, 57) == (Vars { a: 0xfcd1887b, b: 0x38cc9913, c: 0x3ec45cdb, d: 0xf5702fdb, e: 0x9b5e906c, f: 0x54cb266b, g: 0xe50e1b4f, h: 0x9f4787c3 }));
    rounds_step(start(H0()), M, 57);
    assert(K(57) == 0x78a5636f) by (compute);
    assert(step((Vars { a: 0xfcd1887b, b: 0x38cc9913, c: 0x3ec45cdb, d: 0xf5702fdb, e: 0x9b5e906c, f: 0x54cb266b, g: 0xe50e1b4f, h: 0x9f4787c3 }), 0x78a5636f, 0xebe6b238) == (Vars { a: 0xc062d46f, b: 0xfcd1887b, c: 0x38cc9913, d: 0x3ec45cdb, e: 0x7e44008e, f: 0x9b5e906c, g: 0x54cb266b, h: 0xe50e1b4f })) by (compute);
    assert(rounds(start(H0()), M, 58) == (Vars { a: 0xc062d46f, b: 0xfcd1887b, c: 0x38cc9913, d: 0x3ec45cdb, e: 0x7e44008e, f: 0x9b5e906c, g: 0x54cb266b, h: 0xe50e1b4f }));
    rounds_step(start(H0()), M, 58);
    assert(K(58) == 0x84c87814) by (compute);
    assert(step((Vars { a: 0xc062d46f, b: 0xfcd1887b, c: 0x38cc9913, d: 0x3ec45cdb, e: 0x7e44008e, f: 0x9b5e906c, g: 0x54cb266b, h: 0xe50e1b4f }), 0x84c87814, 0x9fe3095e) == (Vars { a: 0xffb70472, b: 0xc062d46f, c: 0xfcd1887b, d: 0x38cc9913, e: 0x6d83bfc6, f: 0x7e44008e, g: 0x9b5e906c, h: 0x54cb266b })) by (compute);
    assert(rounds(start(H0()), M, 59) == (Vars { a: 0xffb70472, b: 0xc062d46f, c: 0xfcd1887b, d: 0x38cc9913, e: 0x6d83bfc6, f: 0x7e44008e, g: 0x9b5e906c, h: 0x54cb266b }));
    rounds_step(start(H0()), M, 59);
    assert(K(59) == 0x8cc70208) by (compute);
    assert(step((Vars { a: 0xffb70472, b: 0xc062d46f, c: 0xfcd1887b, d: 0x38cc9913, e: 0x6d83bfc6, f: 0x7e44008e, g: 0x9b5e906c, h: 0x54cb266b }), 0x8cc70208, 0x78bc8d4b) == (Vars { a: 0xb6ae8fff, b: 0xffb70472, c: 0xc062d46f, d: 0xfcd1887b, e: 0xb21bad3d, f: 0x6d83bfc6, g: 0x7e44008e, h: 0x9b5e906c })) by (compute);
    assert(rounds(start(H0()), M, 60) == (Vars { a: 0xb6ae8fff, b: 0xffb70472, c: 0xc062d46f, d: 0xfcd1887b, e: 0xb21bad3d, f: 0x6d83bfc6, g: 0x7e44008e, h: 0x9b5e906c }));
    rounds_step(start(H0()), M, 60);
    assert(K(60) == 0x90befffa) by (compute);
    assert(step((Vars { a: 0xb6ae8fff, b: 0xffb70472, c: 0xc062d46f, d: 0xfcd1887b, e: 0xb21bad3d, f: 0x6d83bfc6, g: 0x7e44008e, h: 0x9b5e906c }), 0x90befffa, 0xa43fcf15) == (Vars { a: 0xb85e2ce9, b: 0xb6ae8fff, c: 0xffb70472, d: 0xc062d46f, e: 0x961f4894, f: 0xb21bad3d, g: 0x6d83bfc6, h: 0x7e44008e })) by (compute);
    assert(rounds(start(H0()), M, 61) == (Vars { a: 0xb85e2ce9, b: 0xb6ae8fff, c: 0xffb70472, d: 0xc062d46f, e: 0x961f4894, f: 0xb21bad3d, g: 0x6d83bfc6, h: 0x7e44008e }));
    rounds_step(start(H0()), M, 61);
    assert(K(61) == 0xa4506ceb) by (compute);
    assert(step((Vars { a: 0xb85e2ce9, b: 0xb6ae8fff, c: 0xffb70472, d: 0xc062d46f, e: 0x961f4894, f: 0xb21bad3d, g: 0x6d83bfc6, h: 0x7e44008e }), 0xa4506ceb, 0x668b2ff8) == (Vars { a: 0x04d24d6c, b: 0xb85e2ce9, c: 0xb6ae8fff, d: 0xffb70472, e: 0x948d25b6, f: 0x961f4894, g: 0xb21bad3d, h: 0x6d83bfc6 })) by (compute);
    assert(rounds(start(H0()), M, 62) == (Vars { a: 0x04d24d6c, b: 0xb85e2ce9, c: 0xb6ae8fff, d: 0xffb70472, e: 0x948d25b6, f: 0x961f4894, g: 0xb21bad3d, h: 0x6d83bfc6 }));
    rounds_step(start(H0()), M, 62);
    assert(K(62) == 0xbef9a3f7) by (compute);
    assert(step((Vars { a: 0x04d24d6c, b: 0xb85e2ce9, c: 0xb6ae8fff, d: 0xffb70472, e: 0x948d25b6, f: 0x961f4894, g: 0xb21bad3d, h: 0x6d83bfc6 }), 0xbef9a3f7, 0xeeaba2cc) == (Vars { a: 0xd39a2165, b: 0x04d24d6c, c: 0xb85e2ce9, d: 0xb6ae8fff, e: 0xfb121210, f: 0x948d25b6, g: 0x961f4894, h: 0xb21bad3d })) by (compute);
    assert(rounds(start(H0()), M, 63) == (Vars { a: 0xd39a2165, b: 0x04d24d6c, c: 0xb85e2ce9, d: 0xb6ae8fff, e: 0xfb121210, f: 0x948d25b6, g: 0x961f4894, h: 0xb21bad3d }));
    rounds_step(start(H0()), M, 63);
    assert(K(63) == 0xc67178f2) by (compute);
    assert(step((Vars { a: 0xd39a2165, b: 0x04d24d6c, c: 0xb85e2ce9, d: 0xb6ae8fff, e: 0xfb121210, f: 0x948d25b6, g: 0x961f4894, h: 0xb21bad3d }), 0xc67178f2, 0x12b1edeb) == (Vars { a: 0x506e3058, b: 0xd39a2165, c: 0x04d24d6c, d: 0xb85e2ce9, e: 0x5ef50f24, f: 0xfb121210, g: 0x948d25b6, h: 0x961f4894 })) by (compute);
    assert(rounds(start(H0()), M, 64) == (Vars { a: 0x506e3058, b: 0xd39a2165, c: 0x04d24d6c, d: 0xb85e2ce9, e: 0x5ef50f24, f: 0xfb121210, g: 0x948d25b6, h: 0x961f4894 }));
}

/// NIST's worked example for the one-block message "abc" (the bytes 0x61 0x62 0x63). Its published digest is
/// ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad. This checks the definitions above,
/// without RustCrypto's code. The asserts walk Verus's evaluator through the schedule and the 64 rounds one at a time.
pub proof fn nist_abc()
    ensures sha256(seq![0x61u8, 0x62, 0x63]) == seq![0xba7816bfu32, 0x8f01cfea, 0x414140de, 0x5dae2223,
                                                     0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad],
{
    hide(W);
    hide(rounds);
    hide(K);
    let M = seq![0x61626380u32, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000018];
    assert(blocks_of(fips_padded(seq![0x61u8, 0x62, 0x63], 24)) == seq![M]) by (compute);
    schedule_start(M, 0);
    schedule_start(M, 1);
    schedule_start(M, 2);
    schedule_start(M, 3);
    schedule_start(M, 4);
    schedule_start(M, 5);
    schedule_start(M, 6);
    schedule_start(M, 7);
    schedule_start(M, 8);
    schedule_start(M, 9);
    schedule_start(M, 10);
    schedule_start(M, 11);
    schedule_start(M, 12);
    schedule_start(M, 13);
    schedule_start(M, 14);
    schedule_start(M, 15);
    abc_schedule_0(M);
    abc_schedule_1(M);
    abc_schedule_2(M);
    abc_schedule_3(M);
    assert(start(H0()) == (Vars { a: 0x6a09e667, b: 0xbb67ae85, c: 0x3c6ef372, d: 0xa54ff53a, e: 0x510e527f, f: 0x9b05688c, g: 0x1f83d9ab, h: 0x5be0cd19 })) by (compute);
    rounds_none(start(H0()), M);
    abc_rounds_0(M);
    abc_rounds_1(M);
    abc_rounds_2(M);
    abc_rounds_3(M);
    abc_rounds_4(M);
    abc_rounds_5(M);
    abc_rounds_6(M);
    abc_rounds_7(M);
    assert(seq![0xba7816bfu32, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad] =~= hash_block(H0(), M)) by {
        assert(H0() == seq![0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]) by (compute);
        assert(seq![0xba7816bfu32, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad] == seq![add(0x506e3058, 0x6a09e667), add(0xd39a2165, 0xbb67ae85), add(0x04d24d6c, 0x3c6ef372), add(0xb85e2ce9, 0xa54ff53a), add(0x5ef50f24, 0x510e527f), add(0xfb121210, 0x9b05688c), add(0x948d25b6, 0x1f83d9ab), add(0x961f4894, 0x5be0cd19)]) by (compute);
    }
    assert(seq![M].drop_last() =~= seq![]);
    assert(hash_blocks(H0(), seq![M]) == hash_block(hash_blocks(H0(), seq![]), M));
    assert(sha256(seq![0x61u8, 0x62, 0x63]) == hash_block(H0(), M));
}

} // verus!
