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
