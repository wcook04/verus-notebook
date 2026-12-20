use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::prelude::*;

verus! {

/// FIPS 180-4 §5.1.1, specialized to byte-aligned SHA-256 messages.
/// The earlier complete blocks contribute 512 bits apiece.
pub open spec fn message_bits(earlier_blocks: int, tail_bytes: int) -> int {
    512 * earlier_blocks + 8 * tail_bytes
}

/// A 64-bit length field written most-significant byte first.
pub open spec fn big_endian_length(bits: int) -> Seq<u8> {
    seq![
        ((bits / 0x0100_0000_0000_0000int) % 256) as u8,
        ((bits / 0x0001_0000_0000_0000int) % 256) as u8,
        ((bits / 0x0000_0100_0000_0000int) % 256) as u8,
        ((bits / 0x0000_0001_0000_0000int) % 256) as u8,
        ((bits / 0x0000_0000_0100_0000int) % 256) as u8,
        ((bits / 0x0000_0000_0001_0000int) % 256) as u8,
        ((bits / 0x0000_0000_0000_0100int) % 256) as u8,
        (bits % 256) as u8,
    ]
}

/// The first padding byte contains the required one bit and seven zeros.
/// All bytes before the final eight-byte length field are then zero.
pub open spec fn preserves_tail_and_marks_end(tail: Seq<u8>, final_bytes: Seq<u8>) -> bool {
    &&& tail.len() + 9 <= final_bytes.len()
    &&& final_bytes.take(tail.len() as int) =~= tail
    &&& final_bytes[tail.len() as int] == 0x80u8
    &&& forall|i: int| tail.len() < i < final_bytes.len() - 8 ==> final_bytes[i] == 0u8
}

pub open spec fn at_length_position(bit_position: int) -> bool {
    bit_position % 512 == 448
}

/// FIPS puts the length at bit 448 of a 512-bit block, using the fewest zeros.
pub open spec fn minimal_zero_padding(bit_length: int, zero_bits: int) -> bool {
    &&& 0 <= zero_bits < 512
    &&& at_length_position(bit_length + 1 + zero_bits)
    &&& forall|k: int| 0 <= k < zero_bits ==> !(#[trigger] at_length_position(bit_length + 1 + k))
}

pub open spec fn fips_final_blocks(earlier_blocks: int, tail: Seq<u8>, final_bytes: Seq<u8>) -> bool {
    let bits = message_bits(earlier_blocks, tail.len() as int);
    let zeros = 7 + 8 * (final_bytes.len() - tail.len() - 9);
    &&& tail.len() < 64
    &&& final_bytes.len() == if tail.len() < 56 { 64nat } else { 128nat }
    &&& preserves_tail_and_marks_end(tail, final_bytes)
    &&& final_bytes.skip(final_bytes.len() - 8) =~= big_endian_length(bits)
    &&& minimal_zero_padding(bits, zeros)
}

proof fn prove_minimal_padding(earlier_blocks: int, tail_bytes: int, end_bytes: int)
    requires
        0 <= earlier_blocks,
        0 <= tail_bytes < 64,
        end_bytes == if tail_bytes < 56 { 64int } else { 128int },
    ensures
        minimal_zero_padding(
            message_bits(earlier_blocks, tail_bytes),
            7 + 8 * (end_bytes - tail_bytes - 9),
        ),
{
    let bits = message_bits(earlier_blocks, tail_bytes);
    let zeros = 7 + 8 * (end_bytes - tail_bytes - 9);
    let blocks_before_length_block = earlier_blocks + if end_bytes == 64 { 0int } else { 1int };
    assert(0 <= zeros < 512);
    assert(bits + 1 + zeros == 512 * blocks_before_length_block + 448);
    lemma_fundamental_div_mod_converse_mod(
        bits + 1 + zeros, 512, blocks_before_length_block, 448,
    );
    assert forall|k: int| 0 <= k < zeros implies !(#[trigger] at_length_position(bits + 1 + k)) by {
        let difference = zeros - k;
        if difference <= 448 {
            lemma_fundamental_div_mod_converse_mod(
                bits + 1 + k, 512, blocks_before_length_block, 448 - difference,
            );
        } else {
            lemma_fundamental_div_mod_converse_mod(
                bits + 1 + k, 512, blocks_before_length_block - 1, 960 - difference,
            );
        }
    }
}

fn encode_digit(bit_length: u64, place: u64) -> (digit: u8)
    requires place > 0,
    ensures digit == ((bit_length as int / place as int) % 256) as u8,
{
    (bit_length / place % 256) as u8
}

fn encode_length(bit_length: u64) -> (bytes: [u8; 8])
    ensures bytes@ =~= big_endian_length(bit_length as int),
{
    [
        encode_digit(bit_length, 0x0100_0000_0000_0000),
        encode_digit(bit_length, 0x0001_0000_0000_0000),
        encode_digit(bit_length, 0x0000_0100_0000_0000),
        encode_digit(bit_length, 0x0000_0001_0000_0000),
        encode_digit(bit_length, 0x0000_0000_0100_0000),
        encode_digit(bit_length, 0x0000_0000_0001_0000),
        encode_digit(bit_length, 0x0000_0000_0000_0100),
        encode_digit(bit_length, 1),
    ]
}

}

// Lower each named clause to the corresponding Verus obligation with a proof note.
macro_rules! named_property {
    (impl $type:ident { $($property:tt)* }) => {
        named_property! { @lower [impl $type] $($property)* }
    };
    (
        @lower [$($container:tt)*]
        $visibility:vis fn $name:ident($($parameters:tt)*) -> ($($result:tt)*)
        given { $($given:tt => [$($premise:tt)+]),+ $(,)? }
        guarantees { $($guarantee:tt => [$($conclusion:tt)+]),+ $(,)? }
        implementation $body:tt
    ) => {
        named_property! {
            @emit [$($container)*]
            $visibility fn $name($($parameters)*) -> ($($result)*)
                requires $(#![verifier::proof_note($given)] $($premise)+,)+
                ensures $(#![verifier::proof_note($guarantee)] $($conclusion)+,)+
            $body
        }
    };
    (@emit [impl $type:ident] $($function:tt)*) => {
        verus! { impl $type { $($function)* } }
    };
    (@emit [] $($function:tt)*) => {
        verus! { $($function)* }
    };
    ($($property:tt)+) => {
        named_property! { @lower [] $($property)+ }
    };
}

// The length postcondition uses big_endian_length from the port. Its eight
// digits are explicit there, as are the modular arithmetic and minimality check.
named_property! {
pub fn make_final_blocks(earlier_blocks: u64, tail: &[u8]) -> (final_bytes: Vec<u8>)
given {
    "partial_final_block: the pending tail has fewer than 64 bytes"
        => [tail@.len() < 64],
    "length_field_capacity: the full original bit length fits in 64 bits"
        => [message_bits(earlier_blocks as int, tail@.len() as int) <= u64::MAX as int],
}
guarantees {
    "final_block_count: return 64 bytes through a 55-byte tail and 128 bytes thereafter"
        => [final_bytes@.len() == if tail@.len() < 56 { 64nat } else { 128nat }],
    "tail_preserved: the output starts with every original pending byte in order"
        => [final_bytes@.take(tail@.len() as int) =~= tail@],
    "delimiter: the byte immediately after the tail is 0x80"
        => [final_bytes@[tail@.len() as int] == 0x80u8],
    "zero_fill: every byte after the delimiter and before the length field is zero"
        => [forall|i: int| tail@.len() < i < final_bytes@.len() - 8 ==> final_bytes@[i] == 0u8],
    "full_length_suffix: the final eight bytes encode the full original bit count, big-endian"
        => [final_bytes@.skip(final_bytes@.len() - 8) =~=
            big_endian_length(message_bits(earlier_blocks as int, tail@.len() as int))],
    "minimal_padding: the length starts at bit 448 modulo 512, with the fewest zero bits"
        => [minimal_zero_padding(message_bits(earlier_blocks as int, tail@.len() as int),
            7 + 8 * (final_bytes@.len() - tail@.len() - 9))],
    "fips_final_blocks: the port's original compound contract also holds"
        => [fips_final_blocks(earlier_blocks as int, tail@, final_bytes@)],
}
implementation {
    let pos = tail.len();
    let end = if 64 - pos - 1 < 8 { 128usize } else { 64usize };
    let length_start = end - 8;
    let bits = 512u64 * earlier_blocks + 8u64 * pos as u64;
    let encoded = encode_length(bits);

    let mut result = Vec::new();
    let mut i = 0usize;
    while i < pos
        invariant
            pos == tail@.len(),
            0 <= i <= pos,
            result@.len() == i,
            forall|j: int| 0 <= j < i ==> result@[j] == tail@[j],
        decreases pos - i,
    {
        result.push(tail[i]);
        i += 1;
    }
    result.push(0x80u8);
    i += 1;
    while i < length_start
        invariant
            pos == tail@.len(),
            pos + 1 <= i <= length_start,
            result@.len() == i,
            forall|j: int| 0 <= j < pos ==> result@[j] == tail@[j],
            result@[pos as int] == 0x80u8,
            forall|j: int| pos < j < i ==> result@[j] == 0u8,
        decreases length_start - i,
    {
        result.push(0);
        i += 1;
    }
    let mut digit = 0usize;
    while digit < 8
        invariant
            pos == tail@.len(),
            0 <= digit <= 8,
            pos < length_start,
            result@.len() == length_start + digit,
            forall|j: int| 0 <= j < pos ==> result@[j] == tail@[j],
            result@[pos as int] == 0x80u8,
            forall|j: int| pos < j < length_start ==> result@[j] == 0u8,
            forall|j: int| 0 <= j < digit ==> result@[length_start + j] == encoded@[j],
        decreases 8 - digit,
    {
        result.push(encoded[digit]);
        digit += 1;
    }
    proof {
        assert(result@.take(pos as int) =~= tail@);
        assert(result@.skip(length_start as int) =~= encoded@);
        prove_minimal_padding(earlier_blocks as int, pos as int, end as int);
    }
    result
}
}

verus! {
/// Any earlier blocks can be prefixed unchanged. The complete message is
/// preserved before its delimiter and the complete padded length is aligned.
pub proof fn earlier_blocks_are_unchanged(
    prefix: Seq<u8>, tail: Seq<u8>, final_bytes: Seq<u8>, earlier_blocks: int,
)
    requires
        0 <= earlier_blocks,
        prefix.len() == 64 * earlier_blocks,
        fips_final_blocks(earlier_blocks, tail, final_bytes),
    ensures
        (prefix + final_bytes).take(prefix.len() as int + tail.len() as int) =~= prefix + tail,
        (prefix + final_bytes).len() % 64 == 0,
{
    assert forall|i: int| 0 <= i < prefix.len() + tail.len()
        implies #[trigger] (prefix + final_bytes)[i] == (prefix + tail)[i] by {
        if i >= prefix.len() {
            assert(final_bytes.take(tail.len() as int)[i - prefix.len()] == tail[i - prefix.len()]);
        }
    }
    let total_blocks = earlier_blocks + if final_bytes.len() == 64 { 1int } else { 2int };
    lemma_fundamental_div_mod_converse_mod((prefix + final_bytes).len() as int, 64, total_blocks, 0);
}

/// These call sites guard the documented domain as well as the result shape.
pub fn boundary_calls(tail55: &[u8], tail56: &[u8], tail63: &[u8]) -> (sizes: (usize, usize, usize))
    requires tail55@.len() == 55, tail56@.len() == 56, tail63@.len() == 63,
    ensures sizes == (64usize, 128usize, 128usize),
{
    let one_block = make_final_blocks(0, tail55);
    let two_blocks = make_final_blocks(1, tail56);
    let largest_byte_aligned_message = make_final_blocks(0x007f_ffff_ffff_ffff, tail63);
    (one_block.len(), two_blocks.len(), largest_byte_aligned_message.len())
}

} // verus!

fn main() {}
