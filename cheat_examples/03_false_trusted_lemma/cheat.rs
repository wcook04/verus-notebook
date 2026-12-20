// RustCrypto's SHA-2 padding, from block-buffer 0.12.0 (MIT or Apache-2.0).
// build.py copies the three function bodies from the published crate. Nobody retyped them.
use vstd::prelude::*;

verus! {

/// The length of the whole message in bits: 512 per earlier block plus 8 per buffered byte.
pub open spec fn message_bits(earlier_blocks: int, tail_bytes: int) -> int {
    512 * earlier_blocks + 8 * tail_bytes
}

/// The 8-byte big-endian encoding of n modulo 2^64.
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

/// Section 5.1.1 for byte-aligned messages: tail, 0x80, the least number of zero bytes, then bits in 8 bytes.
pub open spec fn fips_padded(tail: Seq<u8>, bits: int) -> Seq<u8> {
    tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + big_endian(bits)
}

/// The least n >= 0 for which tail_bytes + 1 + n + 8 is a multiple of 64.
pub open spec fn fewest_zeros(tail_bytes: int) -> int {
    (64 - (tail_bytes + 1 + 8) % 64) % 64
}

pub open spec fn zeros(n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| 0u8)
}

/// The concatenation of the blocks.
pub open spec fn joined(blocks: Seq<Seq<u8>>) -> Seq<u8>
    decreases blocks.len(),
{
    if blocks.len() == 0 { Seq::empty() } else { joined(blocks.drop_last()) + blocks.last() }
}

/// The elements of `after` from index `before.len()` onwards: the blocks passed since `before`.
pub open spec fn new_blocks(before: Seq<Seq<u8>>, after: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    after.skip(before.len() as int)
}

/// The zeros FIPS asks for: up to the 56th byte of this block, or of the next one.
#[verifier::external_body]
proof fn lemma_fewest_zeros(n: int)
    requires 0 <= n < 64,
    ensures fewest_zeros(n) == if n <= 56 { 55 - n } else { 119 - n },
{
}

/// One block or two, the pieces joined together are the same padded message.
proof fn joined_blocks_are_padded(tail: Seq<u8>, length: Seq<u8>, blocks: Seq<Seq<u8>>)
    requires
        tail.len() < 64,
        blocks =~= if tail.len() < 56 {
            seq![tail + seq![0x80u8] + zeros(55 - tail.len()) + length]
        } else {
            seq![tail + seq![0x80u8] + zeros(63 - tail.len()), zeros(56) + length]
        },
    ensures joined(blocks) == tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + length,
{
    reveal_with_fuel(joined, 3);
    lemma_fewest_zeros(tail.len() as int);
    if tail.len() < 56 {
        assert(blocks.drop_last() =~= seq![]);
    } else {
        assert(blocks.drop_last() =~= seq![blocks[0]]);
        assert(blocks.drop_last().drop_last() =~= seq![]);
        assert(zeros(63 - tail.len()) + zeros(56) =~= zeros(119 - tail.len()));
    }
    assert(joined(blocks) =~= tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + length);
}

/// Models RustCrypto's `compress` callback. `seen` is the sequence of blocks passed to `call`.
pub trait Compress {
    spec fn seen(&self) -> Seq<Seq<u8>>;

    fn call(&mut self, block: &[u8; 64])
        ensures final(self).seen() == old(self).seen().push(block@);
}

pub assume_specification[ u64::to_be_bytes ](x: u64) -> (bytes: [u8; 8])
    ensures bytes@ == big_endian(x as int);

pub assume_specification<T: Clone>[ <[T]>::fill ](slice: &mut [T], value: T)
    ensures
        final(slice)@.len() == old(slice)@.len(),
        forall|i: int| 0 <= i < old(slice)@.len() ==> cloned(value, #[trigger] final(slice)@[i]);

pub struct BS;
impl BS { pub const USIZE: usize = 64; }

pub struct Array<T, N>(core::marker::PhantomData<(T, N)>);
impl Array<u8, BS> {
    fn default() -> (r: [u8; 64])
        ensures r@ == zeros(64),
    { let r = [0u8; 64]; assert(r@ =~= zeros(64)); r }
}

/// RustCrypto's buffer. It reads its bytes and its position through unsafe code, which is assumed here and not checked.
#[verifier::external_body]
pub struct BlockBuffer { bytes: [u8; 64], position: usize }

impl BlockBuffer {
    /// The buffered bytes: message bytes not yet passed to the compression function.
    pub uninterp spec fn data(&self) -> Seq<u8>;

    #[verifier::external_body]
    fn get_pos(&self) -> (position: usize)
        ensures position == self.data().len(), position < 64,
    { self.position }

    #[verifier::external_body]
    fn get_data(&self) -> (data: &[u8])
        ensures data@ == self.data(), data@.len() < 64,
    { &self.bytes[..self.position] }

    #[verifier::external_body]
    fn reset(&mut self)
        ensures final(self).data().len() == 0,
    { self.position = 0; }

    fn size(&self) -> (n: usize)
        ensures n == 64,
    { BS::USIZE }

    /// The buffered bytes followed by zero bytes.
    fn pad_with_zeros(&mut self) -> (res: [u8; 64])
        ensures
            res@ == old(self).data() + zeros(64 - old(self).data().len()),
            final(self).data().len() == 0,
    {
        let mut res = Array::<u8, BS>::default();
        let data = self.get_data();
        res[..data.len()].copy_from_slice(data);
        proof { assert(res@ =~= old(self).data() + zeros(64 - old(self).data().len())); }
        self.reset();
        res
    }

    /// Passes the buffered bytes, `delim`, zero bytes and `suffix` to `compress`, as one 64-byte block or two.
    pub fn digest_pad(&mut self, delim: u8, suffix: &[u8], compress: &mut impl Compress)
        requires suffix@.len() == 8,
        ensures
            old(self).data().len() < 64,
            final(compress).seen() == old(compress).seen() + (if old(self).data().len() < 56 {
                seq![old(self).data() + seq![delim] + zeros(55 - old(self).data().len()) + suffix@]
            } else {
                seq![old(self).data() + seq![delim] + zeros(63 - old(self).data().len()), zeros(56) + suffix@]
            }),
            final(self).data().len() == 0,
    {
        assert!(suffix.len() <= BS::USIZE, "suffix is too long");
        let pos = self.get_pos();
        let mut buf = self.pad_with_zeros();
        buf[pos] = delim;

        let ghost tail = old(self).data();
        let ghost seen = old(compress).seen();
        proof { assert(buf@ =~= tail + seq![delim] + zeros(63 - tail.len())); }
        let n = self.size() - suffix.len();
        if self.size() - pos - 1 < suffix.len() {
            compress.call(&buf);
            buf.fill(0);
            buf[n..].copy_from_slice(suffix);
            compress.call(&buf);
        } else {
            buf[n..].copy_from_slice(suffix);
            compress.call(&buf);
        }
        proof {
            if tail.len() < 56 {
                assert(buf@ =~= tail + seq![delim] + zeros(55 - tail.len()) + suffix@);
                assert(compress.seen() =~= seen + seq![buf@]);
            } else {
                assert(buf@ =~= zeros(56) + suffix@);
                assert(compress.seen() =~= seen + seq![tail + seq![delim] + zeros(63 - tail.len()), buf@]);
            }
        }
        self.reset();
    }

    /// SHA-256 calls this last. The blocks it hands over, joined together, are the end of the message padded as FIPS says.
    pub fn len64_padding_be(&mut self, data_len: u64, compress: &mut impl Compress, Ghost(earlier_blocks): Ghost<int>)
        requires
            earlier_blocks >= 0,
            data_len == message_bits(earlier_blocks, old(self).data().len() as int),
        ensures
            joined(new_blocks(old(compress).seen(), final(compress).seen()))
                == fips_padded(old(self).data(), message_bits(earlier_blocks, old(self).data().len() as int)),
            final(compress).seen().take(old(compress).seen().len() as int) == old(compress).seen(),
    {
        hide(big_endian);
        self.digest_pad(0x80, &data_len.to_be_bytes(), compress);
        proof {
            let seen = old(compress).seen();
            joined_blocks_are_padded(old(self).data(), big_endian(data_len as int), new_blocks(seen, compress.seen()));
            assert(compress.seen().take(seen.len() as int) =~= seen);
        }
    }
}

} // verus!
