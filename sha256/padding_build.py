#!/usr/bin/env python3
"""Write padding.rs: RustCrypto's SHA-256 padding from block-buffer 0.12.0, under contracts written with property!.

  padding_build.py           download block-buffer 0.12.0, check crates.io's checksum, write padding.rs
  padding_build.py --check   also run Verus on padding.rs, then on each bug planted by ../examples/rustcrypto/build.py,
                             and print the clause each bug fails

build.py joins padding.rs with the compression proof into sha256.rs. fips.json links to sha256.rs and build.py checks it.

The function bodies are copied by this script from the published crate, with the one change listed in build.py's CHANGES.
The checksum, the CHANGES and the BUGS are read from build.py itself, so the two scripts cannot disagree.
"""
import importlib.util, unicodedata, io, json, os, re, subprocess, sys, tarfile, tempfile, textwrap, urllib.request, hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUSTCRYPTO = HERE.parent / 'examples' / 'rustcrypto'
VERSION = '0.12.0'
VERUS = os.environ.get('VERUS', 'verus')

_spec = importlib.util.spec_from_file_location('rustcrypto_build', RUSTCRYPTO / 'build.py')
rustcrypto = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rustcrypto)

# Hints for the prover, placed before the given upstream line (None: at the end of the body). Verus erases them.
# Every hint is a call to a lemma with no precondition, so a hint can never fail: when the code is wrong, the
# obligation that fails is a clause of the contract, and Verus names it.
PROOF = {
    'pad_with_zeros': [('res\n', """proof {
    equal_if_equal_everywhere(res@.take(old(self).data().len() as int), old(self).data());
}""")],
    'digest_pad': [
        ('let n = self.size() - suffix.len();', """let ghost tail = old(self).data();
let ghost seen = old(compress).seen();"""),
        (None, """proof {
    let blocks = new_blocks(seen, compress.seen());
    let padded = joined(blocks);
    joined_two(blocks);
    equal_if_equal_everywhere(compress.seen(), seen + blocks);
    equal_if_equal_everywhere(padded.take(tail.len() as int), tail);
    equal_if_equal_everywhere(padded.skip(padded.len() - 8), suffix@);
}"""),
    ],
    'len64_padding_be': [('self.digest_pad(', 'hide(big_endian);'), (None, """proof {
    let seen = old(compress).seen();
    joined_two(new_blocks(seen, compress.seen()));
    equal_if_equal_everywhere(compress.seen().take(seen.len() as int), seen);
}""")],
}

HEADER = f"""// RustCrypto's SHA-2 padding, from block-buffer {VERSION} (MIT or Apache-2.0), under contracts written as named clauses.
// Written by padding_build.py. The three function bodies are copied from the published crate. Nobody retyped them.
// The contracts follow FIPS 180-4 section 5.1.1. build.py joins this file with the compression proof into sha256.rs.
#![recursion_limit = "1024"]
use vstd::prelude::*;

"""

HELPERS = """
/// Extensionality of Seq: equal lengths and equal elements at every index imply equality.
proof fn equal_if_equal_everywhere<A>(a: Seq<A>, b: Seq<A>)
    ensures (a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]) ==> a == b,
{
    if a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i] {
        assert(a =~= b);
    }
}

/// `start` is a prefix of `whole`.
pub open spec fn starts_with<A>(whole: Seq<A>, start: Seq<A>) -> bool {
    whole.len() >= start.len() && whole.take(start.len() as int) == start
}

/// `end` is a suffix of `whole` when `whole.len() >= end.len()`. Otherwise `Seq::skip` calls `Seq::subrange` outside
/// its `recommends` clause.
pub open spec fn ends_with<A>(whole: Seq<A>, end: Seq<A>) -> bool {
    whole.skip(whole.len() - end.len()) == end
}
"""

PROPERTIES = """
property! {
    /// Returns the buffered bytes zero-padded to one 64-byte block, and empties the buffer.
    impl BlockBuffer
    fn pad_with_zeros(&mut self) -> (res: [u8; 64])

    on entry {
        "buffered: the buffered bytes, self.data(), on entry" => [let buffered = self.data()],
    }
    on return {
        "block: the view of the returned array, 64 bytes" => [let block = res@],
        "remaining: the buffered bytes, self.data(), on return" => [let remaining = self.data()],
    }
    ensures {
        "at_most_64_buffered: at most 64 bytes are buffered on entry"
            => [buffered.len() <= 64],
        "buffered_is_prefix: buffered is a prefix of block"
            => [starts_with(block, buffered)],
        "zero_fill: every byte of block from index buffered.len() onwards is 0x00"
            => [forall|i: int| buffered.len() <= i < block.len() ==> block[i] == 0],
        "buffer_empty: the buffer is empty on return"
            => [remaining.len() == 0],
    }
    implementation @pad_with_zeros@
}

property! {
    /// Passes the buffered bytes, `delim`, zero bytes and `suffix` to `compress`, as one 64-byte block or two.
    impl BlockBuffer
    pub fn digest_pad(&mut self, delim: u8, suffix: &[u8], compress: &mut impl Compress)

    on entry {
        "tail: the buffered bytes, self.data(), on entry" => [let tail = self.data()],
        "tail_len: the length of tail in bytes" => [let tail_len = tail.len() as int],
        "suffix_bytes: the view of suffix, a Seq<u8>" => [let suffix_bytes = suffix@],
        "blocks_before: the history `compress.seen()` on entry: every block passed to compress before this call" => [let blocks_before = compress.seen()],
    }
    on return {
        "blocks_after: the history `compress.seen()` on return" => [let blocks_after = compress.seen()],
        "blocks: the blocks passed to compress during this call" => [let blocks = new_blocks(blocks_before, blocks_after)],
        "padded: the concatenation of blocks" => [let padded = joined(blocks)],
        "remaining: the buffered bytes, self.data(), on return" => [let remaining = self.data()],
    }
    requires {
        "suffix_len_is_8: suffix is 8 bytes long"
            => [suffix_bytes.len() == 8],
    }
    ensures {
        "tail_len_under_64: fewer than 64 bytes are buffered on entry"
            => [tail_len < 64],
        "earlier_blocks_unchanged: frame condition on the history: blocks_after is blocks_before followed by blocks"
            => [blocks_after == blocks_before + blocks],
        "one_block: if tail_len < 56, exactly one block is passed to compress"
            => [tail_len < 56 ==> blocks.len() == 1],
        "two_blocks: if tail_len >= 56, exactly two blocks are passed to compress"
            => [tail_len >= 56 ==> blocks.len() == 2],
        "whole_blocks: every element of blocks is 64 bytes long"
            => [forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64],
        "tail_is_prefix: tail is a prefix of padded"
            => [starts_with(padded, tail)],
        "delim_at_tail_len: the byte of padded at index tail_len is delim"
            => [padded[tail_len] == delim],
        "zeros: every byte of padded strictly between delim and the final 8 bytes is 0x00"
            => [forall|i: int| tail_len < i < padded.len() - 8 ==> padded[i] == 0],
        "suffix_is_suffix_of_padded: suffix_bytes is a suffix of padded"
            => [ends_with(padded, suffix_bytes)],
        "buffer_empty: the buffer is empty on return"
            => [remaining.len() == 0],
    }
    implementation @digest_pad@
}

property! {
    /// `finalize` calls this once, after every complete message block has been processed. Pads the buffered bytes as
    /// section 5.1.1 specifies and passes the result to `compress`.
    impl BlockBuffer
    pub fn len64_padding_be(&mut self, data_len: u64, compress: &mut impl Compress, ghost earlier_blocks: int)

    on entry {
        "tail: the buffered bytes, `self.data()`, on entry: the final incomplete block of the message" => [let tail = self.data()],
        "tail_len: the length of tail in bytes" => [let tail_len = tail.len() as int],
        "length_in_bits: ℓ, the length of the whole message in bits: 512 per message block already processed plus 8 per buffered byte"
            => [let length_in_bits = 512 * earlier_blocks + 8 * tail_len],
        "blocks_before: the history `compress.seen()` on entry: every block passed to compress before this call" => [let blocks_before = compress.seen()],
    }
    on return {
        "blocks_after: the history `compress.seen()` on return" => [let blocks_after = compress.seen()],
        "padded: the concatenation of the blocks passed to compress during this call" => [let padded = joined(new_blocks(blocks_before, blocks_after))],
    }
    requires {
        "earlier_blocks_non_negative: earlier_blocks is non-negative"
            => [earlier_blocks >= 0],
        "data_len_in_bits: data_len equals ℓ, length_in_bits"
            => [data_len == length_in_bits],
    }
    ensures {
        "tail_is_prefix: tail is a prefix of padded"
            => [starts_with(padded, tail)],
        "one_bit: the byte of padded at index tail_len is 0x80: the bit “1” of section 5.1.1 and the first seven of the k zero bits"
            => [padded[tail_len] == 0x80],
        "zeros: every byte of padded strictly between the 0x80 and the final 8 bytes is 0x00: the remaining zero bits"
            => [forall|i: int| tail_len < i < padded.len() - 8 ==> padded[i] == 0],
        "length: the final 8 bytes of padded are the 64-bit block equal to ℓ (section 5.1.1), most significant byte first"
            => [ends_with(padded, big_endian(length_in_bits))],
        "zero_bytes_under_64: the number of zero bytes after the 0x80 is at least 0 and less than 64"
            => [0 <= padded.len() - (tail_len + 1 + 8) < 64],
        "whole_blocks: the length of padded is a multiple of 64 bytes, 512 bits (section 5.1.1)"
            => [padded.len() % 64 == 0],
        "earlier_blocks_unchanged: frame condition on the history: blocks_before is a prefix of blocks_after"
            => [starts_with(blocks_after, blocks_before)],
    }
    implementation @len64_padding_be@
}
"""

# Each function's clauses, proved to say exactly what its original contract in ../examples/rustcrypto/template.rs said.
# @ORIGINAL ...@ is replaced by that contract, copied from template.rs, with old(self) written b0, final(self) b1,
# old(compress) c0 and final(compress) c1.
EQUIVALENCE = """
verus! {

/// Equivalence lemma: `pad_with_zeros::postcondition`, the conjunction of the named `ensures` clauses, equals the
/// closed form `res@ == b0.data() + zeros(64 - b0.data().len()) && b1.data().len() == 0`.
proof fn pad_with_zeros_equals_original(b0: BlockBuffer, b1: BlockBuffer, res: [u8; 64])
    ensures
        pad_with_zeros::postcondition((b0, b1), res) == (@ORIGINAL ensures pad_with_zeros@),
{
    let w = b0.data();
    assert(res@.len() == 64);
    if pad_with_zeros::postcondition((b0, b1), res) {
        assert(res@ =~= w + zeros(64 - w.len()));
    }
    if res@ == w + zeros(64 - w.len()) {
        assert(res@.take(w.len() as int) =~= w);
    }
}

/// Equivalence lemma: under the precondition, `digest_pad::postcondition` equals the closed form `c1.seen() ==
/// c0.seen() + digest_pad_blocks(..)` with fewer than 64 bytes buffered on entry and none on return.
proof fn digest_pad_equals_original<C: Compress>(b0: BlockBuffer, b1: BlockBuffer, c0: C, c1: C, delim: u8, suffix: &[u8])
    ensures
        digest_pad::precondition(b0, delim, suffix, c0) == (@ORIGINAL requires digest_pad@),
        digest_pad::precondition(b0, delim, suffix, c0) ==> (
            digest_pad::postcondition((b0, b1), delim, suffix, (c0, c1)) == (@ORIGINAL ensures digest_pad@)),
{
    let (t, s, before, after) = (b0.data(), suffix@, c0.seen(), c1.seen());
    if s.len() == 8 && t.len() < 64 {
        if after == before + digest_pad_blocks(t, delim, s) {
            original_blocks_imply_clauses(t, delim, s, before, after);
        }
        if digest_pad::postcondition((b0, b1), delim, suffix, (c0, c1)) {
            clauses_imply_original_blocks(t, delim, s, before, after);
        }
    }
}

/// The closed form of the blocks `digest_pad` passes to `compress`: the buffered bytes t, `delim`, zero bytes and the
/// 8-byte suffix s as one 64-byte block when t has fewer than 56 bytes, otherwise as two.
pub open spec fn digest_pad_blocks(t: Seq<u8>, delim: u8, s: Seq<u8>) -> Seq<Seq<u8>> {
    if t.len() < 56 {
        seq![t + seq![delim] + zeros(55 - t.len()) + s]
    } else {
        seq![t + seq![delim] + zeros(63 - t.len()), zeros(56) + s]
    }
}

/// One direction of `digest_pad_equals_original`: the closed form implies every named clause.
proof fn original_blocks_imply_clauses(t: Seq<u8>, delim: u8, s: Seq<u8>, before: Seq<Seq<u8>>, after: Seq<Seq<u8>>)
    requires s.len() == 8, t.len() < 64, after == before + digest_pad_blocks(t, delim, s),
    ensures ({
        let blocks = new_blocks(before, after);
        let padded = joined(blocks);
        &&& after == before + blocks
        &&& t.len() < 56 ==> blocks.len() == 1
        &&& t.len() >= 56 ==> blocks.len() == 2
        &&& forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64
        &&& starts_with(padded, t)
        &&& padded[t.len() as int] == delim
        &&& forall|i: int| t.len() < i < padded.len() - 8 ==> padded[i] == 0
        &&& ends_with(padded, s)
    }),
{
    let expected = digest_pad_blocks(t, delim, s);
    let blocks = new_blocks(before, after);
    assert(blocks =~= expected);
    let p = joined(expected);
    joined_two(expected);
    if t.len() < 56 {
        assert(p =~= t + seq![delim] + zeros(55 - t.len()) + s);
    } else {
        assert(p =~= t + seq![delim] + zeros(63 - t.len()) + zeros(56) + s);
    }
    assert(p.take(t.len() as int) =~= t);
    assert(p.skip(p.len() - 8) =~= s);
}

/// The other direction of `digest_pad_equals_original`: the named clauses imply the closed form.
proof fn clauses_imply_original_blocks(t: Seq<u8>, delim: u8, s: Seq<u8>, before: Seq<Seq<u8>>, after: Seq<Seq<u8>>)
    requires
        s.len() == 8,
        t.len() < 64,
        ({
            let blocks = new_blocks(before, after);
            let padded = joined(blocks);
            &&& after == before + blocks
            &&& t.len() < 56 ==> blocks.len() == 1
            &&& t.len() >= 56 ==> blocks.len() == 2
            &&& forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64
            &&& starts_with(padded, t)
            &&& padded[t.len() as int] == delim
            &&& forall|i: int| t.len() < i < padded.len() - 8 ==> padded[i] == 0
            &&& ends_with(padded, s)
        }),
    ensures after == before + digest_pad_blocks(t, delim, s),
{
    let expected = digest_pad_blocks(t, delim, s);
    let blocks = new_blocks(before, after);
    let p = joined(expected);
    let q = joined(blocks);
    joined_two(expected);
    joined_two(blocks);
    if t.len() < 56 {
        assert(p =~= t + seq![delim] + zeros(55 - t.len()) + s);
    } else {
        assert(p =~= t + seq![delim] + zeros(63 - t.len()) + zeros(56) + s);
    }
    assert(q.len() == p.len());
    assert forall|i: int| 0 <= i < q.len() implies q[i] == p[i] by {
        if i < t.len() {
            assert(q.take(t.len() as int)[i] == q[i]);
        } else if i >= q.len() - 8 {
            assert(q.skip(q.len() - 8)[i - (q.len() - 8)] == q[i]);
        }
    }
    assert(q =~= p);
    if t.len() >= 56 {
        assert(blocks[0] =~= q.take(64));
        assert(blocks[1] =~= q.skip(64));
        assert(expected[0] =~= p.take(64));
        assert(expected[1] =~= p.skip(64));
    }
    assert(blocks =~= expected);
}

/// For one or two 64-byte blocks, joined(blocks) is the first block followed by the second.
proof fn joined_two(blocks: Seq<Seq<u8>>)
    ensures
        blocks.len() == 1 ==> joined(blocks) == blocks[0],
        blocks.len() == 2 ==> joined(blocks) == blocks[0] + blocks[1],
{
    reveal_with_fuel(joined, 3);
    if blocks.len() == 1 {
        assert(blocks.drop_last() =~= seq![]);
        assert(joined(blocks) =~= blocks[0]);
    }
    if blocks.len() == 2 {
        assert(blocks.drop_last() =~= seq![blocks[0]]);
        assert(blocks.drop_last().drop_last() =~= seq![]);
        assert(joined(blocks) =~= blocks[0] + blocks[1]);
    }
}

/// Equivalence lemma: `len64_padding_be::postcondition` equals the closed form `joined(new_blocks(..)) ==
/// fips_padded(b0.data(), message_bits(..))` conjoined with `c0.seen()` being a prefix of `c1.seen()`. The prefix
/// includes a length bound. `Seq::take(n)` calls `Seq::subrange(0, n)`, which recommends `0 <= n <= self.len()`.
proof fn len64_padding_be_equals_original<C: Compress>(b0: BlockBuffer, b1: BlockBuffer, c0: C, c1: C, data_len: u64, earlier_blocks: int)
    ensures
        len64_padding_be::precondition(b0, data_len, c0, earlier_blocks) == (@ORIGINAL requires len64_padding_be@),
        len64_padding_be::postcondition((b0, b1), data_len, (c0, c1), earlier_blocks)
            == ((@ORIGINAL ensures len64_padding_be@) && c1.seen().len() >= c0.seen().len()),
{
    let m = b0.data();
    let n = m.len() as int;
    let bits = message_bits(earlier_blocks, n);
    let p = joined(new_blocks(c0.seen(), c1.seen()));
    let f = fips_padded(m, bits);
    let z = fewest_zeros(n);
    assert(0 <= z < 64 && (n + 1 + z + 8) % 64 == 0) by {
        assert(0 <= (n + 9) % 64 < 64);
    }
    assert(f.len() == n + 1 + z + 8);
    if p == f {
        assert(p.take(n) =~= m);
        assert(p.skip(p.len() - 8) =~= big_endian(bits));
    }
    if len64_padding_be::postcondition((b0, b1), data_len, (c0, c1), earlier_blocks) {
        let k = p.len() - (n + 9);
        assert(k == z) by {
            assert((n + 9 + k) % 64 == 0);
            assert((n + 9 + z) % 64 == 0);
        }
        assert forall|i: int| 0 <= i < p.len() implies p[i] == f[i] by {
            if i < n {
                assert(p.take(n)[i] == p[i]);
            } else if i >= p.len() - 8 {
                assert(p.skip(p.len() - 8)[i - (p.len() - 8)] == p[i]);
            }
        }
        assert(p =~= f);
    }
}

} // verus!
"""


def original_contract(template, name):
    """The requires and ensures of `name` in template.rs, each as a list of clauses."""
    start = template.index(f'fn {name}(')
    text = template[template.index('\n', start) + 1:template.index(f'@{name}@')]
    sections, current = {'requires': '', 'ensures': ''}, None
    for line in text.splitlines():
        word = line.strip().split(' ', 1)[0]
        if word in sections:
            current = word
            line = line.strip()[len(word):]
        if current:
            sections[current] += line + '\n'
    return {key: split_top(value) for key, value in sections.items()}


def split_top(text):
    parts, depth, item = [], 0, ''
    for ch in text:
        depth += ch in '([{'
        depth -= ch in ')]}'
        if ch == ',' and depth == 0:
            parts.append(item.strip()); item = ''
        else:
            item += ch
    if item.strip(): parts.append(item.strip())
    return [' '.join(part.split()) for part in parts]


def as_values(clause):
    for a, b in [('old(self)', 'b0'), ('final(self)', 'b1'), ('old(compress)', 'c0'), ('final(compress)', 'c1')]:
        clause = clause.replace(a, b)
    return clause


# The earlier RustCrypto example supplies the code and the closed forms. Both
# notebook generators use these annotations for its definitions and methods.
ANNOTATIONS = {
    'pub open spec fn message_bits(':
        'ℓ, the message length in bits (section 5.1.1): 512 for each message block already processed plus 8 for each buffered byte.',
    'pub open spec fn big_endian(':
        '`spec fn` in the trusted closure of `u64::to_be_bytes`. Section 5.1.1: "the 64-bit block that is equal to the number ℓ", as 8 bytes in the big-endian convention. n is reduced modulo 2^64.',
    'pub open spec fn fips_padded(':
        'Section 5.1.1 for a message of whole bytes: `tail`, the byte 0x80, `fewest_zeros` zero bytes, then `bits` as a 64-bit block. `tail` is the message or its final incomplete block, and `bits` is ℓ.',
    'pub open spec fn fewest_zeros(':
        'Section 5.1.1 in bytes: `(64 - (tail_bytes + 1 + 8) % 64) % 64`, the number z of zero bytes after 0x80. Lemma `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`.',
    'pub open spec fn zeros(':
        'For n >= 0, n bytes, each 0x00.',
    'pub open spec fn joined(':
        'The concatenation of a sequence of byte sequences, in order.',
    'pub open spec fn new_blocks(':
        'The elements of `after` from index `before.len()` onwards. When `before` is a prefix of `after`, these are the elements appended since `before`.',
    'pub trait Compress':
        "Specification of the `compress` callback that block-buffer's padding functions take. `seen` is a history variable: the sequence of blocks passed to `call` so far, in order.",
    '    spec fn seen(':
        'History variable. The sequence of blocks passed to `call` so far, in order.',
    '    fn call(':
        'Appends the view of the message block to the history `seen()`.',
    'pub struct BS;':
        'Block size of SHA-256 in bytes, represented as a type.',
    'pub struct Array<':
        'Model of block-buffer’s array type, specialised here to a message block of 64 bytes.',
    '    fn default(':
        'Returns a 64-byte array with every byte equal to zero.',
    '    fn size(':
        'Returns the number of bytes in a SHA-256 message block.',
    '    pub uninterp spec fn data(':
        '`uninterp spec fn`. The abstract value of the buffer is the bytes of the message received since the last complete block. The specifications of `get_pos`, `get_data` and `reset` constrain it.',
    'pub assume_specification[ u64::to_be_bytes ]':
        '`assume_specification` for `u64::to_be_bytes`: the result is the 8-byte big-endian encoding of x.',
    'pub assume_specification<T: Clone>[ <[T]>::fill ]':
        '`assume_specification` for `<[T]>::fill`: the length is unchanged and every element is a clone of `value` (`cloned`).',
    '#[verifier::external_body]\npub struct BlockBuffer':
        '`external_body` type. Verus does not see the fields of block-buffer’s `BlockBuffer`. The unsafe code that reads them is outside the proof.',
    '    #[verifier::external_body]\n    fn get_pos(':
        "`external_body`: block-buffer's `get_pos` returns the number of buffered bytes, which is less than 64. The body is not verified.",
    '    #[verifier::external_body]\n    fn get_data(':
        "`external_body`: block-buffer's `get_data` returns the buffered bytes as a slice of fewer than 64 bytes. The body is not verified.",
    '    #[verifier::external_body]\n    fn reset(':
        "`external_body`: block-buffer's `reset` leaves no buffered bytes. The body is not verified.",
}


def template_text():
    text = (RUSTCRYPTO / 'template.rs').read_text().replace('@VERSION@', VERSION)
    for signature, message in ANNOTATIONS.items():
        pos = text.index('\n' + signature) + 1
        start = pos
        while start and text[text.rfind('\n', 0, start - 1) + 1:start].lstrip().startswith('///'):
            start = text.rfind('\n', 0, start - 1) + 1
        prefix = re.match(' *', signature)[0] + '/// '
        lines = textwrap.wrap(message, 115, break_long_words=False, break_on_hyphens=False)
        comments = ''.join(prefix + line + '\n' for line in lines)
        # Verus treats uninterpreted functions as external bodies. The external_body
        # type itself needs no mark. Of the definitions only big_endian is referenced
        # in a trusted specification, and only its interface needs to be marked.
        if signature.startswith('pub open spec fn big_endian('):
            comments += '#[verus::trusted(spec)]\n'
        elif signature.startswith(('pub assume_specification', '    #[verifier::external_body]', '    pub uninterp')):
            comments += re.match(' *', signature)[0] + '#[verus::trusted]\n'
        text = text[:start] + comments + text[pos:]
    return rustcrypto.swap(text, 'impl BS { pub const USIZE: usize = 64; }', """impl BS {
    /// Section 5.2.1. A 512-bit message block occupies 64 bytes, as a `usize`.
    pub const USIZE: usize = 64;
}""")


def build(source):
    template = template_text()
    macro = (HERE / 'readable.rs').read_text()
    cut = template.index('    /// The buffered bytes followed by zero bytes.')
    definitions = template[template.index('verus! {'):cut].rstrip() + '\n}\n' + HELPERS + '\n} // verus!\n'
    out = HEADER + macro + '\n' + definitions + PROPERTIES + EQUIVALENCE
    for name in PROOF:
        text = rustcrypto.body(source, name)
        for a, b in rustcrypto.CHANGES: text = text.replace(a, b)
        for before, hint in PROOF[name]:
            assert before is None or text.count(before) == 1, before
            at = text.rindex('\n', 0, text.rindex('}') if before is None else text.index(before)) + 1
            text = text[:at] + textwrap.indent(hint, ' ' * 8) + '\n' + text[at:]
        assert out.count(f'@{name}@') == 1, name
        out = out.replace(f'@{name}@', text)
        contract = original_contract(template, name)
        for key in ('requires', 'ensures'):
            joined = ' && '.join(f'({as_values(c)})' for c in contract[key]) or 'true'
            out = out.replace(f'@ORIGINAL {key} {name}@', joined)
    assert '@' + 'ORIGINAL' not in out
    assert not re.search(r'\b(assume|admit)\s*\(', out), 'padding.rs must not assume or admit anything'
    return out


def download():
    checksum = rustcrypto.CRATES[VERSION]
    data = urllib.request.urlopen(f'https://static.crates.io/crates/block-buffer/block-buffer-{VERSION}.crate').read()
    assert hashlib.sha256(data).hexdigest() == checksum, VERSION
    return tarfile.open(fileobj=io.BytesIO(data)).extractfile(f'block-buffer-{VERSION}/src/lib.rs').read().decode()


def verus(text, name='padding.rs', *options):
    """Run Verus. Return counts and diagnostics together, including when checks run concurrently."""
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, name).write_text(text)
        run = subprocess.run([VERUS, '--crate-type', 'lib', '--output-json', '--time-expanded', *options, name], cwd=tmp,
                             capture_output=True, text=True)
    try:
        report = json.loads(run.stdout)
    except json.JSONDecodeError:
        raise SystemExit(run.stderr)
    failed = [f"{name.partition('::')[2] or name}: {note.split(':')[0]}"
              for name, details in report.get('func-details', {}).items() for note in details['failed_proof_notes']]
    others, lines = [], run.stderr.splitlines()
    for at, line in enumerate(lines):
        if line.startswith('error') and 'aborting' not in line:
            code = next((l.split('|', 1)[1].strip() for l in lines[at + 1:at + 6] if re.match(r'\s*\d+ \|', l)), '')
            item = f"{line[len('error: '):]}: {code.rstrip(';')}" if code else line
            if item not in others: others.append(item)
    smt = report.get('times-ms', {}).get('smt', {}).get('smt-run-module-times', [])
    functions = [f['def-path'] for m in smt for f in m.get('function-breakdown', []) if not f['success']]
    results = report['verification-results']
    verified = results.get('verified', 0)
    if 'errors' not in results:   # Verus stopped before verifying: the file does not compile
        return max(1, len(others)), failed, others or ['the file does not compile'], verified, functions
    return results['errors'] or int(run.returncode != 0), failed, others, verified, functions


def letters_and_digits(text):
    """What fips.txt keeps of a passage: letters and digits. Superscripts and subscripts become plain digits and
    letters. Other symbols (ℓ, ∧, ⊕, ≤, Σ ...) are dropped, because the text extraction dropped them too."""
    out = []
    for ch in text:
        if unicodedata.decomposition(ch).startswith(('<super>', '<sub>')):
            ch = unicodedata.normalize('NFKC', ch)
        if ch.isascii() and ch.isalnum():
            out.append(ch)
    return ''.join(out)


def main():
    text = build(download())
    (HERE / 'padding.rs').write_text(text)
    if '--check' not in sys.argv: return
    errors, failed, others, verified, _ = verus(text, 'padding.rs', '--no-cheating')
    print(f'Verus --no-cheating on padding.rs: {verified} verified, {errors} errors')
    if errors: sys.exit(1)
    for line in failed + others: print('   ', line)
    print('\nBugs planted by ../examples/rustcrypto/build.py, and the clause each one fails')
    for name, (a, b) in rustcrypto.BUGS.items():
        errors, failed, others, _, _ = verus(rustcrypto.swap(text, a, b), 'padding.rs', '--no-cheating')
        clauses = failed or [o for o in others if 'postcondition' not in o]
        print(f'  {name}: ' + ('; '.join(clauses) if errors else 'ACCEPTED'))


if __name__ == '__main__':
    main()
