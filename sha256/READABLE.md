# Verus contracts a proptest reader can read

The exercise: take open-source cryptography, write its specification from NIST FIPS in English, verify it with Verus, then
build the tooling that makes the theorem statements read like a property test, in code.
Here the code is RustCrypto's SHA-256 (sha2 0.11.0 and block-buffer 0.12.0), the standard is FIPS 180-4 and the tooling
is one Rust macro.

| File | What it is |
|---|---|
| [readable.rs](readable.rs) | The macro, `property!` |
| [sha256.rs](sha256.rs) | The whole proof in one file, from the buffered bytes to the 32 digest bytes. Written by build.py |
| [build.py](build.py) | Runs padding_build.py and compress/build.py, cuts their output into items, keeps each once and orders them beside the standard. `--check` runs Verus, every planted bug and the fips.json check |
| [abc.rs](abc.rs) | NIST's "abc" example, checked against the same definitions as sha256.rs (build.py writes both and checks the text is identical) |
| [padding.rs](padding.rs), [padding_build.py](padding_build.py) | The byte-oriented padding proof on its own |
| [padding_bits.rs](padding_bits.rs) | The bit-level definition in section 5.1.1, the two minimality proofs and the proof relating bits to bytes. The generator includes this source in both sha256.rs and abc.rs |
| [evidence.py](../evidence.py) | Records the planted bugs and known answers in `evidence.json` under the exact SHA-256 source digest. When the published crates have been fetched it also records the concrete runs |
| [fips.json](fips.json) | The FIPS 180-4 sentences that govern SHA-256 of whole bytes, with phrases linked to the definitions and clauses of sha256.rs |

## The final theorem

```rust
property! {
    /// sha2 block_api.rs, `finalize_variable_core`: pads the buffered bytes, processes the final one or two message blocks
    /// and writes the message digest to `out`. Called once, after every complete message block has been processed.
    /// `earlier` is a ghost parameter, erased from the compiled code: the message blocks `M(1)` to `M(n)` processed before
    /// this call, in order.
    #[verifier::spinoff_prover]
    impl Sha256VarCore
    fn finalize(&mut self, buffer: &mut BlockBuffer, out: &mut [u8; 32], ghost earlier: Seq<[u8; 64]>)

    on entry {
        "block_len: the block count in self.block_len on entry" => [let block_len = self.block_len],
        "state: `H(n)`: the view of self.state on entry" => [let state = self.state@],
        "message: M, the whole message: the concatenation of earlier followed by the buffered bytes"
            => [let message = joined(earlier.map_values(|b: [u8; 64]| b@)) + buffer.data()],
    }
    on return {
        "written: the view of out, 32 bytes, on return" => [let written = out@],
    }
    requires {
        "block_len_counts_earlier: block_len equals the length of earlier" => [block_len == earlier.len()],
        "state_is_hash_of_earlier: state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order"
            => [state == hash_blocks(H0(), words(earlier))],
        "message_under_2_64_bits: ℓ = 8 * message.len() is less than 2^64, the bound of section 6.2" => [8 * message.len() < 0x1_0000_0000_0000_0000],
    }
    ensures {
        "digest: written is the 256-bit message digest of message: `H_0(N) || … || H_7(N)` of section 6.2.2, as 32 bytes"
            => [written == digest(message)],
    }
    implementation { RustCrypto's body with the changes below, and proof hints }
}
```

For a message of whole bytes, `digest(message)` first pads the message (5.1.1) and parses the result (5.2.1).
Starting with H(0) from section 5.3.3, it processes each message block in order (6.2.2). The message digest is
`H_0(N) || … || H_7(N)`, each word encoded as four bytes in the big-endian convention of section 3.1.

The proof covers RustCrypto's compact backend and the final call. The caller establishes the three preconditions of
`finalize`, including the invariant in `state_is_hash_of_earlier`. The proof omits `update`, the count of complete
message blocks, the unrolled soft backend, SHA-NI and ARM implementations, and timing. It relies on Verus and on the
Rust compiler.

## What Verus trusts

The [Verus guide](https://verus-lang.github.io/verus/guide/tcb.html) describes how `--no-cheating` confines assumptions
to explicitly marked items. On Verus `0.2026.12.13.c2ee748`, removing each mark in turn from the 15 proposed items
left only the one on the `BlockBuffer` type dispensable. The generated notebook uses 14 marks.

| Mark | Items |
|---|---|
| `#[verus::trusted]` | Six `assume_specification` declarations for `u32::from_be_bytes`, `u32::to_be_bytes`, `u64::to_be_bytes`, `<[T; N]>::try_from`, `core::array::from_fn` and `<[T]>::fill` |
| `#[verus::trusted]` | Three `external_body` functions for block-buffer's unsafe code, `get_pos`, `get_data` and `reset` |
| `#[verus::trusted]` | The external type specification `ExTryFromSliceError` and the uninterpreted spec function `BlockBuffer::data` |
| `#[verus::trusted(spec)]` | The interfaces of `word`, `bytes_of` and `big_endian`, which the axiomatic specifications reference |

`BlockBuffer` remains an `external_body` type. Verus does not inspect its fields. The three `trusted(spec)` annotations
leave the function bodies subject to the ordinary checks. The narrower annotation on `BlockBuffer::data` caused
Verus to reject the declaration under `--no-cheating`.

Changes to RustCrypto's `finalize_variable_core`, each listed in build.py's FINALIZE_CHANGES:

| Upstream | Here | Why |
|---|---|---|
| `let bs = ..; let bit_len = 8 * (..);` | `let bit_len = self.message_length_in_bits(buffer);` | the same two lines, unchanged apart from `BS::U64`, are in `message_length_in_bits`, so their condition and result have named clauses |
| `buffer.len64_padding_be(bit_len, \|b\| compress256(&mut self.state, &[b.0]));` | a `Compressor` holds the state, `len64_padding_be` calls it, the state is moved back | the closure becomes an object that runs `compress` on the one block and records it, as in the padding proof. Verus cannot keep a mutable borrow of `self.state` inside another object, so the state is moved in and out |
| `for (chunk, v) in out.chunks_exact_mut(4).zip(self.state.iter())` | `for i in 0..8 { out[4 * i..4 * i + 4].copy_from_slice(..) }` | Verus does not support `chunks_exact_mut` or `zip`. The loop writes the same bytes to the same places |

The output is `[u8; 32]` in place of `Output<Self>`, and `buffer` is the `BlockBuffer` of the padding proof.

## A property, as a reader sees it

```rust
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
    implementation { RustCrypto's body, copied by padding_build.py, with proof hints }
}
```

Top to bottom: the signature, the values bound on entry and on return, the `requires` clauses and the `ensures`
clauses. Each binding and clause is `"key: label" => [...]`.

For comparison, the plain contract it replaces:

```rust
pub fn len64_padding_be(&mut self, data_len: u64, compress: &mut impl Compress, Ghost(earlier_blocks): Ghost<int>)
    requires
        earlier_blocks >= 0,
        data_len == message_bits(earlier_blocks, old(self).data().len() as int),
    ensures
        joined(new_blocks(old(compress).seen(), final(compress).seen()))
            == fips_padded(old(self).data(), message_bits(earlier_blocks, old(self).data().len() as int)),
        final(compress).seen().take(old(compress).seen().len() as int) == old(compress).seen(),
```

## What the macro does

- Each clause becomes its own `requires` or `ensures` obligation with its label as a Verus proof note. When a clause
  fails, Verus prints the label, and `--output-json` lists it under `failed_proof_notes`.
- In the two name sections, `self` and every `&mut` parameter mean their value on entry or on return.
  The macro writes Verus's `old(..)` and `final(..)`. They do not appear in the block. `requires` and `ensures` use the bound names.
- `ghost earlier: T` becomes Verus's `Ghost(earlier): Ghost<T>`. `mut block: T` is a mutable local copy, as in Rust.
- It also writes `mod name { precondition(..), postcondition(..) }`: the conjunction of each section's clauses, as a spec
  function of arbitrary entry and return values. The function's contract and the module come from the same tokens. A proof about the module is a proof
  about the contract. The two functions are `pub(crate)`, so a contract may name private fields.
- It works for free functions (no `impl Type` line) and for methods with `&mut self` or `&self`, with `impl Trait`,
  ghost, `&mut` and `mut` parameters, and with or without a return value. sha256.rs uses all of these.
- The section keywords were renamed on 17 December from `given` and `guarantees` to Verus's own `requires` and `ensures`.

## What Verus verified

The full `--no-cheating` run with Verus `0.2026.12.13.c2ee748` reported `60 verified, 0 errors` for `sha256.rs`
and `27 verified, 0 errors` for `abc.rs`. These are Verus's counts. A store object can account for several
obligations. Separate checks in `cheats.py` examine the specifications.

`fewest_zeros_is_least` establishes the least non-negative number z of zero bytes needed after 0x80.
`fewest_zero_bits_is_least` establishes minimality of k in section 5.1.1. For any byte sequence t,
`fips_padded_is_fips_padded_bits` proves k = 7 + 8z and proves that converting the padded bytes to bits
gives exactly `fips_padded_bits(bits(t))`. Both sides use `big_endian` for the 64-bit length. Section 6.2 bounds
the message length in bits by ℓ < 2^64, as required by `finalize`.

The following lemmas compare the named clauses with the closed forms from
[compress/template.rs](compress/template.rs) and the [block-buffer example](../examples/rustcrypto/template.rs).
Each row names the precondition or postcondition it covers.

| Lemma | States |
|---|---|
| `pad_with_zeros_equals_original` | `postcondition` (four clauses) equals the original `ensures` (two clauses) |
| `digest_pad_equals_original` | `precondition` equals the original `requires`; under it, `postcondition` (ten clauses) equals the original `ensures` (three clauses) |
| `len64_padding_be_equals_original` | `precondition` equals the original `requires`; `postcondition` (seven clauses) equals the original `ensures` (two clauses) and `after.len() >= before.len()` |
| `to_u32s_equals_original`, `compress_u32_equals_original`, `compress_equals_original` | `postcondition` equals the original `ensures` |
| `message_length_in_bits_equals_original` | `precondition` equals the original `requires` and `postcondition` equals the original `ensures` |

`starts_with(whole, start)` includes a length bound. A bare `whole.take(n) == start` would leave a gap when n
exceeds the length of `whole`. In the [pinned vstd source](https://github.com/verus-lang/verus/blob/c2ee7483d80a0141c54b29955b53c1b4f8774bf6/source/vstd/seq.rs#L1087-L1104),
`take` and `skip` both call `subrange`. Its `recommends` clause requires
`0 <= start_inclusive <= end_exclusive <= self.len()`. This is why the equivalence lemma for `len64_padding_be`
includes an extra conjunct.

The type invariant of `Compressor` states that `state` holds H(n) after processing the n message blocks recorded
in `arrays`, starting from H(0). The lemma `digest_of_earlier_and_padded_tail` connects this invariant to the
final hash value of the whole message.

## The planted bugs

`build.py --check` tests 25 edits to the code and four edits to the definitions. Each edit runs on a separate copy.
A clause is credited with rejecting an edit only when Verus names it in `failed_proof_notes`. A failure inside a
loop can precede the postcondition check. The table identifies where to look. The run-specific results are in
`evidence.json`.

| Bug | Where it fails |
|---|---|
| two blocks when one is enough | `digest_pad: one_block` |
| the wrong byte after the message (0x01) | `len64_padding_be: one_bit` |
| that byte never written | `digest_pad: delim_at_tail_len` |
| the first block never passed to `compress` | `digest_pad: two_blocks`, `digest_pad: delim_at_tail_len` |
| the second block not cleared | `digest_pad: zeros` |
| the length one byte early | `copy_from_slice`'s own precondition in `digest_pad`: the two slices differ in length, so Rust would panic |
| bit length counts bytes, not bits | `message_length_in_bits: length` |
| 9 bugs in the rounds and the schedule (compress/mutants.py) | inside `compress_u32`: the loop invariant that the working variables are `rounds(..)`, or the check that `w` is W t |
| only 63 rounds; missing final addition for H7 | inside `compress_u32`, at its last proof step |
| K0 or H(0) word 0 off by one in consts.rs | `K32` or `H256_256`, whose `ensures` clauses equate them with the constants of the standard |
| the block's words parsed in reverse order | inside `to_u32s`, at the check that each chunk is the right four bytes |
| finalize: the length passed in bytes, not bits | the `requires` clause `data_len_in_bits` of `len64_padding_be`, at the call in finalize |
| finalize: the earlier blocks taken in reverse order | the `requires` clause `state_is_hash_of_earlier` of `Compressor::new`, at the call in finalize |
| finalize: the output words written in reverse order | inside `finalize`, the loop invariant that the bytes written so far are the digest's |
| finalize: the state left as it was before the padding | inside `finalize`, the same loop invariant, before the loop |

The four edits to the FIPS definitions in compress/mutants.py are planted in abc.rs, and each breaks NIST's "abc"
example. A bug inside a loop fails at the loop invariant, which is the clause's statement for the part done so far;
Verus stops there and does not go on to the clause.

## Designs compared

1. **The first version's macro** (`named_property!`, December 15). It named clauses but left each one in raw Verus:
   `old(self).data().len() as int`, `@`, `=~=` and the `Ghost(..)` pattern in every clause. Rejected: a reader meets the
   same Verus notation in every line, and the entry and return values are not distinguished by position.
2. **Each clause as its own spec function**, `len64_padding_be::one_bit(..)`, called from the contract. This would make
   every clause an object Verus can name. Rejected: `macro_rules!` cannot turn the key inside a string into a function
   name, and the label format is fixed. The functions would need numbers instead of names. The failure would also point
   at a call with five arguments.
3. **An attribute macro**, `#[property(...)]` on an ordinary `fn`, with the clauses as attribute arguments. It reads
   well, but it needs a procedural-macro crate built for Verus's toolchain. padding.rs must stay one file that
   `verus --crate-type lib` checks. Rejected for that.
4. **Synonyms**: `before(self)` and `after(compress)` in place of `old(self)` and `final(compress)`. Rejected: a new
   word for the same notation, still repeated in every clause.
5. **Chosen**: values named once, in a section that says when they are read, with `self` written plainly. Clauses are
   then plain expressions over those names. The macro rewrites `self` and the `&mut` parameters, so `old`, `final`,
   `Ghost` and `=~=` never reach the reader. The cost is a token-by-token macro, which needs
   `#![recursion_limit = "1024"]`.

## What I could not make readable

- `as int` is still needed in a few names (`tail_len`, `earlier_blocks`): Verus will not pass a length
  (a `nat`) where an index (an `int`) is wanted. `@` sits only in names and in `block@`, `blocks@`, `suffix@`.
- `forall|i: int|` and `map_values(|b: [u8; 64]| b@)` stay. They are Rust closure syntax.
- `starts_with` and `ends_with` are helper names.
- When a clause fails, Verus prints the right label but points at a line inside the macro, with the property below it.
- The key in a name's label repeats the name (`"message: ..." => [let message = ...]`). `build.py --check` checks the binding and requires keys to be unique within a contract.
- The compression proof's hints (from compress/build.py) are asserts and loop invariants, so a bug in the rounds fails
  at a hint inside `compress_u32` before `next_hash_value` is reached.

## fips.json

The passages follow sections 3.1, 3.2, 4.1.2, 4.2.2, 5.1.1, 5.2.1, 5.3.3 and 6.2 in order.
`build.py --check` compares each passage with `fips.txt` and reports where the extraction moved sub- or superscripts.
Each phrase can link to an entire definition or to a named clause. A link records how the two correspond.
A note explains each relation except `defines`, where the note is optional. `order` places the objects beside
the relevant passages.

Dropped: section 2.2.2, a list of symbols whose operations 3.2 defines again or Rust's own operators write; and, because
no phrase in them is stated by sha256.rs and no later sentence needs them, 3.1-a, 3.1-b, 3.1-c
(hex digits), 3.1-g (the right-most hex digit), 3.1-i, 3.1-j, 3.1-k (a 64-bit integer as a pair of 32-bit words),
3.2-a, 3.2-c, 3.2-i, 3.2-m, 4.2.2-b (cube roots) and 5.3.3-b (square roots). Kept with no link, because the next
sentence needs them: 3.2-e, 3.2-f and 3.2-g.

## Run

    python3 build.py           # write sha256.rs and abc.rs (needs the network for crates.io)
    python3 build.py --check   # check docs, links, Verus proofs, edits and known answers

Set `VERUS` to the installed executable. To include trials of the published code, first run `python3 run/fetch.py`
to populate the offline Cargo fixture. The known-answer checks compare the definitions with expected digests for
nine messages. These finite checks complement the proof.

`VERUS` overrides the Verus binary (default `verus` on the PATH).
