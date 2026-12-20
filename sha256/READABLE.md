# Reading the SHA-256 proof

[Padding](#a-property-as-a-reader-sees-it) · [The final call](#the-final-theorem) · [Assumptions](#what-verus-trusts) · [Run the checks](#run) · [Notebook](../README.md)

## A property, as a reader sees it

How can you tell whether the SHA-256 padding function adds **as few zeros as possible**?

SHA-256 processes messages in 64-byte blocks. The padding function, `len64_padding_be`, takes the last few bytes waiting in a buffer and fills out one or two blocks. [Section 5.1.1 of FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=18) specifies how to fill them.

Take the standard’s example, `abc`. The three letters take 3 bytes. The byte `0x80` marks the start of the padding. The last 8 bytes record the original message length, 24 bits. That accounts for 12 bytes. There’s room for **52 zero bytes** in one block, or **116** in two. How do we rule out 116?

### With `property!`

[Verus](https://verus-lang.github.io/verus/guide/requires_ensures.html) checks Rust functions against contracts. If the caller meets the preconditions (`requires`), the function must meet its postconditions (`ensures`) on return. Our Rust macro, `property!`, lets us give each condition a name and describe it in English. **Verus checks the expressions in brackets.** A reader checks whether the English captures their meaning.

Here are [two postconditions](sha256.rs#L1086-L1089) of `len64_padding_be`. The buffer holds `tail_len` bytes when the call starts. The function sends `padded.len()` bytes to the compression function, which updates the hash value one block at a time.

```rust
"zero_bytes_under_64: there are 0 to 63 bytes between 0x80 and the length field"
    => [0 <= padded.len() - (tail_len + 1 + 8) < 64],
"whole_blocks: padded consists of whole 64-byte blocks"
    => [padded.len() % 64 == 0],
```

- **`whole_blocks`** requires a multiple of 64 bytes. The `%` operator gives the remainder after division. For `abc`, a total of 64, 128 or 192 bytes leaves room for 52, 116 or 180 zero bytes.
- **`zero_bytes_under_64`** subtracts the size of the message tail, the marker and the length field from the total. The result must be between 0 and 63, so only **52** works.

These two clauses determine how many positions lie between the marker and the length field. A [third clause, `zeros`](sha256.rs#L1082-L1083), requires every one of those positions to contain `0x00`.

### Before the macro

Here’s how we first wrote the [postcondition for the same function](../examples/rustcrypto/release_0_12_0.rs#L184-L191) when adapting RustCrypto’s code for Verus.

```rust
joined(new_blocks(old(compress).seen(), final(compress).seen()))
    == fips_padded(old(self).data(), message_bits(earlier_blocks, old(self).data().len() as int)),
```

In words, join the blocks sent to the compression function during this call. Their bytes must equal the buffered part of the message with the prescribed padding.

`seen()` is a record of the blocks kept only for the proof. `old(compress)` and `final(compress)` let us compare that record on entry and on return. To find out how many zeros the formula permits, you have to open [`fips_padded`](sha256.rs#L393-L395) and then [`fewest_zeros`](sha256.rs#L371-L373). The named version puts the two conditions where a caller can read them.

### Why does the standard say 423?

The standard counts the zero **bits** between a single 1 bit and the length field. The byte `0x80` is `10000000` in binary, so seven of those zeros are already there. For `abc` the count is `k = 7 + 8 × 52 = 423`.

[The notebook screenshot](../docs/phrase.png) shows what happens when you select “k is the smallest, non-negative solution”. The two linked postconditions imply the minimum together. The [separate lemma](sha256.rs#L413-L421), a helper proof about the number of bits, states directly that every smaller non-negative value fails the equation.

### What if there’s one more byte than will fit?

| Bytes still in the buffer | Marker | Zero bytes | Length field | Bytes sent |
| ---: | ---: | ---: | ---: | ---: |
| 3 (`abc`) | 1 | 52 | 8 | 64 |
| 55 | 1 | 0 | 8 | 64 |
| 56 | 1 | 63 | 8 | 128 |

At 55 bytes the length fits exactly. One more byte of text pushes the length into a second block.

<details>
<summary>Read the full Verus contract before the macro</summary>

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

</details>

<details>
<summary>Read the same function with all seven named guarantees</summary>

This is the [source through the end of the `ensures` section](sha256.rs#L1054-L1092). The implementation follows it.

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
        "zero_bytes_under_64: there are 0 to 63 bytes between 0x80 and the length field"
            => [0 <= padded.len() - (tail_len + 1 + 8) < 64],
        "whole_blocks: padded consists of whole 64-byte blocks"
            => [padded.len() % 64 == 0],
        "earlier_blocks_unchanged: frame condition on the history: blocks_before is a prefix of blocks_after"
            => [starts_with(blocks_after, blocks_before)],
    }
```

</details>

The rewrite also makes a condition about the **history of blocks** explicit. If five blocks had already been recorded, at least five must still be recorded afterwards. The [comparison lemma](sha256.rs#L1561-L1566) shows that the seven postconditions together are equivalent to the earlier two plus this bound on the history. [Why the length of the history matters](#did-rewriting-the-contracts-change-them).

## The final theorem

After all the complete message blocks have been processed, `finalize` handles the remaining bytes. It has one [postcondition](sha256.rs#L1240-L1243).

```rust
"digest: written is the 256-bit message digest of message: `H_0(N) || … || H_7(N)` of section 6.2.2, as 32 bytes"
    => [written == digest(message)],
```

`digest(message)` is the result our mathematical definition of SHA-256 gives for this message. `written` means the 32 bytes in the output buffer on return. `message` includes all the blocks the caller has already processed, followed by the bytes still in the buffer. So the claim is about the digest of the **whole message**, even though the call only processes its last one or two padded blocks.

The proof covers messages made up of whole bytes. The caller has to establish three things on entry.

1. The block count is the number of complete blocks already processed.
2. The saved hash value H(n) is the result of processing exactly those n blocks, in order, starting from the initial hash value H(0).
3. The message length in bits is less than 2⁶⁴.

<details>
<summary>Read the bindings, preconditions and guarantee for finalize</summary>

The proof uses `earlier` to refer to the blocks the caller has already processed. The compiler erases this argument. Here is the [contract up to the implementation](sha256.rs#L1216-L1243).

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
```

</details>

The [definition of `digest`](sha256.rs#L591-L596) follows the standard from padding (§5.1.1) and parsing (§5.2.1) through the initial state (§5.3.3) and compression (§6.2.2). It writes each of the eight final words as four bytes, most significant byte first (§3.1).

We verified the compact software compression function, the padding and the final call, adapted from RustCrypto’s `sha2` 0.11.0 and `block-buffer` 0.12.0.

The proof assumes the caller established those three preconditions. It doesn’t cover [`update_blocks`](upstream/block_api.rs#L36-L42), input splitting, block counting, backend selection, the unrolled and hardware implementations, SHA-224, partial bytes or timing. A reader still has to compare the definitions with FIPS 180-4.

<details>
<summary>What changed in RustCrypto’s final call?</summary>

[`FINALIZE_CHANGES` in the builder](build.py) records three changes to `finalize_variable_core`.

1. The two lines that calculate the bit length moved into `message_length_in_bits` so the calculation could have its own contract. The helper uses the block size `BS::U64`.
2. A `Compressor` takes the place of the closure that updates `self.state`. It records each block for the proof. The code moves the state into the compressor and back out because Verus cannot keep the mutable borrow inside it.
3. An indexed loop writes the eight words into the same four-byte slices. This avoids `chunks_exact_mut` and `zip`, which this version of Verus cannot check.

The output type here is `[u8; 32]` and the buffer is the `BlockBuffer` model from the padding proof.

</details>

## What the macro does

In [`property!`](readable.rs), `on entry` and `on return` say when to read each value. `requires` says what the caller must supply. `ensures` says what the function promises in return.

Each quoted line gives a clause a name and explains it in English. **Verus checks the expression in brackets.** You can correct the English without changing what Verus proves. When Verus reports a named clause failure, the error message and `failed_proof_notes` in the JSON output include its label. An assertion or loop invariant can fail first.

The idea was to make the property as easy to pick out as it would be in a property test. The macro generates a Verus contract. It doesn't generate random inputs or a `proptest!` suite.

<details>
<summary>How the macro expands</summary>

- For `self` and mutable references, the two binding sections expand to `old(..)` and `final(..)`. A declaration such as `ghost earlier: T` becomes `Ghost(earlier): Ghost<T>`. A `mut` value parameter is a local mutable copy.
- The same tokens generate a module with `precondition` and `postcondition` functions. Each joins the corresponding clauses with “and”. The comparison lemmas can call them with arbitrary entry and return values. Both functions are `pub(crate)` so they can refer to private fields.
- The proof uses free functions and methods, including `&self`, `&mut self`, `impl Trait`, ghost and mutable parameters, with and without return values. Older examples use `given` and `guarantees` for `requires` and `ensures`.

</details>

## What Verus verified

With `--no-cheating`, Verus `0.2026.12.13.c2ee748` reported **60 verified, 0 errors** on [the proof](sha256.rs) and **27 verified, 0 errors** on [the separate `abc` example](abc.rs). A single function can account for several checks.

For the padding example there are three useful places to look.

- [`fewest_zeros_is_least`](sha256.rs#L399-L405) proves that no smaller number of whole zero bytes will do.
- [`fewest_zero_bits_is_least`](sha256.rs#L415-L421) makes the same claim about the number of bits in the standard. Its last line quantifies over every smaller non-negative candidate.
- [`fips_padded_is_fips_padded_bits`](sha256.rs#L462-L477) connects them. For any byte sequence, `k = 7 + 8z`, where `z` counts full zero bytes. The padded bytes, read as bits, agree with the bit definition. Both definitions use `big_endian` for the 64-bit length.

For the final call, the `Compressor` invariant ties its current hash state to the blocks it has recorded. [`digest_of_earlier_and_padded_tail`](sha256.rs#L1741-L1753) joins the earlier blocks and the newly padded tail to recover the digest of the whole message.

### Did rewriting the contracts change them?

There is a subtlety in the padding example. Suppose the old history had five blocks and the new one had only four. What should it mean to take the first five blocks of a four-block sequence? In [this version of vstd](https://github.com/verus-lang/verus/blob/c2ee7483d80a0141c54b29955b53c1b4f8774bf6/source/vstd/seq.rs#L1087-L1104), `take` uses `subrange`, which expects the end index to be within the sequence. Outside that range, the result of `take` is unspecified. `starts_with` checks the length explicitly.

<details>
<summary>Compare the named contracts with the original formulas</summary>

The original formulas come from the [compression template](compress/template.rs) and [buffer example](../examples/rustcrypto/template.rs).

| Lemma | States |
|---|---|
| `pad_with_zeros_equals_original` | `postcondition` (four clauses) equals the original `ensures` (two clauses) |
| `digest_pad_equals_original` | `precondition` equals the original `requires`. Under it, `postcondition` (ten clauses) equals the original `ensures` (three clauses) |
| `len64_padding_be_equals_original` | `precondition` equals the original `requires`. `postcondition` (seven clauses) equals the original `ensures` (two clauses) and `after.len() >= before.len()` |
| `to_u32s_equals_original`, `compress_u32_equals_original`, `compress_equals_original` | `postcondition` equals the original `ensures` |
| `message_length_in_bits_equals_original` | `precondition` equals the original `requires` and `postcondition` equals the original `ensures` |

</details>

## What Verus trusts

Some steps rely on a contract that Verus takes as given. For example, the proof can use the fact that `reset` sets the buffer length to zero without checking its implementation. [`--no-cheating`](https://verus-lang.github.io/verus/guide/tcb.html) restricts where the proof may introduce such assumptions. There are **14 explicit trust marks** here. The notebook lists **15 items** because it also shows the external `BlockBuffer` type. Removing the marks one at a time showed that Verus accepted the type without one.

| Mark | Items |
|---|---|
| `#[verus::trusted]` | Six `assume_specification` declarations for `u32::from_be_bytes`, `u32::to_be_bytes`, `u64::to_be_bytes`, `<[T; N]>::try_from`, `core::array::from_fn` and `<[T]>::fill` |
| `#[verus::trusted]` | Three `external_body` functions for block-buffer's unsafe code, `get_pos`, `get_data` and `reset` |
| `#[verus::trusted]` | The external type specification `ExTryFromSliceError` and the uninterpreted spec function `BlockBuffer::data` |
| `#[verus::trusted(spec)]` | The interfaces of `word`, `bytes_of` and `big_endian`, which the axiomatic specifications reference |

The model of `BlockBuffer` has fields for the bytes and the position. Verus relies on the contracts for the three methods that use unsafe code upstream. The three `trusted(spec)` marks leave the bodies subject to checking. Verus required a full trust mark on the uninterpreted `BlockBuffer::data`.

The proof also relies on Verus, vstd's library specifications, Z3 and the Rust compiler.

## The planted bugs

Two experiments ask different questions.

- **Will the proof catch a wrong implementation?** With the contracts held fixed, Verus rejected all 25 changes to the code. Four more changes to the definitions broke the separate `abc` example. The [recorded results](evidence.json) identify the checks that failed.
- **What if the proof or contract changes too?** Ordinary Verus accepted [17 deliberately altered padding proofs](../cheat_examples/results.md). In example 07 the buffer still ends up empty, but a caller can no longer deduce that from the contract. The earlier contract makes the missing guarantee visible.

<details>
<summary>Where the 25 implementation changes failed</summary>

The builder tries one edit per copy. It credits a named clause only if Verus includes it in `failed_proof_notes`. A loop invariant, an assertion or a callee's precondition can fail first.

| Bug | Where it fails |
|---|---|
| two blocks when one is enough | `digest_pad: one_block` |
| the wrong byte after the message (0x01) | `len64_padding_be: one_bit` |
| that byte never written | `digest_pad: delim_at_tail_len` |
| the first block never passed to `compress` | `digest_pad: two_blocks`, `digest_pad: delim_at_tail_len` |
| the second block not cleared | `digest_pad: zeros` |
| the length one byte early | `copy_from_slice`'s precondition in `digest_pad` fails because the slices have different lengths |
| the length counts bytes instead of bits | `message_length_in_bits: length` |
| 9 bugs in the rounds and the schedule (compress/mutants.py) | inside `compress_u32`: the loop invariant that the working variables are `rounds(..)`, or the check that `w` is W t |
| stopping after 63 rounds or omitting the last addition for H7 | inside `compress_u32`, at its last proof step |
| K0 or H(0) word 0 off by one in consts.rs | `K32` or `H256_256`, whose `ensures` clauses equate them with the constants of the standard |
| the block's words parsed in reverse order | inside `to_u32s`, at the check that each chunk is the right four bytes |
| finalize: the length passed in bytes | the `requires` clause `data_len_in_bits` of `len64_padding_be`, at the call in finalize |
| finalize: the earlier blocks taken in reverse order | the `requires` clause `state_is_hash_of_earlier` of `Compressor::new`, at the call in finalize |
| finalize: the output words written in reverse order | inside `finalize`, the loop invariant that the bytes written so far are the digest's |
| finalize: the state left as it was before the padding | inside `finalize`, the same loop invariant, before the loop |

The four edits to the definitions live in [`compress/mutants.py`](compress/mutants.py). The builder applies them to `abc.rs`.

</details>

## Designs compared

The useful change was giving a value a name **once**, at the point where it's read. Then the rest of the contract can just say `tail_len`. Adding labels alone left the reader working through `old(self).data().len() as int` each time. Calling it `before(self)` didn't help much either.

<details>
<summary>Why use a Rust macro?</summary>

Making every clause a separate spec function would give Verus something to name, but `macro_rules!` can't turn a key inside a string into a Rust identifier. A failure would point at a call with several arguments. An attribute macro would need a separate crate built for the Verus toolchain. The current version keeps the proof in one file that `verus --crate-type lib` can check. Processing the tokens this way requires `#![recursion_limit = "1024"]`.

</details>

## What I could not make readable

You still have to infer “smallest” from two clauses. The [lemma about bits](sha256.rs#L415-L421) says it directly. That's worth knowing if you want to review the contract without opening the notebook.

Some Verus notation remains even with the names in place.

- `tail.len() as int` converts the length to Verus’s mathematical integer type.
- `out@` views the output array as a mathematical sequence of bytes.
- In [`zeros`](sha256.rs#L1082-L1083), `forall|i: int|` means “for every integer index i”. The expression after `==>` must hold whenever the condition before it holds. Here, every byte between the marker and the length field must be zero.

You still have to look up helpers such as `starts_with` and `ends_with`.

When a clause fails, the label is usually more useful than the line number, which can point inside the macro. A mistake in a compression round can fail at an invariant inside `compress_u32` before Verus reaches `next_hash_value`.

## fips.json

[The annotations](fips.json) follow sections 3.1, 3.2, 4.1.2, 4.2.2, 5.1.1, 5.2.1, 5.3.3 and 6.2. Each link records how a phrase relates to a definition or clause. For example, “implied by” means the reader has to put facts together. The note explains why. A note is optional for “defines”.

[The builder](build.py) compares passages with [the extracted text](fips.txt), reports displaced subscripts and superscripts, checks that link targets exist and checks the clause labels and bindings. `order` places the code beside the relevant passages. These checks can't establish that a phrase has the intended mathematical meaning.

<details>
<summary>Which passages were left out?</summary>

Section 2.2.2 lists symbols covered by section 3.2 or Rust operators. The following passages have no counterpart in the proof and no later passage needs them.

- 3.1-a, b, c, g, i, j and k (hexadecimal notation and pairs of 32-bit words)
- 3.2-a, c, i and m
- 4.2.2-b and 5.3.3-b (cube and square roots)

The text keeps 3.2-e, f and g without links because the next sentence needs them.

</details>

## Run

From the repository root, with Verus on your path, you can check the committed proof directly.

```sh
verus --crate-type lib --no-cheating sha256/sha256.rs
verus --crate-type lib --no-cheating sha256/abc.rs
```

To rebuild the files and repeat the experiments, set `VERUS` to the executable if it isn't on your path. The build needs network access to crates.io. The first command is optional and adds concrete trials using the published crates.

```sh
python3 sha256/run/fetch.py
python3 sha256/build.py --check
```

[`build.py`](build.py) assembles the [byte padding proof](padding.rs), [bit proofs](padding_bits.rs) and [compression proof](compress/build.py). It checks that `abc.rs` and `sha256.rs` use identical definitions. [`evidence.py`](../evidence.py) records the changes, nine known answers and any concrete runs against the source digest in [`evidence.json`](evidence.json).

[Back to the notebook](../README.md) · [Run the 17 examples](../cheat_examples/results.md)
