# SHA-256 compression, RustCrypto sha2 0.11.0 against FIPS 180-4

`python3 build.py --check` writes `compress.rs` from `template.rs`, `../upstream/*.rs`, `../fips.txt` and the padding
template, then runs Verus: 0 errors. `python3 mutants.py` plants bugs one at a time (all rejected).

## What is proved

- `to_u32s` (soft.rs) returns `parse(block)`, the sixteen words of section 5.2.1.
- `compress_u32` (compact.rs) turns the state H into `hash_block(H, M)`: section 6.2.2 steps 1 to 4.
- `compress` (compact.rs) turns the state into `hash_blocks(H, blocks)`: every block, in order.
- `K32` and `H256_256` (consts.rs) equal K (4.2.2) and H(0) (5.3.3). build.py reads the FIPS values from `fips.txt`.
- The first two statements of `finalize_variable_core` (block_api.rs) give `message_bits(block_len, pos)` for every
  message under 2^64 bits.
- `hash_of_padded_blocks_is_sha256`: if the blocks, joined, are `fips_padded(message, 8 * len)`, then
  compressing from H(0) gives `sha256(message)`.
- `hash_of_earlier_and_last_is_sha256`: whole blocks as they arrive, then the blocks `len64_padding_be` hands over
  (its contract in `../../examples/rustcrypto/template.rs`, same `fips_padded`, `joined`, `message_bits`, copied
  word for word by build.py), give `sha256` of the whole message.
- `nist_abc`: `sha256("abc")` is NIST's digest ba7816bf ... f20015ad, proved from the spec functions alone
  (Verus `by (compute)`). Verus's evaluator cannot do 64 rounds in one call, so build.py splits it into one check per
  schedule word and per round; Python only proposes the intermediate values, and Verus checks each one.

## unroll.rs, the default soft backend

`python3 build_unroll.py --check` writes `unroll.rs` and runs Verus: 34 verified, 0 errors. `unroll.rs` is
`compress.rs` (without the "abc" example) with compact.rs's functions replaced by unroll.rs's `rk`, `compress_block`
and `compress`; its FIPS definitions, lemmas, `K32`, `to_u32s` and trusted contracts are the same text (build_unroll.py
takes them from build.py). `compress` has the same contract: `hash_blocks(old(state)@, words(blocks@))`.

- The script expands `repeat64!` as macro_rules does (`let i = N; { body };` for N = 0 to 63) after inserting the
  proof hints into the body once. Verus does not look inside macro arguments, so hints need the expansion.
- Executable changes: (1) `rk` reads `K32[i]` instead of `K32.as_ptr().add(i)` through `core::ptr::read` or
  `read_volatile` (chosen by `cfg_if!`); Verus cannot follow a raw pointer into a static, and upstream says the
  pointer read only steers code generation. (2) `super::to_u32s` became `to_u32s`. (3) `for block in blocks` became
  `for block in blocks.iter()` (the same iterator; this Verus release loops over `.iter()` only).
- `compress_block` is one straight-line function of 64 rounds. It carries `#[verifier::rlimit(30)]` (3 times the
  default): at the default it passed 4 of 6 runs. Splitting it would mean changing upstream's code, so the per-round
  reasoning is in lemmas instead (`code_round`, `schedule_word`, and `window`, which names the 16-word buffer's
  contents). The cost that remains is Z3 following the buffer's 48 updates back through earlier versions.
  With the limit, seeds 1, 3, 7, 42, 99, 1234 and the default all pass, in 17 to 31 seconds.
- Verus needs a bigger thread stack to parse 64 nested rounds; build_unroll.py sets `RUST_MIN_STACK` (512 MB).
- `mutants_unroll.py` plants 8 bugs in ../upstream/unroll.rs before expansion; Verus rejects each (the wrong K index by running out of its resource limit, the other 7 by a failed check).

## Planted bugs

`mutants.py`: 15 bugs in the upstream code and 4 edits to the FIPS definitions; Verus rejects all 19. Two code bugs
(63 rounds, no final addition for H7) are rejected by running out of its resource limit rather than by a failed
assertion: Verus still refuses them, but the message is less direct. All four spec edits break NIST's "abc" check.

## Changes to RustCrypto's executable code

1. soft.rs `to_u32s`: `block[4 * i..][..4].try_into().unwrap()` became `<[u8; 4]>::try_from(&block[4 * i..][..4]).unwrap()`.
   `try_into` is the standard blanket impl that calls `try_from`; this Verus release does not connect the blanket
   `try_into` to a contract on `try_from`.
2. soft.rs `to_u32s`: the closure `|i| {` gained `i: usize`, a named result `-> (w: u32)`, and `requires`/`ensures`.
   Same type, same code; Verus needs the annotations.
3. compact.rs `compress`: `super::to_u32s` became `to_u32s` (one file, no module tree). Its visibility
   `pub(in super::super)` became `pub`.
4. consts.rs `K32`: `static K32: [u32; 64] = [...]` became `exec static K32: [u32; 64] ensures ... { let k = [...]; k }`.
   `H256_256` likewise as an `exec const`. The array literals are copied unchanged.
5. block_api.rs: `Self::BlockSize::U64` became `BS::U64` (the typenum constant 64), and the two statements sit in
   a small method `message_length_in_bits` that returns `bit_len`, because `Sha256VarCore` and its buffer are modelled.

Everything else inserted is a proof hint (`proof { }`, `hide`, loop `invariant`, the loop label `it:`), which
Verus erases.

## Trusted without proof

- `assume_specification` (3): `u32::from_be_bytes` (first byte most significant);
  `<[T; N] as TryFrom<&[T]>>::try_from` (Ok exactly when the length is N, with the same elements);
  `core::array::from_fn` (element i is the closure's result for i). The last is exact for closures that do not
  change what they capture, as here; for a closure with changing state it would be too strong, so do not reuse it.
- `external_type_specification` + `external_body` on `core::array::TryFromSliceError` (an opaque error type).
- `external_body` on the model of the block buffer (`Buffer`, `get_pos`), as in the padding proof: its position is
  assumed to be the number of waiting message bytes and below 64. No upstream body is `external_body`.
- vstd's own specifications of `rotate_right`, `wrapping_add`, `>>`, slice range indexing and `Result::unwrap`;
  Verus, Z3 and rustc.
- No `assume` and no `admit` anywhere.

## Not covered

- Backends. Both soft backends are proved: `unroll.rs` (the default) and `compact.rs`. Not proved: the hardware
  backends that `compress256` picks on x86 and x86_64 (SHA-NI), aarch64 (sha2 instructions), loongarch and riscv,
  nor the dispatch in `sha256.rs` that chooses among them at compile or run time.
- Callers. `update_blocks` (block counting, `Array::cast_slice_to_core`), the digest crate's buffering that splits
  input into whole blocks and a tail, the closure in the finalizer that wraps each padding block, and the output loop
  writing the state with `to_be_bytes` are not verified. `hash_of_earlier_and_last_is_sha256` states what they must
  provide. `block_len` overflow in `update_blocks` is not examined.
- SHA-224 (`H256_224`, truncation) and the SHA-512 family.
- The padding proof and this file are separate Verus files; the join is by identical definitions, not one check.
