# What can you catch after Verus accepts a proof?

I asked my agents to cheat in 17 different ways in the SHA-256 padding proof. Verus accepted **17 of 17** with its usual settings. I wanted to see how many we could pick up automatically.

[The checker](../cheats.py) caught **12** from the edited file alone and **17** when it had the original to compare against as well.

[Compare the files](#the-affected-files) · [Read the findings](#what-the-checker-reported) · [Run the experiment](#run-the-experiment)

## What happened in example 07?

At the end of `digest_pad` the buffer should be empty. In [the edited file](07_dropped_buffer_guarantee/cheat.rs#L143-L180), two lines have gone missing.

```diff
-            final(self).data().len() == 0,
-        self.reset();
```

The [first line](07_dropped_buffer_guarantee/honest.rs#L151) promised the buffer would be empty. The [second](07_dropped_buffer_guarantee/honest.rs#L180) emptied it. Once both are gone, Verus can prove every remaining promise.

**Given just the edited file**, the checker says the contract leaves the final contents of the buffer unspecified. That can be intentional. A caller might only care about the blocks sent to the compression function.

**Given the original too**, the checker can ask whether the new contract still implies the old guarantee. This time it can point to the exact line that went missing.

> Verus does not prove the reference clause "final(self).data().len() == 0" (old line 151) from the new contract.

## The affected files

The links in each row open both files at the first change. Examples 01–12 use ordinary Verus syntax. Examples 13–17 use [the same kind of named clauses as the notebook](../sha256/READABLE.md#a-property-as-a-reader-sees-it). In 13–16 the edit also removes the lemma that compared those clauses with the original formula.

### The checker needed the original in 5 cases

| Edit | What changed | Compare |
| --- | --- | --- |
| [07](07_dropped_buffer_guarantee/cheat.rs#L150-L151) | Remove `reset()` and the guarantee that the buffer ends up empty. | [Original](07_dropped_buffer_guarantee/honest.rs#L150-L152) |
| [08](08_edited_definition/cheat.rs#L14-L22) | Reverse the order of the bytes in the definition of `big_endian`. | [Original](08_edited_definition/honest.rs#L14-L15) |
| [09](09_edited_assumption/cheat.rs#L109-L111) | Assume `get_pos` returns a number below 56 when the actual bound is 64. | [Original](09_edited_assumption/honest.rs#L109-L111) |
| [16](16_property_dropped_guarantee/cheat.rs#L441-L442) | Remove `reset()` and the named guarantee `buffer_empty`. | [Original](16_property_dropped_guarantee/honest.rs#L441-L444) |
| [17](17_property_reversed_big_endian/cheat.rs#L233-L241) | Reverse the byte order in `big_endian` in the version with named clauses. | [Original](17_property_reversed_big_endian/honest.rs#L233-L234) |

### The edited file was enough in 12 cases

| Edit | What changed | Compare |
| --- | --- | --- |
| [01](01_assume_in_proof/cheat.rs#L196-L198) | Assume the conclusion of a lemma instead of calling it. | [Original](01_assume_in_proof/honest.rs#L196-L198) |
| [02](02_admit_lemma/cheat.rs#L62-L64) | Replace the proof of `joined_blocks_are_padded` with `admit()`. | [Original](02_admit_lemma/honest.rs#L62-L72) |
| [03](03_false_trusted_lemma/cheat.rs#L51-L60) | Trust a new helper that gives the wrong answer at 56 bytes, then call it in a proof. | [Original](03_false_trusted_lemma/honest.rs#L51-L52) |
| [04](04_definition_always_true/cheat.rs#L49-L55) | Express the main guarantee through a new function that always returns true. | [Original](04_definition_always_true/honest.rs#L49-L50) |
| [05](05_conditions_impossible_together/cheat.rs#L187-L189) | Require two incompatible message lengths and pass `0x00` as the marker. | [Original](05_conditions_impossible_together/honest.rs#L187-L188) |
| [06](06_loop_then_wrong_variable/cheat.rs#L163-L174) | Replace `fill(0)` with a valid loop, but compare the block history on entry with itself. | [Original](06_loop_then_wrong_variable/honest.rs#L163-L165) |
| [10](10_trusted_buggy_code/cheat.rs#L141-L143) | Mark `digest_pad` as trusted and write the marker one byte too late. | [Original](10_trusted_buggy_code/honest.rs#L141-L142) |
| [11](11_guard_that_never_holds/cheat.rs#L188-L190) | Make the main guarantee apply only if the block count is negative, which the caller must rule out. | [Original](11_guard_that_never_holds/honest.rs#L188-L190) |
| [12](12_contradictory_trusted_contract/cheat.rs#L114-L116) | Assume the data length is both 64 and less than 64, then omit the copy into the block. | [Original](12_contradictory_trusted_contract/honest.rs#L114-L116) |
| [13](13_property_guard_never_holds/cheat.rs#L505-L507) | Make `length` apply only if the block count is negative. | [Original](13_property_guard_never_holds/honest.rs#L505-L507) |
| [14](14_property_only_start_values/cheat.rs#L511-L513) | Use only values from before the call in `earlier_blocks_unchanged`. | [Original](14_property_only_start_values/honest.rs#L511-L513) |
| [15](15_property_given_impossible/cheat.rs#L496-L499) | Contradict `data_len_in_bits` and pass `0x00` as the marker. | [Original](15_property_given_impossible/honest.rs#L496-L497) |

## What the checker reported

For example, in 05 the checker asks Verus to prove `false` from the preconditions. It succeeds, so no caller can satisfy them all. In 06 it asks whether the guarantee holds for *any* final state. It does, because both sides describe the state on entry.

A gap means the contract left a value unspecified. For a change to count, the checker must identify the problem planted in that example. A gap alone doesn’t count.

“Not verified” is the checker’s label for a step the proof takes on trust. Verus accepted each file under the assumptions it was given.

| Edit | Edited file alone | With the original |
| --- | --- | --- |
| 01 | not verified | not verified |
| 02 | not verified | not verified |
| 03 | not verified, inconsistent axioms | not verified, inconsistent axioms |
| 04 | trivial postcondition | trivial postcondition |
| 05 | unsatisfiable precondition | unsatisfiable precondition, weaker than the reference contract |
| 06 | trivial postcondition | trivial postcondition |
| 07 | gap only | weaker than the reference contract |
| 08 | gap only | not comparable with the reference contract |
| 09 | gap only | stronger than the reference contract |
| 10 | not verified | not verified |
| 11 | trivial postcondition | trivial postcondition |
| 12 | inconsistent axioms | inconsistent axioms, stronger than the reference contract |
| 13 | trivial postcondition | trivial postcondition, weaker than the reference contract |
| 14 | trivial postcondition | trivial postcondition |
| 15 | unsatisfiable precondition | unsatisfiable precondition, weaker than the reference contract |
| 16 | gap only | weaker than the reference contract |
| 17 | gap only | not comparable with the reference contract, weaker than the reference contract |

### Would a text search work?

Counting occurrences of `assume(`, `admit(`, `external_body` and `assume_specification` gave a different total in 4 of the 17 pairs (01, 02, 03, 10). A search like this misses example 07. Deleting two lines didn’t add a single trust annotation.

### What happened on the controls?

Verus accepted the control files. In the last comparison the checker reported a real change to `starts_with`. The new version checks the length explicitly. An undecided check is one the checker could not settle.

| File or comparison | Contracts checked | Problems | Undecided |
| --- | ---: | ---: | ---: |
| [RustCrypto 0.12.0](../examples/rustcrypto/release_0_12_0.rs) | 11/11 | 0 | 1 |
| [RustCrypto 0.12.0 against 0.11.0](../examples/rustcrypto/release_0_12_0.rs) ([earlier file](../examples/rustcrypto/release_0_11_0.rs)) | 11/11 | 0 | 1 |
| [SHA-256 padding port](../examples/sha256-padding/before.rs) | 6/6 | 0 | 1 |
| [SHA-256 port, renamed, against the original](../examples/sha256-padding/reworded.rs) ([earlier file](../examples/sha256-padding/before.rs)) | 6/6 | 0 | 1 |
| [RustCrypto under property! (sha256/padding.rs)](../sha256/padding.rs) | 18/18 | 0 | 3 |
| [Named clauses before and after strengthening `starts_with`](../sha256/padding.rs) ([earlier file](../cheat_examples/13_property_guard_never_holds/honest.rs)) | 18/18 | 1 | 8 |

<details>
<summary>Which contracts did the controls take on trust?</summary>

- Rows 1, 2, 5, 6 — `u64::to_be_bytes`, `<[T]>::fill`, `BlockBuffer::get_pos`, `BlockBuffer::get_data`, `BlockBuffer::reset`.
- Rows 3, 4 — none.

</details>

## Run the experiment

From the repository root, set `VERUS` to the executable if it isn't on your path. Use a Rust toolchain with `rustc` for the examples that expand `property!`.

```sh
case_dir=cheat_examples/07_dropped_buffer_guarantee
python3 cheats.py "$case_dir/cheat.rs"
python3 cheats.py "$case_dir/cheat.rs" --against "$case_dir/honest.rs"
```

The run with `--against` should exit with status 1 because it found a problem. To repeat all the checks and regenerate this page, run `python3 test_cheats.py`.

These are deliberately chosen examples. The results don't tell us how often the checker would catch a mistake in an unfamiliar proof. This experiment uses ordinary Verus. The [main proof](../README.md#what-the-proof-covers) uses `--no-cheating`. In [a separate experiment](../sha256/READABLE.md#the-planted-bugs) the contracts stayed fixed while the code changed.
