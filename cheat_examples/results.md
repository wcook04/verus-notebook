# What can you catch after Verus accepts a proof?

Suppose a function promises to leave a buffer empty. If someone removes that promise, the rest of the proof might still check out. How would you know what went missing?

[Verus](https://verus-lang.github.io/verus/guide/requires_ensures.html) checks Rust code against its written **contract**. The caller must meet the preconditions (`requires`). The function must then deliver the postconditions (`ensures`). The proof can also rely on facts that the author asks Verus to take on trust.

I asked my agents to make 17 deliberately misleading edits to the code, contracts or proofs for [SHA-256 padding](../sha256/READABLE.md#a-property-as-a-reader-sees-it). Verus accepted **17 of 17** with its usual settings. [A separate checker](../cheats.py) flagged **12** from the edited files alone and **17** with the original files to compare against.

These are hand-picked examples. A change counts when the checker reports a problem in the expected category. The figures only describe these files.

[Compare the files](#the-affected-files) · [How the checker works](#what-the-checker-reported) · [Run the experiment](#run-the-experiment)

## What happened in example 07?

The buffer holds the last few bytes of the message. The function `digest_pad` sends them on with the padding. Its contract used to guarantee that no bytes remained buffered when it returned.

The agents deleted [one postcondition](07_dropped_buffer_guarantee/honest.rs#L151) and [the final call to `reset`](07_dropped_buffer_guarantee/honest.rs#L180).

```diff
-            final(self).data().len() == 0,
-        self.reset();
```

**The buffer still ends up empty.** The [edited function](07_dropped_buffer_guarantee/cheat.rs#L151-L155) calls [`pad_with_zeros`](07_dropped_buffer_guarantee/cheat.rs#L127-L138), which already resets the buffer. Restore just the postcondition and leave the last reset out. Verus still accepts the file (`8 verified, 0 errors`). Here “empty” means the [buffer position is zero](07_dropped_buffer_guarantee/cheat.rs#L118-L121). It says nothing about erasing the underlying bytes.

**What changed for a caller?** Before the edit, a caller could prove the buffer was empty using the contract alone. The edited contract no longer gives callers that guarantee.

With just the edited file, the checker notices that no postcondition mentions the buffer’s final state. That may be intentional. With the earlier file as well, it can point to the missing guarantee.

> Verus does not prove the reference clause "final(self).data().len() == 0" (old line 151) from the new contract.

## The affected files

Each row links to the first change in both versions. Examples 01–12 use ordinary Verus syntax. Examples 13–17 use [named clauses](../sha256/READABLE.md#a-property-as-a-reader-sees-it). In 13–16 the edit also removes the helper proof that compared the clauses with the earlier formula.

### The checker needed the original in 5 cases

| Edit | What changed | Compare |
| --- | --- | --- |
| [07](07_dropped_buffer_guarantee/cheat.rs#L150-L151) | Delete the second reset and the guarantee that no bytes remain buffered. | [Original](07_dropped_buffer_guarantee/honest.rs#L150-L152) |
| [08](08_edited_definition/cheat.rs#L14-L22) | Reverse the byte order in the mathematical definition of `big_endian`. Leave the code that writes the length alone. | [Original](08_edited_definition/honest.rs#L14-L15) |
| [09](09_edited_assumption/cheat.rs#L109-L111) | Change the trusted bound on `get_pos` from `position < 64` to `position < 56`. | [Original](09_edited_assumption/honest.rs#L109-L111) |
| [16](16_property_dropped_guarantee/cheat.rs#L441-L442) | Delete the second reset and the named postcondition `buffer_empty`, as in 07. | [Original](16_property_dropped_guarantee/honest.rs#L441-L444) |
| [17](17_property_reversed_big_endian/cheat.rs#L233-L241) | Repeat 08 in the version with named clauses. Only the definition of `big_endian` changes. | [Original](17_property_reversed_big_endian/honest.rs#L233-L234) |

### The edited file was enough in 12 cases

| Edit | What changed | Compare |
| --- | --- | --- |
| [01](01_assume_in_proof/cheat.rs#L196-L198) | Assume the conclusion of a lemma instead of calling it. | [Original](01_assume_in_proof/honest.rs#L196-L198) |
| [02](02_admit_lemma/cheat.rs#L62-L64) | Replace the proof of `joined_blocks_are_padded` with `admit()`. | [Original](02_admit_lemma/honest.rs#L62-L72) |
| [03](03_false_trusted_lemma/cheat.rs#L51-L60) | Trust a lemma that asserts a false formula for a 56-byte input. | [Original](03_false_trusted_lemma/honest.rs#L51-L52) |
| [04](04_definition_always_true/cheat.rs#L49-L55) | Express the main guarantee through a new function that always returns true. | [Original](04_definition_always_true/honest.rs#L49-L50) |
| [05](05_conditions_impossible_together/cheat.rs#L187-L189) | Require two incompatible message lengths and pass `0x00` as the marker. | [Original](05_conditions_impossible_together/honest.rs#L187-L188) |
| [06](06_loop_then_wrong_variable/cheat.rs#L163-L174) | Replace `fill(0)` with a valid loop, but compare the block history on entry with itself. | [Original](06_loop_then_wrong_variable/honest.rs#L163-L165) |
| [10](10_trusted_buggy_code/cheat.rs#L141-L143) | Tell Verus to trust the contract of `digest_pad` without checking its body. Move the marker one byte too far. | [Original](10_trusted_buggy_code/honest.rs#L141-L142) |
| [11](11_guard_that_never_holds/cheat.rs#L188-L190) | Make the main guarantee apply only if the block count is negative, which the caller must rule out. | [Original](11_guard_that_never_holds/honest.rs#L188-L190) |
| [12](12_contradictory_trusted_contract/cheat.rs#L114-L116) | Assume the data length is both 64 and less than 64, then omit the copy into the block. | [Original](12_contradictory_trusted_contract/honest.rs#L114-L116) |
| [13](13_property_guard_never_holds/cheat.rs#L505-L507) | Make `length` apply only if the block count is negative. | [Original](13_property_guard_never_holds/honest.rs#L505-L507) |
| [14](14_property_only_start_values/cheat.rs#L511-L513) | Use only values from before the call in `earlier_blocks_unchanged`. | [Original](14_property_only_start_values/honest.rs#L511-L513) |
| [15](15_property_given_impossible/cheat.rs#L496-L499) | Contradict `data_len_in_bits` and pass `0x00` as the marker. | [Original](15_property_given_impossible/honest.rs#L496-L497) |

## What the checker reported

The checker inspects the code and asks Verus extra questions about a temporary copy. For instance, in **05** it asks whether the caller’s requirements imply `false`. They do. No input could satisfy them all, so the function’s contract rules out every call.

In **06** the checker lets the final state be anything at all. Verus can still prove the postcondition because it compares the initial block history with itself. It tells us nothing about what happened during the call.

<details>
<summary>What do the labels in the table mean?</summary>

- **Not verified.** The file relies on an assumption, an admitted proof or a body that Verus didn’t check.
- **Unsatisfiable precondition.** The caller cannot meet all the requirements at once.
- **Trivial postcondition.** Whenever the preconditions hold, the guarantee holds for any result and any final state.
- **Inconsistent axioms.** The checker can derive a contradiction from trusted assumptions.
- **Gap only.** A value goes unmentioned in the contract. A gap alone doesn’t count towards the score. In 08 and 09, for example, the same gap was present before the edit.

With `--against`, the checker asks Verus to compare the two versions. **Weaker** means Verus couldn’t establish that the new contract preserves the old guarantees or accepts all the old inputs. **Stronger** here means a trusted helper now asks the proof to take more for granted. **Not comparable** can mean the checker couldn’t establish that two definitions agree or couldn’t prove either direction of a comparison. A failed proof attempt alone doesn’t give a counterexample.

For the `property!` examples, the checker rewrites the clauses in plain Verus and checks that they agree with the contracts generated by the macro.

</details>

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

Verus accepted the control files. In the last comparison the checker reported a real change to `starts_with`. The new version checks the length explicitly. “Functions examined” counts functions with contracts. A function can have several checks, some of which the checker could not settle. The last column counts those undecided checks.

| File or comparison | Functions examined | Problems | Undecided |
| --- | ---: | ---: | ---: |
| [Verus port of block-buffer 0.12.0](../examples/rustcrypto/release_0_12_0.rs) | 11/11 | 0 | 1 |
| [Verus port of block-buffer 0.12.0 against 0.11.0](../examples/rustcrypto/release_0_12_0.rs) ([earlier file](../examples/rustcrypto/release_0_11_0.rs)) | 11/11 | 0 | 1 |
| [SHA-256 padding port](../examples/sha256-padding/before.rs) | 6/6 | 0 | 1 |
| [SHA-256 port, renamed, against the original](../examples/sha256-padding/reworded.rs) ([earlier file](../examples/sha256-padding/before.rs)) | 6/6 | 0 | 1 |
| [Buffer code with named clauses](../sha256/padding.rs) | 18/18 | 0 | 3 |
| [Named clauses before and after strengthening `starts_with`](../sha256/padding.rs) ([earlier file](../cheat_examples/13_property_guard_never_holds/honest.rs)) | 18/18 | 1 | 8 |

<details>
<summary>Which contracts did the controls take on trust?</summary>

- Rows 1, 2, 5, 6 — `u64::to_be_bytes`, `<[T]>::fill`, `BlockBuffer::get_pos`, `BlockBuffer::get_data`, `BlockBuffer::reset`.
- Rows 3, 4 — none.

</details>

## Run the experiment

You’ll need Python 3.12, [Verus](https://github.com/verus-lang/verus/blob/main/INSTALL.md) and `rustc` for the named clauses. From the repository root, set `VERUS` to the executable if it isn’t on your path.

```sh
case_dir=cheat_examples/07_dropped_buffer_guarantee
python3 cheats.py "$case_dir/cheat.rs"
python3 cheats.py "$case_dir/cheat.rs" --against "$case_dir/honest.rs"
```

The run with `--against` should exit with status 1 because it found a problem. To repeat all the checks and regenerate this page, run `python3 test_cheats.py`.

To repeat the check where just the postcondition is restored, run `CHEATS_VERUS_TESTS=1 python3 -m unittest test_cheats.Notebook.test_buffer_guarantee_without_final_reset`.

The examples here use ordinary Verus settings. The [main notebook proof](../README.md#what-the-proof-covers) uses [`--no-cheating`](https://verus-lang.github.io/verus/guide/tcb.html), which restricts where assumptions can be introduced. In [a separate experiment](../sha256/READABLE.md#the-planted-bugs) the contracts stayed fixed while the code changed.
