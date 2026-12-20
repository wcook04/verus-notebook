# Terms for every sentence the notebook shows

The terms every stored annotation, doc comment and page label uses. `sha256/build.py --check` rejects the replaced words, and `agents.py` gives this file to the model with each question.

The reader knows Verus, SMT-based program verification and the SHA-2 standard. A sentence that names a thing by a word of this project, where Verus, FIPS 180-4 or the verification literature already has a word, reads to that reader as an error. This file fixes the word for each thing, gives its source, and gives the replacement for every sentence in the store that breaks a rule.

Sources, checked on 19 Dec 2026:

- **Verus**: the installed verifier, `Version: 0.2026.12.13.c2ee748`, its `--help`, its output on `sha256/sha256.rs`, and the Verus guide at `verus-lang.github.io/verus/guide/` (pages named in the tables).
- **FIPS 180-4**: `sha256/fips.txt`, sections 2.2, 3, 4.1.2, 4.2.2, 5 and 6.2.
- **Literature**: terms in common use in deductive program verification and cryptographic engineering. Used only where Verus and the standard have no word.

## 1. Rules

1. **A Verus thing takes Verus's word.** The keyword in code font when the keyword is the name (`spec fn`, `assume_specification`, `external_body`, `requires`, `ensures`), the guide's noun otherwise (precondition, postcondition, loop invariant, trigger, fuel).
2. **A thing from the standard takes the standard's word and symbol**, with the section: message block `M(i)`, hash value `H(i)`, message schedule `W_t`, working variables, message digest. Write symbols as `H(0)`, `H(i)`, `H(N)`, `M(i)`, `M_j(i)`, `W_t`, `K_t`, `ℓ`, `k`.
3. **A word from the cryptographic literature that the standard does not use** (compression function, round, round constant) is allowed once it has been tied to the standard's step, for example "round t: section 6.2.2, step 3, for one t".
4. **One clause, one proposition.** A clause label states the proposition its expression states, with the same names, and nothing else. A reason, a consequence or a caveat goes in a note (section 6), because Verus prints the label when the clause fails.
5. **A doc line states what the body is, or what a named lemma proves.** If the sentence claims a property (least, inverse, equivalent, unchanged), a lemma must prove it and the sentence names the lemma. Section 5 lists two doc lines that claim more than any lemma proves.
6. **Every annotation stands alone.** The store has no file order, and a view may show an item without its neighbours. No "the same statement", "below", "above", "the original".
7. **A trusted item says which Verus construct makes it trusted**, in its first words: `assume_specification`, `external_body`, `uninterp spec fn`, `external_type_specification`.
8. **Where the code restricts or changes what the standard says, the annotation says how**, with one of the relation words of section 6.
9. **Numbers and bounds are written as the expression writes them**: "less than 64", "0 <= t <= 63", never "small" or "in range".
10. Plain declarative sentences. No "says", "rests on", "follows", "sees", "absorbs", "talks about". No first person. No em dashes.

## 2. Verus terms

| Thing | Term to use | Source |
|---|---|---|
| The three modes | `spec`, `proof`, `exec`; "spec function", "proof function", "exec function" | guide, modes: "Every function in Verus is either a `spec` function, a `proof` function, or an `exec` function" |
| `spec` and `proof` code together | ghost code | guide, modes: "Both `spec` code and `proof` code are forms of ghost code" |
| `requires` | precondition, or "`requires` clause" | guide, requires_ensures |
| `ensures` | postcondition, or "`ensures` clause" | guide, requires_ensures |
| `requires` and `ensures` of one function together | contract. The guide says "specification"; this project keeps "the standard" for FIPS 180-4, so "contract" is unambiguous | literature (design by contract; function contracts in ACSL, Prusti, Creusot, Kani) |
| `x@` | the view of `x` (`x.view()`, vstd's `View` trait) | [Verus guide, the View trait](https://verus-lang.github.io/verus/guide/traits.html#the-view-trait) |
| `old(x)`, `final(x)` for `x: &mut T` | the value of `x` on entry, the value of `x` on return. Once, in the macro's doc: "on entry is `old(x)`, on return is `final(x)`" | guide, mutable-references: "the input value (via `old`) and the output value (via `final`)" |
| `Ghost<T>` parameter | ghost parameter, erased from the compiled code | guide, reference-var-modes |
| `=~=` | extensional equality | guide, extensional_equality: "the extensional equality operator `=~=`" |
| `open spec fn` / `closed spec fn` | body public / body hidden from other modules | guide, spec_functions |
| `#[verifier::opaque]`, `reveal`, `hide` | opaque: "the solver does not automatically reveal the definition". Use "opaque" only for this. A type whose fields Verus does not see is an "`external_body` type", never "opaque" | guide, reference-attributes, reference-reveal-hide |
| `uninterp spec fn` | uninterpreted spec function | [Verus guide, spec fn signature](https://verus-lang.github.io/verus/guide/reference-spec-signature.html#the-uninterp-specifier) |
| `assume_specification` | "`assume_specification` for `f`"; as a kind, "axiomatic specification". "Verus assumes that this specification holds without proof" | guide, reference-assume-specification and tcb |
| `#[verifier::external_body]` on an exec function | "`external_body` function": Verus trusts "that it correctly satisfies its specification" and does not read the body. As a kind, also an axiomatic specification | guide, reference-attributes and tcb |
| A contract Verus takes without proof, by either construct | trusted contract. This is the page's label for both; the item's own first words name the construct (rule 7) | guide, tcb: "axiomatic specification" covers both |
| `#[verifier::external_body]` on a struct | "`external_body` type": Verus does not see its fields | guide, tcb: such a type "does not introduce a new assumption per se" |
| `#[verifier::external_type_specification]` | external type specification | attribute name |
| `assume(..)`, `admit()` in a body | `assume` statement, `admit` | guide, tcb |
| Everything taken without proof | the trusted base; "trusted code"; marked `#[verus::trusted]` | guide, tcb: "the trusted base", "Code is untrusted by default" |
| The check that nothing else is assumed | `verus --no-cheating` | `--help`: "Do not allow assume, admit, verifier::external_body, and assume_specification; also reject options that skip or weaken checks" |
| `#[verifier::type_invariant]` | type invariant | guide: "Declares that a spec function is a type invariant for some datatype" |
| `invariant` on a loop | loop invariant | guide, while |
| `decreases` | `decreases` clause; termination | guide, reference-decreases. Exec functions with recursion or loops need one unless `exec_allows_no_decreases_clause` |
| How far a recursive spec function unfolds | fuel; "the default fuel is 1"; `reveal_with_fuel` | guide, recursion |
| `#[trigger]`, `#![trigger ..]`, chosen by Verus | trigger; "automatically chosen triggers" | guide, forall, multitriggers |
| `assert(..) by (bit_vector)`, `by (nonlinear_arith)`, `by (compute)` | the `bit_vector` solver mode, the `nonlinear_arith` prover mode, proof by computation | guide, bitvec, nonlinear, assert_by_compute |
| `#[verifier::spinoff_prover]` | "verified in a fresh SMT solver instance" | guide, reference-attributes |
| `#[verifier::rlimit(n)]`, `--rlimit` | rlimit, the solver's resource limit ("roughly in seconds", default 10) | `--help` |
| `#[verifier::proof_note("..")]` | proof note: "a string note" attached "to a requires/ensures clause" | guide, reference-attributes |
| Verus's verdict | "verified", in its line `verification results:: 60 verified, 0 errors`. Never "proved" for a function, never "passes" | Verus output |
| Verus's failure text | verbatim: "precondition not satisfied", "postcondition not satisfied", "assertion failed", "possible arithmetic underflow/overflow" | Verus output |
| A value outside a `recommends` clause | unspecified. "`Seq::take` is specified only when `0 <= n <= self.len()`" | [vstd at c2ee748](https://github.com/verus-lang/verus/blob/c2ee7483d80a0141c54b29955b53c1b4f8774bf6/source/vstd/seq.rs#L1087-L1104), via `subrange` |

## 3. Terms of FIPS 180-4

| Thing | Term to use | Section |
|---|---|---|
| The input | message `M`, of length `ℓ` bits | 2.2.1, 5.1.1 |
| The input after 5.1.1 | padded message | 5.1 |
| A 512-bit piece | message block `M(i)`; `N` blocks | 2.2.1, 5.2.1 |
| A 32-bit piece of a block | word `M_j(i)`, "the first 32 bits of message block i are denoted M_0(i)" | 5.2.1 |
| Splitting into blocks and words | parsing; "parsed into N 512-bit blocks" | 5.2.1 |
| Padding, parsing and setting `H(0)` | preprocessing | 5 |
| Steps 1 to 4 over all blocks | hash computation; blocks are "processed in order" | 6.2.2 |
| The eight words carried between blocks | hash value `H(i)`: "the ith hash value". `H(0)` is the initial hash value, `H(i)` for `0 < i < N` an intermediate hash value, `H(N)` the final hash value | 2.2.1, 6.2, 6.2.2 step 4 |
| The 256-bit output | message digest, `H_0(N) || H_1(N) || … || H_7(N)` | 6.2.2 |
| `W_0 … W_63` | message schedule; "the words of the message schedule" | 6.2 |
| `a … h` | working variables | 6.2 |
| `T1`, `T2` | temporary words | 6.2 |
| `K_0 … K_63` | "constant 32-bit words" `K_t` | 4.2.2 |
| `Ch`, `Maj`, `Σ0`, `Σ1`, `σ0`, `σ1` | the six logical functions; cite the equation, (4.2) to (4.7) | 4.1.2 |
| `ROTR`, `SHR` | "rotate right (circular right shift)", "right shift" | 3.2 |
| `+` on words | addition modulo 2^32 | 3.2, 6.2.2 |
| Byte order | the big-endian convention | 3.1 |

Words the standard does not use, and what to do with each:

| Word in the store now | Problem | Use |
|---|---|---|
| "absorbed" (`len64_padding_be`, `hash_of_earlier_and_last_is_sha256`) | the vocabulary of sponge functions (SHA-3). SHA-256 has no absorbing phase | "processed" (6.2.2) |
| "compress", "compression function" | literature and RustCrypto's function name, not in the standard | allowed after "section 6.2.2, steps 1 to 4, for one message block" |
| "round", "round constants" | literature | "round t: section 6.2.2, step 3, for one t"; the constants are "the constant words `K_t`" |
| "the hash value computed from H(0) over earlier" | no index, so it is unclear which hash value | "the hash value `H(n)` reached from the initial hash value `H(0)` by processing the `n` message blocks of `earlier` in order" |
| "tail", and `message` for the buffered bytes in `len64_padding_be` | two names for one thing, and one of them is the standard's name for the whole input | "the buffered bytes: the final incomplete block of the message". Rename the `let` in `len64_padding_be` from `message` to `tail` so both functions use one name |
| "byte-aligned message" | fine, define once | "a message of whole bytes (`ℓ` a multiple of 8)" |
| "digest" alone | the standard's term has two words | "message digest" |
| "state" for `H(i)` | RustCrypto's field name | "the hash value held in `state`" |
| "seen" | our name | keep the identifier; describe it as "a history variable: the sequence of blocks passed to `call` so far" |

## 4. Terms from the verification literature

For the kind of statement an item is, for the cheat checks, and for the Requirements view.

| Thing | Term |
|---|---|
| What `finalize`'s contract establishes | functional correctness of `finalize` with respect to the definition `digest`, under three preconditions |
| A precondition that carries what earlier calls established | an invariant of the streaming interface, assumed here as a precondition |
| A postcondition saying what did not change | frame condition |
| A `spec fn` recording past calls (`Compress::seen`) | history variable (ghost state) |
| An `uninterp spec fn` standing for hidden data (`BlockBuffer::data`) | abstract value of the type; its model |
| Two specifications proved to imply each other | equivalence lemma; "the conjunction of the clauses is equivalent to the closed form" |
| A single-equation postcondition (`res@ == a + zeros(..)`) | closed form |
| `f(A + B) == f(A) + f(B)` | `f` distributes over concatenation |
| `hash_blocks` | left fold of `hash_block` |
| Reordering additions | "by associativity and commutativity of addition modulo 2^32" |
| A lemma relating vstd's specification of a library function to a definition from the standard (`rotate_right_is_ROTR`) | bridge lemma: "vstd's specification of `u32::rotate_right` equals `ROTR`" |
| `false` provable from the `requires` clauses (cheats.py check 2) | unsatisfiable precondition. The check is a smoke test |
| An `ensures` clause provable with no body and an arbitrary result (check 3) | trivial postcondition: it holds for every result |
| `false` provable from the trusted specifications (check 4) | inconsistent axioms |
| An output or `&mut` parameter no clause mentions (check 5) | underspecified: the contract leaves the value unconstrained |
| Clause-by-clause comparison with an earlier contract (check 6) | the new contract is weaker than, stronger than, or equivalent to the old one |
| A planted bug Verus must reject | mutant; the clause that fails kills it |
| A fixed input with its published output | known-answer test |
| A concrete input on which a clause is false | counterexample |
| Running a contract on generated inputs (`run/examples.py`) | property-based testing. "No counterexample in 400 runs" |
| A sentence of the standard a clause must answer | requirement |
| A link from a requirement to a clause | trace link; the table is a traceability matrix |
| A requirement with no trace link | uncovered requirement |
| A clause no requirement asks for | derived clause |

## 5. What the store sends as data

The page prints most of these, so they are text the reader sees.

**Kinds.** `objects[].kind` today is one of `lemma`, `definition`, `assumption`, `function`, `type`. None is a Verus word, and three are wrong for some objects.

| Now | Objects it mislabels | Send |
|---|---|---|
| `lemma` | none | `mode: "proof"`, `item: "fn"` |
| `definition` | `BS::U64`, `BS::USIZE` (associated consts), `Compress::call` (an exec method declared in a trait, with an `ensures` clause), `BlockBuffer::data` (uninterpreted), `Compressor::state_follows_the_blocks` (a type invariant) | `mode: "spec"` or `"exec"`, `item`, and `attrs` with `uninterp`, `type_invariant` |
| `assumption` | covers `assume_specification` and `external_body` functions without telling them apart | `trusted: "assume_specification"` or `"external_body fn"` |
| `function` | `K32` (`exec static`), `H256_256` (`exec const`) | `mode: "exec"`, `item: "static"` or `"const"` |
| `type` | `Compress` (a trait), `BlockBuffer` (an `external_body` type) | `item: "struct"`, `"trait"`, `"type"` |

**Clause roles and keys.** `role: "given" | "then" | "name"` becomes `"requires" | "ensures" | "let"`. Unlabelled clauses are keyed `"then 1"`, `"given 2"`: send `"ensures 1"`, `"requires 2"`. The page already prints the Verus words; with this the data and the page agree.

**Fixed messages in `store.py`.**

| Now | Replace with |
|---|---|
| "The published code violates this contract." | "Counterexample: a run of the published function returns a value that does not satisfy this `ensures` clause." |
| "The body contains assume or admit: Verus accepts those statements without proof." | "The body contains an `assume` statement or `admit()`. Verus accepts these without proof, and `verus --no-cheating` rejects them." |
| "The body verifies against the contracts of its dependencies, but a dependency does not verify." | "Verified against the contracts of the functions it calls. One of them is not verified:" followed by the names |

**Names in `cheats.py`.** `CHECK_NAME` and `LABEL` become, in order: "not verified"; "unsatisfiable precondition"; "trivial postcondition"; "inconsistent axioms"; "underspecified result"; "weaker than the reference contract" (or "stronger than", "not comparable with"). `LABEL['gap']` "Unconstrained" becomes "Underspecified"; `LABEL['relies']` "Depends on" becomes "Trusted, through"; `LABEL['ok']` "Checked" becomes "No finding".

**Doc lines that claim more than a lemma proves** (rule 5). Either add the lemma or state only the body.

- `fewest_zeros`: "The least n >= 0 for which …". The body is a closed form. The new lemma `fewest_zeros_is_least` proves that the value is a solution and no smaller non-negative value is.
- `blocks_of_joined`: "blocks_of is a left inverse of joined". The lemma proves `blocks_of(joined(bs)) == words(blocks)`, which is parsing after concatenation. `blocks_of` returns words and `joined` takes bytes, so neither inverts the other.

**Text that is not about the mathematics.** `// Checked in a fresh solver (spinoff_prover): after the rest of the file, the shared solver takes ten times as long.` sits inside `finalize`'s statement. Keep the attribute, move the sentence out of the statement (request A7).

## 6. Notes and trace links

A clause label is one proposition. Anything more goes in a note: a row the page shows when the reader asks about that clause or phrase. A trace link from a phrase of the standard to a clause or definition carries one relation word and, unless the relation is `defines`, one note (request T5).

| Relation | Meaning |
|---|---|
| `defines` | the `spec fn` is the standard's definition, written in Verus |
| `states` | the clause states the requirement, with no change |
| `specialises` | the clause or definition states the requirement for a narrower case; the note says which case and who checked the narrowing |
| `implied by` | the requirement follows from the listed clauses; the note names the lemma |
| `assumed` | the requirement is a precondition or an axiomatic specification here; nothing in the file proves it |
| `not stated` | no clause or definition states it; the note says why, or that it is open |

Notes to write first, because a reader will ask exactly these questions:

| Phrase or clause | Relation | Note |
|---|---|---|
| 5.1.1-b "the bit “1”" → `len64_padding_be` `one_bit` | `specialises` | The message is whole bytes, so the bit "1" and the first seven zero bits are the byte 0x80. |
| 5.1.1-b "k is the smallest, non-negative solution to ℓ + 1 + k ≡ 448 mod 512" → `zero_bytes_under_64`, `whole_blocks` | `implied by` | With `ℓ = 8 L` and `k = 7 + 8 z`, the congruence is `L + 1 + z + 8 ≡ 0 (mod 64)`. `whole_blocks` gives the congruence and `zero_bytes_under_64` gives `0 <= z < 64`, so `z` is the least solution. `len64_padding_be_equals_original` proves the clauses equivalent to `padded == fips_padded(..)`. The lemma `fips_padded_is_fips_padded_bits` proves the step from whole bytes to bits. |
| 5.1.1-c "the 64-bit block that is equal to the number ℓ" → `length` | `states` | `big_endian` reduces its argument modulo 2^64; precondition `message_under_2_64_bits` keeps `ℓ` below 2^64, so nothing is reduced. |
| 6.2-a "0 ≤ ℓ < 2⁶⁴" → `finalize` `message_under_2_64_bits` | `assumed` | A precondition of `finalize`. The caller must establish it. |
| 6.2.1-a "Set the initial hash value, H(0)" → `finalize` `state_is_hash_of_earlier` | `assumed` | `finalize` runs after `update`, which is outside this file. The precondition states the invariant `update` must maintain: `state` is `H(n)` for the `n` blocks processed so far. With `earlier` empty it reads `state == H(0)`. |
| 6.2.2-c "processed in order" → `compress` `every_block_in_order` | `states` | `hash_blocks` is a left fold over the sequence, so the order is the sequence order. |
| 6.2.2-h "the resulting 256-bit message digest" → `finalize` `digest` | `states` | `digest(message)` is defined from sections 5.1.1, 5.2.1, 5.3.3, 6.2.2 and 3.1 alone. This clause is the functional-correctness statement of the file. |
| 3.2-l `ROTR` | `defines` | The standard allows `0 <= n < w`. SHA-256 uses n in {2, 6, 7, 11, 13, 17, 18, 19, 22, 25}; `rotate_right_is_ROTR` is proved for `0 < n < 32`. |
| 4.2.2-c the constants → `K` | `defines` | `build.py` extracts the sixty-four values from the text of the standard; `K32`'s `ensures` clause proves RustCrypto's table equal to them by computation. |

## 7. Replacement sentences

`doc` is the `///` line of an item; other keys are clause keys. A row not listed here stays as it is. Where a key is renamed, `fips.json` links and `page/test/run.mjs` name the old key: change them in the same commit.

### Definitions from the standard

| Item | Key | Replace with |
|---|---|---|
| `add` | doc | Section 3.2, operation 2, with w = 32: addition modulo 2^32, `Z = (X + Y) mod 2^32`. |
| `ROTR` | doc | Section 3.2, operation 4: the rotate right (circular right shift) operation `ROTR^n(x)`. Used here for 0 < n < 32. |
| `SHR` | doc | Section 3.2, operation 3: the right shift operation `SHR^n(x) = x >> n`. |
| `Ch` | doc | Equation (4.2), `Ch`. Bitwise: the bit of y where x has 1, the bit of z where x has 0. |
| `K` | doc | Section 4.2.2: the constant 32-bit word `K_t`, 0 <= t <= 63. build.py extracts the sixty-four values from the text of the standard. Outside 0..63 the value is unspecified. |
| `zeros` | doc (none now) | n bytes, each 0x00. |
| `fewest_zeros` | doc | Section 5.1.1 in bytes: `(64 - (tail_bytes + 9) % 64) % 64`, the number z of zero bytes after 0x80. Lemma `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`. |
| `big_endian` | doc | Section 5.1.1: "the 64-bit block that is equal to the number ℓ", as 8 bytes in the big-endian convention. n is reduced modulo 2^64. |
| `fips_padded` | doc | Section 5.1.1 for a message of whole bytes: `tail`, the byte 0x80, `fewest_zeros` zero bytes, then `bits` as a 64-bit block. `tail` is the message or its final incomplete block, and `bits` is ℓ. |
| `parse` | doc | Section 5.2.1: one message block `M(i)`, 64 bytes, parsed into its sixteen 32-bit words `M_0(i)` to `M_15(i)`. |
| `blocks_of` | doc | Section 5.2.1: the padded message parsed into N message blocks `M(1)` to `M(N)`, each as sixteen 32-bit words. N is `padded.len() / 64`. |
| `W` | doc | Section 6.2.2, step 1: the word `W_t` of the message schedule of message block M, 0 <= t <= 63. |
| `Vars` | doc | Section 6.2: the eight working variables a, b, c, d, e, f, g and h. |
| `start` | doc | Section 6.2.2, step 2: the working variables initialized with the hash value `H(i-1)`, here H. |
| `round` | doc | Section 6.2.2, step 3, for one t: the temporary words T1 and T2, then the new working variables. The literature calls this round t. |
| `rounds` | doc | Section 6.2.2, step 3, for t = 0 to n - 1: the working variables after n rounds. |
| `hash_block` | doc | Section 6.2.2, steps 1 to 4, for one message block: the hash value `H(i)` from `H(i-1)` = H and `M(i)` = M. The literature calls this the SHA-256 compression function. |
| `hash_blocks` | doc | Section 6.2.2, "For i = 1 to N": the left fold of `hash_block` over `blocks` from the hash value H. Each message block is processed in order. |
| `sha256` | doc | Section 6.2: the final hash value `H(N)` of a message of whole bytes. The standard restricts SHA-256 to ℓ < 2^64; this function is total, and beyond that bound the length block holds ℓ mod 2^64. |
| `digest` | doc | Section 6.2.2, after the last block: the 256-bit message digest `H_0(N) || H_1(N) || … || H_7(N)`, each word as 4 bytes in the big-endian convention of section 3.1. |

### Definitions used in the contracts

| Item | Key | Replace with |
|---|---|---|
| `message_bits` | doc | ℓ, the message length in bits (section 5.1.1): 512 for each message block already processed plus 8 for each buffered byte. |
| `joined` | doc | The concatenation of a sequence of byte sequences, in order. |
| `new_blocks` | doc | The elements of `after` from index `before.len()` onwards. When `before` is a prefix of `after`, these are the elements appended since `before`. |
| `words` | doc | `parse` applied to each 64-byte array: each message block as sixteen 32-bit words (section 5.2.1). |
| `ends_with` | doc | `end` is a suffix of `whole`. Specified only when `whole.len() >= end.len()`; otherwise `Seq::skip` calls `subrange` outside its recommended bounds. |
| `digest_pad_blocks` | doc | The closed form of the blocks `digest_pad` passes to `compress`: the buffered bytes t, `delim`, zero bytes and the suffix s as one 64-byte block when t has fewer than 56 bytes, otherwise as two. |
| `Compress` | doc | Specification of the `compress` callback that block-buffer's padding functions take. `seen` is a history variable: the sequence of blocks passed to `call` so far, in order. |
| `Compressor::state_follows_the_blocks` | doc | Type invariant: the view of `state` is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of `arrays` in order. |
| `Compressor` | doc, last line | `arrays` is a ghost field: every message block processed so far, in order. |

### Trusted items

| Item | Key | Replace with |
|---|---|---|
| `u32::from_be_bytes` | doc | `assume_specification` for `u32::from_be_bytes`: the result is the 32-bit word whose big-endian encoding is the 4 bytes. |
| `u32::to_be_bytes` | doc | `assume_specification` for `u32::to_be_bytes`: the result is the 4-byte big-endian encoding of x. |
| `u64::to_be_bytes` | doc | `assume_specification` for `u64::to_be_bytes`: the result is the 8-byte big-endian encoding of x. |
| `<[T; N]>::try_from` | doc | `assume_specification` for `<[T; N]>::try_from(&[T])`: the result is `Ok` if and only if the slice has length N, and then the array has the elements of the slice. |
| `core::array::from_fn` | doc | `assume_specification` for `core::array::from_fn`: requires the precondition of f at every i < N (`call_requires`); ensures element i of the result satisfies the postcondition of f at i (`call_ensures`). It does not state the order of the calls. |
| `<[T]>::fill` | doc | `assume_specification` for `<[T]>::fill`: the length is unchanged and every element is a clone of `value` (`cloned`). |
| `ExTryFromSliceError` | doc | `external_type_specification` for `core::array::TryFromSliceError`, with `external_body`: Verus knows the type and none of its fields. |
| `BlockBuffer` | doc | block-buffer's `BlockBuffer` as an `external_body` type: Verus does not see its fields. Upstream reads them through unsafe code, which is not verified here. |
| `BlockBuffer::data` | doc | Uninterpreted spec function: the abstract value of the buffer, the bytes of the message received since the last complete block. Verus knows of it only what the specifications of `get_pos`, `get_data` and `reset` state. |
| `BlockBuffer::get_pos` | doc | `external_body`: block-buffer's `get_pos` returns the number of buffered bytes, which is less than 64. The body is not verified. |
| `BlockBuffer::get_data` | doc | `external_body`: block-buffer's `get_data` returns the buffered bytes as a slice of fewer than 64 bytes. The body is not verified. |
| `BlockBuffer::reset` | doc | `external_body`: block-buffer's `reset` leaves no buffered bytes. The body is not verified. |

### Contracts

| Item | Key | Replace with |
|---|---|---|
| `K32` | doc | sha2 consts.rs, `K32`: the sixty-four constant words. `K32[t] == K(t)` for 0 <= t < 64, proved by computation. |
| `to_u32s` | `sixteen_words` | words is the sixteen 32-bit words `M_0(i)` to `M_15(i)` of the message block `block` (section 5.2.1) |
| `compress_u32` | `before` | `H(i-1)`: the view of state on entry |
| `compress_u32` | `after` | `H(i)`: the view of state on return |
| `compress_u32` | `next_hash_value` | after is the hash value `H(i)` that section 6.2.2, steps 1 to 4, computes from `H(i-1)` = before and `M(i)` = block |
| `compress` | doc | sha2 compact.rs: section 6.2.2, steps 1 to 4, applied to each message block of `blocks` in order. |
| `compress` | `before`, `after` | the hash value: the view of state on entry / on return |
| `compress` | `every_block_in_order` | after is the hash value reached from before by processing each message block of blocks in order (section 6.2.2) |
| `BlockBuffer::digest_pad` | `blocks_before` | the history `compress.seen()` on entry: every block passed to compress before this call |
| `BlockBuffer::digest_pad` | `blocks_after` | the history `compress.seen()` on return |
| `BlockBuffer::digest_pad` | `earlier_blocks_unchanged` | frame condition on the history: blocks_after is blocks_before followed by blocks |
| `BlockBuffer::len64_padding_be` | doc, line 1 | `finalize` calls this once, after every complete message block has been processed. |
| `BlockBuffer::len64_padding_be` | `message` → rename `tail` | the buffered bytes, `self.data()`, on entry: the final incomplete block of the message |
| `BlockBuffer::len64_padding_be` | `message_len` → rename `tail_len` | the length of tail in bytes |
| `BlockBuffer::len64_padding_be` | `length_in_bits` | ℓ, the length of the whole message in bits: 512 per message block already processed plus 8 per buffered byte |
| `BlockBuffer::len64_padding_be` | `blocks_before`, `blocks_after` | as in `digest_pad` |
| `BlockBuffer::len64_padding_be` | `data_len_in_bits` | data_len equals ℓ, length_in_bits |
| `BlockBuffer::len64_padding_be` | `message_is_prefix` → rename `tail_is_prefix` | tail is a prefix of padded |
| `BlockBuffer::len64_padding_be` | `one_bit` | the byte of padded at index tail_len is 0x80: the bit "1" of section 5.1.1 and the first seven of the k zero bits |
| `BlockBuffer::len64_padding_be` | `zeros` | every byte of padded strictly between the 0x80 and the final 8 bytes is 0x00: the remaining zero bits |
| `BlockBuffer::len64_padding_be` | `length` | the final 8 bytes of padded are the 64-bit block equal to ℓ (section 5.1.1), most significant byte first |
| `BlockBuffer::len64_padding_be` | `fewest_zeros` → rename `zero_bytes_under_64` | the number of zero bytes after the 0x80 is at least 0 and less than 64 |
| `BlockBuffer::len64_padding_be` | `whole_blocks` | the length of padded is a multiple of 64 bytes, 512 bits (section 5.1.1) |
| `BlockBuffer::len64_padding_be` | `earlier_blocks_unchanged` | frame condition on the history: blocks_before is a prefix of blocks_after |
| `Sha256VarCore::message_length_in_bits` | `earlier_blocks` | the number of message blocks processed before finalization |
| `Sha256VarCore::message_length_in_bits` | `message_under_2_64_bits` | ℓ < 2^64, the bound of section 6.2 |
| `Sha256VarCore::message_length_in_bits` | `length` | bit_len is ℓ, the length of the whole message in bits |
| `Compressor::new` | `state_is_hash_of_earlier` | as in `finalize` |
| `Compressor::new` | `earlier_seen` | the history `seen()` equals earlier, each array as its view |
| `Sha256VarCore::finalize` | doc | sha2 block_api.rs, `finalize_variable_core`: pads the buffered bytes, processes the final one or two message blocks and writes the message digest to `out`. Called once, after every complete message block has been processed. `earlier` is a ghost parameter, erased from the compiled code: the message blocks `M(1)` to `M(n)` processed before this call, in order. |
| `Sha256VarCore::finalize` | `state` | `H(n)`: the view of self.state on entry |
| `Sha256VarCore::finalize` | `message` | M, the whole message: the concatenation of earlier followed by the buffered bytes |
| `Sha256VarCore::finalize` | `state_is_hash_of_earlier` | state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order |
| `Sha256VarCore::finalize` | `message_under_2_64_bits` | ℓ = 8 * message.len() is less than 2^64, the bound of section 6.2 |
| `Sha256VarCore::finalize` | `digest` | written is the 256-bit message digest of message: `H_0(N) || … || H_7(N)` of section 6.2.2, as 32 bytes |

### Lemmas

| Item | Replace the doc with |
|---|---|
| `add4`, `add5` | Nested addition modulo 2^32 of four (five) words equals their integer sum reduced modulo 2^32. |
| `schedule_word` | RustCrypto's schedule expression for t >= 16 equals `W_t`, by associativity and commutativity of addition modulo 2^32. |
| `code_round` | RustCrypto's round expression equals round t (section 6.2.2, step 3, for one t), by associativity and commutativity of addition modulo 2^32. |
| `rounds_none` | Base case of `rounds`: `rounds(v, M, 0) == v`. |
| `rounds_step` | Step case of `rounds`: `rounds(v, M, n + 1) == round(rounds(v, M, n), M, n)` for n >= 0. |
| `last_step` | Section 6.2.2, step 4, with the operands of each addition in RustCrypto's order, by commutativity of addition modulo 2^32. |
| `pad_with_zeros_equals_original` | Equivalence lemma: `pad_with_zeros::postcondition`, the conjunction of the named `ensures` clauses, equals the closed form `res@ == b0.data() + zeros(64 - b0.data().len()) && b1.data().len() == 0`. |
| `digest_pad_equals_original` | Equivalence lemma: under the precondition, `digest_pad::postcondition` equals the closed form `c1.seen() == c0.seen() + digest_pad_blocks(..)` with fewer than 64 bytes buffered on entry and none on return. |
| `original_blocks_imply_clauses` (no doc now) | One direction of `digest_pad_equals_original`: the closed form implies every named clause. |
| `clauses_imply_original_blocks` (no doc now) | The other direction of `digest_pad_equals_original`: the named clauses imply the closed form. |
| `len64_padding_be_equals_original` | Equivalence lemma: `len64_padding_be::postcondition` equals the closed form `joined(new_blocks(..)) == fips_padded(b0.data(), message_bits(..))` conjoined with `c0.seen()` being a prefix of `c1.seen()`. The length inequality is stated separately because `Seq::take` is specified only up to the length of the sequence. |
| `to_u32s_equals_original`, `compress_u32_equals_original`, `compress_equals_original` | Equivalence lemma: `X::postcondition` equals the single `ensures` clause, with the expression written out. |
| `message_length_in_bits_equals_original` | Equivalence lemma for the precondition and the postcondition of `message_length_in_bits`. Both arguments are shared references, so their values on entry and on return are equal. |
| `blocks_of_joined` | Parsing after concatenation: for 64-byte blocks, `joined` has 64 bytes per block and `blocks_of(joined(..))` is `parse` applied to each block. |
| `hash_of_padded_blocks_is_sha256` | If the concatenation of `blocks` is `message` padded as section 5.1.1 specifies, then processing `blocks` in order from the initial hash value `H(0)` gives the final hash value `H(N)` of `message`. |
| `hash_blocks_append` | `hash_blocks` over `A + B` equals `hash_blocks` over B from the hash value of A. |
| `joined_append` | `joined` distributes over concatenation: `joined(A + B) == joined(A) + joined(B)`. |
| `hash_of_earlier_and_last_is_sha256` | `earlier` is the message blocks processed before finalization, and `last` the blocks `len64_padding_be` passes to `compress`. If the concatenation of `last` is `tail` padded as section 5.1.1 specifies with ℓ the length of the whole message, then processing `earlier` and then `last` from `H(0)` gives the final hash value `H(N)` of the message `earlier` followed by `tail`. |
| `digest_of_earlier_and_padded_tail` | If `arrays` is `earlier` followed by blocks whose concatenation is `tail` padded as section 5.1.1 specifies, then processing `arrays` from `H(0)` gives the final hash value `H(N)` of the message `earlier` followed by `tail`. |

## 8. Source checks

- `take` and `skip` call `subrange`. In the [pinned vstd source](https://github.com/verus-lang/verus/blob/c2ee7483d80a0141c54b29955b53c1b4f8774bf6/source/vstd/seq.rs), the recommendation about ordered in-bounds indices is on `subrange`.
- The Verus guide references for `uninterp` and `@` are in section 2.
- The four contract key changes are scoped to `BlockBuffer::len64_padding_be`. The definition `fewest_zeros` retains its name. Run the annotation, requirements and notebook tests after changing a label.
