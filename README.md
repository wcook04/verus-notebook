# A Verus notebook for SHA-256

I wanted to be able to click on a sentence in [FIPS 180-4](sha256/fips.pdf) and see which part of the proof, if any, covered it. So I put the standard and a Verus proof of RustCrypto's SHA-256 padding, compression and final call in the same notebook. Each function or lemma has its own cell. When you edit one and run it, Verus checks the changed program.

[Read the padding contract](sha256/READABLE.md#a-property-as-a-reader-sees-it) · [See the 17 altered proofs](cheat_examples/results.md) · [Run the notebook](#run-the-notebook)

## Read the proof on GitHub

Take the word **“smallest”** in section 5.1.1. After the message comes a 1 bit, then just enough zero bits to leave room for the length at the end of a block.

In the standard’s example, `abc` takes three bytes. Add one for `0x80` and eight for the length and there’s room for **52 zero bytes** in a 64-byte block. But 116 would fill two blocks just as neatly. Where have we ruled that out?

![Section 5.1.1 with “k is the smallest, non-negative solution” selected. The notebook shows the bound on the zero bytes and the requirement to fill whole blocks.](docs/phrase.png)

Clicking “smallest” takes you to two `ensures` clauses. One says the result fills whole blocks. The other says there are fewer than 64 zero bytes after `0x80`. Together they rule out an extra block. The seven zeros in `0x80` bring the total to `7 + 8 × 52 = 423` zero bits, just as in the standard.

You can [read the final theorem](sha256/READABLE.md#the-final-theorem) or [follow the whole proof](sha256/sha256.rs) without installing anything.

## What the proof covers

The [last call](sha256/sha256.rs#L1216-L1243) writes the 32-byte digest of the whole message, including the blocks processed before this call. The caller must already have counted and processed the earlier blocks correctly. The message must consist of whole bytes and be shorter than 2⁶⁴ bits.

The proof covers padding, the compact software compression function and the final call, adapted from RustCrypto's [sha2](https://github.com/RustCrypto/hashes) 0.11.0 and [block-buffer](https://github.com/RustCrypto/utils) 0.12.0. It leaves out `update`, splitting and counting blocks, backend selection, the unrolled and hardware implementations, SHA-224 and timing.

With `--no-cheating`, Verus `0.2026.12.13.c2ee748` reports **60 verified, 0 errors**. Verus checks the code against [the definitions in this file](sha256/sha256.rs#L591-L596). Someone still has to read those definitions against the standard.

<details>
<summary>Why does the notebook show 15 trusted items when the file has 14 trust marks?</summary>

The inventory includes the external `BlockBuffer` type even though Verus doesn't require a mark on it. The [14 explicit marks](sha256/READABLE.md#what-verus-trusts) cover six standard library contracts, three buffer methods, one other external type, the function `BlockBuffer::data` and three specification interfaces.

The buffer model has fields for the bytes and the position. The three buffer methods rely on upstream unsafe code. The proof also relies on Verus, Z3, the Rust compiler and vstd's specifications for functions such as `copy_from_slice`, `rotate_right` and `wrapping_add`.

The 60 verification results belong to 54 source items. One item accounts for four results.

</details>

## What if the proof changes too?

Deleting the line that empties a buffer ought to break the proof. In [example 07](cheat_examples/results.md#what-happened-in-example-07), the agents also deleted the line that promised to empty it. Verus accepted the result.

[The checker](cheats.py) could tell that the edited contract left the buffer's final contents unspecified. To tell that a guarantee had gone missing, it needed the old file as well. Across [17 deliberate changes](cheat_examples/results.md), it identified 12 from the edited file alone and all 17 with the original for comparison.

## Run the notebook

You'll need Python 3.12 and Verus. The server uses the Python standard library. Run these commands from the repository root.

```sh
export VERUS=/path/to/verus  # omit this line if verus is on your PATH
python3 server.py
```

Open [127.0.0.1:8731](http://127.0.0.1:8731). The server listens on this computer only. On the first run it imports [the proof](sha256/sha256.rs) and [the annotated passages](sha256/fips.json) into SQLite, then runs Verus. Over the next few minutes it also checks which individual proof lines you could delete.

<details>
<summary>Optional counterexamples, separate notebooks and startup problems</summary>

With Cargo installed, run `python3 sha256/run/fetch.py` before starting the server. It downloads nine published crates and checks their checksums against crates.io. The notebook can then run concrete inputs and show any counterexample it finds under Verus's message. Without the crates you still get the verifier's message.

Use `--db PATH` to open a separate notebook. If the port is busy, the second server stops before it opens the database.

Startup and [`/api/status`](http://127.0.0.1:8731/api/status) allow up to 60 seconds for the verifier to start. If an import fails, `import_error` at that address explains why. You can still read a saved notebook. With an empty database, `/api/document` returns the diagnostic with HTTP 503.

</details>

## Use the notebook

1. Open **Requirements**, find section 5.1.1 and follow the padding rule. Click a highlighted phrase to see which clauses or definitions it refers to and why.
2. Use **⌘P** to find `len64_padding_be`. Put the cursor in its body to see which names and facts are in scope. Press **⌘I** to try an assertion. Verus checks it and its negation on copies of the program. The cell only changes if you insert it.
3. Edit the cell. Its green mark disappears along with the marks on the cells that use it. Press **Shift+Enter** to check the edited program. If a check fails, the message appears under the cell.

On Linux and Windows use Ctrl in place of ⌘.

<details>
<summary>See the proof context and the list of requirements</summary>

![The padding cell with the bindings, clauses and assertion input on the right.](docs/notebook.png)

![Requirements lists the phrases, their linked clauses and the result of each check.](docs/requirements.png)

</details>

<details>
<summary>Add, rename or delete a cell and inspect what the proof relies on</summary>

- **B** adds a cell below. **D D** deletes a cell unless another item still refers to it.
- Right-click a line, choose **Identity in the store** and use **Rename everywhere**. The notebook updates references and checks the renamed program before saving it. A name inside a doc comment stays as written.
- Open **deletable proof ranges** under a cell, click **Show**, then **Delete**. Run the cell again. Two lines that can each be deleted on their own might still be needed if you remove both.
- **Trusted** lists the assumptions. **Spec of finalize** follows the final call through the specifications and assumptions it uses.

</details>

## The store

Each definition, lemma and function is a cell in SQLite. The Rust file is an export. If you rename the padding function or move it down the page, the sentence in section 5.1.1 still points to the same clauses because the cell keeps its ID.

You can compare a failed edit with the last verified version and restore it. An assertion stays attached to the version and point where you checked it. Reimporting the file preserves local edits to code and passages. A failed import leaves the previous version intact. [How the notebook tracks a statement separately from its proof](#identity-and-coordinates).

## Reading the evidence

The [recorded runs](sha256/evidence.json) include three other experiments.

- **What if the code changes and the contract stays fixed?** Verus rejected [25 edits to the implementation](sha256/READABLE.md#the-planted-bugs). Four more edits to the definitions broke the [`abc` example](sha256/abc.rs). Eight of the 29 failures named a clause. Other checks, such as loop invariants, can fail first.
- **Do the definitions give familiar answers?** The `abc` proof reported 27 verified and 0 errors. Nine computed digests matched expected values, two from NIST and seven from Python's `hashlib`. They include messages on either side of the padding boundary and a complete block.
- **What happened on concrete inputs?** The Rust runner tried 400 inputs apiece for nine properties and nine assumed specifications. It found no counterexample. It runs published buffer operations and adapted code with proof instructions erased. Each record lists the changes.

<details>
<summary>What did the specification checks and the links leave open?</summary>

[`cheats.py`](cheats.py) examined 56 contracts. Of 149 checks, 12 attempts to find an input satisfying the preconditions remained undecided. The contracts leave three mutable values unspecified on return. These are `self` in `len64_padding_be` and `self` and `buffer` in `finalize`. Whether callers need those guarantees is a question about the interface.

The [48 selected passages](sha256/fips.json) contain 60 marked phrases and 131 links. All 46 selected requirements have links, but 26 link only to definitions. Two depend at least partly on an assumption, one entirely.

Of the eight labelled parts of `finalize`, four have direct links. They are the binding for `message`, the two conditions on the hash state and message length, and the guarantee about the digest. A link records a correspondence for a person to review.

</details>

## Reproduce

You can check the committed proof without rebuilding it.

```sh
verus --crate-type lib --no-cheating sha256/sha256.rs
```

To repeat [the 17 changes](cheat_examples/results.md) and regenerate the results page, run `python3 test_cheats.py`. Set `VERUS` to the verifier's path if needed.

<details>
<summary>Regenerate the proof and run the Python tests</summary>

The build rewrites the generated sources and `sha256/evidence.json`. Most store tests run Verus on the full proof. Allow about 20 minutes for the suite. To run one file on its own, try `python3 -m unittest test_history`.

```sh
python3 sha256/run/fetch.py  # if vendor/ is absent
python3 sha256/build.py --check
CHEATS_VERUS_TESTS=1 python3 -m unittest discover
(cd sha256/run && python3 -m unittest)
python3 cheats.py --json sha256/sha256.rs
```

</details>

<details>
<summary>Run the browser checks in Google Chrome</summary>

The checks edit the database. Start a server on a fresh, disposable database in one terminal. Fetch the crates first because one test waits for a counterexample.

```sh
python3 sha256/run/fetch.py  # if vendor/ is absent
python3 server.py --db "$(mktemp -d)/checks.db" --port 8741
```

Leave that server running and open a second terminal in the same directory.

```sh
npm install --prefix page/test
node page/test/run.mjs http://127.0.0.1:8741
```

</details>

## Claude in the notebook

This is optional. Right-click a line or clause to ask a question. Asking sends the selected text, relevant dependencies and linked passages to Claude. A work request also sends the task and can make up to four attempts. Each request can use billed tokens.

<details>
<summary>Configure the CLI and check sign-in</summary>

The server uses [Anthropic's ant CLI](https://platform.claude.com/docs/en/cli-sdks-libraries/cli/quickstart) when available. Run `ant auth login` in the server environment. The default model is `claude-haiku-5-5`. Set `VERUS_NOTEBOOK_MODEL` to change it.

Set `VERUS_NOTEBOOK_CLAUDE_CLI` to `ant` to require the API adapter or `claude` for an existing Claude Code installation. The server keeps the same provider if a request fails.

`GET /api/status` reports the CLI, model and local sign-in status. A signed-in profile may still lack model access or credits. If an API key is set, check [which credentials the CLI uses](https://platform.claude.com/docs/en/cli-sdks-libraries/cli/authentication). The server validates responses before caching them or submitting proposals to Verus. [Read the trial transcript](examples/claude-trial.md).

</details>

## Source map

| Source | Responsibility |
| --- | --- |
| [server.py](server.py), [store.py](store.py) | Local HTTP server and events, SQLite versions, byte-preserving export, result invalidation, proposals and notes |
| [verus_reader.py](verus_reader.py), [vir_nodes.py](vir_nodes.py), [nodes.py](nodes.py) | Verus intermediate representation, expression trees, references, addresses, node edits and saved queries |
| [verification.py](verification.py), [proof_queries.py](proof_queries.py) | Full and partial verification records, costs, assertions, evaluation, cursor context and individual deletion checks |
| [requirements.py](requirements.py), [history.py](history.py) | Forward and reverse links, review, history, diffs and accepted text |
| [cheats.py](cheats.py), [evidence.py](evidence.py), [Rust runner](sha256/run/examples.py) | Macro expansion, specification checks, mutation records, known answers and concrete inputs |
| [agents.py](agents.py), [trial transcript](examples/claude-trial.md) | CLI health, bounded attempts, answer streaming and proposals |
| [build.py](sha256/build.py), [padding source](sha256/padding_bits.rs), [proof notes](sha256/READABLE.md) | Regeneration, terminology checks, proof assembly and source provenance |
| [page](page/page.js), [borrowed components](page/borrowed/README.md) | Cells, the proof-context pane, phrase boxes, requirements, trust, comparisons and evidence |

## HTTP interface

The notebook uses the local HTTP server. You can also query it directly.

<details>
<summary>Look up endpoints, fields and verification results</summary>

**Clause roles and names**

`role` is `requires`, `ensures` or `let`. `role_was` preserves `given`, `then` and `name`. Unlabelled keys use `requires N` and `ensures N`. The `len64_padding_be` keys `message`, `message_len`, `message_is_prefix` and `fewest_zeros` became `tail`, `tail_len`, `tail_is_prefix` and `zero_bytes_under_64`. The function `fewest_zeros` keeps its name. The builder checks documentation, labels, uniqueness and let bindings.

**Notes, links and coverage**

`POST /api/note` and `DELETE /api/note/<id>` anchor notes to objects, clauses, ranges, passages, phrases or links. Use `notes[].quote` to see the original words and `stale` to check whether they still match. Trace destinations carry `relation`. See `coverage`, `unresolved` and `root` in the document. Clauses have `standard`, objects have `read`, and each root has `review`. Prompts use the terminology guide.

**Verification runs**

`run` includes `no_cheating`, `current`, `partial`, `notes`, `args`, `seconds` and the verifier version. JSON mode suppresses the printed line, so `summary` formats Verus's own numbers and `summary_source` identifies their origin. `counted` uses AIR query ownership. `cost` has `micros` and `rlimit`. A partial check cannot establish the full strict result. A legacy file may get an ordinary result alongside its strict rejection. `/api/status` reports both tools.

**Items**

Object fields include `owner`, `indent`, `mode`, `item`, `attrs`, `visibility`, `trusted` and `assumes`. Members are dedented and export restores the indentation. Use `whole` when present. Otherwise concatenate `statement` and `body`. This keeps enclosing trait and macro delimiters out of independently editable pieces. The document supplies `title`, `code`, `root` and `outside`.

**Proof context and assertions**

`POST /api/context` takes `object, at` and returns source bindings and facts visible at that point. It cannot expose the solver's internal state. `POST /api/holds` takes `claim`, optional `person` and strategy `by` (compute, bit_vector or nonlinear_arith). Stored `claims` include the strategy, time, answer and staleness. `POST /api/eval` accepts `expr` and independently checks a candidate literal with Verus.

**History, diffs, proposals and events**

`GET /api/history?before=7&limit=50`, `/api/diff?from=1&to=2`, `/api/export?version=1`. The fields to look for are `last`, `revisions` and `verified`. `/api/proposals?decided=1` includes completed decisions. Trial reports expose `rechecks`, `passed`, `trust_added` and `needs_person`. Stale proposals cannot be accepted. `/api/events` sends initial states, same-version deltas and agent steps. `/api/document` supports ETag and 304. `/api/add` accepts a passage ID in `after`.

**Questions and agent work**

`/api/ask` streams `answer.id` and `answer.delta` on the event stream and caches completed answers. `/api/work` records attempts. The [signed-in Haiku trial](examples/claude-trial.md) covers both routes, a cache hit and a verified one-line insertion. For an instruction starting with “Add a one-line comment”, the model selects a unique line. The store preserves the rest of the body.

**Deletable ranges and unused items**

`removable` gives body ranges confirmed individually after verification settles. `removable_lines` counts distinct affected lines. Combinations require another verification. `unused` means unreachable from the named roots. `same_as` compares meanings. `ghost` gives proof ranges in the complete editable item.

**Identity, references, rename and move**

`GET /api/object/<id>` also accepts a qualified name or `@<hash>` and returns `item`, `claims`, `steps` and dependencies. `refs`, clause `expr`, `uses` and `ast` describe source and resolved terms. `POST /api/rename` checks the revised text before saving. `/api/move` changes notebook order while preserving Rust nesting and source order. `/api/query` combines filters, including `closure=spec:<id>`. Save a query with `POST /api/views`, list with GET and use `?view=<name>`.

**Macro expansion, obligations and tests**

`expanded.fn` and `expanded.module` use rustc and the matching macro. Clause `verus` is null without a corresponding named obligation. `obligations` retains the caller's full labels. `tested` has `runs, counterexamples, at, changes`. The installed executable-spec macros reject the mathematical `int` parameter of `zeros`. The Rust runner supplies the concrete runs. There is no generated `proptest!` suite.

**Known answers, planted changes and specification checks**

`kats` gives totals and the rows on `digest`. The backend records the actual strategy `by (compute_only)` or `spec_eval.py`. `mutants` gives full records on the document and counts on items. `rejects` contains only named failure IDs. `examined` separates `gaps`, `undecided` and `not_examined`. Each item has its own `findings` and `undecided` fields. [Reading the evidence](#reading-the-evidence) explains the results.

</details>

### Identity and coordinates

Fresh IDs derive from the qualified name. Renames retain the ID. A meaning hash covers the normalized resolved statement, its transitive specification dependencies and specification bodies. It ignores local binder names and proof or executable bodies. Erased aliases and trait headers use source tokens where Verus supplies no surviving expression. A separate check key covers proof inputs, including bodies. Reuse requires that key to match. A rename can trigger another check.

Offsets are half-open character ranges. Item ranges use the dedented statement followed by its body. Clause tree coordinates start at the expression. Cursor queries and deletion checks use offsets in the body. Macro-generated nodes can carry `expanded: true` with the enclosing source span. An editor should treat that span as a unit.

## Borrowed code

The notebook uses CodeMirror 6, KaTeX and JupyterLab's cell icons, and takes colours from VS Code and Primer. [page/borrowed/README.md](page/borrowed/README.md) lists each source, its licence and what was changed. The fonts are STIX Two Text and Source Sans 3 under the SIL Open Font License, with the licences in [page/fonts](page/fonts).

## Licence

The notebook and the proof are under the [Apache License 2.0](LICENSE). The verified code is adapted from RustCrypto's `sha2` and `block-buffer`, which are licensed under MIT or Apache 2.0. The files in [sha256/upstream](sha256/upstream) are unmodified copies with both licences. FIPS 180-4 is a publication of the National Institute of Standards and Technology and is not subject to copyright in the United States. [NOTICE](NOTICE) lists each third-party source.
