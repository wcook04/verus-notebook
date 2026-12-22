# A Verus notebook for SHA-256

I wanted to be able to click on a sentence in the SHA-256 standard and see which lines of a proof I’d have to read to check it. So I built a notebook that puts passages from [FIPS 180-4](sha256/fips.pdf) next to a proof about RustCrypto’s implementation in Rust.

**[Open the notebook](https://wcook04.github.io/verus-notebook/)** · [Try the padding example](https://wcook04.github.io/verus-notebook/?p=5.1.1-b&n=3) · [Browse the requirements](https://wcook04.github.io/verus-notebook/?view=reqs)

You can click through the standard, follow the links to the Rust code and inspect the recorded Verus run in your browser. To edit a function and check the proof again, [run the notebook locally](#run-the-notebook).

[Verus](https://verus-lang.github.io/verus/guide/requires_ensures.html) checks Rust code against a **contract**. A `requires` clause sets out what the caller has to establish before a call. An `ensures` clause sets out what the function guarantees when it returns. The links from the standard to the code are hand-written. You can use them to judge whether those guarantees capture what the standard asks for.

[Read the padding contract before and after the rewrite](sha256/READABLE.md#a-property-as-a-reader-sees-it) · [What the proof covers](#what-the-proof-covers) · [The 17 altered proofs](cheat_examples/results.md)

## Read the proof

SHA-256 turns a message into a 32-byte value called its **message digest**. It reads the input in 64-byte blocks. **Padding** fills out the last block or two. [Section 5.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf#page=18) asks for a single 1 bit and then the *fewest* zero bits that leave exactly 64 bits at the end of a block for the original message length.

Take the standard’s example, `abc`. The three letters take 3 bytes. Add 1 byte for `0x80` (the 1 bit and seven zeros) and 8 bytes to record the original length of 24 bits. That leaves **52 zero bytes** in one block. But 116 would fill two blocks just as neatly. Where does the code rule that out?

In the notebook, [clicking “smallest”](https://wcook04.github.io/verus-notebook/?p=5.1.1-b&n=3) brings up two guarantees from the padding function, `len64_padding_be`. Here’s what you see.

[![FIPS 180-4 section 5.1.1 in the SHA-256 notebook. The two postconditions require complete 64-byte blocks and fewer than 64 zero bytes between the marker and the length field.](docs/phrase.png)](https://wcook04.github.io/verus-notebook/?p=5.1.1-b&n=3)

`whole_blocks` allows 52, 116, 180 and so on. `zero_bytes_under_64` leaves only 52. Include the seven zeros in `0x80` and you get `7 + 8 × 52 = 423` zero bits, just as in the standard.

The [padding contract](sha256/READABLE.md#a-property-as-a-reader-sees-it) gives those two conditions separately. A [lemma in the proof](sha256/sha256.rs#L413-L421) states directly that no smaller number of zero bits works.

<details>
<summary>What do the colours and numbers in the screenshot mean?</summary>

Yellow marks the selected phrase and the code it leads to. Each grey block on the right is one clause of the function: `ensures`, the name of the clause and its condition. Green means that Verus has checked the linked code in this version. A phrase with a line under it leads to a definition or an assumption. A person still has to review the connection to the standard.

**Phrase 29 of 60** is its place among the marked phrases. The 8 trusted items shown under the two clauses are the ones the padding function depends on. In the bar at the top of the notebook, **60 verified** counts Verus results across 54 source items and **Trusted 15** covers the notebook as a whole. That there are 60 phrases and 60 results is a coincidence.

</details>

## What the proof covers

Suppose the caller has already processed the complete blocks of a message. [`finalize`](sha256/READABLE.md#the-final-theorem) pads the bytes left in the buffer, processes the last one or two blocks and writes the message digest for the whole message.

The guarantee is `written == digest(message)`. Verus checks that the bytes written by the code match [our mathematical definition of the message digest](sha256/sha256.rs#L591-L596). The caller must supply the right block count and the hash value reached by processing those blocks in order. The message must consist of whole bytes and be shorter than 2⁶⁴ bits.

[The proof](sha256/sha256.rs) covers padding, the compact software compression function (the step that updates the hash value for each block) and the final call. The code is adapted from RustCrypto’s [sha2](https://github.com/RustCrypto/hashes) 0.11.0 and [block-buffer](https://github.com/RustCrypto/utils) 0.12.0. It leaves out `update_blocks`, splitting and counting blocks, backend selection, the unrolled and hardware implementations, SHA-224 and timing.

Verus `0.2026.12.13.c2ee748` reports **60 verified, 0 errors** on the full file. We used [`--no-cheating`](https://verus-lang.github.io/verus/guide/tcb.html) to restrict where the proof can introduce assumptions. You can [inspect the trusted items](sha256/READABLE.md#what-verus-trusts) separately.

<details>
<summary>Why does the notebook show 15 trusted items when the file has 14 trust marks?</summary>

The inventory includes the external `BlockBuffer` type even though Verus doesn't require a mark on it. The [14 explicit marks](sha256/READABLE.md#what-verus-trusts) cover six standard library contracts, three buffer methods, one other external type, the function `BlockBuffer::data` and three specification interfaces.

The buffer model has fields for the bytes and the position. The three buffer methods rely on upstream unsafe code. The proof also relies on Verus, Z3, the Rust compiler and vstd's specifications for functions such as `copy_from_slice`, `rotate_right` and `wrapping_add`.

</details>

## What if the proof changes too?

In [example 07](cheat_examples/results.md#what-happened-in-example-07), the agents removed the last call to `reset` and the promise that the buffer would be empty. An earlier call still empties it. The change is easy to miss because the code still works, but a caller can no longer rely on that promise when proving something else.

I asked my agents to make [17 deliberate changes](cheat_examples/results.md) to copies of the padding code, its contracts and the proofs. Verus accepted all 17 with its usual settings. A [separate checker](cheats.py) flagged 12 from the edited files alone and all 17 when given the earlier versions too. Example 07 was one of the five that needed the earlier file.

## Run the notebook

To edit cells and run your own checks, install Python 3.12 and [Verus](https://github.com/verus-lang/verus/blob/main/INSTALL.md). You don’t need any Python packages. From the repository root, check the Verus version and start the server.

```sh
verus --version
python3 server.py
```

If Verus isn’t on your path, use `python3 server.py --verus /path/to/verus`.

Open [127.0.0.1:8731](http://127.0.0.1:8731) on the same computer. For the example above, open **Requirements** and find “smallest” in section 5.1.1.

On the first run the server imports [the proof](sha256/sha256.rs) and [the annotated passages](sha256/fips.json) into SQLite and runs Verus. Each function, definition or lemma has its own editable cell. Over the next few minutes the server also checks which individual proof lines you could delete.

<details>
<summary>Optional counterexamples, separate notebooks and startup problems</summary>

With Cargo installed, run `python3 sha256/run/fetch.py` before starting the server. It downloads nine published crates and checks their checksums against crates.io. The notebook can then run concrete inputs and show any counterexample it finds under Verus's message. Without the crates you still get the verifier's message.

Use `--db PATH` to open a separate notebook. If the port is busy, the second server stops before it opens the database.

Startup and [`/api/status`](http://127.0.0.1:8731/api/status) allow up to 60 seconds for the verifier to start. If an import fails, `import_error` at that address explains why. You can still read a saved notebook. With an empty database, `/api/document` returns the diagnostic with HTTP 503.

</details>

## Use the notebook

1. Open **Requirements**, find section 5.1.1 and follow the padding rule. Click a highlighted phrase to see which clauses or definitions it refers to and why. **←** and **→** move between phrases. **Show in code** opens the cell at the clause.
2. Use **⌘P** to find `len64_padding_be`. Put the cursor in its body to see which names and facts are in scope. Press **⌘I** to try an assertion. Verus checks it and its negation on copies of the program. The cell only changes if you insert it.
3. Edit the cell. Its green mark disappears along with the marks on the cells that use it. Press **Shift+Enter** to check the edited program. If a check fails, the message appears under the cell.

On Linux and Windows use Ctrl in place of ⌘.

<details>
<summary>See the proof context and the list of requirements</summary>

![The padding cell with the bindings, clauses and assertion input on the right.](docs/notebook.png)

![Requirements shows each phrase, the clauses and definitions it links to, and the status of the linked items.](docs/requirements.png)

</details>

<details>
<summary>Add, rename or delete a cell and inspect what the proof relies on</summary>

- **B** adds a cell below. **D D** deletes a cell unless another item still refers to it.
- Right-click a line, choose **Identity in the store** and use **Rename everywhere**. The notebook updates references and checks the renamed program before saving it. A name inside a doc comment stays as written.
- Open **deletable proof ranges** under a cell, click **Show**, then **Delete**. Run the cell again. Two lines that can each be deleted on their own might still be needed if you remove both.
- **Trusted** lists the items the proof takes on trust. **Specification** follows the final call through the specifications and assumptions it uses.

</details>

## The store

Each definition, lemma and function is a cell in SQLite. The Rust file is an export. If you rename the padding function or move it down the page, the sentence in section 5.1.1 still points to the same clauses because the cell keeps its ID.

You can compare a failed edit with the last verified version and restore it. An assertion stays attached to the version and point where you checked it. Reimporting the file preserves local edits to code and passages. A failed import leaves the previous version intact. [How the notebook tracks a statement separately from its proof](#identity-and-coordinates).

## Reading the evidence

The [recorded runs](sha256/evidence.json) include three other experiments.

- **What if the code changes and the contract stays fixed?** Verus rejected [25 edits to the implementation](sha256/READABLE.md#the-planted-bugs). Four more edits to the definitions broke the [`abc` example](sha256/abc.rs). Eight of the 29 failures named a clause. Other checks, such as loop invariants, can fail first.
- **Do the definitions give familiar answers?** The `abc` proof reported 27 verified and 0 errors. Verus evaluated `digest` on nine fixed messages. All nine results matched the expected message digests, two from NIST and seven from Python’s `hashlib`. They include messages on either side of the padding boundary and a complete block.
- **What happened on concrete inputs?** The Rust runner tried 400 inputs apiece for nine properties and nine assumed specifications. It found no counterexample. It runs published buffer operations and adapted code with proof instructions erased. Each record lists the changes.

<details>
<summary>What did the specification checks and the links leave open?</summary>

[`cheats.py`](cheats.py) examined 56 contracts. Of 149 checks, 12 attempts to find an input satisfying the preconditions remained undecided. The checker found no postcondition mentioning the value on return of three mutable parameters. Those were `self` in `len64_padding_be` and `self` and `buffer` in `finalize`. Whether callers need those guarantees is a question about the interface.

The [48 selected passages](sha256/fips.json) contain 60 marked phrases and 131 links. All 46 selected requirements have links, but 26 link only to definitions. Two have links marked `assumed`. One of those has only that kind of link.

Of the eight labelled parts of `finalize`, four have direct links. They are the binding for `message`, the two conditions on the hash state and message length, and the guarantee about the digest. A link records a correspondence for a person to review.

</details>

## Reproduce

You can check the committed proof without rebuilding it.

```sh
verus --crate-type lib --no-cheating sha256/sha256.rs
```

To repeat [the 17 changes](cheat_examples/results.md) and regenerate the results page, run `python3 test_cheats.py`. The examples with named clauses need the Rust compiler, `rustc`. Set `VERUS` to the verifier’s path if needed.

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
<summary>Build and test the read-only site</summary>

From a Git checkout with Verus on your path, run the following commands. Use a new output directory each time.

```sh
python3 server.py --export-site ../verus-site
python3 -m http.server 8742 --bind 127.0.0.1 --directory ../verus-site
```

The export checks the bundled proof in a fresh in-memory store. It includes the recorded result, source links, dependencies and evidence. It skips the local database, agent requests and background searches for specification defects and removable lines. GitHub Pages serves the exported files from the root of the `gh-pages` branch. Rebuild and publish that branch after changing the proof or reader.

In another terminal, test the export in Chrome.

```sh
npm install --prefix page/test
node page/test/snapshot.mjs http://127.0.0.1:8742/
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
| [server.py](server.py), [store.py](store.py) | Read-only site export, local HTTP server and events, SQLite versions, byte-preserving export, result invalidation, proposals and notes |
| [verus_reader.py](verus_reader.py), [vir_nodes.py](vir_nodes.py), [nodes.py](nodes.py) | Verus intermediate representation, expression trees, references, addresses, node edits and saved queries |
| [verification.py](verification.py), [proof_queries.py](proof_queries.py) | Full and partial verification records, costs, assertions, evaluation, cursor context and individual deletion checks |
| [requirements.py](requirements.py), [history.py](history.py) | Forward and reverse links, review, history, diffs and accepted text |
| [cheats.py](cheats.py), [evidence.py](evidence.py), [Rust runner](sha256/run/examples.py) | Macro expansion, specification checks, mutation records, known answers and concrete inputs |
| [agents.py](agents.py), [trial transcript](examples/claude-trial.md) | CLI health, bounded attempts, answer streaming and proposals |
| [build.py](sha256/build.py), [padding source](sha256/padding_bits.rs), [proof notes](sha256/READABLE.md) | Regeneration, terminology checks, proof assembly and source provenance |
| [page](page/page.js), [borrowed components](page/borrowed/README.md) | Cells, the explanation of a phrase, the proof context, requirements, trust, comparisons and evidence |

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

The notebook uses CodeMirror 6, KaTeX and JupyterLab's cell icons, and takes the colours of a suggested change from Primer. [page/borrowed/README.md](page/borrowed/README.md) lists each source, its licence and what was changed. The fonts are STIX Two Text, Source Sans 3 and Source Code Pro under the SIL Open Font License, with the licences in [page/fonts](page/fonts).

## Licence

The notebook and the proof are under the [Apache License 2.0](LICENSE). The verified code is adapted from RustCrypto's `sha2` and `block-buffer`, which are licensed under MIT or Apache 2.0. The files in [sha256/upstream](sha256/upstream) are unmodified copies with both licences. FIPS 180-4 is a publication of the National Institute of Standards and Technology and is not subject to copyright in the United States. [NOTICE](NOTICE) lists each third-party source.
