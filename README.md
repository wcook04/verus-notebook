# A notebook for Verus: RustCrypto's SHA-256 beside FIPS 180-4

A literate editor for verified Rust. One page holds the text of FIPS 180-4 and the Verus source of SHA-256. Each definition, lemma and function is a cell kept in SQLite. Running a cell has Verus check the edited program. The strip beside a cell is green when Verus verified the text on screen. A phrase of the standard links to the `requires` clause, `ensures` clause or definition that corresponds to it, and each link names the relation: defines, states, specialises, implied by or assumed.

The verified code is `finalize_variable_core` from RustCrypto [sha2](https://github.com/RustCrypto/hashes) 0.11.0, with the padding functions of [block-buffer](https://github.com/RustCrypto/utils) 0.12.0 and the compact software compression function. With `--no-cheating`, Verus 0.2026.12.13.c2ee748 reports **60 verified, 0 errors**. [What the proof covers](#what-the-proof-covers) lists the 14 trust marks and what the proof omits.

![Section 5.1.1 of FIPS 180-4 in the notebook. The phrase "k is the smallest, non-negative solution" is selected, and a box shows the two ensures clauses of len64_padding_be that imply it, with the note that gives the reason](docs/phrase.png)

## Read the proof on GitHub

| File | What it is |
| --- | --- |
| [sha256/sha256.rs](sha256/sha256.rs) | The whole proof in one file, from the buffered bytes to the 32 digest bytes, in the order of the standard |
| [sha256/READABLE.md](sha256/READABLE.md) | The `property!` macro, which writes a contract as named clauses, and the lemmas that each rewritten contract equals the original `requires` and `ensures` |
| [sha256/fips.json](sha256/fips.json) | The sentences of FIPS 180-4 that govern SHA-256 of whole bytes, with each phrase linked to a clause or definition |
| [sha256/evidence.json](sha256/evidence.json) | Recorded runs: planted changes, known answers and concrete inputs |

## Run the notebook

```sh
export VERUS=/path/to/verus
python3 server.py
```

Open [the notebook](http://127.0.0.1:8731). The server binds to loopback and needs Python 3.12 and Verus, with no Python packages. With Cargo installed, `python3 sha256/run/fetch.py` downloads the nine published crates and checks each against the checksum crates.io gives. The server then runs the published code on concrete inputs, and a rejected clause shows a counterexample under Verus's message. Without the crates the notebook works and shows Verus's message alone. With an empty database the server imports [the proof](sha256/sha256.rs) and [the annotated standard](sha256/fips.json), runs Verus, and then checks in the background which proof lines Verus verifies the item without. Those ranges appear under the cells over the following minutes. Use `--db PATH` for a separate notebook. Startup and `/api/status` allow up to 60 seconds for the verifier to start. If the import fails, the server keeps the saved notebook available and reports `import_error` at `/api/status`. An empty notebook returns the same diagnostic with HTTP 503 at `/api/document`. A second launch on an occupied port stops before opening the database.

## Use the notebook

Start with `Sha256VarCore::finalize`, the item named in the top bar. Where a key is written with ⌘, use Ctrl on Linux and Windows.

| To | Do this |
| --- | --- |
| See which clause a phrase of the standard corresponds to | Click a highlighted phrase. A box shows the clause or definition, the relation and the note that gives the reason. **Requirements** lists every linked phrase with the result Verus gave |
| See the hypotheses and bindings at a point in a proof | Put the cursor in a function body. The proof-context pane lists the bindings and facts visible there |
| Check an assertion without editing the file | Press **⌘I** in a body. Verus tries the assertion and its negation on copies of the file. Inserting the assertion changes the notebook. Asking leaves the source alone |
| Edit and verify | Type in a cell and press **⇧Enter**. Cells that use the edited item lose their green until Verus has verified the new text. A rejected edit shows Verus's own message under the cell |
| Add or delete a cell | **B** adds a cell below. **D D** deletes one, and is refused while another item refers to it |
| See what the proof takes on trust | **Trusted** lists each trust mark in this file and the one external type. **Specification of finalize** shows `finalize`, its specification dependencies and the items it takes on trust |
| Delete proof text Verus does not need | Open "deletable proof ranges" under a cell, press **Show**, then **Delete**, then run the cell. Each range was confirmed on its own, so a combination needs the run |
| Rename an item in every cell that refers to it | Right-click a line, open **Identity in the store**, type the new name and press **Rename everywhere**. Verus checks the renamed program before it is saved. A mention inside a doc comment keeps the old name |
| Ask about a line or a clause | Right-click it and type a question for Claude. This needs the CLI described below |
| Go to any item | **⌘P** |

![The cell of BlockBuffer::len64_padding_be, written with property!, with the cursor in its body. The pane on the right lists the bindings and clauses in scope there and takes an assertion to check](docs/notebook.png)

![Requirements: each linked phrase, the item and clause it links to, and the verification result](docs/requirements.png)

## The store

The SQLite database preserves the order, text, identities and history of the cells. The Rust file is an export. Compare and Restore use the most recent accepted text. Assertions stay attached to the version and program point where they were checked. Locally edited source and passages take precedence over a later import. A failed import leaves the last version intact. Ordinary edits that fail verification remain in history for comparison.

An item keeps its ID when it is renamed or moved. Its meaning hash covers the resolved statement and the specification it depends on, so renaming a bound variable, editing a comment or changing a proof body leaves the hash unchanged. [Identity and coordinates](#identity-and-coordinates) gives the details.

## Claude in the notebook

The API adapter uses [Anthropic's ant CLI](https://platform.claude.com/docs/en/cli-sdks-libraries/cli/quickstart) when installed. Run `ant auth login` in the same environment as the server. The default model is `claude-haiku-5-5`. Override it with `VERUS_NOTEBOOK_MODEL`. Set `VERUS_NOTEBOOK_CLAUDE_CLI=ant` to require the API adapter, or `claude` to use an existing Claude Code installation. The server never changes provider after a failed request.

`GET /api/status` reports the CLI, model and local sign-in status. An active profile does not establish model access or available credits. Use the CLI's [credential precedence](https://platform.claude.com/docs/en/cli-sdks-libraries/cli/authentication) when an API key is already set. Asking sends the selected text, relevant dependencies and linked passages. Work sends that context and the task and makes up to four attempts. Each request can use billed tokens. Responses are validated before caching or submitting a proposal to Verus.

## What the proof covers

For a byte-aligned message of fewer than 2⁶⁴ bits, the caller supplies the count of complete message blocks and the intermediate hash value H(n) after those blocks. The caller also passes those earlier blocks as a ghost argument. Under the preconditions, the code of RustCrypto sha2 0.11.0 `finalize_variable_core`, with the three edits listed in [the proof notes](sha256/READABLE.md) and the compact software compression function, writes to `out` the 32 bytes `digest(message)` defined in the file. The new lemmas prove that the byte and bit padding definitions agree and that each zero count is minimal.

The strict run reports **60 verified, 0 errors**. Verus's count of 60 is spread over 54 items. One item accounts for four of them. The file has 14 explicit trust marks, including three `trusted(spec)` marks. Dropping each in turn showed that the remaining external type, `BlockBuffer`, requires no mark. The inventory still includes it. Six standard library specifications and three buffer methods supply nine trusted contracts. The remaining entries are two external types, three definitions used by the trusted specifications, and the uninterpreted function `BlockBuffer::data`.

The caller establishes the length and prior state. The notebook omits input splitting, `update`, block counting, backend selection, the unrolled and hardware backends, SHA-224 and messages ending in a partial byte. The three buffer methods rely on upstream unsafe code. Verus, including vstd's specifications of standard-library functions such as `copy_from_slice`, `rotate_right` and `wrapping_add`, Z3 and the Rust compiler are trusted. `BlockBuffer` here is a stand-in with the fields `bytes` and `position`. The proof makes no timing claim. Review of the definitions against FIPS 180-4 remains a human task.

## Reading the evidence

- Verus reports 27 verified, 0 errors on the separate [abc example](sha256/abc.rs). The [recorded checks](sha256/evidence.json) include nine digests computed from the specification function `digest`. Two expected values come from NIST examples and seven from Python's hashlib. The cases include both sides of the padding boundary and a complete block.
- All 29 planted changes were rejected: 25 to the code, and four to the definitions, which the abc example rejects. Eight changes produced a named clause failure. The remaining changes failed at other checks, such as an assertion or invariant. A caller can fail a callee's precondition. The receipt preserves the function Verus reported and the API identifies the clause owner where unambiguous.
- The Rust runner found no counterexamples in 400 inputs per contract for nine properties and nine axiomatic specifications. It runs published buffer operations and adapted executable bodies with proof code erased. Each row lists its changes. These are finite tests.
- The separate specification checks examined 56 contracts. Of 149 probes, 12 searches for a precondition witness were undecided. Two contracts say nothing about three mutable values on return: `self` in `len64_padding_be`, and `self` and `buffer` in `finalize`. No probe reported a confirmed defect. Review these omissions against the intended interface before adding promises about state after the call.
- The 48 selected passages contain 60 marked phrases and 131 links. All 46 selected requirements have links, 26 of them to definitions only. Two include an assumption, one of them entirely. Of the eight labelled items of `finalize` (four bindings, three `requires` clauses and one `ensures` clause), four have direct phrase links: the binding `message`, the `requires` clauses on H(n) and on the length bound, and the `ensures` clause `digest`. A resolved link records a correspondence for review.

## Source map

| Source | Responsibility |
| --- | --- |
| [server.py](server.py), [store.py](store.py) | Local HTTP and events, SQLite versions, byte-preserving export, result invalidation, proposals and notes |
| [verus_reader.py](verus_reader.py), [vir_nodes.py](vir_nodes.py), [nodes.py](nodes.py) | Verus intermediate representation, expression trees, references, addresses, node edits and saved queries |
| [verification.py](verification.py), [proof_queries.py](proof_queries.py) | Full and partial verification records, costs, assertions, evaluation, cursor context and individual deletion checks |
| [requirements.py](requirements.py), [history.py](history.py) | Forward and reverse links, review, history, diffs and accepted text |
| [cheats.py](cheats.py), [evidence.py](evidence.py), [Rust runner](sha256/run/examples.py) | Macro expansion, specification checks, mutation records, known answers and concrete inputs |
| [agents.py](agents.py), [trial transcript](examples/claude-trial.md) | CLI health, bounded attempts, answer streaming and proposals |
| [build.py](sha256/build.py), [padding source](sha256/padding_bits.rs), [proof notes](sha256/READABLE.md) | Regeneration, terminology checks, proof assembly and source provenance |
| [page](page/page.js), [borrowed components](page/borrowed/README.md) | The page: cells, the proof-context pane, phrase boxes, requirements, trust, comparisons and evidence |

## HTTP interface

The page is one client. The interface exposes more than the page uses.

| Subject | Interface and conventions |
| --- | --- |
| Clause roles and names | `role` is `requires`, `ensures` or `let`. `role_was` preserves `given`, `then` and `name`. Unlabelled keys use `requires N` and `ensures N`. The `len64_padding_be` keys `message`, `message_len`, `message_is_prefix` and `fewest_zeros` became `tail`, `tail_len`, `tail_is_prefix` and `zero_bytes_under_64`. The function `fewest_zeros` keeps its name. The builder checks documentation, labels, uniqueness and let bindings. |
| Notes, links and coverage | `POST /api/note` and `DELETE /api/note/<id>` anchor notes to objects, clauses, ranges, passages, phrases or links. Read `notes[].quote` and `stale`. Trace destinations carry `relation`. The document has `coverage`, `unresolved` and `root` IDs. Clauses have `standard`, objects have `read`, and each root has `review`. Prompts use the terminology guide. |
| Verification runs | `run` includes `no_cheating`, `current`, `partial`, `notes`, `args`, `seconds` and the verifier version. JSON mode suppresses the printed line, so `summary` formats Verus's own numbers and `summary_source` identifies their origin. `counted` uses AIR query ownership. `cost` has `micros` and `rlimit`. A partial check cannot establish the full strict result. A legacy file may get an ordinary result alongside its strict rejection. `/api/status` reports both tools. |
| Items | Object fields include `owner`, `indent`, `mode`, `item`, `attrs`, `visibility`, `trusted` and `assumes`. Members are dedented and export restores the indentation. Read `whole` when present, otherwise concatenate `statement` and `body`. This keeps enclosing trait and macro delimiters out of independently editable pieces. The document supplies `title`, `code`, `root` and `outside`. |
| Proof context and assertions | `POST /api/context` takes `object, at` and returns source bindings and facts visible at that point. It cannot expose the solver's internal state. `POST /api/holds` takes `claim`, optional `person` and strategy `by` (compute, bit_vector or nonlinear_arith). Stored `claims` include the strategy, time, answer and staleness. `POST /api/eval` accepts `expr` and independently checks a candidate literal with Verus. |
| History, diffs, proposals and events | `GET /api/history?before=7&limit=50`, `/api/diff?from=1&to=2`, `/api/export?version=1`. See `last`, `revisions` and `verified`. `/api/proposals?decided=1` includes completed decisions. Trial reports expose `rechecks`, `passed`, `trust_added` and `needs_person`. Stale proposals cannot be accepted. `/api/events` sends initial states, same-version deltas and agent steps. `/api/document` supports ETag and 304. `/api/add` accepts a passage ID in `after`. |
| Questions and agent work | `/api/ask` streams `answer.id` and `answer.delta` on the event stream and caches completed answers. `/api/work` records attempts. The [signed-in Haiku trial](examples/claude-trial.md) covers both routes, a cache hit and a verified one-line insertion. For an instruction starting with “Add a one-line comment”, the model selects a unique line. The store preserves the rest of the body. |
| Deletable ranges and unused items | `removable` gives body ranges confirmed individually after verification settles. `removable_lines` counts distinct affected lines. Combinations require another verification. `unused` means unreachable from the named roots. `same_as` compares meanings. `ghost` gives proof ranges in the complete editable item. |
| Identity, references, rename and move | `GET /api/object/<id>` also accepts a qualified name or `@<hash>` and returns `item`, `claims`, `steps` and dependencies. `refs`, clause `expr`, `uses` and `ast` describe source and resolved terms. `POST /api/rename` checks the revised text before saving. `/api/move` changes notebook order while preserving Rust nesting and source order. `/api/query` combines filters, including `closure=spec:<id>`. Save a query with `POST /api/views`, list with GET and use `?view=<name>`. |
| Macro expansion, obligations and tests | `expanded.fn` and `expanded.module` use rustc and the matching macro. Clause `verus` is null without a corresponding named obligation. `obligations` retains the caller's full labels. `tested` has `runs, counterexamples, at, changes`. The installed executable-spec macros reject the mathematical `int` parameter of `zeros`. The Rust runner supplies the concrete runs. There is no generated `proptest!` suite. |
| Known answers, planted changes and specification checks | `kats` gives totals and the rows on `digest`. The backend records the actual strategy `by (compute_only)` or `spec_eval.py`. `mutants` gives full records on the document and counts on items. `rejects` contains only named failure IDs. `examined` separates `gaps`, `undecided` and `not_examined`. See per-item `findings` and `undecided`. The proof and scope are described above. |

### Identity and coordinates

Fresh IDs derive from the qualified name. Renames retain the ID. A meaning hash covers the normalized resolved statement, its transitive specification dependencies and specification bodies. It ignores local binder names and proof or executable bodies. Erased aliases and trait headers use source tokens where Verus supplies no surviving expression. A separate check key covers proof inputs, including bodies. Reuse requires that key to match. A rename can trigger another check.

Offsets are half-open character ranges. Item ranges use the dedented statement followed by its body. Clause tree coordinates start at the expression. Cursor queries and deletion checks use offsets in the body. Macro-generated nodes can carry `expanded: true` with the enclosing source span. An editor should treat that span as a unit.

## Reproduce

```sh
export VERUS=/path/to/verus
python3 sha256/run/fetch.py  # only when vendor/ is absent
python3 sha256/build.py --check
CHEATS_VERUS_TESTS=1 python3 -m unittest discover
(cd sha256/run && python3 -m unittest)
python3 cheats.py --json sha256/sha256.rs
```

The build rewrites generated sources and the evidence receipt. The unit tests need `VERUS`. Most of the 31 tests in `test_store.py` run Verus on the whole proof, so the 115 tests take about 20 minutes. One file runs alone with `python3 -m unittest test_history`.

The page has its own checks, which drive it in Google Chrome and edit the database they run against. They expect the published crates, because one check waits for a counterexample. Start a server on a disposable database first:

```sh
python3 sha256/run/fetch.py  # only when vendor/ is absent
python3 server.py --db /tmp/checks.db --port 8741
npm install --prefix page/test
node page/test/run.mjs http://127.0.0.1:8741
```

The optional signed-in CLI trial described in [the transcript](examples/claude-trial.md) sends selected context to Claude.

## Borrowed code

The page uses CodeMirror 6, KaTeX and JupyterLab's cell icons, and takes colours from VS Code and Primer. [page/borrowed/README.md](page/borrowed/README.md) lists each source, its licence and what was changed. The fonts are STIX Two Text and Source Sans 3 under the SIL Open Font License, with the licences in [page/fonts](page/fonts).

## Licence

The notebook and the proof are under the [Apache License 2.0](LICENSE). The verified code is adapted from RustCrypto's `sha2` and `block-buffer`, which are licensed under MIT or Apache 2.0. The files in [sha256/upstream](sha256/upstream) are unmodified copies with both licences. FIPS 180-4 is a publication of the National Institute of Standards and Technology and is not subject to copyright in the United States. [NOTICE](NOTICE) lists each third-party source.
