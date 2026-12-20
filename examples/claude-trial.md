# Agent trials on `BlockBuffer::digest_pad`

## Authenticated Haiku 5.5 trial

On 19 December 2026 both HTTP endpoints ran through Anthropic's `ant` 2.22.0 and `claude-haiku-5-5`. The trial copied the fresh demonstration database into memory, checked its source and document against the shipped files, and ran Verus again. The copy contained no questions, proposals, steps or active locks. The trial disabled the background worker. Proposals went through the usual verification and decision path.

The first run revealed two problems. The answer attributed proof dependencies to the clause without sufficient evidence. A free-form rewrite put a line comment and the rest of the implementation on the same line. Verus rejected that attempt. A retry used a block comment, which passed Verus but lost the original line breaks. The test rejected that change.

The revised question prompt limits claims about proof dependencies. For a request beginning with “Add a one-line comment”, the model now selects a unique code line and supplies comment text. The notebook inserts the line, preserving the rest of the body. The following is the successful repeat. The event stream is summarized and the answer and added line are verbatim.

```text
GET /api/status
200  Verus 0.2026.12.13.c2ee748
     Claude signed in through ant, model claude-haiku-5-5

POST /api/ask
{"object":"17c936b5","clause":"whole_blocks","id":"trial","question":"What does the whole_blocks postcondition require of each message block?"}
200  {"object": "17c936b5", "clause": "whole_blocks", "id": "trial", "answer": "The whole_blocks clause of BlockBuffer::digest_pad states that for every index i with 0 <= i < blocks.len(), the element blocks[i] has length 64, so each message block passed to compress during this call is 64 bytes long (one 512-bit block, section 5.2.1).", "used": ["17c936b5", "9616acc3", "0ec7b360"], "model": "claude-haiku-5-5", "version": 1, "cached": false, "stale": false}

GET /api/events  (subscribed before both requests)
15 answer events for trial. Their joined text matched the returned answer.
POST /api/ask  (same object, clause and question)
200  cached=true

POST /api/work
{"object":"17c936b5","task":"Add a one-line comment explaining when a second message block is needed. Keep every executable and proof statement unchanged."}
200  {}
asked Add a one-line comment explaining when a second message block is needed. Keep every executable and proof statement unchanged.
proposed The comment is placed before the branch test so a reader sees the condition under which the two-block path, with two calls to compress, is taken.
verus verification results:: 60 verified, 0 errors
strict True outcome accepted by the store version 2
+         // A second message block is needed when self.size() - pos - 1 < suffix.len(), that is, when the delimiter byte and the suffix do not both fit in the same 64-byte block after the buffered bytes.
```

The store accepted this proposal on the first attempt after the fix. The test checked the resulting diff, the absence of added trust or regressions, the saved step history and the release of the work lock. The delivered database stayed at version 1. The answer matches the [quantified clause](../sha256/sha256.rs#L1011) and the comment describes [the branch condition](../sha256/sha256.rs#L1033). Verus verifies code and specifications. A reader must judge the prose.

### Reproduce

Run `python3 -m unittest test_agents` for offline tests. To repeat the authenticated trial in the notebook directory, use a signed-in shell and the following command. Live requests send selected code and linked context to the provider and may incur charges. Responses can vary.

```sh
VERUS=/path/to/verus VERUS_TRIAL_SEED_DB=sha256/store.db python3 test_agents.py --live
```

Omit `VERUS_TRIAL_SEED_DB` to start from the source and run the checks without a preloaded evidence cache.

## Earlier signed-out and offline tests

On 19 December 2026 the local HTTP server imported `sha256/sha256.rs` and `sha256/fips.json` into a fresh in-memory store. Verus resolved the source. The background verifier was disabled for this trial. Both requests used the installed Claude Code 2.1.287 CLI. It reported no signed-in account, so the two calls could not establish that an authenticated model will answer or propose a valid edit.

### Installed CLI

The [CLI streaming flags](https://code.claude.com/docs/en/headless#stream-responses) were accepted. The CLI listed only `StructuredOutput` in its available tools. Its error was `authentication_failed`. Local paths, timestamps and unrelated fields are omitted from the following transcript.

```text
GET /api/status
200  Verus 0.2026.12.13.c2ee748
     "claude": {"ok": false, "error": "not signed in"}

POST /api/ask
{"object":"17c936b5","clause":"whole_blocks","question":"What does the whole_blocks postcondition require of each message block?"}
409  {"error":"Claude is not signed in."}

POST /api/work
{"object":"17c936b5","task":"Add a one-line comment explaining when a second message block is needed. Keep every executable and proof statement unchanged."}
200  {}

GET /api/events  (subscribed before the requests)
working  17c936b5  Claude  attempt 1 of 4
step     asked     Add a one-line comment explaining when a second message block is needed. Keep every executable and proof statement unchanged.
step     gave_up   Claude is not signed in.
working  {}

GET /api/object/17c936b5
200  steps = [asked, gave_up]
```

The store remained at version 1 with no proposals, cached answers or active locks. The HTTP 200 for `work` acknowledges the request. The final step records the outcome.

### Offline transport test

A separate test supplied [structured output events](https://code.claude.com/docs/en/agent-sdk/structured-outputs#recognize-the-structuredoutput-tool-call) from a fixture to the parser. The same HTTP server streamed 12 answer fragments for request `qa0`. Joining their `delta` fields gave the fixture text `Demonstration fixture. No model ran.`

Repeating the question returned `cached: true` with no second fixture invocation. Posting the full answer response to `/api/note` created a current note on `whole_blocks`. Its quote was the expression `forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64`.

### Ant before sign-in

A second run used `ant` 2.22.0 with `claude-haiku-5-5`. With no saved profile the status endpoint reported signed out, Ask returned 409, and Work released the item after recording the sign-in error. The installed CLI also sent both request shapes to a local fixture. The answer arrived in seven visible fragments. The proposal returned the required body and explanation. No remote model generated these fixture values.
