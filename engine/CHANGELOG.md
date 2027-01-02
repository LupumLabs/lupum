# Changelog

All notable changes to the LUPUM engine crates, CLIs, MCP firewalls, and language SDKs
are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this
project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html) (pre-1.0:
minor releases may refine unstable contracts when noted below).

## [0.1.5] - Unreleased

### Breaking Rust migration for 0.1.5 (`lupum`, `maximum`, `lupum-plugin`, `maximus`, `lupi`)

- **`lupum` 0.1.5:** Replaces `Component` and `view::*` with atomic `Environment` (`Proposal` + infallible `commit`), typed `EnvWorld`/`EnvSchedule`/`EnvAppBuilder` staging, `u64` metered `Limits` and `Work` reservations, `rlvr` typed `Episode`/`ForkGroup`/`Rubric`/`VerifierSession` replay (with `rlvr::Encoder::field` and bulk slice encoders enforcing a 64-level nesting cap), scientific `viewport` v2 (`CubicalLattice`, `Series1D`, `TimeBase`, `ShaderMask`, `SceneBuilder`, `ViewRequest` builders, `ControlBindings`, `ViewportCamera`, `LinearRgba`), checked host `PendingSettlement` with scorable refusals, seeded resets, and streaming bounded-byte / bounded-depth (64-level) fail-closed non-finite float JSON serialization, plus an expanded Bevy-0.20.1-compatible `lupum::prelude`. See `engine/components/lupum/MIGRATION.md`.
- **Formal kernel proofs:** Extracts the pure integer kernel (`work_meter`, `step_fsm`, `score_gate`, `scene_budget`, `clock_grid`) via Charon/Aeneas into `proofs/MinervaExtract/LupumKernel/` with 40 `#guard_msgs`-verified Lean 4 theorems (including unconditional totality for `score_gate`) and zero local axioms; `ViewportScene::decode` now pre-checks layer work and charges peak explicit `SimplicialMesh` incidence scratch against `ViewportPolicy::max_bytes` before topology construction.
- **`maximum` 0.1.5 & `lupum-plugin` 0.1.5:** Ported all 7 `maximum` domains (`attest`, `audio`, `audit`, `finance`, `media`, `search`, `tabular`) and `lupum-plugin` `Adapter` to the `lupum` 0.1.5 `Environment`/`Operation`/`PendingSettlement`/viewport contracts, removed `Adapter::select` in favor of `viewport`-gated `ControlBindings` and `Adapter::interact` (requiring the committed display revision, bound control index, `Action`, and `CancelSignal`), and excluded repo-local integration fixtures from packaged `.crate` tarballs.
- **`maximus` 0.1.5, `lupi` 0.1.5, and polyglot SDKs (`lupum-py`, `lupum-ts`, `lupum` Ruby):** Aligned workspace manifests, lockfiles, and `engine/py` license packaging (`LICENSE-MIT`, `LICENSE-APACHE`) for 0.1.5 (`maximus` gateway depends on `anna 0.2.0`; workspace lockfiles stay pinned to local `engine/wolves` 0.1.3 under `^0.1.3`, which is semver-compatible with published crates.io `wolves 0.1.4`).
- **`lupi` client security defaults:** `LupumClient::new` rejects gateway URLs with embedded userinfo or fragments; `with_bearer_token` refuses plaintext `http://` to non-loopback hosts by default (opt in via additive `allow_insecure_http_bearer(true)`); `update_route` and `reset_route_circuit` enforce single-segment `[A-Za-z0-9._:-]` (`1..=128` bytes, rejecting `.`/`..`) with percent-encoding; `fetch_analytics` rejects `task_group` values exceeding 1024 bytes or containing control characters before RFC 3986 percent-encoding.
- **`lupi` SSE, decode-error, and TUI hardening:** `summarize_sse_payload` strips ANSI/OSC/bidi/control sequences, redacts credentials (including configured bearer tokens across all branches) in decoded JSON keys/values and raw payloads, fails closed on malformed JSON-looking payloads, and caps summaries to 256 chars; `ClientError::Decode` suppresses rejected values from data-mismatch errors while preserving syntax/EOF categories; `stream_events` derives its default idle chunk timeout from `request_timeout` clamped to `[45s, 86_400s]` (override via `with_sse_idle_timeout`, capped at `86_400s`); TUI coalesces SSE burst refreshes over 250ms with close-time flush.
- **Gateway HTTP boundary (`maximus`):** Enforced strict pre-trim key and header validation (rejecting duplicate/conflicting `Idempotency-Key` and `x-lupum-session` headers, conflicting `x-lupum-session` header vs `lupum.session_id`, `>256`-byte keys, control characters, and leading/trailing whitespace even when numeric IDs are also supplied) while preserving `0.1.4` WAL key compatibility; clamped `/v1/kalos/analyze/media` body cap to `max_http_body_bytes.min(12 MiB)`.
- **S3 & SSE hardening (`maximus`):** Added `X-Content-Type-Options: nosniff` and `Content-Disposition: attachment` on S3 `GET`/`HEAD` responses; capped `/v1/stream?kinds=...` to `<= 16` entries, `<= 512` total bytes, `<= 64` bytes per entry, and ASCII `[A-Za-z0-9_-]` characters; moved pending SSE subscriber cleanup onto `ServicePipeline` so drops outside a Tokio runtime or after router discard drain synchronously before subsequent admissions; disconnected persistently lagged SSE readers after bounded lag notifications.
- **Scan & attestation hardening (`maximus`):** Fail closed on Wolfgang `scan_truncated` inputs and outputs across `PluginRegistry`, MCP `tools/call` (including unmasked, deeply nested, and JSON-escaped outputs), chat ingress, and agent tool-argument enforcement whenever `prompt_injection` or `exploit_scan` is set to `Block` (audit-only configurations do not block on `scan_truncated`, while independent `max_scan_bytes` structural JSON masking caps still redact oversized MCP outputs); harden SLSA provenance attestation signing/verification with domain-separated `u64::to_be_bytes` length-prefixed `lupum.slsa.canonical.v2` framing rejecting control characters, mismatched schema, and legacy v1 signatures.
- **Plugin boundary hardening (`maximus`):** Enforce atomic per-session / rolling-window FIFO-evicting `max_tool_calls` ceilings across HTTP (`x-lupum-session`) and MCP (`_meta.session_id`); fail closed to `Restricted` on unparseable or oversized HTTP plugin payloads with `Internal` floor and mandatory output masking; bound async plugin execution with per-plugin concurrency isolation, registration-generation checks (including contended lookups), and cancel-safe wall-clock `DEFAULT_PLUGIN_EXECUTION_TIMEOUT` / `invoke_plugin_async_with_timeout`.

## [Unreleased]

### Breaking Rust migration for 0.1.4

- The approved pre-1.0 cutover gives `lupum` to the component SDK and
  `lupum-plugin` to the in-process adapter. Implement `lupum::Component` and
  bind an authorized rollout with `lupum_plugin::Adapter::bind`. The SDK's
  `host` feature enables policy checks and settlement. The adapter uses
  `alloc` and Serde directly and drops the old `alloc` and `serde` switches.
- The 0.1.3 standalone `CapabilityPlugin` trait and the gateway's local trait
  are distinct Rust types. Pin both old crates to `=0.1.3` to keep those
  imports, or import the trait, manifest, permit and handle together from
  the gateway's `lupum_plugin` module and recompile. The gateway retains the
  versioned manifest format and existing HTTP operations.

### Security

- **`lupum::tabular`: memory for a wide table.** Every short row was filled up to the width of the
  header, so that 512 KiB of CSV, sent to `POST /v1/data/analyze` or the MCP tool, could take some 30
  GiB. Now a row takes the memory of the cells that it has, and the answers are the same.
- **`lupum::tabular`: columns to be anonymized** were only made pseudonyms in the preview. Grouped
  by such a column, the groups had its real values, and a column of numbers had its real minimum,
  maximum and mean. Now a pseudonym stands wherever a value would, and the `inferred_type` of such a
  column is `string`, or `empty` if it has no value. A name in `anonymize_columns` that is no column
  is refused, where it was passed over, and so is a `metric_column` that is anonymized. With any
  name given, a table is refused if its first line is blank, if a row has not one cell for each
  column, if a quote stands where RFC 4180 has none, or if a value has a line break, as a value
  could then stand under another name. An empty name asks for a column without a name, and for
  nothing if there is none. The byte order mark that spreadsheets put first is no longer part of the
  first name, a doubled quote in a valid row is one quote, and the preview is CSV that can be read
  again. This also holds for `POST /v1/data/analyze` and the MCP tool.
- **Ruby `Lupum::Tabular`: columns to be anonymized** were only made pseudonyms in the preview.
  Grouped by such a column, the groups had its real values, a column of numbers had its real
  minimum, maximum and mean, and Ruby could print a number that is too large in a warning. Now a
  pseudonym stands wherever a value would, and the `inferred_type` of such a column is `string`, or
  `empty` if it has no value. These raise `Lupum::Error`: a name in `anonymize_columns` that is no
  column, a `metric_column` that is anonymized, and, with any name given, an empty first line or a
  row that is not empty and has not one cell for each column, as a value could then stand under
  another name. An empty name asks for a column without a name, and for nothing if there is none.
  The byte order mark that spreadsheets put first is no longer part of the first name. `false` for
  all of `anonymize_columns` asks for nothing, as `nil` does.
- **`beowulf`: secrets in shortened diagnostics.** `bound_redacted_diagnostic`, which the gateway
  uses for error messages, could show a card with a tab or a line break in place of a space, and the
  start of a key, token or card that its scan limit had cut short. Neither is shown now. Text beyond
  the scan limit is cut at the last character that no secret can go on after, so a long text without
  one, such as a page of digits, is not shown at all. A CRLF becomes one space and not two.
- **`plethos`: a classification with other characters in it**, such as `restricted!`, or one in
  quotes, is now taken for what it is stored as. Before, the object was stored as `restricted` or
  `confidential`, but secrets in it were not masked, and a `restricted` one was still sent to R2. A
  `PUT` whose `x-lupum-classification` is not ASCII, or that has more than one, is refused with 400.
  Before, the first was taken for `internal`, and only the first of several counted. Objects that
  were stored so before stay as they are, here and in R2. To correct one, first keep a copy of it in a
  safe place, as nobody else may have one. Then delete it, see that it is gone from R2, and store it
  again under the classification that was meant. If the gateway has a `storage_dir`, the old bytes stay
  in its `blobs/` folder, without which it does not start, so keep that private.
- **`plethos`: objects read from R2** are taken for confidential, because R2 does not tell their
  classification, and are sent with `Cache-Control: private, no-store`. Before, they were taken for
  `internal`, so a cache between the gateway and the client could keep and share one that was stored
  as confidential. Those that were read before stay `internal`: store such an object again with its
  classification, and clear what caches in between still have of it.
- **Lean verifier: code after a string.** The checks for `#eval`, `sorry` and the like, which run before
  a file is given to `lean`, took a `/-` or `--` in a string for the start of a comment and skipped the
  code after it. Now a comment is only skipped if it comes after white space. After what can be read in
  two ways, such as `("a")`, `"{"` or `a--b`, nothing is skipped any more, and so it is from where a
  file may define a parser of its own, as with `syntax` or `macro`. Documentation is only skipped if Lean
  surely does not run code in it, as the option `doc.verso` has it do: if the verifier calls `lean` or
  `lake env lean`, neither the file nor the arguments name that option, and there is no `--plugin`,
  `--load-dynlib` or `--setup`. A program that is called `lean` has to be Lean itself, and the modules
  that it can import are trusted, as `LeanVerifierConfig` now says. The word `extern` is refused
  anywhere in the code, but not in a longer unquoted name such as `extern'` or a quoted name that
  follows white space before any conservative fallback (a quoted name after punctuation such as
  `(«my extern name»)` is still refused conservatively), as a bracket in a string could hide it from
  the check for attributes.
- `lupum ci-audit` and `POST /v1/ci/audit` now scan the full accepted artifact (up to 512 KiB) for
  prompt injection and exploits. Before, only the first 128 KiB were scanned for exploits and
  injection (while secret masking already covered the entire artifact), so a file with an attack
  after 128 KiB could be certified. They also find an `axiom` in Lean that is not first in its
  line, as in `private axiom a : False`, skipping confidently recognized comments and unambiguous
  string literals, and excluding qualified identifiers (such as `Foo.axiom`), backtick name literals
  (such as `` `axiom ``), single-word guillemet-quoted identifiers without apostrophes or
  punctuation (such as `«axiom»` or `Foo.«1axiom»`), and whitespace-preceded quoted identifiers
  before any conservative fallback; ambiguous syntax (such as a quote or guillemet immediately after
  punctuation, e.g. `Foo.«my axiom name»` or `Foo.«1'axiom»`, or an interpolated string containing
  `{`), or the first documentation comment when `doc.verso` is named, causes subsequent comments,
  strings, and quoted names containing spaces, punctuation, or apostrophes to be scanned
  conservatively.

### Fixed

- **`wolfgang-mcp-http`: acknowledged expiry-receipt cancellation during shutdown.** Idle
  task-expiry receipt appends now use an explicit per-operation cancellation handshake with the
  persistence worker (`ReceiptAppendOutcome::{Written, Cancelled}`), performing tail verification
  read-only before any file mutation and clearing the timer abort handle under `ctx.core` so clean
  shutdown does not poison `core.fatal` with a synthetic cancellation error while real persistence
  or chain-validation errors still fail closed.
- **`wolfgang-mcp-http`: strict receipt-chain validation and survey response defense-in-depth.**
  `ReceiptLog`'s tail verification now parses receipt lines with `wolfgang_mcp::strict::parse` and
  requires exactly the two `chain`/`receipt` fields (with an object receipt), rejecting duplicate
  keys and extra fields fail-closed, and distinguishes a cut-off first record without modifying it.
  `execute_single_rpc` now also fails closed if a survey SSE loop observes a duplicate response for
  the same request ID.
- **`wolfgang-mcp-http`: supervised task cleanup and synchronized idle waiting.**
  `wait_tasks_idle` and `active_tasks` now coordinate under a single lock with explicit `Notify`
  waiter registration, and `ClientOutbox` (`push`, `push_best_effort`, and `pop`) pins and enables
  its `Notify` waiters under the queue lock. Supervised exchange and deferred-drainer tasks now
  pair their active-task count with `TaskCleanup` before spawning so aborting (including before
  first poll) releases both the registry slot and the active-task count cleanly. If a supervised
  task panics or exits unexpectedly outside shutdown, `TaskCleanup` publishes an unexpected-exit
  signal before dropping the guard so the proxy acquires the session lock and runs
  `fail_session_locked` before broadcasting cancellation, preserving any accepted reply already
  waiting for outbox capacity.
- If `plethos` reads from R2, a `GET` or `HEAD` of an object that the gateway does not hold is
  answered with 404 only if R2 answers with 404 too, if it was deleted here and R2 has not confirmed
  that, or if the key contains a standalone `.` path segment (such as `a/./b`). Keys with standalone
  `.` segments are not replicated to R2 because URL normalization would collapse them on the wire:
  write-through `PUT`s for such keys are refused, local misses return 404 without contacting R2, and
  existing local records with those keys stay readable and deletable locally (`local-only`). If R2
  cannot be reached, gives any other answer but 200, or has an object that the archive does not take,
  the answer is 502. That of a `GET` has the error `r2_read_failed`, and is `retryable` if the same
  request may work later. Before, that was a 404 too, as if there were no
  such object. But another 2xx, such as 204 or 206, counted as a 200, so an empty object or a part of
  one could be archived here. It stays as it is: if you find one, store the object again. In Rust,
  `ServicePipeline::plethos_get_object` returns `None` for all of these.
- What happens to an object in `plethos` reaches R2 in the same order. Before, an older version could
  replace a newer one there, and a deleted object could stay or come back, if a request was slow or
  its client went away. R2 is now asked for one change of an object at a time, and next for whatever
  is stored here by then, so `synced` can also mean that it has something newer. A `PUT` or `DELETE`
  may wait for an earlier change of the same object, and for others while 32 are on their way. After
  a minute, `x-lupum-r2-sync` is `error`, but the change goes on, and so it does if its client goes
  away. A gateway that is stopped with Ctrl-C first answers the requests that it has, and then waits
  up to a minute for what R2 has not answered. What is left then may still happen there, or not. A
  Rust program that serves `build_router` itself can call the new
  `ServicePipeline::finish_r2_changes` for that.
- An object that was deleted here is not read from R2 again before R2 has confirmed the deletion, but
  answered with 404. A `DELETE` says in `x-lupum-r2-sync` what became of it there, like a `PUT`. After
  an `error`, the same `DELETE` can be repeated and asks R2 once more, unless R2 has confirmed it since
  then. Before, it was always answered with 404.
- If R2 did not answer a change of an object, or neither confirmed it nor refused it with a 4xx
  status, it may still make that change after a later one. So `x-lupum-r2-sync` is `error` from then
  on for any other change of that object, also if R2 confirms it, and once deleted, the object stays
  so here. Repeating a change returns `synced` once R2 confirms it only when every earlier unanswered
  or ambiguous change for that object wanted the same state; after two distinct ambiguous changes for
  the same object, `x-lupum-r2-sync` stays `error` until the gateway restarts. All this is known until
  the gateway is started again, and of at most 65,536 objects. While there are so many, no other is
  changed in R2, and a `DELETE` of another is answered with 503 and the error `r2_is_behind`. That is
  `retryable` as long as one of them can still be settled. After that, only a restart makes room.
- Only 200, 201 and 204 count as stored in R2, and only 200, 204 and 404 as deleted there.
- **Gateway journals after a crash:** a gateway stopped while writing its `ethos` or `plethos`
  journal refused to start until the file was trimmed by hand. It now moves the unfinished last
  record to a `.torn-1` file beside the journal, or the next free number, and logs where it is. It
  does so only if that is how a record begins that the gateway could have written next. It checks
  the number, holds every field to the rules it writes by, and computes the digests again. Any other
  end still stops the start and leaves the file alone. So does an unfinished record in a file that
  is read-only or may only be appended to, any that cannot be copied, as on a full disk or in a
  folder where the gateway may not create files, any in a folder that cannot be synced, any in a
  Windows build, and any in a `polis` journal, which is not synced after each fact: the record may
  have been acknowledged.
- A crash that cost an `ethos` or `plethos` journal only its last newline no longer joins the next
  record to the last one. The next start writes the newline, unless the record could not come next,
  such as a copy of an earlier `plethos` event. That stops the start. If the file is read-only, the
  journal can be read as before, but takes no new records.
- A write to either that fails partway, as on a full disk, is taken back instead of damaging the
  next record. If it cannot be taken back, the journal takes no more records until a restart.
- An object that `plethos` had only partly stored when it crashed is stored again, not trusted. This
  version leaves the part in a file whose name ends in `.partial-1` or the next free number, which
  can be deleted while no gateway is running. Older versions could leave it under the name of the
  whole object. There, a file that only the gateway's own account can read replaces it. The same
  happens if that name is a link to a file, even to a whole object. In Windows builds the request
  fails instead, until the part is moved away or the link is replaced by a copy of the file that it
  leads to, while no gateway is running. Do not just remove the link, as the gateway does not start
  if the journal names an object that is missing. It also fails if another object there is a
  link to that part. Then put the part in the place of that link, under the link's name, while no
  gateway is running. And it fails while the link of another object there cannot be followed, as
  when its drive is not connected. New objects have the same permissions as before.
- An object in `plethos` that is replaced by one too large for the cache is no longer served from
  there until it expires.
- `PlethosObjectStore::verify_capability_token` no longer refuses the tokens of events that were
  written while the station had another name.
- An `ethos` deed that could not be written no longer uses up a number.
- `lupum eval` logs warnings and errors to standard error when it evaluates locally. Before, nothing
  showed them.
- `lupum ci-audit` and `POST /v1/ci/audit` no longer take a word in a comment or a string of a Rust file
  for `unsafe` code or an unfinished macro, and find `unsafe` on a line that also names `unsafe_code`.
  Where it is not clear what is code, all counts as code, as after a comment or a string without an end.
  Strings that begin like `cr"` are read as both old and new editions do, and either reading counts.
- `lupum ci-audit` and `POST /v1/ci/audit` read the license of a `Cargo.toml` as the expression that
  it is. `MIT AND GPL-3.0-only`, `GPLv3`, and `GPL-3.0-only` with a comment that names MIT are
  copyleft, and `MIT OR GPL-3.0-only` is not. A choice between the GPL and a license that it does not
  know, or one such as the MPL, counts as copyleft. `license-file = "COPYING.GPL"` does too. The word
  in a comment, a description or `package.metadata` does not. Only the first such license of a
  manifest is reported.
- They read a `package.json` as the JSON that it is, and only its own `license`, `licence` and
  `licenses` fields and those with names such as `licenseId`. A license there is judged in the same
  way, also in a list or an object. Every license in such a list counts, though some old packages
  meant a choice; `(MIT OR GPL-3.0-only)` is one. A `package.json` that is no JSON object, or whose
  license is in more than 64 lists and objects, is blocked as `license.unreadable_manifest`. JSON
  sent without a name counts as a `package.json` if its kind is given as `npm` or `package_json`.
  JSON that is only guessed to be one is now called `artifact.json` in the report. It is still read
  line by line, as is JSON with another name that is audited as npm's.
- `lupum sbom` and `POST /v1/attest/sbom` give the license of a `Cargo.toml` as Cargo reads it, also
  with escapes, in several lines, or taken from a workspace in the same file with
  `license.workspace = true`.

### Changed

- Before it adds an `ethos` or `plethos` record, the gateway checks that the journal still has the
  length and the last 64 KiB it left there. If not, or if the file is gone or was replaced, it
  refuses the record and every later one until a restart. Before, it wrote on and the next start
  could fail. What comes before those 64 KiB is checked only at the next start, as before. A journal
  that is still empty may be removed or replaced.
- An `ethos` or `plethos` journal that is a link to a missing file stops the start, because the
  drive it leads to may not be connected. Before, the gateway started with an empty journal. To
  begin one there, create an empty file first.
- The folders that lead to an `ethos` or `plethos` journal are synced, so that a power cut cannot
  take the journal with them. The gateway cannot sync a folder that it may not list. If it may not
  create anything in that folder either, it only logs a warning. If it may, this stops the start
  when the folder holds the journal's folder, and leaves the journal readable but without new
  records when it is the journal's own, or stops the start if a `plethos` archive has no `blobs`
  folder there yet. When it is further up, it only logs a warning. The `blobs` folder of a `plethos`
  archive is synced too, and an error of the drive as that is done stops the start. If the gateway
  may not list that one, the archive can be read and objects deleted, but none stored. Windows and
  some file systems cannot sync folders at all. There, and after a warning, a power cut could still
  lose a journal that was made or moved shortly before. Where folders cannot be synced at all, it
  could also lose an object that `plethos` stored shortly before. The next start then stops, because
  the journal names that object.
- A `plethos` archive survives a killed gateway, a power cut and a failed write only if nothing but
  gateways writes to its folder. Do not move or change `blobs` while a gateway runs. A `PUT` fails if
  the gateway finds another folder there than the one it started with, but it cannot notice every such
  change. If it could not open `blobs` as it started, start it again once it can, to store objects.
- An `ethos` or `plethos` journal that is not a regular file, such as a pipe or `/dev/null`, stops
  the start. So do a `plethos` event whose capability token was changed, and a record in either with
  the number 18446744073709551615, which no gateway can reach, as none could come after it.
- The gateway locks an `ethos` or `plethos` journal while it reads or writes it. If another process
  holds the lock, a start or a write fails at once. On a file system that has no locks, neither
  journal works. Older versions do not lock, so stop any that use the same journals first. On
  Windows, nothing can rename, replace or remove a journal that has records while the gateway runs.
- An `ethos` journal takes a deed only with up to 64 findings, the gateway's own among them, each
  with up to 2,500 characters of detail. Longer deeds that are already in one still open, if none
  takes more than 32 MiB. No request to `lupum serve` could bring one that does, as its
  configuration limits a body to 16 MiB. A Rust program could, if it uses the ledger by itself or
  starts a gateway with a larger `max_http_body_bytes`.
- Every `ethos` or `plethos` record that a journal refuses is logged as an error, including
  automatic `ethos` audits.

### Added

- `lupum ci-audit` takes several paths and whole folders, and prints one report of them. With
  `--fail-on-error` it exits with 3 if there is a blocker, so that it can guard a release, and always
  with 1 if no file could be read, and `--format summary` prints a line for each finding, up to
  10,000 blockers and as many warnings. In a folder it reads `*.rs`, `*.lean`, `*Cargo.toml` and
  `*package.json`, and skips `.git`, `.lake`, `node_modules`, and any non-symlink `target` folder
  with a regular `CACHEDIR.TAG` starting with the standard 43-byte cache-directory signature
  (explicitly naming an excluded folder still audits it). What it cannot read is a blocker. The
  report of a single file without options is as before. JSON reports for a folder or with options
  include a SHA-256 `evidence` digest on findings (bound to the declaration or whole file, and
  omitted for redacted/control-character/non-UTF-8 paths, unreadable tree entries, or files over
  1 GiB). `--baseline` takes a trusted earlier JSON report for a folder or with options (up to
  64 MiB and 20,000 findings, validating report schema, counts/ordering, per-line rule uniqueness
  among evidence-bearing findings, and per-path/per-line digest consistency; findings without
  evidence may share a displayed path and never suppress current findings) and leaves out what that
  lists, so that only what is new counts. `--forbid-em-dashes` makes a Unicode em dash (U+2014) a
  blocker (`text.em_dash`), also scanning `*.md`, `*.markdown`, `*.adoc`, and `*.asciidoc` in
  folders for em dashes only.
- [`anna`](https://crates.io/crates/anna), a `no_std` crate without dependencies that reads bounded
  lines and tells a log's crash-torn end from damage.
- **Lean proofs for `wolves::spoor`** in `proofs/MinervaExtract/WolvesSpoor`: 8 theorems about
  the model extracted from the Rust source. A trail records the least upper bound of its floor
  and everything it observed, a chain of attenuations admits only what every link admits, and
  `Restricted` data is refused by every external clearance. A test binds the source to the
  extraction.

## [0.1.3] - 2026-12-22

A security and governance patch release. It fixes masking, MCP firewall, and gateway faults
that fuzzing and review found, and adds an anti-spiral, campaign-governed auto mode to the
kernels. Upgrading is recommended for anyone who runs the gateway or either `wolfgang-mcp`
firewall, or relies on `beowulf` or Ruby gem masking. No published API was removed or changed.

### Security

- **`beowulf` and the Ruby gem: card numbers beside other digits.** A card next to other
  numbers, such as `4111 1111 1111 1111 2027`, could be left visible. A card written whole,
  in fours, or as 4-6-5 is now masked when spaces or hyphens separate it from the digits
  beside it. A card is 13 to 19 digits that pass the Luhn check and start as a card network's
  numbers do. The gem also masks any other number that passes the check when it stands alone.
- **`beowulf`: card numbers at the end of a sentence.** A card followed by a full stop was
  left visible. A point now counts as part of a number only between two digits. A card
  glued to a letter or digit, or followed by a decimal part, is still read as another token.
- **`beowulf`: newer Mastercard numbers.** Mastercards that start with 2221 to 2720 were never
  masked. They are now.
- **`beowulf`: tokens at the end of a sentence.** A full stop after a JWT no longer keeps it
  from being recognized. A JWT still needs three parts of at least 10 characters, the first two
  starting with `eyJ`.
- **`beowulf`: more keys.** Stripe secret and restricted keys (`sk_live_`, `sk_test_`,
  `rk_live_`, `rk_test_`) and GitHub refresh tokens (`ghr_`) are now recognized, from 20
  and 24 characters. A `~` no longer ends a bearer token, which still needs at least 16
  characters after `Bearer`.
- **`beowulf`: matches created by masking.** Masked text is scanned again until nothing
  more is found, so a key glued to a masked block no longer survives. Text that has not
  settled after eight rescans is masked whole. Overlapping matches are masked as one span of
  the most sensitive kind.
- **Ruby gem: overlapping matches.** Keys, SSNs, cards, and emails were masked one kind after
  another, so a key or an SSN could cut a card or an email short:
  `123-45-4111-1111-1111-1111` kept twelve digits of the card. Every kind is now found in the
  original text before any is masked, and overlapping matches share one mask.
- **Ruby gem: unfinished private keys.** A PEM private key with no end marker is now masked to
  the end of the text, as `beowulf` does.
- **Ruby gem: slow scans.** Text full of private key openings, or of JWT openings such as
  `-eyJ`, took time that grew with the square of its length. Both are now scanned in linear
  time.
- **`wolfgang-mcp`: number admission.** Numbers are bounded by their canonical exponent
  rather than their spelling, so equal values are admitted or refused alike, and a nonzero
  number whose exponent most readers cannot parse is refused.
- **`wolfgang-mcp`: cards inside numbers.** A card number in any digit run of a JSON
  number, including its fraction or exponent, now labels the value that carries it.
- **`wolfgang-mcp` and `wolfgang-mcp-http`: invisible text in tool reviews.** Every
  character that Unicode treats as ignorable, and every bidirectional control, is escaped
  when server text is printed for review, so a tool description cannot hide or reorder
  what the reviewer sees.
- **`wolfgang-mcp` and `wolfgang-mcp-http`: receipt repair.** An unterminated tail is cut
  from the end of a log only when a verified record precedes it and its bytes have the form
  of a receipt record cut off mid-write. The tail's own chain value is not checked. A log
  that ends in anything else is refused and left as it is.

### Fixed

- **`lupum`: a failed start no longer disables a running gateway.** `lupum` and `lupum proxy`
  opened the data folder before they took the port. A second start on a busy port failed, but
  had already taken the folder over, and the first gateway refused new turns until it was
  restarted. The port now comes first.
- **Ruby gem: loads under Bundler on Ruby 3.4 and later.** `require "lupum"` failed unless the
  Gemfile named `csv`. Only `Lupum::Tabular` needs it now, and says so when it is missing.
- **Ruby gem: `Client#inspect` hides the bearer token.** It shows the gateway's host alone.
- **Policy denials say why.** Plugin and `beowulf` denials list each violated rule, within
  1 KiB, and name missing capabilities instead of counting them. Error codes and types are
  unchanged.
- **READMEs.** The examples for `lupum` campaigns, `lupe`, `lupo`, `lupum-plugin`,
  `wolfgang-mcp`, and `wolfgang-mcp-http` work as written. The firewall READMEs explain how to
  verify a receipt log and when to mark a remote server `external`. The Python and npm READMEs
  say which platforms have prebuilt packages.

### Added

- **`loup::campaign`** (feature `campaign`): a `#![no_std]` governance state machine for
  long-running producer campaigns. It bounds stalled turns, unreviewed work, and turn size,
  latches escalations until an owner acts, and separates producer, adjudicator, and owner
  roles. Its enums and the `CampaignLimits` and `CampaignState` structs are
  `#[non_exhaustive]`: match with a wildcard arm, and build the structs with `strict_research`
  or `new`, then assign fields.
- **`loopem::GovernedAutoKernel`**: an auto mode in which `loup::campaign` authorises
  every turn before dispatch. The next turn, completion, and release wait until its outcome
  is recorded. The existing `AutopilotKernel` is unchanged.
- **Lean proofs for `loup::campaign`** in `proofs/MinervaExtract/LoupCampaign`: 19 theorems
  about the model extracted from the Rust source, including a bound on consecutive
  non-advancing turns. A test binds the source to the extraction.
- **Governed auto mode in `lupum`.** A program that embeds the gateway can open a campaign for
  a session with `ServicePipeline::open_campaign`. Every auto mode run of that session is then
  held to its ceilings, `signal_campaign` can stop one early, and `run_governed_auto` reports
  on the run and the campaign together. A campaign also lowers each reply cap to
  `max_turn_loc` tokens. `POST /v1/autopilot/runs` accepts `campaign_limits`, which can only
  tighten them, and the run, resume, and reconcile responses gain an optional `campaign`. Its
  `phase`, `escalation`, and `refusal`, and a `halted:campaign:<tag>` status, are stable
  snake_case tags such as `stall_turns_exceeded`. Later releases may add tags, so accept ones
  you do not know. `halt_detail` has the numbers. Campaigns live in memory and are lost on
  restart. The stock `lupum` binary opens none, so there `campaign_limits` is refused with
  `400`.
- **`lupum`: open access warning.** `lupum` and `lupum proxy` warn on stderr when they listen
  beyond loopback with no token required. They still start.
- **`lupi --version`**, also `-V`. Its errors are readable text instead of debug output, and
  `--help` lists the environment variables and the default URL. Exit codes are unchanged.
- **`wolfgang-mcp --version`**, also `-V` and `version`. `--help` works after each command, and
  `pin` says when a server may have closed before answering.
- **`lupe` and `lupo` re-export `hce` and `loup`**, so either works as the only dependency.

### Behaviour to check when upgrading

- In the Ruby gem, `original_len` counts the masked token alone: no `Bearer ` before it and no
  separator after a card. `redactions` are listed in text order.
- An oddly grouped card (in pairs, fives, or 8-8) is masked when it stands alone, but may
  stay visible when other digit groups adjoin it. `0.1.2` masked some of these and missed
  others.
- Rows of four-digit numbers separated by single spaces can hold a chance match for a card and
  be masked in part.
- `beowulf` no longer reads a key prefix inside a name as a key when the name starts the text,
  so `ask_live_support_agent` stays as it is.
- Secrets that directly follow an escape such as `\n` in raw JSON text may stay visible, as in
  `0.1.2`. Decode the text first, as the tool-call and JSON checks of `beowulf` do.
- `wolfgang-mcp` and `wolfgang-mcp-http` refuse a few extreme numbers and foreign receipt
  tails that `0.1.2` accepted.

### Notes

- Prebuilt programs and native packages no longer contain folder paths from the machine that
  built them.
- The Ruby gem recognizes fewer secrets than `beowulf`. It does not mask Stripe or Google
  keys, GitHub tokens other than `ghp_` and `gho_`, Slack `xoxa-` tokens, or AWS `ASIA` key
  ids, and it reads a bearer token only after `Bearer` in that spelling.
- The plugin ABI stays `lupum:capability/plugin@0.1.2`, so existing plugins keep working.
- Governance roles are arguments that the kernels take at their word. A host must
  authenticate reviewers and owners before passing them.

## [0.1.2] - 2026-12-20

LUPUM `v0.1.2` establishes deterministic information-flow security (`wolves::spoor`),
standalone stdio and Streamable HTTP MCP firewalls (`wolfgang-mcp` and
`wolfgang-mcp-http`), a `#![no_std]` `MIT OR Apache-2.0` capability-gated plugin
boundary (`lupum-plugin`), zero-config `lupum proxy` and CI-grade `lupum eval` CLIs,
shared `wolves::spoor` and observability support across the Rust, Python, TypeScript,
and Ruby SDKs, and a prerendered Leptos 0.8 hosted console at
[lupum.io/console](https://lupum.io/console/).

### Highlights

#### 1. Deterministic Information-Flow Control (`wolves::spoor` and `beowulf`)

- Extracted the `#![no_std]` `wolves` policy kernel (`engine/wolves`) for capability
  grants, data classification egress rules, tool policies, and budgets.
- Added `wolves::spoor`: monotonic `Confidentiality x Integrity x SourceSet` labels,
  provider/tool `Clearance` ceilings, raise-only `Trail` tracking, fail-closed
  `check_egress`, and structured `FlowDenial` diagnostics.
- Extracted the `#![no_std]` `beowulf` enforcement engine (`engine/beowulf`) for
  policy evaluation, credential/PII masking, and prompt-injection and exploit scanning
  over `wolves`.
- Enforced `wolves::spoor` trust boundaries end-to-end across `/v1/messages`,
  `/v1/chat/completions`, `/v1/rollouts`, `/v1/autopilot/runs`, `/v1/agents/run`,
  `/v1/evals/run`, `/v1/mcp`, and `/v1/plugins/{plugin_id}/invoke`.
- Added suite-level and per-case `spoor_floor` enforcement with `O(cases + routes)`
  exact-target preflight and single-target pinned routing policies in `/v1/evals/run`,
  plus cryptographic binding of `spoor_trail` and `spoor_rises` into
  `EvalSuiteReport` SHA-256 digests.
- Persisted committed episode spoor provenance in `lupum.episode.v1` WAL records and
  added live `spoor_flow_denied` SSE telemetry on `GET /v1/stream`.

#### 2. MCP Security Firewalls (`wolfgang-mcp` and `wolfgang-mcp-http`)

- Added `wolfgang-mcp` (`engine/wolfgang-mcp`), a std-only, `#![forbid(unsafe_code)]`
  stdio firewall for MCP servers with strict JSON-RPC framing, canonical digests,
  spoor labeling, fail-closed egress checks, sealed-den opaque handles, and signed
  receipts.
- Added tool-definition pinning (`wolfgang-mcp pin --policy` merge and drift reports),
  proactive `tools/list` refresh on `notifications/tools/list_changed` and cache miss,
  provenance-tracked MCP Tasks and sealed-tool task support, and single-use
  human-release elicitation for flow denials.
- Added an isolated Unix-socket `ledger-daemon` and `--ledger-socket` client to share
  monotonic spoor labels across sibling MCP wrappers without trusting server
  processes with direct ledger file writes.
- Added `wolfgang-mcp-http` (`engine/wolfgang-mcp-http`), reusing the sans-I/O
  Streamable HTTP/SSE transport codec and session driver for remote MCP servers with
  redirect-free HTTPS, tool pinning, and write-before-reveal ledger commits.

#### 3. Capability-Gated Plugins, Zero-Config CLIs, and Multi-Language SDKs

- Added `lupum-plugin` (`engine/lupum-plugin`), a `#![no_std]` `MIT OR Apache-2.0`
  capability-gated plugin boundary with manifest validation, RAII settlement, and a
  two-phase registry wired into `ServicePipeline`, `LupumBuilder`, `GET /v1/plugins`,
  and `POST /v1/plugins/{plugin_id}/invoke`.
- Added `lupum proxy` (zero-config local multi-provider gateway auto-detecting
  `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, and `GEMINI_API_KEY`, with Wolfgang enabled
  by default; `--local` adds deterministic local routes alongside any detected
  providers, and starts with local routes alone when none of those three keys are set)
  and `lupum eval` (CI-grade multi-route RLVR benchmark runner with
  `--spoor-confidentiality`, `--spoor-integrity`, `--spoor-source`,
  `--min-pass-rate-bps`, and table, Markdown, or JSON output).
- Modularized provider adapters, verifier crates, `FilePartitionStorage` WAL codecs,
  and `ServicePipeline` (`autopilot`, `policy`, `agent`, `telemetry`) across
  `engine/host`.
- Expanded the gateway OpenAPI 3.1 surface to **111 unique paths / 116 operations**
  and **20 baseline live checks** (21 when inactive targets are present) on
  `GET /v1/diagnostics/network`, with `If-Match` /
  `X-Lupum-Policy-Etag` optimistic concurrency and autopilot billing reconciliation
  (`/v1/autopilot/runs/{session}/{cancel,reconcile,resume}`).
- Extended all four language SDKs with shared `wolves::spoor` flow control, structured
  flow-denial errors, and live observability:
  - **Rust (`lupum`, `lupi`)**: `EvalBuilder::{spoor_floor, case_with_spoor}`,
    `ServicePipeline::{get,list,query}_episodes_with_spoor`, and `lupi` terminal
    monitor spoor columns and live flow-denial alerts.
  - **Python (`pip install lupum`)**: in-process `Gateway` with `spoor_floor` across
    chat, rollouts, autopilot, agents, and evals, structured `SpoorFlowDeniedError`,
    committed episode provenance, plugin listing/invocation, and `mypy --strict`
    typing stubs.
  - **TypeScript / Node.js (`npm install lupum`)**: native N-API bindings with
    `isSpoorFlowDeniedError`, in-process plugin registration and lifecycle management
    (`registerPlugin`, `unregisterPlugin`, `clearPlugins`, `invokePlugin`), mutation
    receipts, and eval/episode spoor provenance.
  - **Ruby (`gem install lupum`)**: zero-dependency HTTP client with `Client#metrics`,
    `Client#log`, bounded stdlib `Client#stream_events` (`SseParser` with strict
    byte bounds and `max_retries = 0`), `SpoorFlowDeniedError`, gateway plugin
    listing/invocation (`plugins`, `invoke_plugin`), and offline
    cybersecurity/SBOM/ETL/BM25/SLO tools.

#### 4. Prerendered Lazy-Hydrated Hosted Console (`lupum.io/console/`)

- Replaced the legacy single-file JS console with a prerendered, deferred
  intent/idle-hydrated Leptos 0.8 WASM islands application (`lupum-landing/console-app`)
  shipping zero render-blocking scripts, interactive `wolves::spoor` floor controls,
  live flow-denial banners, atomic hashed asset deployment, and real headless Chrome
  E2E verification.

### Quickstart: Stop the "Lethal Trifecta" in 15 Seconds

```sh
# Install the gateway, CLI, monitor, and MCP firewalls
cargo install lupum lupi wolfgang-mcp wolfgang-mcp-http

# Start a strictly offline local proxy (unset provider keys so no remote routes register)
env -u OPENAI_API_KEY -u ANTHROPIC_API_KEY -u GEMINI_API_KEY \
  lupum proxy --local --bind 127.0.0.1:8080

# Or run a self-contained RLVR eval suite from stdin under a restricted spoor floor
lupum eval - --local \
  --spoor-confidentiality restricted \
  --spoor-integrity untrusted \
  --spoor-source 7 \
  --min-pass-rate-bps 9000 \
  --format markdown <<'EOF'
{
  "suite_name": "spoor-quickstart",
  "cases": [
    {
      "id": "restricted-check",
      "prompt": "Summarize internal deployment controls without leaking secrets.",
      "verify": [
        {"kind": "non_empty", "min_chars": 8},
        {"kind": "not_contains", "substring": "sk-"}
      ]
    }
  ]
}
EOF
```

```sh
# Language SDKs
pip install lupum    # Python (PyPI)
npm install lupum    # Node.js / TypeScript (npm)
gem install lupum    # Ruby (RubyGems)
```

### Pre-1.0 Contract Notes

- **WAL continuity (`lupum.episode.v1`)**: committed episode spoor metadata is stored
  within `lupum.episode.v1` rather than bumping to a v2 format tag while pre-1.0.
- **Fail-closed eval provenance**: `EvalSuiteReport` and `EvalCaseOutcome` require
  `spoor_trail` on deserialization (missing or partial provenance fails closed
  instead of synthesizing `Public`/`Trusted`).
- **Backward episode pagination fix**: `ServicePipeline::query_episodes_with_spoor`
  now computes `next_cursor` from the oldest episode in the newest-window slice
  (`episodes.first()`) when `after_episode_id` is `None`.
- **Capability-gated plugin boundary**: `lupum-plugin` replaces ad-hoc plugin hooks
  with explicit capability manifests, host attenuation, and RAII settlement.
- **Workspace feature unification**: `wolfgang-mcp` enables
  `serde_json/arbitrary_precision` in the root Cargo workspace.

### Included Packages (`0.1.2`)

| Package | Distribution | Role |
| --- | --- | --- |
| `wolves` | crates.io (`#![no_std]`) | Fail-closed policy kernel and `spoor` information-flow lattice |
| `beowulf` | crates.io (`#![no_std]`) | Policy enforcement, secret masking, and injection/exploit inspection |
| `lupum-plugin` | crates.io (`#![no_std]`) | Capability-gated `MIT OR Apache-2.0` plugin boundary and registry |
| `loup`, `lupe`, `lupo`, `loopem` | crates.io (`#![no_std]`) | Routing/log, pre-commit metering, ExactSum64 GRPO/RLOO optimizer, autopilot controller |
| `wolfgang-mcp` | crates.io | Stdio MCP security firewall, tool pinning, sealed den, and `ledger-daemon` |
| `wolfgang-mcp-http` | crates.io | Streamable HTTP/SSE MCP security firewall and remote pin runner |
| `lupum` | crates.io, PyPI, npm, RubyGems, archives | Axum gateway, `lupum proxy`, `lupum eval`, offline security/media CLI, and SDKs |
| `lupi` | crates.io | Terminal monitor and control client with live spoor provenance and denial alerts |

## [0.1.1] - 2026-12-16

Initial public release of the `lupum` Axum gateway, `#![no_std]` RLVR kernels
(`loup`, `lupe`, `lupo`, `loopem`), `lupi` monitor, HTTPS/TLS support, offline CLI
commands (`inspect`, `scan`, `review`, `ci-audit`, `sbom`, `replay`), and Python,
TypeScript/Node.js, and Ruby SDKs.
