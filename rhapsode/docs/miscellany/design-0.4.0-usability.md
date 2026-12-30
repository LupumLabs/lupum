# Design of 0.4.0: usability, editor ergonomics, and reach

Draft RFC prepared on `dev` ahead of `dd7cd41`. Nothing in this document alters the frozen 0.3.0 wire format (`RHAP` v`0x01`) or public APIs; it defines the next release once 0.3.0 ships.

## Goals and invariants

`rhapsode` 0.3.0 settled the core engine: one `RHAP` envelope, bounded collections over `rhapsody::domain`, durable append-journal text, and byte-identical behavior across Rust, Python, Node.js, Ruby, and freestanding `wasm32`. The remaining friction is ergonomic and environmental:

- **Terminal and GUI editors** (such as `marcellus`, CodeMirror, and Monaco) need incremental UI patches, sticky cursors, viewport slices, and UTF-16/UTF-8/line-column translation without copying the whole document on every remote edit.
- **Browser and edge runtimes** cannot load native N-API addons, even though the core already compiles cleanly to a 344.5 KiB freestanding `wasm32` binary.
- **Services and desktop hosts** need Windows durability, pluggable storage backends in Python/Node.js/Ruby, durable collections, lightweight counters/registers, local undo, multi-object sync routing, smaller no-op text claims, and a clean generation-rollover path when tombstones fill a budget.

Every addition must preserve the crate's hard invariants:

1. `#![no_std]` + `alloc` and `#![forbid(unsafe_code)]` in `rhapsody` and core `rhapsode` (OS bindings stay isolated behind explicit feature/target gates).
2. Deterministic, bit-identical state and wire output across `aarch64`, `x86_64`, and `wasm32-unknown-unknown`.
3. Bounded memory and fail-closed admission: reject invalid or over-limit inputs before mutating state or allocating unboundedly.
4. One vocabulary across Rust, Python, Node.js, Ruby, and Wasm, verified by shared fixtures (`tests/fixtures/conformance.json` and `frames.json`).

---

## Priority 1: Editor essentials

All four items below are purely additive over existing `Text`, `ObservedSet`, and `ObservedMap` state and require **zero wire changes**.

### 1.1 Incremental deltas: `receive_delta`

Today `Text::receive(&mut self, change: &Change) -> Result<bool, TextError>` reports only whether history grew. An editor holding a rope or DOM mirror must call `Text::text()` and diff the full document (O(N) allocation and scan) after every remote keystroke.

**Text API.** Add `Text::receive_delta(&mut self, change: &Change) -> Result<Vec<TextDelta>, TextError>` (and matching `DurableText::receive_delta`), keeping `receive()` as the zero-delta-allocation fast path:

```rust
pub enum TextDelta {
    /// Remove a half-open scalar range in the text as it stands before this op.
    Delete { range: Range<usize> },
    /// Insert scalars at an offset in the text as it stands before this op.
    Insert { offset: usize, text: String },
}
```

- **Ordering and coordinate convention.** Deltas are sequential scalar splice operations: applying each `TextDelta` in order to the pre-receive visible text produces the exact post-receive `Text::text()`. Sequential splices apply directly to terminal ropes without caller-side offset arithmetic; UTF-16 batch editor APIs (CodeMirror `ChangeSet`, Monaco `applyEdits`, LSP `TextDocumentContentChangeEvent`) convert scalar offsets to UTF-16 code units (Section 1.4) and either compose sequential changes or rebase them into a shared pre-edit coordinate space before submitting a batch.
- **Computation.** `Admission::check` already validates the incoming `Change` and isolates the exact newly removed dots and newly inserted runs. Because a single `Change` can contain interleaved runs (for example a run `"ab"` split by another run `"X"` anchored between `a` and `b`, producing `"aXb"`), an admitted run is not guaranteed to remain contiguous in final visible order. Before mutating the sequence, resolve every newly removed visible dot via `offset_of`, sort descending, and coalesce adjacent offsets into `Delete` ranges (deleting back-to-front keeps earlier offsets stable). After applying the admission, resolve every newly inserted visible dot via `offset_of`, sort by final visible offset, and coalesce only strictly adjacent final offsets into `Insert` ops. Beyond the normal `receive` input-validation and merge cost (which scales with the incoming `Change` even if already known), extra delta-extraction work is O(delta log N + emitted_text_bytes) instead of an O(N) full-document read and diff.
- **Determinism.** Because deletes are emitted in strictly descending order and inserts in strictly ascending final-offset order, identical merges produce identical `Vec<TextDelta>` across all targets and bindings.

**Collection API.** Add `ObservedSet::receive_delta` and `ObservedMap::receive_delta` alongside `receive`:

- `SetDelta<K>`: `{ added: Vec<K>, removed: Vec<K> }` (keys whose membership actually flipped, in ascending key order; duplicate concurrent additions of an already-present key emit nothing).
- `MapDelta<K, V>`: `Vec<MapKeyDelta<K, V>>` listing each affected key with its resulting `Read<'_, V>` state (or owned `MapKeyChange::Set(V) | Concurrent(usize) | Removed`), computed from the exact keys touched in `Preview` before and after `commit()`.
- `MultiValueRegister` holds a single slot, so `receive() -> bool` plus O(1) `read()` already suffices.

### 1.2 Sticky `Anchor`

Editors need cursors, selections, bookmarks, and inline annotations that stay pinned to the right spot across concurrent remote edits, snapshots, and reloads. Exposing raw `minerva::metis::Dot` leaks internals and does not express insertion affinity.

**Design.** Introduce a small, `Copy` value type `rhapsode::text::Anchor` plus `Bias`:

```rust
pub enum Bias {
    /// Stay to the left of text inserted at this boundary (typical for selection end or caret sticking to predecessor).
    Left,
    /// Stay to the right of text inserted at this boundary (typical for selection start).
    Right,
}
```

- Representation: an internal struct carrying `document: DocumentId` plus an enum over `Start`, `End`, or `Dot { station: u32, counter: u64, bias: Bias }` (copyable, `Eq`, `Ord`, with an explicit `(document, station, counter, bias)` or `to_bytes`/`from_bytes` codec for persistence in host metadata or an `ObservedMap` without adding a new `RHAP` frame kind). Scoping every `Anchor` to its `DocumentId` ensures an anchor from an older generation can never alias a reused dot after rollover (Section 3.7).
- `Text::anchor_at(&self, offset: usize, bias: Bias) -> Result<Anchor, TextError>`: validates `offset <= self.len()`. With `Bias::Left`, binds to the visible dot at `offset - 1` (or `Start` if `offset == 0`); with `Bias::Right`, binds to the visible dot at `offset` (or `End` if `offset == self.len()`).
- `Text::resolve_anchor(&self, anchor: Anchor) -> Result<Option<usize>, TextError>`:
  - If `anchor.document() != self.document()`, return `Err(TextError::DocumentMismatch { .. })` immediately so cross-generation bookmarks and presence messages are never resolved against unrelated dots.
  - `Start` -> `Ok(Some(0))`, `End` -> `Ok(Some(self.len()))`.
  - If the referenced `Dot` is visible, `sequence.offset_of(dot)` returns `Some(pos)` (for `Bias::Left`, returns `Ok(Some(pos + 1))`; for `Bias::Right`, returns `Ok(Some(pos))`).
  - If the `Dot` exists in the skeleton as a tombstone, walk in skeleton order (left for `Bias::Left`, right for `Bias::Right`) to the nearest surviving visible dot and return its boundary offset, or `0`/`len()` at the edges.
  - If the `Dot` is unknown to this replica (e.g., an anchor sent over an out-of-band presence channel before the text `Change` arrived), return `Ok(None)` rather than guessing an offset.
- **Invariant check.** Requires Minerva's skeleton walk (already available via `sequence.locus` / `order_walk` / `is_visible`) without changing Minerva's wire or sequence representation.

### 1.3 Viewport slicing: `Text::slice`

Terminal editors (`marcellus`) and virtualized browser editors render a small window (typically 2-20 KiB) of a 100k-1M character document. Calling `Text::text()` allocates and walks the whole document on every redraw.

- Add `Text::slice(&self, range: Range<usize>) -> Result<String, TextError>` (and `DurableText::slice`).
- Validate `range` with `check_range(self.len(), &range)?`.
- Reuse the exact `order_at(offset)` + `BTreeMap::range` cursor loop already proven in `Text::text()` (`src/text/mod.rs:201-229`), restricted to `range.start..range.end`, pre-allocating `String::with_capacity(range.len())`.
- Cost: O(k log N) worst-case, O(k + log N) across contiguous runs, and O(k) heap allocation.

### 1.4 Coordinate helpers (UTF-16, UTF-8, line/column)

`Text` and `DurableText` must keep **Unicode scalar offsets** as the single canonical coordinate space across Rust, Python, Node.js, Ruby, and Wasm so `replace`, `ViewVersion`, and durable replay remain language-independent. However, JavaScript/TypeScript strings, CodeMirror, Monaco, and LSP use UTF-16 code units, Rust callers often hold UTF-8 byte offsets, and terminal/LSP UIs work in `(line, column)` pairs.

Add explicit, stateless conversion helpers in `rhapsode::text::coords` (and lightweight JS/TS wrappers on `@rhapsode/wasm` and `ts/`):

- `scalar_to_utf16(&self, offset: usize) -> Result<usize, TextError>` and `utf16_to_scalar(&self, utf16: usize) -> Result<usize, TextError>` (refusing a `utf16` offset that lands inside a surrogate pair with a typed error or `InvalidRange`, never silently snapping).
- `scalar_to_utf8(&self, offset: usize) -> Result<usize, TextError>` and `utf8_to_scalar(&self, byte: usize) -> Result<usize, TextError>`.
- `line_count(&self) -> usize`, `offset_to_line_col(&self, offset: usize) -> Result<LineCol, TextError>`, `line_col_to_offset(&self, lc: LineCol) -> Result<usize, TextError>` (LF `\n` line breaks, 0-based `line` and scalar/UTF-16 `col`, documented explicitly).
- **Performance boundary.** Stateless helpers walk visible scalars in O(offset) time with O(1) memory, which is fast for documents up to ~50k chars and zero-cost for callers that never use them. Editors handling 200k+ char files should maintain an external rope or line-index patched incrementally via `receive_delta()` rather than embedding secondary UTF-16/line trees inside `Text` (which would bloat memory and slow `receive` for every non-editor caller).

---

## Priority 2: Browser and edge Wasm (`@rhapsode/wasm`)

### Proven baseline

Verified on `dd7cd41` with `wasm32-unknown-unknown` `--no-default-features` (`opt-level = "z"`, `lto = true`, `codegen-units = 1`, `panic = "abort"`, `strip = true`):

| Metric | Measured value |
| --- | --- |
| Stripped `.wasm` cdylib (`Text` + `ObservedSet` + `ObservedMap` + `Domain` + wire) | **344.5 KiB** (`code = 342,601 B`, `data = 8,618 B`) |
| Static data breakdown | `8,192 B` slice-by-8 CRC-32 table + `426 B` constants |
| Formatting / panic footprint | `fmtBytes = 3 B`, `panicBytes = 375 B`, `0` embedded panic/fmt strings |
| Cross-target determinism | Bit-identical 44,122 B 5-family transcript (`sha256 = fc7cd066...`) across `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu`, and freestanding `wasm32` |

### Package architecture

Create a standalone crate `wasm/` (excluded from the root Cargo workspace like `py/`, `ts/`, `rb/`, pinning its own `Cargo.lock`) shipping as `@rhapsode/wasm` on npm:

- **API parity with `ts/index.ts`.** Export `Text`, `MultiValueRegister`, `ObservedSet`, `ObservedMap`, `peek`, `RhapsodeError` (same `ErrorCode` union and own-property descriptors), `Scope`, `Header`, `CollectionLimits`, `Read`, `Version`, `Applied`, and Priority 1 editor methods (`receiveDelta`, `slice`, `anchorAt`, `resolveAnchor`, UTF-16 helpers). Omit Unix `FileStore`-backed `DurableText` from the default browser entrypoint (or expose it only via a pluggable `Store` adapter once Priority 3.2 lands).
- **Runtime-agnostic initialization.** Support both zero-config bundler/browser loading (`init(wasmInput?: WebAssembly.Module | BufferSource | URL)`) and static `WebAssembly.Module` imports so Cloudflare Workers, Deno, Bun, Web Workers, and Node.js work without `fetch` or Node-only built-ins (`node:util` in `ts/index.ts` is replaced by pure ES2022 checks such as `ArrayBuffer.isView` and `DataView`).
- **Memory lifecycle.** Every replica handle wraps a linear-memory pointer behind `close()` and `[Symbol.dispose]`, backed by a `FinalizationRegistry` safety net for forgotten handles. Incoming `Uint8Array` frames are bounds-checked (rejecting detached buffers) and copied into Wasm linear memory before decoding; outgoing frames are copied out into fresh `Uint8Array` instances so detached/grown Wasm `ArrayBuffer` views can never corrupt JS callers.
- **Size discipline.** Gate `wasm/` CI on a hard stripped `.wasm` budget (for example <= 420 KiB uncompressed / <= 160 KiB gzipped) and zero embedded `core::fmt` panic strings.
- **Verification.** Run the in-memory subset of `tests/fixtures/conformance.json` + `frames.json` (`Text`, `MultiValueRegister`, `ObservedSet`, `ObservedMap`, `peek`, and all wire frame vectors) against `@rhapsode/wasm` under Node.js (and headless browser CI) so every error code and frame byte matches Rust, Python, Node N-API, and Ruby. The `DurableText` scenarios in `conformance.json` are explicitly deferred until a Wasm `Store` adapter ships.

### Browser persistence patterns (IndexedDB and OPFS)

Browser storage lacks POSIX `rename` + directory `fsync`, exposes asynchronous transactions (`IndexedDB`) alongside synchronous Worker-only file handles (`OPFS`), and is subject to browser quota eviction unless granted persistent storage. S5 therefore ships `@rhapsode/wasm` with in-memory replicas only and documents two client-cache persistence patterns (never claiming single-writer crash authority on browser storage):

1. **IndexedDB snapshot + outgoing change queue (main thread or Worker).** Persist the latest `Snapshot` bytes together with any unsent outgoing `Change` frames in a single atomic `readwrite` transaction (preferring `{ durability: "strict" }` where available) serialized across tabs via the Web Locks API or single-tab ownership. On reload, restore the cached `Snapshot` under a **fresh `Writer` station** (never reusing an old station across unverified browser storage, which may have rolled back or been evicted) and resync via `claim()` / `changes_since()` against an authoritative peer or server.
2. **OPFS local snapshot cache (`FileSystemSyncAccessHandle` in a Dedicated Worker).** Useful for fast synchronous reads and writes of large `Snapshot`s (1-40 MB) off the main thread without structuring large blobs through IndexedDB. Because OPFS has no atomic cross-file rename, treat OPFS files the same way: a local cache that restores under a fresh `Writer` station on cold start and verifies every loaded frame via `Snapshot::from_bytes` CRC-32 checks before use.
3. **Why authoritative browser `DurableText` (`Store`) is deferred.** Implementing `rhapsode::durable::Store` (`src/durable/mod.rs:42-79`) safely in browsers requires a dedicated storage design and fault-injection suite covering cross-worker locking across `load`/`commit`/`append`, write-all loops with short-write detection, flush confirmation on recovery and mismatch, atomic publication without stale suffixes or rollback of acknowledged edits, and verified strict durability. Rather than shipping an unverified browser `Store` in S5, authoritative durability stays on native `FileStore` or server-side custom `Store` backends until a dedicated async browser-store RFC is approved.

---

## Priority 3: Persistence and primitives

### 3.1 Windows `FileStore`

Today `FileStore` (`src/durable/file.rs`) is `#[cfg(all(feature = "std", unix))]`; Windows callers in Python, Node.js, and Ruby receive `UnsupportedPlatform`.

- **Locking.** Open `.lock` with `OpenOptions` and acquire an exclusive lock (`std::fs::File::lock` / `LockFileEx(LOCKFILE_EXCLUSIVE_LOCK)`), holding it across `load`, `commit`, and `append` just like Unix `FileStore`.
- **Durability and replacement (unresolved requirement for S7).** Staging into `.checkpoint.tmp`, calling `File::sync_all()` (`FlushFileBuffers`), closing the handle (Windows forbids replacing an open unshared file), and calling `ReplaceFileW` or `MoveFileExW(MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)` is **not** automatically equivalent to POSIX atomic `rename` + `fsync(dir_fd)`: `ReplaceFileW` alone has no namespace flush barrier, and directory-entry durability on Windows varies across NTFS, ReFS, and volume caches. Before returning `CommitStatus::Committed`, S7 must design and verify a crash-safe publication and recovery protocol covering **both** first creation and subsequent replacements (for example verifying volume/directory flush barriers or an explicit recoverable publication protocol on Windows, plus bounded handling for transient `ERROR_SHARING_VIOLATION` from antivirus/indexers or surfacing `OutcomeUnknown`).
- **Slot hygiene.** `FileStore::open` must enforce exclusive ownership and reject symlinks and reparse points on the target slot.
- **Safety boundary.** `src/durable/file.rs` already uses MSRV 1.98's `std::fs::File::lock` on Unix; verify its Windows cross-process locking semantics and keep `#![forbid(unsafe_code)]` in `rhapsode` core by isolating any required Windows publication syscalls inside a tiny audited `#[cfg(windows)]` helper.

### 3.2 Pluggable custom `Store` in `py/`, `ts/`, and `rb/`

Rust callers can already back `DurableText<S: Store>` with SQLite, Postgres, Redis, or S3 conditional PUT (`If-Match`). Python, Node.js, and Ruby are restricted to `FileStore`.

- **Host callback contract.** Accept a `store` object implementing three synchronous methods:
  - `load() -> bytes | None`
  - `commit(expected: bytes | None, next: bytes) -> bool` (`True` = `Committed`, `False` = `Changed`)
  - `append(expected: bytes, tail: bytes) -> bool` (optional, defaulting to `False` so simple key-value stores only implement `load` + `commit`)
- **FFI safety invariants.**
  - **No re-entrancy.** Hold a borrow/busy flag on the `DurableText` wrapper across every callback invocation; any re-entrant call into the same handle raises `Inactive` / `RuntimeError` immediately rather than panicking or corrupting state.
  - **Fail-closed error mapping.** Any host exception inside `load()` maps to `LoadFailed`; any host exception inside `commit()` or `append()` maps to `OutcomeUnknown` (leaving the handle inactive until `reload()`), never `Changed` or `false`.
  - **Byte ownership.** Copy `expected` / `next` / `tail` into host-owned byte objects before invoking the callback so the host cannot retain pointers into Rust buffers.
  - **Language-specific traps.** Python must re-acquire the GIL for the callback (never run callbacks inside `py.detach`); Ruby must wrap callbacks in `rb_protect` and guard against Fiber suspension (`Fiber.yield`) using the exact RAII guard pattern landed in `212ff48`; Node.js validates callback return types strictly. Crucially, if a JS `commit()` or `append()` callback returns a `Promise` (or any invalid non-boolean value) or throws, an asynchronous write may already be in flight and cannot be cancelled: the wrapper must map that failure to `OutcomeUnknown` (leaving the handle inactive, never a clean `TypeError` that leaves the handle active), and the host must settle or fence the in-flight write before calling `reload()` so recovery cannot observe a stale head.

### 3.3 Durable persistence for `Domain` and collections

Applications often persist a `Text` alongside an `ObservedMap` (document metadata, permissions, comments) or `ObservedSet` (tags). Today only `Text` has `DurableText`.

- Generalize the `DurableText` persistence pattern into `DurableDomain<S: Store>` (or `DurableCollection`) backed by the same `Store` trait, preserving compare-and-commit serialization, monotonic revisions, and fail-closed `reload()` / `receipt()` recovery:
  - Full checkpoint carries `Scope`, `CollectionLimits`, `Domain` snapshot body, revision counter, and local operation receipts (for idempotent retry).
  - Append journal embeds raw `Domain` change bodies wrapped in the same CRC-32C journal framing used by `src/durable/journal.rs`, folding back into a full checkpoint once the journal hits `JOURNAL_SHARE`.
- Reuses `FileStore` (Unix + Windows) and pluggable `Store` automatically, keeping `rhapsody` free of I/O.

### 3.4 New CRDT primitives

- **`LWWRegister<V>` (over `Domain`).** As sketched in `design-0.3.0.md` (f): stores records `(stamp: u64, value: V)` in `rhapsody::domain::Domain`. Reads select the greatest `(stamp, station, counter)` deterministically with no wall-clock calls inside the crate (callers supply an HLC or monotonic logical timestamp). To uphold greatest-key LWW semantics, `assign(stamp, value)` must compare the full prospective ordering key `(stamp, local_station, next_counter)` against observed records and never retire any observed dot with a greater or equal key: either reject any assignment whose prospective `(stamp, local_station, next_counter)` is not strictly greater than the greatest observed key (or require `stamp > max_observed_stamp`), or retire only observed dots whose full `(stamp, station, counter)` is strictly less than the new record's key (preserving any higher-keyed winner). Include regression tests for both lower-stamp and equal-stamp, lower-station assignments after observing a higher winner.
- **`PNCounter` (bounded station map).** Maintains `(positive: BTreeMap<u32, u64>, negative: BTreeMap<u32, u64>)` bounded by `max_stations` (default 1,024). Merges by pointwise `max`; local `increment(n)` / `decrement(n)` uses checked `u64` addition on the writer's own station entry (refusing overflow with `CounterExhausted` before mutating state); `value() -> i128` returns `sum(pos) - sum(neg)` without overflow (since `max_stations * u64::MAX < i128::MAX`). No tombstones, O(S) snapshot and claim size, and trivial `changes_since` delta (only stations where sender > claimant).
- **Local `UndoManager` (zero wire change).** Purely local wrapper over `Text` (and optionally `ObservedMap`):
  - Records grouped local edits as the net inserted local dots and net removed pre-group dot payloads paired with sticky `Anchor` endpoints (Priority 1.2). Any dot both inserted and deleted within the same undo group cancels out so undoing an insert-then-delete group never resurrects transient text.
  - Concurrent remote insertions can split a local run (for example local `"ab"` becomes `"aXb"` after remote `"X"`). Undoing `"ab"` must never replace the enclosing range `0..3`, because deleting and re-inserting `X` under a new dot would break concurrent remote edits or deletions of `X`. Instead, `UndoManager` selectively removes only the surviving local dots (leaving intervening remote dots untouched) and re-inserts any net undone pre-group deletions at their resolved anchors.
  - **Fail-closed atomicity.** Re-inserting undone deletions consumes fresh retained dots, so an undo or redo group can exceed `TextLimits::max_retained` even when deletions in the same group would succeed. Every `undo()` and `redo()` group must therefore preflight total required retained dots (or stage the complete group on temporary state / an atomic internal `Change` builder) before mutating either `Text` or the undo/redo stacks; on `LimitExceeded` or any other refusal, both `Text` and undo history remain completely unchanged. Peers receive standard forward `Change`s and require zero protocol awareness.

### 3.5 Multi-object sync session multiplexing

`peek()` already extracts `(Family, Kind, Scope)` without decoding, letting a host dispatch frames to replicas (as shown in `README.md`). Hosts managing dozens of objects per room still write repetitive boilerplate for:

- routing incoming frames to the right replica,
- responding to `Premature` or `Collection` loss with a throttled `claim()`,
- coalescing periodic anti-entropy claims across objects without saturating a link.

Provide a `#![no_std]` + `alloc`, I/O-free `SyncRouter` / `Session` helper (or trait-based registry) that holds per-object dispatch adapters, tracks pending claims/retries with caller-supplied ticks, and enforces a caller-provided per-step frame and byte budget. Keep transports (WebSocket, QUIC, HTTP, IPC) completely outside the crate.

### 3.6 Digest no-op claim fast path for `Text`

`roadmap.md` notes a real cost: `Text::claim()` lists every removed run (up to 28 MB at `TextLimits::MAX`). On long-lived documents with scattered edits, periodic anti-entropy between already-synced peers wastes bandwidth and CPU building and parsing full claims.

- Define a fixed-size **digest claim** (32-64 bytes total: envelope + `DocumentId` + station count + total retained count + 128-bit deterministic fingerprint over canonical held and removed runs, computed without allocating).
- Protocol: a peer sends its digest claim first; if the responder's local digest matches, `changes_since` returns an empty `Change` immediately in O(1) bytes. On mismatch, the responder signals `NeedFullClaim` (or the caller falls back to full `Text::claim()`).
- **Exactness vs probability.** Unlike full-claim comparison, which is exact, digest equality is probabilistic: two distinct histories that collide on the digest would stay silent until a full claim runs. A 128-bit collision-resistant hash (such as BLAKE3 or SHA-256 truncated to 128 bits) makes accidental or adversarial collisions negligible compared with the 64-bit mixes analyzed in `design-0.3.0.md` (b), while callers needing zero collision probability can keep using full `Text::claim()` (or run periodic full claims alongside digest fast paths).

### 3.7 Generation rollover and tombstone compaction

Tombstones are never collected within a generation (`roadmap.md`), because causal anchors may reference deleted dots. When `skeleton_len()` nears `max_retained` (or `DurableText` nears `operation_limit` / quota), applications need a safe, repeatable rollover to a fresh `DocumentId` or `Scope { generation: g + 1, .. }`.

- **Shared seed identity invariant.** Rebuilding the same visible text independently under different peer stations mints distinct dots per station, so merging two independently compacted replicas would duplicate the entire document. Every peer joining generation `g + 1` must therefore start from one identical canonical base `Snapshot`.
- **Core helper (zero wire change).** Add `Snapshot::compact_into(&self, next_document: DocumentId, seed_station: u32, limits: TextLimits) -> Result<Snapshot, TextError>` (and a convenience `Text::compact_snapshot`), which constructs a clean zero-tombstone `Snapshot` of the current visible text under `next_document` using a single designated `seed_station` (either the coordinator's exclusive station or a reserved seed station that no peer ever uses as an active `Writer`).
- **Coordinated rollover protocol (host-driven, documented and testable).**
  1. **Quiesce, drain, and cutover.** An elected coordinator (or consensus layer) freezes new writes on generation `g` and runs an explicit drain/acknowledgement barrier (`claim()` / `changes_since()` exchange) until the cutover snapshot `S_g` covers every participating writer's acknowledged frontier, preventing loss of in-flight pre-freeze edits. Writers that cannot participate in the barrier must be explicitly fenced/excluded under host policy or reconciled into `g + 1` by the host before retiring `g`.
  2. **Seed generation `g + 1`.** Either the coordinator builds `B_{g+1} = S_g.compact_into(doc_{g+1}, seed_station, limits)` once and distributes it, or every peer derives the bit-identical `B_{g+1}` from the agreed cutover `S_g` under the same reserved non-writing `seed_station`.
  3. **Switch and drain.** Each peer opens `doc_{g+1}` from that shared `B_{g+1}` under its own distinct local `Writer` (`Text::restore(B_{g+1}, local_writer, limits)` or `Manifest::new(B_{g+1}, ...)` for `DurableText`, enrolling `seed_station` with quota `0`). Merging peers on `doc_{g+1}` converges without duplicating base text. Late frames for `doc_g` are cleanly rejected by `DocumentMismatch` / `ScopeMismatch` and ignored (or reconciled by the host under its offline-writer policy). Because `B_{g+1}` mints fresh dots under `seed_station`, persisted `Anchor` handles and presence cursors from `doc_g` are rejected by `resolve_anchor` (`DocumentMismatch`); hosts must invalidate or explicitly re-anchor bookmarks against `doc_{g+1}` offsets at cutover.

---

## Wire-compatibility matrix

Per `design-0.3.0.md` (d), the envelope version byte stays `0x01` until 1.0, `Family` codes 6+ and `Kind` codes 6+ are unassigned, and any wire format addition bumps the minor package version (`0.4.0`) and regenerates `tests/fixtures/frames.json`.

| Item | Wire impact | Envelope / format touchpoint |
| --- | --- | --- |
| `Text::receive_delta`, `ObservedSet`/`ObservedMap` `receive_delta` | **None** | Pure local computation on existing `Change` |
| Sticky `Anchor` and `Bias` | **None** | `DocumentId`-scoped local handle; optional host serialization of `(document, station, counter, bias)` |
| `Text::slice(range)` | **None** | Pure local read |
| UTF-16 / UTF-8 / line-col helpers | **None** | Pure local coordinate conversion |
| `@rhapsode/wasm` package | **None** | Speaks identical `RHAP` v`0x01` frames |
| Windows `FileStore` | **None** | Same on-disk `Checkpoint` + journal format as Unix `FileStore` |
| Pluggable custom `Store` (`py`/`ts`/`rb`) | **None** | Same `Store` byte contract |
| Local `UndoManager` | **None** | Emits ordinary `Text` `Change` frames |
| `SyncRouter` / multi-object dispatch helper | **None** | Uses existing `peek()` headers; no new wrapper frame |
| `Snapshot::compact_into` rollover helper | **None** | Produces ordinary `RHAP` v`0x01` `Text` snapshot under new `DocumentId` |
| `LWWRegister` | **Wire-touching** | Assign `Family::LwwRegister = 6` (reuses `Domain` change/claim/snapshot bodies) |
| `PNCounter` | **Wire-touching** | Assign `Family::Counter = 7` + compact `(station, pos, neg)` body |
| Durable `Domain` / collections | **Wire-touching** | Allow `Kind::Checkpoint = 5` for `Register`/`Set`/`Map`/`Records` (local storage only, never sent on wire) |
| `Text` digest no-op claim | **Wire-touching** | Assign `Kind::DigestClaim = 6` (or reuse `Kind::AbridgedClaim = 4` for `Family::Text`) |

---

## Proposed ordered 0.4.0 slice sequence

Keep every slice small (~200-450 production lines), independently Helen-gateable, and ordered so all zero-wire-change editor and Wasm wins ship first without waiting on new wire tags:

| Slice | Scope | Wire impact | Depends on | Primary gate |
| --- | --- | --- | --- | --- |
| **S1** | `Text::slice` + `Text::receive_delta` + `DurableText::receive_delta` | None | None | Property tests: applying `Vec<TextDelta>` to pre-text equals post-`text()`, including interleaved runs within one `Change` |
| **S2** | `ObservedSet::receive_delta` + `ObservedMap::receive_delta` | None | None | Model tests in `rhapsody/tests/collections.rs` verifying exact delta vs before/after state diff |
| **S3** | Sticky `Anchor` (`Bias::Left` / `Bias::Right`) + coordinate helpers (`coords`) | None | None | Property tests for tombstone resolution, surrogate-pair boundaries, and native-vs-wasm32 parity |
| **S4** | Bindings update (`py/`, `ts/`, `rb/`) for S1-S3 + `Snapshot::compact_into` | None | S1, S2, S3 | Cross-language conformance, GC/UTF-16 soaks, cross-peer rollover-and-merge (including delayed pre-freeze delivery), and cross-generation `Anchor` rejection with reused dot IDs |
| **S5** | `@rhapsode/wasm` package + OPFS/IndexedDB persistence guide | None | S4 | In-memory `conformance.json` subset + `frames.json` under Wasm + <= 420 KiB binary-size gate |
| **S6** | Local `UndoManager` + `SyncRouter` multi-object helper | None | S1, S3 | Selective undo with intervening remote text + subsequent remote deletion, grouped insert-then-delete undo/redo, atomic undo-at-`max_retained` refusal test, lossy-link fuzz tests |
| **S7** | Windows `FileStore` + pluggable custom `Store` in `py/`, `ts/`, `rb/` | None | None | Windows CI crash/lock suite + re-entrancy/fiber/GIL/delayed-Promise fault tests |
| **S8** | `LWWRegister` + `PNCounter` + `Text` digest claim (wire batch) | Wire-touching | None | Regenerated `frames.json`, hostile-decode preflight bounds, lower-stamp and equal-stamp/lower-station LWW regression tests, wasm32 determinism check |
| **S9** | Durable `Domain` / collections (`DurableDomain` + checkpoint codec) | Wire-touching (local) | S7 | Torn-write, rollback, and multi-process contention suite |

Slices S1, S2, S3, and S7 are mutually independent and can run in parallel. All wire-touching items sit cleanly at the end (S8-S9) so 0.4.0 can ship S1-S7 early if Will prefers a zero-wire-change 0.4.0 and defers new families to 0.5.0.

---

## Open design choices for Will

1. **Zero-wire 0.4.0 vs bundled wire additions:** Should 0.4.0 stay 100% wire-compatible with 0.3.0 (shipping S1-S7: editor deltas/anchors/slices, `@rhapsode/wasm`, Windows + pluggable `Store`, `UndoManager`, `SyncRouter`) and defer new `Family`/`Kind` codes (`LWWRegister`, `PNCounter`, `Text` digest claim, durable collections) to 0.5.0, or bundle S8-S9 into 0.4.0 while pre-1.0?
2. **`TextDelta` coordinate convention:** Prefer sequential splices (each op's offset reflects prior ops in the same `Vec<TextDelta>`, applying directly to ropes and composing into CodeMirror/Monaco batches after UTF-16 conversion) or simultaneous pre-edit offsets (matching multi-range batch APIs directly while requiring back-to-front sequential application)? This RFC recommends sequential splices.
3. **`Anchor` portability across bindings:** Should `Anchor` expose an explicit `(document, station, counter, bias)` / JSON-friendly tuple for presence and comment storage, or stay an opaque `DocumentId`-scoped byte token (`Anchor::to_bytes` / `from_bytes`)?
4. **Coordinate helper placement:** Put UTF-16/UTF-8/line-col helpers directly on `Text` (ergonomic, slightly wider method surface) or in a dedicated `rhapsode::text::coords` module / free functions (keeping `Text` minimal for non-editor users)?
5. **Windows `FileStore` dependency policy:** If `std::fs::File::lock` covers locking on MSRV 1.98, is a tiny internal `unsafe`-isolated helper crate (or `windows-sys` dependency gated strictly to `#[cfg(windows)]`) acceptable for `ReplaceFileW` / `MoveFileExW`, or should Windows wait until a safe replacement primitive exists?
6. **`Text` digest claim hash function:** Is a 128-bit collision-resistant hash (introducing a small `no_std` pure-Rust dependency or internal SHA-256) worth the ~4 KiB Wasm cost for adversarial-safe no-op claims, or should digest claims be documented as honest-peer-only like `Domain` digests (`design-0.3.0.md` (b))?
7. **`@rhapsode/wasm` `DurableText` surface:** Should `@rhapsode/wasm` omit `DurableText` in S5 (pairing in-memory `Text` with documented IndexedDB persistence patterns, as recommended here) and wait for an explicit async store boundary for browser durability, or expose `DurableText` earlier behind a host-supplied synchronous `Store` for non-browser Wasm runtimes?
