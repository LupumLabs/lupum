# Changelog

`rhapsode` shares one release version across crates.io, PyPI, npm (`rhapsode`, including the `rhapsode/wasm` subpath export), and RubyGems. From 0.3.0 the crate `rhapsody` has the same one.

## rhapsode and rhapsody 0.3.0

This version refuses every frame, snapshot and checkpoint of 0.2. Replicas that exchange frames, and a process that opens a checkpoint, must run the same minor version as their writer. Nothing checks that.

### Added

- **Breaking: `Store::append`:** A store can extend its checkpoint instead of replacing it. `FileStore` does. Every store has to provide the method, and one that cannot append returns `Ok(false)`. The whole checkpoint is then replaced.
- **`ObservedMap`:** a map whose keys go as those of an `ObservedSet` do, each with the concurrent versions of a `MultiValueRegister`.
- **`rhapsody` is the engine:** its new modules `domain` and `collections` hold the causal store and the registers, sets and maps over it, `no_std` and without frames or files. `rhapsode` re-exports both and adds the frames.
- **`prepare` for registers, sets and maps:** a batch is checked against the limits, and nothing moves before `commit`, which cannot fail. So a host can encode the change first, which alone tells whether a key or value is too long for a frame.
- **`peek`:** reads the family, kind and scope of a frame, to find the replica that it is for. It verifies nothing. Python, Node.js and Ruby have it too, and show family and kind by the `name` that `Family` and `Kind` now have.
- **Breaking: `RhapsodeError` in Node.js:** every refusal is an instance of it, with the type `ErrorCode` for its `code`. `Read` has `versions` for each `kind`. `DurableText` works with `using`.
- **Breaking: `Read` in Python** is `Empty`, `One` or `Concurrent`, which `match` and type checkers tell apart, and only `One` has a `value`. Records show themselves without what was stored. A field that a `RhapsodeError` lacks is `None`. `size` and `has` are gone, for `len` and `in`.
- **Records in Ruby** show themselves without what was stored, also in `pp`.
- **Iteration over sets and maps** in Python, Node.js and Ruby, over what is present when it starts. A map gives each key with what `get` reads for it, and in Python its keys, with `items()` for both.
- **Reading registers, sets and maps:** `ObservedMap::iter`, and `&set` and `&map` in a `for` loop. Lookups and removals take a borrowed key, such as `&[u8]` for a `Vec<u8>`. `Read::value` and `Read::versions` save a `match`.
- **`DurableText` for Ruby:** the same commits, receipts and recovery as in Python and Node.js.
- **More to read in Python, Node.js and Ruby:** `DurableText` has `document`, `station`, its length and `next_operation`, and `Text` its `station` and `max_retained`. `receive` of both returns whether anything was new.
- **Frames for `rhapsode::domain`:** `Frames::records` encodes and decodes the changes, snapshots and claims of a domain, and gives the `Scope` of the object that each is about. Records implement `Canonical`, as byte strings do. `WIRE.md` has the layout and the bounds.
- **`rhapsode::domain` for hosts with frames of their own:** `DomainLimits::UNBOUNDED` suits a host that enforces its own cap. `DotRuns` converts from a `minerva::DotSet`, and a `Change` from a single `Atom`. `Domain::conflicts` names every dot for which a change has another record. `Domain::changes_about` tells of chosen dots alone, and `Domain::live_in` reads those of them that are live. `Change::without_withheld` leaves out fingerprints, `Run::before` and `Run::after` cut a run at a dot, and `DotRuns::stations` lists the stations.
- **Incremental deltas (`receive_delta`) and viewport slicing (`slice`):** `Text::receive_delta`, `DurableText::receive_delta`, `ObservedSet::receive_delta`, and `ObservedMap::receive_delta` return structured deltas (`TextDelta`, `SetDelta`, `MapDelta`) so callers updating an external mirror avoid re-scanning full state (durable persistence on `DurableText::receive_delta` may still write a full checkpoint when journal append is unavailable or declined). `Text::slice` and `DurableText::slice` extract a half-open scalar range without copying the whole document. Exposed across Rust, Python, Node.js, Ruby, and WebAssembly.
- **Sticky anchors and coordinate helpers:** `DocumentId`-scoped `Anchor` (`Bias::Left`, `Bias::Right`, 38-byte `to_bytes` / `from_bytes` encoding) stays pinned across concurrent edits and tombstones. `rhapsode::text::coords` converts between scalar offsets, UTF-8 byte offsets, UTF-16 code units, and 0-based LF `(line, column)` pairs.
- **Generation rollover helper:** `Snapshot::compact_into`, `Text::compact_snapshot`, and `DurableText::compact_snapshot` build a zero-tombstone snapshot for a fresh `DocumentId`.
- **Freestanding WebAssembly subpath (`rhapsode/wasm`):** `#![no_std]` `wasm32` build (zero panic/fmt strings) and TypeScript wrapper bundled into the `rhapsode` npm package (`rhapsode/wasm` and `rhapsode/wasm/rhapsode_wasm.wasm`) for browsers, Workers, Deno, Bun, and Node.js, with an IndexedDB/OPFS client-cache persistence guide and headless Chrome conformance tests.
- **Runnable examples:** `examples/sync_hub.rs` and `examples/durable_recovery.rs`.

### Changed

- **Breaking: plainer names in `rhapsode::domain`:** `Limits` and `Error` are `DomainLimits` and `DomainError`, whose variants `Exhausted` and `Limit` are `CounterExhausted` and `LimitExceeded`, whose fields are `resource`, `limit` and `required`. `Print` is `Fingerprint`, and `Record::print` and `Holdings::print` are `fingerprint`. `Domain::lags` is `is_behind`, and `Change::try_from_parts` is `from_parts`.
- **Breaking: plainer names in `collections`:** `Limits` and `Error` are `CollectionLimits` and `CollectionError`, whose variants `IdentityMismatch`, `WriterAhead`, `Exhausted` and `Limit` are `ScopeMismatch`, `WriterBehind`, `CounterExhausted` and `LimitExceeded`, whose field `max` is `limit`. `CollectionError::code` names the variant. `resume` is `restore`, `writer_station` is `station`, and `receive` returns whether anything changed. `Dot`, `Run` and `Canonical` are in `domain` alone, and `Scope` and `Writer` also at the root.
- **Breaking: plainer names in `text`:** the struct behind `Text` has that name too, and is no longer `Rhapsode`. `Error` is `TextError`, whose variants `Capacity`, `BindingConflict` and `WriterAhead` are `LimitExceeded`, `Conflict` and `WriterBehind`. `Limits` is `TextLimits`, with `with_max_retained` for `at_most`, and `max_bytes` and `max_claim_bytes` in place of the `MAX_BYTES` of a `Change`, `Snapshot` and `Claim`. `Text::restore` takes the snapshot first, as the collections do. `Text` tells its `document`, `station` and `limits`. The crate root keeps the replicas, `Writer`, `Scope`, `FrameError` and `peek` with its types. All else of a text is in `text` alone, and `Writer`, `FrameError`, `Family` and `Kind` are no longer there.
- **Breaking: `DurableText` owns its `Manifest`:** the struct has that name too, and is no longer `DurableWriter`. `create` and `open` take the manifest by value, so `create_owned` and `open_owned` are gone with the lifetime. A failed start gives all three arguments back from `StartError::into_parts`. Converted into a `DurableError`, as `?` does in a function that returns one, it is the cause alone. The writer tells its `document`, `station`, `limits`, `len` and `is_empty`.
- **Breaking: plainer names in `durable`:** of `DurableError`, `UnknownWriter`, `NoRights`, `IntentConflict`, `ViewAuthority`, `IdentityMismatch`, `RecoveryBehind` and `Load` are `NotEnrolled`, `QuotaExhausted`, `OperationReused`, `ViewMismatch`, `ManifestMismatch`, `CheckpointBehind` and `LoadFailed`. Of `HistoryError`, `Document`, `Station`, `Quota` and `Base` are `DocumentMismatch`, `NotEnrolled`, `QuotaExceeded` and `BaseMismatch`. Of `ManifestError`, `BaseStation` and `Capacity` are `NotEnrolled` and `LimitExceeded`.
- **Breaking: one name for every error:** `TextError`, `FrameError`, `DurableError`, `HistoryError` and `ManifestError` have a `code`, as `CollectionError` does. It is the name of the variant, or the code of the error that the variant holds. Python, Node.js and Ruby give the same code in place of `ERR_RHAPSODE_...`, so that `ERR_RHAPSODE_CAPACITY` and `ERR_RHAPSODE_LIMIT_EXCEEDED` are `LimitExceeded`, `ERR_RHAPSODE_WRITER_AHEAD` is `WriterBehind`, and a frame that is refused tells why instead of `ERR_RHAPSODE_WIRE`. Their own codes are `ChangeUnavailable`, `Closed`, `OpenFailed` for a store that cannot be opened, and `UnsupportedPlatform` in Node.js.
- **Breaking: a smaller default limit of a text:** `TextLimits::default()` admits 100,000 characters, tombstones included, instead of a million. `TextLimits::MAX` still does. Python, Node.js and Ruby have the same default, and the ceiling as `Text.MAX_RETAINED`. All replicas of a document need the same limits.
- **Breaking: a `Manifest` in Python, Node.js and Ruby:** `DurableText.create` and `open` take a directory, a `Manifest` of what all stations share, and the station's own options. Its `quotas` map stations to characters, as a `dict`, a `Map` or a `Hash`, so no station can be named twice. In Python and Ruby it is refused where it is made. Only its `max_retained` has a default.
- **Breaking: smaller default limits of a `Domain`:** 16,384 live records and 1,024 stations, as for a register, set or map, instead of a million and 4,096.
- **Breaking: registers and sets are views over `rhapsode::domain`:** the feature `collections` is gone, so they are always there. `Identity` is `Scope`, and values and keys implement `Canonical`. A claim fetches all that was lost: `changes_since` has no visit budget, mode or limits, and answers an equal replica with nothing, even after removals. An answer that fetches anything repeats which events were removed. Inserting a present key replaces the additions it observed, as two events, and an edit that changes nothing is none. `Limits` count runs instead of gaps, also bound keys and versions, and judge only the state that a batch or a change leaves. A claim that knows the writer better than it does itself is `CollectionError::WriterBehind`.
- **Breaking: the first registers and sets of `rhapsody`** are gone, with `Identity`, `ElementId`, `SyncLimits` and the other types at its root. Those of `rhapsody::collections` replace them, also at the root.
- **Breaking: frames of registers and sets:** the trait `collections::Frame` gives `Change`, `Claim` and `Snapshot` `to_bytes` and `from_bytes`, held to the `FrameLimits` that all replicas share, in the header that every other frame has. A `Change` is read from the frame of a snapshot too. `rhapsody::wire`, also `collections::wire`, is gone. So is `collections::FrameError`, because `FrameError` serves every type and is at the crate root.
- **Breaking: registers and sets in Python, Node.js and Ruby:** they are those of `rhapsode::collections`. `receive` returns whether anything changed, and `changes_since(claim)` the frame alone. `apply_batch(edits)` takes any number of edits, and its `events` list all events in order, of which an edit makes none, one or two. A `Scope` takes the place of `Identity`, and of the arguments `object_id`, `domain` and `generation`, and an integer still does for domain 0 and generation 0. `CollectionLimits` has `max_live`, `max_stations`, `max_runs`, `max_keys` and `max_versions`, and a `LimitExceeded` names its `resource` by the same words without `max_`. The station of a writer is its `station`. `RegisterRead` is now `Read`. `SyncResponse`, `ReceiveReceipt`, `delta_dot_visits`, `output` and `max_operations` are gone, with `ERR_RHAPSODE_UNCOVERED_BINDING` and the resource `batch_operations`. A wrong checksum is `ChecksumMismatch`. Node.js has all of these names in camel case.
- **Breaking: one `receive` for texts, registers, sets and maps:** it takes a change and returns whether anything changed. `Change::from_bytes` and `Frames::decode_change` read a snapshot too, as the change that it is, and `Change::from` takes a text's `Snapshot`. So `Update`, `Received` and the `receive_change` of `Text` and `DurableText` are gone. Only `Snapshot::from_bytes` refuses a snapshot that is no complete history. Read as a change, it is one like any other, and `receive` refuses it as `TextError::Premature` if it builds on what the replica lacks. A `DurableText` compares it with the base of the manifest only where both have the same element.
- **One header for text frames:** changes, claims and snapshots of a text start with `RHAP`, a version, a family and a kind. An intact frame of an unknown version, family or kind is `FrameError::UnknownVersion`, `UnknownFamily` or `UnknownKind`, and one of another known kind is `Unexpected`. Damage is never reported as one of these four. `WIRE.md` gives the order of the checks. The version byte is 1 and stays so until 1.0. Frames and checkpoints from 0.2 are refused. Those of registers and sets have this byte too, so the refusal need not be `UnknownVersion`.
- **The same header for checkpoints:** a checkpoint file starts with it too. One with another version byte is `FrameError::UnknownVersion` on `open` and `reload`, and one of another family or kind is named as above unless records follow it. The file is left as it is. Damage to a stored manifest or a cut checkpoint is now a checksum mismatch instead of an identity mismatch or an invalid format.
- **Breaking:** `durable::CodecError` is gone. `DurableError::Codec` and `ManifestError::Encoding` hold a `FrameError`, and `DurableError::ManifestMismatch` is a variant of its own.
- **Smaller text snapshots:** a snapshot frame, and a checkpoint, holds the whole history in the layout of a change instead of a format of Minerva. 100,000 ASCII characters typed in one go take 100 KB instead of 2.2 MB, and the longest falls to 42,000,035 bytes. `Error::SequenceDecode`, `MissingCharacter` and `UnexpectedCharacter` are gone, with `ERR_RHAPSODE_MISSING_CHARACTER` and `ERR_RHAPSODE_UNEXPECTED_CHARACTER` in the bindings, because no frame can have these flaws any more.
- **Cheaper `DurableText` commits:** A commit appends the edit to the checkpoint file and syncs it, instead of rewriting the whole document. The file is rewritten by the first commit after opening, and once the appended edits outgrow a quarter of it or 64 KiB, whichever is larger. A rewritten file can be larger than one with appended edits, so a checkpoint near `max_checkpoint_bytes` may need a higher limit after reopening.
- **Faster `rhapsode::domain`:** answering a claim, `Change::join`, restoring a snapshot, and the set operations of `DotRuns` walk the runs they compare instead of searching for each one. Results are unchanged.
- **Faster edits of crowded and of long texts:** taking turns with a peer at one place, or between two places, no longer walks every earlier insertion there. 5,000 rounds of two peers take 0.05 s instead of 2.7. The first deletion from a text of 200,000 characters keeps 560 bytes instead of 3.8 MB, whoever made it.
- **Minerva 0.3.141** is the least version.
- **Breaking: `DotRuns::try_from` a `minerva::DotSet`** replaces `from`. It takes one step for each run instead of one for each dot above a gap, and refuses a set that Minerva cannot encode.
- **Faster collections:** `receive` merges a change into the held state instead of rebuilding it, and `ObservedSet::apply_batch` no longer rescans the set for each edit. If a comparison, clone or drop of a record panics during the merge, discard the owner.

### Fixed

- Preflight `Claim`, `Change`, `Snapshot`, `Frames`, and durable checkpoint decoders before allocating so hostile or over-limit inputs are refused without large pre-refusal allocations.
- Flat text buffer in `Change`, sorted `Vec` in `Claim`, pure-safe slice-by-8 CRC, exact frame pre-reservation, inline single-run admission, and deduplicated checkpoint scans cut allocations across text sync, snapshot encoding, and durable reload.
- `FileStore` removes its staging file when a commit fails, instead of leaving it on a full disk until the next one.
- A process forked during a `DurableText` commit no longer keeps the store locked after the commit ends.
- Ruby: drop Rust buffers before constructing Ruby errors, receipts, or scopes so fiber suspension cannot leak native buffers.
- Ruby: an edit of a register or set whose receipt cannot be allocated raises `ChangeUnavailable`, as for a text. The edit stands.
- Ruby: a writer that is frozen while the arguments of an edit are read is no longer edited.
- Python: the PyPI page shows the Python README instead of the Rust one, the wheels no longer name paths of the machine that built them, and the Windows wheel includes the MinGW-w64 notice.

## rhapsode 0.2.0

All `0.1.0` wire and storage formats remain compatible: `0.1.0` and `0.2.0` replicas can exchange text snapshots and register/set frames in both directions, and either version can open durable checkpoints written by the other for the same manifest and station.

### Added

- **Incremental text sync:** `claim`, `changes_since`, and `receive_change` on `Text` and `DurableText`, portable `Change` and `Claim` wire frames, and `Update` to decode either a change or a snapshot.
- **`rhapsode::domain`:** Causal store for immutable application records with transactional `Preview` / `Ready` commits and derived retirements.
- **Ruby gem:** `Text`, `MultiValueRegister`, and `ObservedSet` for CRuby 4.0 or newer, exchanging the same frames as the other packages. It compiles on installation and does not include `DurableText` yet.
- **`Error::Premature`:** Explicit refusal when a text change depends on history the replica does not yet hold.
- **`DurableText::next_operation`:** Returns the next undecided operation ID accepted by the retry journal.
- Additional trait impls: `Clone` and `Debug` for `durable::Manifest`, and `Clone` for `Error` and `FrameError`.
- Python and Node.js text capacity errors now report `required` alongside `limit`.

### Changed

- **Breaking:** `Text::insert`, `Text::delete`, and `Text::replace` now return a `Change` (or encoded change frame in Python and Node.js). In Python and Node.js, if the local edit succeeds but its frame cannot be allocated or encoded, the error code is `ERR_RHAPSODE_CHANGE_UNAVAILABLE` (do not repeat the edit).
- **Breaking:** `receive` on `Text` and `DurableText` returns `Received` indicating whether the replica learned any new history (Python and Node.js `receive` still returns `None` / `undefined`).
- **Breaking:** `Error::DocumentMismatch` and `HistoryError::Document` now carry `expected` and `received`; `Error::Capacity` carries `required`; `ManifestError::Capacity` carries `limit` and `required`.
- **Breaking:** Renamed `SnapshotError` to `FrameError`.
- **Breaking:** Removed `Error::EditBufferUnavailable`, which covered only part of the memory an edit allocates.
- **Breaking:** The `collections` feature now re-exports `rhapsody` `0.2.0`.
- **Breaking (Python):** Renamed `Text.receive`'s parameter from `snapshot` to `frame` (accepts either a change or a snapshot).
- **Breaking (Python, Node.js):** `DurableText.receive` now reports a foreign document as `ERR_RHAPSODE_DOCUMENT_MISMATCH`, like every other call, instead of `ERR_RHAPSODE_DOCUMENT`.
- **Breaking (Node.js):** An oversized `applyBatch` now throws a plain coded `Error` carrying the exact `required` count instead of a `RangeError`.
- **Breaking (Node.js):** Replacement text over 1,000,000 characters now throws a `RangeError` before the writer is consulted, in `Text` and `DurableText` edits and in `DurableText.receipt`. `Text` edits used to report `ERR_RHAPSODE_CAPACITY`.
- Register and set frames that cannot be allocated now report `ERR_RHAPSODE_BUFFER_UNAVAILABLE` in Python and Node.js, as text frames do.
- Snapshot decoding now rejects elements carrying ranks that no valid writer could assign.
- `Snapshot::sequence`, `Snapshot::characters`, `Snapshot::try_from_parts`, and `Snapshot::try_from_sequence_bytes` are `#[doc(hidden)]` and outside the semver contract; use `to_bytes` and `from_bytes` instead.
- `Error::source()` on `FrameError::Invalid` and `StartError` no longer duplicates the outer error message.
- Consecutive local insertions or replacements at one caret no longer walk every earlier insertion there.

### Upgrading

Replicas still running `0.1.0` cannot decode `0.2.0` text `Change` or `Claim` frames; continue exchanging text snapshots with them until all replicas upgrade to `0.2.0`. Registers and observed sets require no staged rollout.

## rhapsody 0.2.0

### Added

- **`rhapsody::wire` (also `rhapsode::collections::wire`):** Portable v1 wire codecs for register and set snapshots, changes, and claims over any `OwnedBytes` type.
- `ElementId::station` and `ElementId::counter` accessors.
- `From<RegisterSnapshot>` for `RegisterChange` and `From<SetSnapshot>` for `SetChange`.

### Changed

- **Breaking:** Marked `Error`, `Resource`, `SyncMode`, `Limits`, and `SyncLimits` as `#[non_exhaustive]`; construct limits via `new`.
- Register edits now emit the full register state in their change (including in Python and Node.js), so a lost earlier change no longer leaves superseded versions visible. Wire format remains v1.
- Once a claim is admitted, `changes_since` now falls back to `SyncMode::FullState` when a delta's causal context exceeds the output limits, returning `LimitExceeded` only if the full state itself exceeds those output limits (including in Python and Node.js).
- Expert APIs exposing `minerva` types directly track `minerva`'s versioning and are outside `rhapsody`'s semver guarantee.
