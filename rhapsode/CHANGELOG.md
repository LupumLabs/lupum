# Changelog

`rhapsode` shares one release version across crates.io, npm, PyPI, and RubyGems. `rhapsody` is versioned independently.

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
