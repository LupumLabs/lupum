# Rhapsode for Python

Replicated Unicode text, registers, sets and maps for the [LUPUM](https://github.com/LupumLabs/lupum) ecosystem across Python, Rust, Node.js, Ruby and WebAssembly. This package is the Rust crate [`rhapsode`](https://crates.io/crates/rhapsode) (built on `rhapsody` and `minerva`) with a Python API.

Edit replicas independently, offline or across processes, and exchange immutable `RHAP` byte frames in any order. Replicas that hold the same history hold the same state, and one round trip fetches whatever was lost, if the limits admit it. The Rust, [Node.js and WebAssembly](https://www.npmjs.com/package/rhapsode) (`rhapsode` and `rhapsode/wasm`), and [Ruby](https://rubygems.org/gems/rhapsode) packages exchange the same frames. Transport, authentication, and storage stay with the application.

## Install

```sh
pip install rhapsode
```

Requires a standard GIL build of CPython 3.10 or newer. Prebuilt wheels require no Rust toolchain or runtime Python dependencies. From `py/` in the repository, run `uv pip install .` to build the native extension in an active virtual environment.

## Quick Start

Every type that lives in memory works the same way. An edit returns a change to send. A `claim()` says what a replica holds, and `changes_since(claim)` answers with the rest. A `snapshot()` is the whole state. An edit of `DurableText` returns a receipt instead, and its peers get the change by their claims.

```python
from rhapsode import Text

ada = Text(42, exclusive_station=1)
ada.insert(0, "café")
bea = Text.restore(ada.snapshot(), exclusive_station=2)
change = ada.insert(len(ada), "!")
ada.receive(bea.insert(len(bea), " ☕"))
bea.receive(change)
assert ada.text() == bea.text()

ada.delete(0, 1)  # never delivered
bea.receive(ada.changes_since(bea.claim()))
assert ada.text() == bea.text()
```

## Text (`Text`)

- **Changes and anti-entropy:** Local edits return encoded change bytes for peers. `receive(frame)` accepts both change and snapshot frames and returns whether anything was new. `Premature` means a change depends on history this replica has not seen yet; instead of buffering, send `claim()` to a peer and pass its `changes_since(claim)` reply to `receive`. Send claims periodically to repair lost edits.
- **Unicode indexing:** Offsets and `len` count Unicode scalar values. `delete(start, end)` and `replace(start, end, text)` take half-open ranges. Text preserves NUL characters and existing Unicode normalization and rejects lone surrogates. Pass built-in `int`, `str`, and `bytes` values (`bool` is not accepted where an integer is expected).

## Registers, Sets and Maps (`MultiValueRegister`, `ObservedSet`, `ObservedMap`)

```python
from rhapsode import MultiValueRegister, ObservedMap, ObservedSet, One

a = MultiValueRegister(43, exclusive_station=1)
b = MultiValueRegister(43, exclusive_station=2)
x, y = a.assign(b"draft"), b.assign(b"review")
a.receive(y.change)
b.receive(x.change)
assert a.read().kind == "concurrent"
assert {v.value for v in a.versions()} == {b"draft", b"review"}
b.receive(a.assign(b"ready").change)
ready = b.read()
assert isinstance(ready, One) and ready.value == b"ready"

tags = ObservedSet(44, exclusive_station=1)
tags.insert(b"reviewed")
peer = ObservedSet.restore(tags.snapshot(), exclusive_station=2)
tags.remove(b"reviewed")
peer.insert(b"reviewed")
tags.receive(peer.changes_since(tags.claim()))
assert b"reviewed" in tags

fields = ObservedMap(45, exclusive_station=1)
fields.put(b"title", b"draft")
other = ObservedMap.restore(fields.snapshot(), exclusive_station=2)
fields.put(b"title", b"final")  # never delivered
other.receive(fields.changes_since(other.claim()))
title = other.get(b"title")
assert isinstance(title, One) and title.value == b"final"
```

- **Scopes and payloads:** A register, set or map is a replica of one object, named by a `Scope(object, domain, generation)` of unsigned 128, 128 and 64 bits. A plain `int` is the object of that number in domain 0 and generation 0. Keys and values are opaque `bytes` up to `4,096` bytes each; a key and its value in a map have at most `4,092` together. Agree on one encoding across replicas.
- **Registers:** `read()` returns a `Read`, which is `Empty()`, `One(element, value)` or `Concurrent(versions)`. Tell them apart with `match`, `isinstance` or `kind`, `"empty"`, `"one"` or `"concurrent"`. All have `versions`, their count, and only `One` has a value. `assign` and `clear` supersede all locally observed versions. The `change` of a register edit carries the full state left behind, so it makes up for the writer's earlier lost ones. To clear an empty register is no edit, and its empty change makes up for nothing: a peer that missed the first clear needs the answer to its claim, or a snapshot.
- **Observed sets:** `insert` replaces the additions of the key that are observed locally, and `remove` deletes them. Those made apart survive both. `len(tags)` counts distinct keys, iteration and `keys()` give them in lexicographic byte order, and `additions(key)` returns surviving addition IDs.
- **Observed maps:** `put` and `remove` end the versions of the key that are observed locally. `get(key)` returns a `Read` and `versions(key)` every surviving version. Iteration, `keys()`, `len` and `in` are those of a set, and `items()` pairs each key with its `Read`. There is no `m[key]`, because `put` returns the change to send and `get` can find several values.
- **Batches and receipts:** `apply_batch` takes a list or tuple of edits and makes all of them or none: `("assign", v)` and `("clear",)` for registers, `("insert", k)` and `("remove", k)` for sets, `("put", k, v)` and `("remove", k)` for maps. Only the state that the batch leaves must satisfy limits. Every edit returns `Applied` with the `change` for peers and one ID in `events` for each event, in order. To replace what a key had before the batch takes two events, one for its end and then one for the new addition or version. What the batch itself added ends without an event. An edit that changes nothing for others has none. A refused edit changes nothing and consumes no ID. A batch has no ceiling of its own, and its items are copied before it is judged, so cap what you take from others.
- **Synchronization:** `receive` accepts changes and snapshots, and returns whether the replica changed. A replica that lost a change can show what that change had replaced or removed, so exchange claims regularly: `changes_since(claim)` returns the frame with all that the claimant lacks, and nothing new if it is level. That answer suits its claimant only. Send `snapshot()` to anyone else.
- **Mixed frames:** `peek(frame)` returns a `Header` with the `family` of a frame, `"register"`, `"set"`, `"map"`, `"text"` or `"records"`, its `kind` and its `scope`, so that one transport can serve many replicas. It verifies nothing. A text has no domain or generation, so its scope has 0 for both. Route by `family` first.

## Durable Text on Unix (`DurableText`)

```python
from tempfile import TemporaryDirectory
from rhapsode import DurableText, Manifest

manifest = Manifest(46, quotas={1: 100, 2: 100}, operation_limit=1000, max_retained=200)
station = dict(exclusive_station=1, max_checkpoint_bytes=1 << 20)
with TemporaryDirectory() as directory:
    with DurableText.create(directory, manifest, **station) as writer:
        view = writer.view_version()
        saved = writer.insert(1, view, 0, "café")
    with DurableText.open(directory, manifest, **station) as resumed:
        assert resumed.receipt(1, view, 0, 0, "café") == saved
        assert resumed.next_operation() == 2
```

- **Storage provisioning:** Provision a stable, private directory per station on a filesystem supporting advisory file locks, durable file and directory `fsync` (a synced append keeps its full length, and an interrupted one the bytes before it), and crash-atomic rename. Reserve `checkpoint`, `.checkpoint.tmp`, and `.lock`, and never roll the directory back. Call `create` once in a fresh slot and `open` with an equal `Manifest`, which all stations share. It names the document, the number of characters that each station may insert and an optional `base` snapshot that all start from. That history and all quotas must fit within `max_retained`. A commit extends the checkpoint or replaces it whole, up to `max_checkpoint_bytes` (positive, up to `256 MiB`). If `open` reports `ChecksumMismatch` after a power loss, restore the latest bytes or retire the station. Each station retains up to `1,000,000` decisions including exact replacement text. Using the context manager calls idempotent `close()`.
- **Edits, retries, and recovery:** Number operations sequentially starting from `1` (`next_operation()` tells which is next), and keep the original `ViewVersion(document, station, revision)`, range, and exact replacement text until the edit is confirmed. After `Stale` or `OutcomeUnknown`, call `reload()` and inspect `receipt(...)`: an exact retry returns the original receipt, a conflicting intent means the ID was already used for a different edit, and if no decision exists and the view changed, recompute offsets against the new view. After an uncertain `create`, call `open` with an equal manifest and retry `create` only if a previously fresh slot reports `MissingCheckpoint` (a missing checkpoint in a previously initialized slot requires external recovery). Peers fetch committed edits with `claim` / `changes_since`, and `receive` durably commits a peer change or snapshot and returns whether it had anything new.

## Limits

What the package does not do, and what it needs from you:

- **One writer for each station:** Give each history a unique unsigned 128-bit document or object ID, and each active writer an exclusive unsigned 32-bit station ID across all processes. A snapshot carries no authority to write. Restore it under a fresh station, or from that station's latest durable state, and persist before publishing if the station must survive a restart.
- **Authenticated peers:** Checksums detect accidental damage only. Authenticate peers, and accept histories and claims only from those you trust to tell the truth.
- **The same minor version and limits everywhere:** Replicas that exchange frames, and a process that opens a checkpoint, must run the minor version that wrote them. Nothing checks this for you.
- **Removed text still counts:** `max_retained` is `100,000` characters by default and at most `Text.MAX_RETAINED`, `1,000,000`, removed ones included. Deletion never refunds any, and histories that fit one by one can exceed the limit when merged. All replicas of a document need the same limit. Cap transport reads at `42 * max_retained + 35` bytes, `4,200,035` by default.
- **Ceilings of registers, sets and maps:** Pass `limits=CollectionLimits(...)` at construction or restore, or update ceilings with `set_limits`. Defaults are `16,384` `max_live`, `1,024` `max_stations`, `65,536` `max_runs` (unbroken runs of known events, so each gap costs one), `16,384` `max_keys` and `1,024` `max_versions` of a register or of one key. Stations can be raised to `4,096` and versions to `16,384`. Give all replicas of an object the same limits. Input frames are capped at `70,336,571` bytes. Peak memory can exceed these structural limits.
- **Durable text on Unix only:** `DurableText` is undefined on Windows. It has been tested against failed and interrupted writes, not against a real power cut.
- **The GIL:** The package needs a standard GIL build of CPython and its main interpreter.

## Errors and Concurrency

- Catch `RhapsodeError` and inspect `.code`. All other attributes are `None`, unless they describe that refusal:
  - `LimitExceeded`: `resource` (`"live"`, `"stations"`, `"runs"`, `"keys"` or `"versions"`), `limit`, `required` (may be a lower bound). A text names no `resource`.
  - `WriterBehind`: `station`, `held`, `incoming` (local state is stale; halt writes and recover).
  - Invalid text ranges (`InvalidRange`): `start`, `end`, `length` (for reversed or out-of-bounds document ranges).
  - History gaps and exhausted counters: `station`.
  - Premature changes: `station`, `counter`.
  - `ChangeUnavailable`: the local edit succeeded and stands; do not repeat it (peers can still fetch it via `claim` / `changes_since`).
  - `ScopeMismatch`: `expected`, `received`. `Conflict` of a register, set or map: `element`.
- Invalid argument types or out-of-range numeric conversions raise standard Python exceptions (`TypeError`, `ValueError`, `OverflowError`).
- All calls are synchronous. Serialize access to each writer instance; overlapping calls during a mutation can raise `RuntimeError`. The extension requires the main Python interpreter and refuses import after an interpreter restart.

## Build and Verify

From `py/` in the repository, build release artifacts with Rust `1.98.0` to match the native runtime notices. The source archive bundles the required Rust crates, and wheels target the CPython 3.10 stable ABI (`abi3`).

```sh
export PATH="$HOME/.cargo/bin:$PATH" RUSTUP_TOOLCHAIN=1.98.0
uv --no-config run --python 3.10 --no-editable --reinstall-package rhapsode --with pytest pytest
uv --no-config build --sdist
(
set -eu
stage=$(mktemp -d /tmp/rhapsode.XXXXXXXX)
RUSTFLAGS="--remap-path-prefix=$HOME=/home/builder --remap-path-prefix=/private/tmp=/tmp" \
  uv --no-config build --wheel --python 3.10 --out-dir "$stage" \
  -C 'maturin.build-args=--compatibility pypi' dist/rhapsode-0.3.0.tar.gz
cp "$stage"/*.whl dist/ && rm -f "$stage"/*.whl "$stage/.gitignore"
rmdir "$stage"
)
uv --no-config venv --python 3.10 .venv-dist
uv --no-config --no-cache pip install --python .venv-dist/bin/python --no-index --find-links dist --only-binary rhapsode rhapsode==0.3.0
uv --no-config run --python .venv-dist/bin/python --no-project --with pytest pytest tests
uv --no-config run --python .venv-dist/bin/python --no-project --with mypy mypy --strict tests/fixtures/recovery.py
uv --no-config tool run --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option. See `THIRD-PARTY-NOTICES.txt` for locked crates and native runtime notices.
