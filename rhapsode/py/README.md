# Rhapsode for Python

Replicated Unicode text, multi-value registers, and observed sets backed by Rust ([`rhapsode`](https://crates.io/crates/rhapsode) and [`rhapsody`](https://crates.io/crates/rhapsody) over `minerva`). Edit replicas independently and exchange immutable byte frames with other Python processes, Rust services, or the Node.js package. Transport, authentication, and storage stay with the application.

## Install

```sh
pip install rhapsode
```

Requires a standard GIL build of CPython 3.10 or newer. Prebuilt wheels require no Rust toolchain or runtime Python dependencies. From `py/` in the repository, run `uv pip install .` to build the native extension in an active virtual environment.

## Replicated Text (`Text`)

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

- **Changes and anti-entropy:** Local edits return encoded change bytes for peers. `receive(frame)` accepts both change and snapshot frames and ignores duplicates (the parameter was renamed from `snapshot` in `0.2.0`). `ERR_RHAPSODE_PREMATURE` means a change depends on history this replica has not seen yet; instead of buffering, send `claim()` to a peer and pass its `changes_since(claim)` reply to `receive`. Send claims periodically to repair lost edits.
- **Unicode indexing:** Offsets and `len` count Unicode scalar values. `delete(start, end)` and `replace(start, end, text)` take half-open ranges. Text preserves NUL characters and existing Unicode normalization and rejects lone surrogates. Pass built-in `int`, `str`, and `bytes` values (`bool` is not accepted where an integer is expected).
- **Retained capacity and frame bounds:** The default and maximum `max_retained` is `1,000,000` positions including tombstones; deletion never refunds positions, and merging partitioned histories can exceed the limit even when each snapshot fits individually. Cap transport reads at `90,000,050` bytes (`28,000,036` bytes for claims).
- **Ownership and trust:** Assign a unique unsigned 128-bit document/object ID per history and an exclusive unsigned 32-bit station ID to each active writer across all processes. Snapshots carry no writer authority: restore either under a fresh station ID or from that station's latest durable state, and persist local state before publishing if the station must survive restarts. Authenticate peers and verify truthful histories and claims; structural validation and checksums cannot prove authenticity.

## Byte Collections (`MultiValueRegister` and `ObservedSet`)

```python
from rhapsode import MultiValueRegister, ObservedSet

a = MultiValueRegister(43, exclusive_station=1)
b = MultiValueRegister(43, exclusive_station=2)
x, y = a.assign(b"draft"), b.assign(b"review")
a.receive(y.change)
b.receive(x.change)
assert a.read().kind == "concurrent"
assert {v.value for v in a.versions()} == {b"draft", b"review"}
b.receive(a.assign(b"ready").change)
assert b.read().value == b"ready"

tags = ObservedSet(44, exclusive_station=1)
tags.insert(b"reviewed")
peer = ObservedSet.restore(tags.snapshot(), exclusive_station=2)
tags.remove(b"reviewed")
peer.insert(b"reviewed")
tags.receive(peer.changes_since(tags.claim()).change)
assert b"reviewed" in tags
```

- **Identities and payloads:** Collection identities take an unsigned 128-bit object ID plus optional unsigned `domain` (128-bit) and `generation` (64-bit), both defaulting to `0`. Keys and values are opaque `bytes` up to `4,096` bytes each; agree on one encoding across replicas.
- **Registers:** `read()` returns a state with `kind` equal to `"empty"`, `"one"` (including `element` and `value`), or `"concurrent"` (with a version count). `assign` and `clear` supersede all locally observed versions. Each register edit's `change` carries the full register state left behind, so a writer's latest change supersedes any earlier lost ones.
- **Observed sets:** Every `insert` adds a new live binding even if the key is already present; to renew a key without binding growth, remove and re-insert it in one batch. `remove` deletes only locally observed additions. `len(tags)` counts distinct keys, `keys()` returns keys in lexicographic byte order, and `additions(key)` returns surviving addition IDs.
- **Batches and receipts:** Apply atomic batches with `apply_batch([("assign", b"v"), ("clear",)])` for registers or `apply_batch([("insert", b"k"), ("remove", b"k")])` for sets (a list or tuple of up to `max_operations`, default and max `1,024`). Every intermediate state must satisfy limits; refused edits consume no event IDs. Local receipts expose `change` bytes and `events` in edit order. `receive` accepts changes and snapshots and returns `identity` and `changed`.
- **Limits:** Pass `limits=Limits(...)` at construction or restore, or update ceilings with `set_limits`. Defaults are `16,384` live bindings, `1,024` context stations, and `65,536` context exceptions. Only the station ceiling can be raised above its default (up to `4,096`). Frames are capped at `72 MiB`. Peak memory can exceed these structural limits, and edits stage a private copy until the receipt is built.
- **Synchronization:** `changes_since(claim, delta_dot_visits=65536, output=None)` returns a `"delta"` or `"full_state"` response bounded by `output` (or the owner's limits). `delta_dot_visits` is capped at `1,048,576`; pass `0` to prefer full state. When a sparse delta exceeds the visit cap or the output context limits, `changes_since` attempts a `"full_state"` fallback and still refuses with `ERR_RHAPSODE_LIMIT_EXCEEDED` if the full state does not fit `output`. A `"delta"` is complete only for the replica that generated the claim, whereas `"full_state"` applies to any replica.

## Durable Text on Unix (`DurableText`)

```python
from tempfile import TemporaryDirectory
from rhapsode import DurableText

options = dict(document=45, exclusive_station=1, max_retained=200,
               quotas=[(1, 100), (2, 100)], operation_limit=1000,
               max_checkpoint_bytes=1 << 20)
with TemporaryDirectory() as directory:
    with DurableText.create(directory, **options) as writer:
        view = writer.view_version()
        saved = writer.insert(1, view, 0, "café")
    with DurableText.open(directory, **options) as resumed:
        assert resumed.receipt(1, view, 0, 0, "café") == saved
```

- **Storage provisioning:** Provision a stable, private directory per station on a filesystem supporting advisory file locks, durable file and directory `fsync`, and crash-atomic rename. Reserve `checkpoint`, `.checkpoint.tmp`, and `.lock`, and never roll the directory back. Call `create` once in a fresh slot and `open` with the identical manifest (including any optional `base` snapshot). Base history plus all station quotas must fit within `max_retained`. Each commit writes the complete checkpoint up to `max_checkpoint_bytes` (positive, up to `256 MiB`). Each station retains up to `1,000,000` decisions including exact replacement text. Using the context manager calls idempotent `close()`.
- **Edits, retries, and recovery:** Number operations sequentially starting from `1`, and keep the original `ViewVersion(document, station, revision)`, range, and exact replacement text until the edit is confirmed. After `ERR_RHAPSODE_STALE` or `ERR_RHAPSODE_OUTCOME_UNKNOWN`, call `reload()` and inspect `receipt(...)`: an exact retry returns the original receipt, a conflicting intent means the ID was already used for a different edit, and if no decision exists and the view changed, recompute offsets against the new view. After an uncertain `create`, call `open` with the same manifest and retry `create` only if a previously fresh slot reports `ERR_RHAPSODE_MISSING_CHECKPOINT` (a missing checkpoint in a previously initialized slot requires external recovery). Peers fetch committed edits with `claim` / `changes_since`, and `receive` durably commits a peer change or snapshot.

## Errors and Concurrency

- Catch `RhapsodeError` and inspect `.code`. Only read attributes defined for that refusal code:
  - `ERR_RHAPSODE_LIMIT_EXCEEDED`: `resource`, `limit`, `required`.
  - `ERR_RHAPSODE_WRITER_AHEAD`: `station`, `held`, `incoming` (local state is stale; halt writes and recover).
  - Invalid text ranges (`ERR_RHAPSODE_INVALID_RANGE`): `start`, `end`, `length` (for reversed or out-of-bounds document ranges).
  - Text capacity errors: `limit`, `required` (may be a lower bound).
  - History gaps and exhausted counters: `station`.
  - Premature changes: `station`, `counter`.
  - `ERR_RHAPSODE_CHANGE_UNAVAILABLE`: the local edit succeeded and stands; do not repeat it (peers can still fetch it via `claim` / `changes_since`).
  - Register/set identity mismatches: `expected`, `received`; binding conflicts and uncovered bindings: `element`.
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
  -C 'maturin.build-args=--compatibility pypi' dist/rhapsode-0.2.0.tar.gz
cp "$stage"/*.whl dist/ && rm -f "$stage"/*.whl "$stage/.gitignore"
rmdir "$stage"
)
uv --no-config venv --python 3.10 .venv-dist
uv --no-config --no-cache pip install --python .venv-dist/bin/python --no-index --find-links dist --only-binary rhapsode rhapsode==0.2.0
uv --no-config run --python .venv-dist/bin/python --no-project --with pytest pytest tests
uv --no-config run --python .venv-dist/bin/python --no-project --with mypy mypy --strict tests/fixtures/recovery.py
uv --no-config tool run --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option. See `THIRD-PARTY-NOTICES.txt` for locked crates and native runtime notices.
