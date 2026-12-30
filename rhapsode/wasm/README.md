# `rhapsode/wasm`

Freestanding WebAssembly bindings for [Rhapsode](https://crates.io/crates/rhapsode)
CRDTs (`Text`, `MultiValueRegister`, `ObservedSet`, `ObservedMap`, and `peek`)
in the [LUPUM](https://github.com/LupumLabs/lupum) ecosystem, bundled into the
[`rhapsode`](https://www.npmjs.com/package/rhapsode) npm package as the
`rhapsode/wasm` subpath export. It runs in browsers, Web Workers, Cloudflare
Workers, Deno, Bun, and Node.js with zero Node-only built-ins.

Built on `rhapsody` and `minerva` (`#![no_std]` + `alloc`, zero embedded panic
or formatting strings), it speaks the identical `RHAP` v`0x01` wire format as
the Rust, Python, Node.js N-API, and Ruby packages.

## Install

```sh
npm install rhapsode
```

## Initialization

```ts
// Browser, Web Worker, Deno, Bun (serving the adjacent rhapsode_wasm.wasm asset):
import { init, Text } from "rhapsode/wasm";

await init(); // fetches ./rhapsode_wasm.wasm relative to this module
// Or pass a WebAssembly.Module, ArrayBuffer/ArrayBufferView, or URL:
// await init(wasmBytes);

const doc = new Text(42n, { exclusiveStation: 1 });
try {
  const change = doc.insert(0, "hello");
} finally {
  doc.close();
}
// In runtimes or TypeScript 5.2+ configs supporting Explicit Resource Management (`Symbol.dispose`),
// you can also write: `using doc = new Text(42n, { exclusiveStation: 1 });`
```

In Cloudflare Workers (where Wasm modules must be statically imported rather
than fetched and dynamically compiled), import the exported `.wasm` asset as a
precompiled `WebAssembly.Module` and pass it to `initSync`:

```ts
import wasmModule from "rhapsode/wasm/rhapsode_wasm.wasm";
import { initSync, Text } from "rhapsode/wasm";

initSync(wasmModule);

const doc = new Text(42n, { exclusiveStation: 1 });
try {
  // edit or merge...
} finally {
  doc.close();
}
```

In Node.js (where `fetch` does not read local `file://` URLs), load the
exported `.wasm` asset via the package resolver and call `initSync`:

```ts
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { initSync, Text } from "rhapsode/wasm";

const require = createRequire(import.meta.url);
const wasmPath = require.resolve("rhapsode/wasm/rhapsode_wasm.wasm");
initSync(readFileSync(wasmPath));

const doc = new Text(42n, { exclusiveStation: 1 });
try {
  const change = doc.insert(0, "hello");
} finally {
  doc.close();
}
```

Call `replica.close()` (or use `using`) when finished with a replica so its
linear-memory slot is released immediately. A `FinalizationRegistry` acts as a
fallback safety net for forgotten handles.

## Host Responsibilities

- **Exclusive station assignment.** No two simultaneous writers for the same
  document or collection scope may ever share an `exclusiveStation` ID.
- **Complete-history station reuse.** Restoring a replica under a previously
  used station ID is valid only from a verified snapshot that covers every
  prior write of that station. When restoring from unverified client caches
  (such as IndexedDB or OPFS), always allocate a **fresh** `exclusiveStation`.
- **Peer authentication.** `RHAP` frames carry a CRC-32 checksum for integrity
  detection only, not cryptographic authentication or authorization (`peek()`
  intentionally reads an unverified header without checking the CRC-32). The
  host must authenticate and authorize peers before delivering frames to
  `restore`, `changesSince`, `receive`, or `receiveDelta`.
- **Committed-operation refusals.** `ChangeUnavailable` (on `Text#replace`,
  `insert`, `delete`, or collection `applyBatch` and its convenience methods
  `assign`, `clear`, `insert`, `put`, and `remove`) means the local edit has
  already committed to replica state, so retrying can duplicate the edit; sync
  peers via `claim()` / `changesSince()` instead. `DeltaUnavailable` (on
  `receive` or `receiveDelta`) means the incoming merge already committed, so
  rebuild any external UI mirror from the replica's current state rather than
  relying on the boolean return or incremental deltas.
- **Trap recovery.** The `wasm32` module compiles with `panic = "abort"`. If a
  Wasm trap occurs (for example, linear-memory exhaustion inside core CRDT
  allocations), `rhapsode/wasm` marks that instance poisoned and rejects
  further calls against it. Re-initialize with `init()` or `initSync()` and
  restore replicas from snapshots or peer state; handles from the poisoned
  instance cannot affect the replacement instance.

## Browser Client-Cache Persistence (IndexedDB and OPFS)

`rhapsode/wasm` intentionally ships in-memory replicas only and does **not**
expose `DurableText` over browser storage. Browser storage lacks POSIX atomic
`rename` + directory `fsync` and can be evicted under quota pressure, so never
claim single-writer crash authority on browser storage.

Use one of two client-cache patterns instead, and **always restore a cached
snapshot under a fresh `exclusiveStation` on cold start, carrying forward your
application's configured `maxRetained`**:

### 1. IndexedDB snapshot + outgoing change queue (main thread or Worker)

1. Prevent two tabs from clobbering each other's offline edits by using one of
   two Web Locks (`navigator.locks.request`) ownership patterns:
   - **Single active writer tab:** hold an exclusive Web Lock for the entire
     lifetime of the open writer replica (other tabs wait or stay read-only).
   - **Multi-tab read-merge-write:** inside each per-write exclusive Web Lock,
     read the latest persisted `{ snapshot, maxRetained, pendingChanges }` from
     IndexedDB, merge `latest.snapshot` into the local replica via
     `doc.receive(latest.snapshot)` (or `receiveDelta`), combine the persisted
     `pendingChanges` with the newly created local changes, and write the merged
     `{ snapshot: doc.snapshot(), maxRetained: doc.maxRetained, pendingChanges }`
     back inside a single `readwrite` transaction (passing
     `{ durability: "strict" }` where supported).
2. On reload, read the cached `snapshot` and configured `maxRetained`, allocate
   a **fresh** `exclusiveStation` (never reuse an old station after unverified
   browser storage that may have rolled back or been evicted), restore via
   `Text.restore(snapshot, { exclusiveStation: freshStation, maxRetained })`,
   verify `doc.document === expectedDocument` (since `Text.restore` derives the
   document ID from the snapshot), replay any unsent `pendingChanges` to peers,
   and resync via `claim()` / `changesSince()` against an authoritative server
   or peer.

### 2. OPFS local snapshot cache (Dedicated Worker)

For large documents (1-40 MB serialized snapshots; note that serialized snapshot
byte length depends on UTF-8 width of 1-4 bytes per scalar plus run metadata,
and documents with more than `100_000` retained scalars/tombstones require an
explicit `maxRetained` up to `Text.MAX_RETAINED` = `1_000_000`) where structured
IndexedDB writes are slow:

1. In a Dedicated Worker, open an Origin Private File System handle via
   `fileHandle.createSyncAccessHandle()` and wrap its use in a `try { ... } finally { access.close(); }` block.
   Because `createSyncAccessHandle()` holds an exclusive file lock only while
   the handle is open, prevent a second tab from later overwriting the cache
   with a stale snapshot by using lifetime single-writer ownership (via Web
   Locks) or a locked read-merge-write cycle before writing back.
2. Write the complete `doc.snapshot()` bytes: `access.truncate(0)`, loop
   `access.write(bytes.subarray(written), { at: written })` until all bytes are
   written (handling any short write), then `access.flush()`.
3. On cold start, check `const size = access.getSize()` against the trusted
   bound `35 + 42 * maxRetained` **before** allocating the read buffer (if
   `size` exceeds that cap, discard the cache and bootstrap from a peer). Read
   the file in a loop with `access.read(buf.subarray(offset), { at: offset })`
   (handling short reads and aborting if `read` returns `0` before `size`),
   verify integrity via
   `Text.restore(bytes, { exclusiveStation: freshStation, maxRetained })`
   (passing the application's configured `maxRetained`, since the default
   `100_000` admits text snapshots up to ~4.2 MB), confirm
   `doc.document === expectedDocument` (since a valid checksum does not prove
   the cache belongs to the intended document), and reconcile with an
   authoritative peer using `claim()` / `changesSince()`.

Distinguish cache corruption from a limit mismatch on reload:

- `InvalidFormat` or `ChecksumMismatch`: the cached file was truncated or
  corrupted; discard the local cache and bootstrap cleanly from a peer snapshot.
- `LimitExceeded`: the frame exceeded the `maxRetained` ceiling passed to
  `Text.restore`. This error alone does not establish whether CRC-32 checksum
  verification ran (an over-byte-limit frame fails before CRC, whereas a
  within-byte-limit frame fails during the post-checksum scan). Retry under the
  application's trusted configured `maxRetained` ceiling and accept the cache
  only after `Text.restore` succeeds (if the retry fails with `ChecksumMismatch`
  or `InvalidFormat`, discard the cache and bootstrap from a peer).

## Generation Rollover (`compactSnapshot`)

`Text#compactSnapshot(nextDocument, { seedStation, maxRetained })` creates a
zero-tombstone snapshot for a fresh generation ID. Before calling it for an
authoritative rollover, freeze writes on the old generation, drain every
participating writer's acknowledged frontier via `claim()` / `changesSince()`,
fence or reconcile unreachable writers, share that single compacted base across
peers under a reserved non-writing `seedStation`, and invalidate or re-anchor
old generation anchors.

## Build and Verify

```sh
npm test
# In CI, require real headless Chrome/Chromium conformance (fail instead of skipping):
RHAPSODE_REQUIRE_BROWSER=1 npm test
```

Builds `wasm32-unknown-unknown --release`, compiles TypeScript, and runs the
binary-size/panic-string check, the in-memory subset of
`tests/fixtures/conformance.json` + `tests/fixtures/frames.json` (in both Node
and headless Chrome/Chromium when available), usability and fault-injection
tests, and strict TypeScript consumer checks (both DOM and zero-DOM Node).
