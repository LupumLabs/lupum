# Rhapsode for Node.js and WebAssembly

Replicated Unicode text, registers, sets and maps for the [LUPUM](https://github.com/LupumLabs/lupum) ecosystem across Node.js, WebAssembly, Rust, Python, and Ruby. This package is the Rust crate [`rhapsode`](https://crates.io/crates/rhapsode) (built on `rhapsody` and `minerva`) with a TypeScript API.

Edit replicas independently, offline or across processes, and exchange `RHAP` byte frames in any order. Replicas that hold the same history hold the same state, and one round trip fetches whatever was lost, if the limits admit it. The Rust, [Python](https://pypi.org/project/rhapsode/), [Ruby](https://rubygems.org/gems/rhapsode), native Node.js (`rhapsode`), and freestanding WebAssembly (`rhapsode/wasm`) targets exchange the same frames. Transport, authentication, and storage stay with your application.

The package ships named ESM and CommonJS exports for Node.js (`rhapsode`), a freestanding WebAssembly ESM subpath export (`rhapsode/wasm` and `rhapsode/wasm/rhapsode_wasm.wasm`) for browsers, Workers, Deno, Bun, and Node.js, and TypeScript declarations for both. All operations are synchronous; run large histories, batches, or blocking disk I/O in worker threads when needed.

## Install

```sh
npm install rhapsode
```

To install a locally built release archive instead:

```sh
npm install ./rhapsode-0.3.0.tgz
```

Requires Node.js 20.5 or newer for the native addon (`rhapsode`). Prebuilt native addons are bundled for macOS (`arm64`, `x64`), Linux (`arm64`, `x64`, glibc 2.28+), and Windows (`x64`). The freestanding WebAssembly target is bundled under `rhapsode/wasm` (with its binary at `rhapsode/wasm/rhapsode_wasm.wasm`) for browsers, Web Workers, Cloudflare Workers, Deno, Bun, and Node.js. Installation needs no compiler, runtime npm dependencies, or install scripts. `DurableText` is available on Unix only (native Node.js).

## WebAssembly Subpath (`rhapsode/wasm`)

```js
// Browser, Web Worker, Deno, or Bun:
import { init, Text } from "rhapsode/wasm";

await init(); // loads the bundled rhapsode_wasm.wasm asset
const doc = new Text(42n, { exclusiveStation: 1 });
try {
  const change = doc.insert(0, "hello");
} finally {
  doc.close();
}
```

In Node.js or Cloudflare Workers, pass the bundled `rhapsode/wasm/rhapsode_wasm.wasm` bytes or module to `initSync(...)`. See `wasm/README.md` in the repository for Cloudflare Workers, IndexedDB, and OPFS usage.

## Quick Start

Every type that lives in memory works the same way. An edit returns a change to send. A `claim()` says what a replica holds, and `changesSince(claim)` answers with the rest. A `snapshot()` is the whole state. An edit of `DurableText` returns a receipt instead, and its peers get the change by their claims.

```js
import { Text } from "rhapsode";

const ada = new Text(42n, { exclusiveStation: 1 });
ada.insert(0, "café");
const bea = Text.restore(ada.snapshot(), { exclusiveStation: 2 });
const change = ada.insert(4, "!");
ada.receive(bea.insert(4, " ☕"));
bea.receive(change);
console.log(ada.text() === bea.text()); // true

ada.delete(0, 1); // never delivered
bea.receive(ada.changesSince(bea.claim()));
console.log(ada.text() === bea.text()); // true
```

## Text (`Text`)

- **Changes and anti-entropy:** Text edits return encoded change bytes for peers. `receive` accepts both changes and snapshots and returns whether anything was new. `Premature` means a change builds on history this replica has not seen yet; instead of buffering, send `claim()` to a peer and apply its `changesSince(claim)` reply. Send claims periodically to repair lost edits.
- **Unicode indexing:** Offsets and `length` count Unicode scalar values (for example, `"🐺"` occupies one position and two UTF-16 code units). `replace(start, end, text)` and `delete(start, end)` use half-open ranges. Input must contain no lone surrogates, and text is never normalized.

## Multi-Value Registers (`MultiValueRegister`)

```js
import { MultiValueRegister } from "rhapsode";

const alice = new MultiValueRegister(43n, { exclusiveStation: 1 });
const bob = new MultiValueRegister(43n, { exclusiveStation: 2 });
const a = alice.assign(Buffer.from("draft"));
const b = bob.assign(Buffer.from("review"));
alice.receive(b.change);
bob.receive(a.change);
console.log(alice.read()); // { kind: "concurrent", versions: 2 }
for (const { element, value } of alice.versions()) {
  console.log(element.station, Buffer.from(value).toString());
}
bob.receive(alice.assign(Buffer.from("ready")).change);
```

`read()` returns `{ kind: "empty", versions: 0 }`, `{ kind: "one", versions: 1, element, value }`, or `{ kind: "concurrent", versions }`, and TypeScript knows from `kind` whether there is a `value`. Equal concurrent assignments remain distinct. `assign` and `clear` supersede every locally observed version, and each edit's `change` carries the full register state left behind, so a writer's latest change makes up for any earlier lost ones. To clear an empty register is no edit, and its empty change makes up for nothing.

## Observed Sets (`ObservedSet`)

```js
import { ObservedSet } from "rhapsode";

const tags = new ObservedSet(44n, { exclusiveStation: 1 });
const peer = new ObservedSet(44n, { exclusiveStation: 2 });
const key = Buffer.from("reviewed");
tags.insert(key);
peer.receive(tags.snapshot());
tags.remove(key);
peer.insert(key); // unseen by the removal
tags.receive(peer.changesSince(tags.claim()));
console.log(tags.has(key)); // true
```

`insert` replaces the additions of the key that this replica has observed, and `remove` removes them; a concurrent addition survives both. `additions(key)` returns surviving addition IDs, `size` counts distinct keys, and iteration and `keys()` give them in lexicographic byte order.

## Observed Maps (`ObservedMap`)

```js
import { ObservedMap } from "rhapsode";

const ada = new ObservedMap(45n, { exclusiveStation: 1 });
const bea = new ObservedMap(45n, { exclusiveStation: 2 });
const title = Buffer.from("title");
const a = ada.put(title, Buffer.from("draft"));
const b = bea.put(title, Buffer.from("review"));
ada.receive(b.change);
bea.receive(a.change);
console.log(ada.get(title)); // { kind: "concurrent", versions: 2 }
bea.receive(ada.put(title, Buffer.from("ready")).change);
console.log(Buffer.from(bea.get(title).value).toString()); // ready
```

`get(key)` reads a key as `read()` does a register, and `versions(key)` lists its surviving versions. `put` replaces the versions that this replica has observed, and `remove` removes them; a concurrent `put` survives both, and brings a removed key back with its value alone. `size`, `has`, and `keys()` are those of a set, and iteration gives `[key, read]` pairs. There is no `map[key]`: a `put` returns the change that peers need, and a `get` can be concurrent.

## Records, Batches, and Synchronization

Pass plain objects with own data properties for options, identities, views, and batch edits; inherited properties and accessors are rejected.

- **Scopes and stations:** A register, set or map is a replica of one object, named by a `Scope`: `{ object, domain, generation }`, bigints of 128, 128 and 64 bits. A bare `bigint` is the object of that number in domain `0n` and generation `0n`. Station IDs are unsigned 32-bit numbers (`0` is valid).
- **Byte frames:** All in-memory types support `snapshot()`, `receive(bytes)`, and static `restore(bytes, options)`. Pass ordinary non-shared `Uint8Array` views or `Buffer`s; inputs are copied into Rust state and returned buffers are independent.
- **Mixed frames:** `peek(frame)` returns the `family` of a frame, `"register"`, `"set"`, `"map"`, `"text"` or `"records"`, its `kind` and its `scope`, so that one transport can serve many replicas. It verifies nothing. A text has no domain or generation, so its scope has `0n` for both. Route by `family` first.
- **Payloads and receipts:** Register values and set keys are opaque byte strings up to `4,096` bytes each, and a map key and its value have up to `4,092` together; agree on one encoding across replicas. Local collection edits return `{ change, events }` with committed event IDs in edit order. An edit makes none, one, or two: in a set or map, ending what others may have seen is an event of its own, just before that of what the edit adds, and an edit that finds nothing to remove and adds nothing makes none. `receive` returns whether the replica changed. Local receipts indicate in-memory publication only, not durability.
- **Batches:** `applyBatch(edits)` makes any number of edits on one owner (`{ kind: "assign", value }` / `{ kind: "clear" }` for registers; `{ kind: "insert", key }` / `{ kind: "remove", key }` for sets; `{ kind: "put", key, value }` / `{ kind: "remove", key }` for maps). Only the state that a batch leaves must satisfy limits; a refusal leaves state and ID allocation unchanged. A batch has no ceiling of its own, and its items are copied before it is judged, so cap what you take from others.
- **Collection sync:** `changesSince(claim)` returns what the claimant lacks, and an empty change if that is nothing. The answer suits its claimant alone; send anyone else a `snapshot()`. A change of a set or map tells what its own edit replaced or removed, not what earlier ones did, so a replica that lost one can show a replaced version or removed key until a claim is answered. Send claims regularly, not changes alone.

## Durable Text on Unix (`DurableText`)

```js
import { DurableText } from "rhapsode";

const manifest = {
  document: 42n, quotas: new Map([[1, 100], [2, 100]]), operationLimit: 1000, maxRetained: 200,
};
const directory = "/var/lib/editor/42/1";
const options = { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 };
const writer = DurableText.create(directory, manifest, options); // once, in a fresh slot
const view = writer.viewVersion();
try {
  writer.insert(1, view, 0, "café");
} finally {
  writer.close();
}
const resumed = DurableText.open(directory, manifest, options);
try {
  console.log(resumed.receipt(1, view, 0, 0, "café"));
} finally {
  resumed.close();
}
```

- **Storage provisioning:** Provision a stable private directory per station on storage supporting exclusive advisory locks, durable file and directory `fsync` (a synced append keeps its full length, and an interrupted one the bytes before it), and crash-atomic rename. Reserve `checkpoint`, `.checkpoint.tmp`, and `.lock`, and never roll the store back. A commit extends the checkpoint or replaces it whole, up to `maxCheckpointBytes` (positive, up to `256 MiB`). If `open` reports `ChecksumMismatch` after a power loss, restore the latest bytes or retire the station. Reopen with an equal `Manifest`, which all stations share. It names the document, the number of characters that each station may insert and an optional `base` snapshot that all start from. That history and all quotas must fit within `maxRetained`, deletion never refunds quota, and each station retains up to `1,000,000` decisions including exact replacement text.
- **Retries and recovery:** Number operations sequentially from `1` (`nextOperation()` tells which is next) and retain the original `view`, range, and replacement text until confirmed. On `Stale` or `OutcomeUnknown`, call `reload()` before querying `receipt`: an exact retry returns the same receipt, a conflict means the ID is already bound to a different edit, and if undecided after a view change, recompute offsets against the current view. After an uncertain `create`, call `DurableText.open` with an equal manifest and retry `create` only if a previously fresh slot reports `MissingCheckpoint` (a missing checkpoint in a previously initialized slot requires external recovery). Call `close()` to release the store (repeated calls are safe), or declare the writer with `using`, which closes it at the end of its block. Peers fetch committed edits with `claim` / `changesSince`, and `receive` durably commits a change or snapshot and returns whether it had anything new.

## Limits

What the package does not do, and what it needs from you:

- **One writer for each station:** Each active writer needs an exclusive station ID for its object across all processes. A snapshot carries no authority to write. Restore it only under a fresh station ID or from that station's latest durable state, and persist before publishing if a restart must resume the station.
- **Authenticated peers:** Checksums and routing IDs detect accidents only. Authenticate peers, and accept histories and claims only from those you trust to tell the truth.
- **The same minor version and limits everywhere:** Replicas that exchange frames, and a process that opens a checkpoint, must run the minor version that wrote them. Nothing checks this for you.
- **Removed text still counts:** `maxRetained` is `100,000` characters by default and at most `Text.MAX_RETAINED`, `1,000,000`, removed ones included. Deletion never refunds any, and histories that fit one by one can exceed the limit when merged, so agree on a budget or use fixed quotas (`DurableText`). All replicas of a document need the same limit. Cap transport reads at `42 * maxRetained + 35` bytes, `4,200,035` by default.
- **Ceilings of registers, sets and maps:** Set `limits` at construction or update individual ceilings with `setLimits`. Defaults are `16,384` `maxLive` (versions or additions, of all keys), `1,024` `maxStations`, `65,536` `maxRuns` (unbroken runs of known events; each gap costs one), `16,384` `maxKeys`, and `1,024` `maxVersions` (of a register or one key). Hard maxima match these defaults except for `maxStations`, which can reach `4,096`, and `maxVersions`, which can reach `16,384`. Cap transport reads at `70,336,571` bytes. These bounds constrain per-object structural entries rather than peak memory.
- **Durable text on Unix only:** `DurableText` is not available on Windows. It has been tested against failed and interrupted writes, not against a real power cut.

## Errors and Development

- Invalid argument types and numeric-conversion range mistakes throw `TypeError` or `RangeError`. Replication, storage, and document-range failures (such as reversed or out-of-bounds text ranges: `InvalidRange`) throw a `RhapsodeError` with a stable `code`, which is the same in every package. `ErrorCode` lists them all, and these have fields of their own:
  - `LimitExceeded`: `limit` and `bigint` `required`, which may be a lower bound, and but for a text `resource`: `"live"`, `"stations"`, `"runs"`, `"keys"` or `"versions"`.
  - `InvalidRange`: `start`, `end`, and `length`.
  - `HistoryGap`: `station`. `CounterExhausted`: `station`, which has no event ID left.
  - `ScopeMismatch`: `expected` and `received`. `Conflict` of a register, set or map: `element`.
  - `WriterBehind`: `station`, `held`, and `incoming` (local state is stale; halt writes and recover).
  - `Premature`: `station` and `bigint` `counter`.
  - `ChangeUnavailable`: the local edit stands; do not repeat it (peers can still fetch it via `claim` / `changesSince`).
- Handle malformed frames and identity/binding conflicts before retrying, and protect snapshots and checkpoints as application data.
- To build and test from source, run `npm ci` and `npm test` in `ts/` with Rust 1.98 or newer. See `RELEASE.md` in `rhapsode/ts` in the repository for packaging and the five-target release distribution.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
