# Rhapsode for Node.js

Replicated Unicode text, multi-value registers, and observed sets backed by Rust ([`rhapsode`](https://crates.io/crates/rhapsode) and [`rhapsody`](https://crates.io/crates/rhapsody) over `minerva`). Edit local replicas independently and exchange canonical byte frames with other Node.js, Python, or Rust replicas (using claims to repair any missed or out-of-order text dependencies). Transport, authentication, and conflict resolution stay with your application.

The package ships named ESM and CommonJS exports together with TypeScript declarations. All operations are synchronous; run large histories, batches, or blocking disk I/O in Node worker threads when needed.

## Install

```sh
npm install rhapsode
```

To install a locally built release archive instead:

```sh
npm install ./rhapsode-0.2.0.tgz
```

Requires Node.js 20.5 or newer. Prebuilt native addons are bundled for macOS (`arm64`, `x64`), Linux (`arm64`, `x64`, glibc 2.28+), and Windows (`x64`). Installation needs no compiler, runtime npm dependencies, or install scripts. `DurableText` is available on Unix only.

## Replicated Text (`Text`)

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

- **Changes and anti-entropy:** Text edits return encoded change bytes for peers. `receive` accepts both changes and snapshots and ignores duplicates. `ERR_RHAPSODE_PREMATURE` means a change builds on history this replica has not seen yet; instead of buffering, send `claim()` to a peer and apply its `changesSince(claim)` reply. Send claims periodically to repair lost edits.
- **Unicode indexing:** Offsets and `length` count Unicode scalar values (for example, `"🐺"` occupies one position and two UTF-16 code units). `replace(start, end, text)` and `delete(start, end)` use half-open ranges. Input must contain no lone surrogates, and text is never normalized.
- **Retained capacity and frame bounds:** Snapshots hold the full retained sequence (including tombstones so replay cannot resurrect deletions) and visible characters. The default and maximum `maxRetained` is `1,000,000` positions; partitioned replicas can outgrow that budget when merged, so coordinate the budget or use fixed quotas (`DurableText`). Cap transport reads at `90,000,050` bytes (`28,000,036` bytes for claims).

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

`read()` returns `{ kind: "empty" }`, `{ kind: "one", element, value }`, or `{ kind: "concurrent", versions }`. Equal concurrent assignments remain distinct. `assign` and `clear` supersede every locally observed version, and each edit's `change` carries the full register state left behind so a writer's latest change supersedes any earlier lost ones.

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
const reply = peer.changesSince(tags.claim());
tags.receive(reply.change);
console.log(tags.has(key)); // true
```

Every `insert` adds a new live binding even if the key is already present; to renew a key without binding growth, remove and re-insert it in one batch. `remove` removes only locally observed additions. `additions(key)` returns surviving addition IDs, `size` counts distinct keys, and `keys()` returns keys in lexicographic byte order.

## Ownership, Records, and Limits

Pass plain objects with own data properties for options, identities, views, and batch edits; inherited properties and accessors are rejected.

- **Identities and stations:** Use a distinct unsigned 128-bit `bigint` ID per object and generation. Registers and sets also accept `{ object, domain, generation }` (`u128`, `u128`, `u64` bigints); a bare `bigint` defaults `domain` and `generation` to `0n`. Station IDs are unsigned 32-bit numbers (`0` is valid).
- **Exclusive writers:** Each active writer needs an exclusive station ID for its object across all processes. Snapshots carry no authority: restore only under a fresh station ID or from that station's latest durable state, and persist before publishing if a restart must resume the station.
- **Byte frames and trust:** All three types support `snapshot()`, `receive(bytes)`, and static `restore(bytes, options)`. Pass ordinary non-shared `Uint8Array` views or `Buffer`s; inputs are copied into Rust state and returned buffers are independent. Authenticate peers and verify truthful histories and claims; routing IDs, checksums, and structural checks do not provide authentication.
- **Payloads and receipts:** Register values and set keys are opaque byte strings up to `4,096` bytes each; agree on one encoding across replicas. Local collection edits return `{ change, events }` with committed event IDs in edit order (including no-op removals and clears). `receive` returns `{ identity, changed }`. Local receipts indicate in-memory publication only, not durability.
- **Batches:** Use `applyBatch(edits, maxOperations)` for up to `1,024` operations on one owner (`{ kind: "assign", value }` / `{ kind: "clear" }` for registers; `{ kind: "insert", key }` / `{ kind: "remove", key }` for sets). Every intermediate state must satisfy limits; a refusal leaves state and ID allocation unchanged.
- **Collection limits:** Set `limits` at construction or update individual ceilings with `setLimits`. Defaults are `16,384` live bindings, `1,024` context stations, and `65,536` context exceptions. Hard maxima match these defaults except for stations, which can reach `4,096`. Frames are capped at `72 MiB`. These bounds constrain per-object structural entries rather than peak memory.
- **Collection sync:** `changesSince(claim, { deltaDotVisits, output })` reports `mode: "delta"` or `mode: "fullState"`. The default visit budget is `65,536` (capped at `1,048,576`; pass `0` to prefer compact full state). Without an explicit `output` policy, the owner's limits apply. When a sparse set delta exceeds the visit cap or output context ceilings, `changesSince` attempts a `"fullState"` fallback and still throws `ERR_RHAPSODE_LIMIT_EXCEEDED` if the full state does not fit `output`. A `"delta"` is complete only for the claimant, whereas `"fullState"` applies to any replica.

## Durable Text on Unix (`DurableText`)

```js
import { DurableText } from "rhapsode";

const options = {
  directory: "/var/lib/editor/42/1", maxCheckpointBytes: 1 << 20,
  document: 42n, exclusiveStation: 1, maxRetained: 200,
  quotas: [[1, 100], [2, 100]], operationLimit: 1000,
};
const writer = DurableText.create(options); // once, in a fresh slot
const view = writer.viewVersion();
try {
  writer.insert(1, view, 0, "café");
} finally {
  writer.close();
}
const resumed = DurableText.open(options);
try {
  console.log(resumed.receipt(1, view, 0, 0, "café"));
} finally {
  resumed.close();
}
```

- **Storage provisioning:** Provision a stable private directory per station on storage supporting exclusive advisory locks, durable file and directory `fsync`, and crash-atomic rename. Reserve `checkpoint`, `.checkpoint.tmp`, and `.lock`, and never roll the store back. Each commit replaces the complete checkpoint up to `maxCheckpointBytes` (positive, up to `256 MiB`). Reopen with the exact same `document`, limits, `quotas`, `operationLimit`, and optional `base` snapshot. Base history plus all quotas must fit within `maxRetained`, deletion never refunds quota, and each station retains up to `1,000,000` decisions including exact replacement text.
- **Retries and recovery:** Number operations sequentially from `1` and retain the original `view`, range, and replacement text until confirmed. On `ERR_RHAPSODE_STALE` or `ERR_RHAPSODE_OUTCOME_UNKNOWN`, call `reload()` before querying `receipt`: an exact retry returns the same receipt, a conflict means the ID is already bound to a different edit, and if undecided after a view change, recompute offsets against the current view. After an uncertain `create`, call `DurableText.open(options)` with the identical manifest and retry `create` only if a previously fresh slot reports `ERR_RHAPSODE_MISSING_CHECKPOINT` (a missing checkpoint in a previously initialized slot requires external recovery). Call `close()` to release the store (repeated calls are safe). Peers fetch committed edits with `claim` / `changesSince`, and `receive` durably commits a change or snapshot.

## Errors and Development

- Invalid argument types and numeric-conversion range mistakes throw `TypeError` or `RangeError`. Replication, storage, and document-range failures (such as reversed or out-of-bounds text ranges: `ERR_RHAPSODE_INVALID_RANGE`) throw errors with a stable `ERR_RHAPSODE_*` `.code`:
  - `ERR_RHAPSODE_LIMIT_EXCEEDED`: `resource`, `limit`, and `bigint` `required`.
  - `ERR_RHAPSODE_WRITER_AHEAD`: `station`, `held`, and `incoming` (local state is stale; halt writes and recover).
  - `ERR_RHAPSODE_PREMATURE`: `station` and `bigint` `counter`.
  - `ERR_RHAPSODE_CHANGE_UNAVAILABLE`: the local edit stands; do not repeat it (peers can still fetch it via `claim` / `changesSince`).
  - `ERR_RHAPSODE_CAPACITY`: insufficient retained history (for text, carries `limit` and `bigint` `required`, which may be a lower bound).
- Handle malformed frames and identity/binding conflicts before retrying, and protect snapshots and checkpoints as application data.
- To build and test from source, run `npm ci` and `npm test` in `ts/` with Rust 1.98 or newer. See `RELEASE.md` in `rhapsode/ts` in the repository for packaging and the five-target release distribution.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
