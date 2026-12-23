import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { MultiValueRegister, ObservedSet, Text } from "rhapsode";

const identity = { object: (1n << 128n) - 1n, domain: 1n << 100n, generation: (1n << 64n) - 1n };
const bytes = (...values) => Uint8Array.of(...values);
const options = (exclusiveStation, limits) => ({ exclusiveStation, limits });
const code = name => ({ code: "ERR_RHAPSODE_" + name });

test("equal concurrent writes remain separate until observed resolution", () => {
  const a = new MultiValueRegister(identity, options(0));
  const b = new MultiValueRegister(identity, options(0xffff_ffff));
  assert.deepEqual(a.read(), { kind: "empty" });
  const x = a.assign(bytes(1));
  const y = b.assign(bytes(1));
  assert.deepEqual(x.events, [{ identity, station: 0, counter: 1n }]);
  assert.deepEqual(b.receive(x.change), { identity, changed: true });
  assert.equal(b.receive(x.change).changed, false);
  a.receive(y.change);
  assert.deepEqual(a.read(), { kind: "concurrent", versions: 2 });
  assert.deepEqual(a.versions(), b.versions());
  assert.deepEqual(a.versions().map(v => v.element.station), [0, 0xffff_ffff]);
  const resolved = a.assign(bytes(2));
  b.receive(resolved.change);
  assert.deepEqual(b.read(), { kind: "one", element: resolved.events[0], value: bytes(2) });
  b.receive(a.clear().change);
  b.receive(y.change);
  assert.deepEqual(b.read(), { kind: "empty" });
});

test("golden frames match every binding", () => {
  const path = new URL("../../tests/fixtures/collections-v1.txt", import.meta.url);
  const golden = Object.fromEntries(readFileSync(path, "utf8").trimEnd().split(/\r?\n/)
    .filter(line => !line.startsWith("#")).map(line => line.split(" ")));
  const scope = { object: 0x000102030405060708090a0b0c0d0e0fn, domain: 7n, generation: 3n };
  const pair = Family => [0x10111213, 7].map(station => new Family(scope, options(station)));
  const frames = {};

  let [ada, bea] = pair(MultiValueRegister);
  frames["register-assign"] = ada.assign(Buffer.from("draft")).change;
  frames["register-concurrent"] = bea.assign(bytes(0xff, 0)).change;
  ada.receive(frames["register-concurrent"]);
  bea.receive(frames["register-assign"]);
  frames["register-claim"] = bea.claim();
  frames["register-batch"] = ada.applyBatch([
    { kind: "clear" }, { kind: "assign", value: bytes() },
  ]).change;
  frames["register-delta"] = ada.changesSince(frames["register-claim"]).change;
  frames["register-snapshot"] = ada.snapshot();
  frames["register-latest"] = ada.assign(Buffer.from("final")).change;

  [ada, bea] = pair(ObservedSet);
  frames["set-insert"] = ada.insert(Buffer.from("k")).change;
  bea.receive(frames["set-insert"]);
  frames["set-concurrent"] = bea.insert(Buffer.from("k")).change;
  frames["set-batch"] = ada.applyBatch([
    { kind: "remove", key: Buffer.from("k") },
    { kind: "insert", key: Buffer.from("k\0") },
    { kind: "insert", key: bytes() },
  ]).change;
  frames["set-claim"] = bea.claim();
  frames["set-delta"] = ada.changesSince(frames["set-claim"]).change;
  ada.receive(frames["set-concurrent"]);
  frames["set-snapshot"] = ada.snapshot();
  const actual = Object.entries(frames).map(([name, frame]) => [name, Buffer.from(frame).toString("hex")]);
  assert.deepEqual(Object.fromEntries(actual), golden);
});

test("a lost middle assignment leaves no superseded version", () => {
  const a = new MultiValueRegister(1n, options(0));
  const b = new MultiValueRegister(1n, options(1, { contextExceptions: 0 }));
  b.receive(a.assign(bytes(1)).change);
  a.assign(bytes(2));
  b.receive(a.assign(bytes(3)).change);
  assert.deepEqual(b.read().value, bytes(3));
  assert.deepEqual(b.snapshot(), a.snapshot());
});

test("set observes additions per key and iteration is lexicographic by bytes", () => {
  const a = new ObservedSet(3n, options(1));
  const b = new ObservedSet(3n, options(2));
  const key = bytes(5);
  const insert = a.insert(key);
  b.receive(insert.change);
  const second = b.insert(key);
  assert.equal(b.size, 1);
  assert.equal(b.additions(key).length, 2);
  const remove = a.remove(key);
  a.receive(second.change);
  b.receive(remove.change);
  b.receive(insert.change);
  assert.deepEqual(a.additions(key), second.events);
  assert.deepEqual(b.snapshot(), a.snapshot());
  a.insert(bytes(5, 0));
  a.insert(bytes());
  assert.deepEqual(a.keys(), [bytes(), key, bytes(5, 0)]);
  assert.equal(a.has(key), true);
});

for (const Family of [MultiValueRegister, ObservedSet]) {
  test(Family.name + " snapshots, claims, bounded fallback and restoration", () => {
    const a = new Family(identity, options(1));
    const b = new Family(identity, options(2));
    const edit = doc => doc instanceof ObservedSet ? doc.insert(bytes(3)) : doc.assign(bytes(3));
    edit(a);
    const first = a.snapshot();
    const restored = Family.restore(first, options(1));
    assert.deepEqual(restored.identity, identity);
    assert.equal(edit(restored).events[0].counter, 2n);
    const delta = restored.changesSince(b.claim());
    const full = restored.changesSince(b.claim(), { deltaDotVisits: 0 });
    assert.equal(delta.mode, "delta");
    assert.equal(full.mode, "fullState");
    assert.throws(() => restored.changesSince(b.claim(), { deltaDotVisits: 0, output: { liveBindings: 0 } }),
      code("LIMIT_EXCEEDED"));
    b.receive(delta.change);
    assert.equal(b.receive(full.change).changed, false);
    assert.deepEqual(b.snapshot(), restored.snapshot());
    const c = new Family(identity, options(3));
    c.receive(restored.snapshot());
    assert.deepEqual(c.snapshot(), b.snapshot());
    assert.throws(() => a.receive(restored.snapshot()), code("WRITER_AHEAD"));
    assert.throws(() => a.receive(a.claim()), code("WIRE"));
    assert.throws(() => a.receive(new Text(1n, { exclusiveStation: 1 }).snapshot()), code("WIRE"));
    assert.throws(() => Family.restore(delta.change, options(7)), code("WIRE"));
    assert.throws(() => a.receive(new Family(0n, options(4)).snapshot()), code("IDENTITY_MISMATCH"));
    assert.deepEqual(a.snapshot(), first);
  });

  test(Family.name + " refuses an intermediate limit violation and preserves next ID", () => {
    const a = new Family(0n, options(0, { liveBindings: 0 }));
    const edits = a instanceof ObservedSet
      ? [{ kind: "insert", key: bytes(1) }, { kind: "remove", key: bytes(1) }]
      : [{ kind: "assign", value: bytes(1) }, { kind: "clear" }];
    const before = a.snapshot();
    assert.throws(() => a.applyBatch(edits), { ...code("LIMIT_EXCEEDED"), resource: "liveBindings", required: 1n });
    assert.throws(() => a.applyBatch([...edits, edits[1]], 1),
      { ...code("LIMIT_EXCEEDED"), name: "Error", resource: "batchOperations", limit: 1, required: 3n });
    const lying = new Proxy(edits, { get: (list, key) => key === "length" ? NaN : list[key] });
    assert.throws(() => a.applyBatch(lying), TypeError);
    assert.throws(() => a.applyBatch([...edits, { kind: "bad" }]), TypeError);
    assert.deepEqual(a.snapshot(), before);
    a.setLimits({ liveBindings: 1 });
    assert.deepEqual(a.applyBatch(edits).events.map(e => e.counter), [1n, 2n]);
    assert.deepEqual(a.applyBatch([]).events, []);
    assert.throws(() => a.setLimits({ contextStations: 0 }), code("LIMIT_EXCEEDED"));
    assert.equal(a.limits.contextStations, 1024);
  });
}

test("identity and writer arguments reject lossy conversions and misspelled options", () => {
  for (const id of [-1n, 1n << 128n]) assert.throws(() => new MultiValueRegister(id, options(0)), RangeError);
  assert.throws(() => new ObservedSet({ ...identity, generation: 1n << 64n }, options(0)), RangeError);
  assert.throws(() => new Text(1, { exclusiveStation: 0 }), TypeError);
  assert.throws(() => new ObservedSet(1n, { exclusiveStation: 0, limit: 3 }), TypeError);
  assert.throws(() => new ObservedSet(1n, Object.create(options(0))), TypeError);
  for (const station of [NaN, -1, 2 ** 32, 0.1]) {
    assert.throws(() => new ObservedSet(1n, options(station)), RangeError);
  }
});

test("payloads are copied, bounded, and never read through detached or shared views", () => {
  const a = new MultiValueRegister(1n, options(1));
  const data = Buffer.from([0, 1, 2]);
  a.assign(data.subarray(1)).change.fill(0);
  data.fill(3);
  a.read().value.fill(9);
  assert.deepEqual(a.read().value, bytes(1, 2));
  const detached = bytes(1);
  structuredClone(detached, { transfer: [detached.buffer] });
  for (const invalid of [undefined, null, ["a"], detached, new Uint8Array(new SharedArrayBuffer(4))]) {
    assert.throws(() => a.assign(invalid), TypeError);
    assert.throws(() => a.applyBatch([{ kind: "assign", value: invalid }]), TypeError);
  }
  assert.throws(() => a.assign(new Uint8Array(4097)), RangeError);
  assert.equal(a.assign(new Uint8Array(4096)).events[0].counter, 2n);
});

test("partial policies retain omitted and undefined ceilings", () => {
  const a = new ObservedSet(44n, options(0, { liveBindings: 2, contextStations: 1 }));
  a.setLimits({ liveBindings: undefined, contextExceptions: 3 });
  assert.deepEqual(a.limits, { liveBindings: 2, contextStations: 1, contextExceptions: 3 });
  a.insert(bytes(1));
  const peer = new ObservedSet(44n, options(1, { liveBindings: 0 }));
  const frame = a.snapshot();
  assert.throws(() => peer.receive(frame), code("LIMIT_EXCEEDED"));
  peer.setLimits({ liveBindings: 1 });
  assert.equal(peer.receive(frame).changed, true);
});

test("a retained dot cannot silently change its binding", () => {
  const a = new MultiValueRegister(1n, options(1));
  const b = new MultiValueRegister(1n, options(1));
  const held = a.assign(bytes(1));
  const conflict = b.assign(bytes(2));
  assert.throws(() => a.receive(conflict.change), {
    ...code("BINDING_CONFLICT"), element: held.events[0],
  });
  assert.deepEqual(a.read().value, bytes(1));
});

test("inherited configuration cannot silently select defaults", () => {
  const inherited = Object.assign(Object.create({ maxRetained: 0 }), { exclusiveStation: 1 });
  assert.throws(() => new Text(1n, inherited), TypeError);
  assert.throws(() => new MultiValueRegister(1n, options(0, Object.create({ liveBindings: 0 }))), TypeError);
  const set = new ObservedSet(1n, options(0));
  assert.throws(() => set.setLimits(Object.create({ contextStations: 0 })), TypeError);
  assert.equal(set.limits.contextStations, 1024);
});

test("receipt fields bypass inherited setters for single and batch edits", () => {
  const owner = new MultiValueRegister(42n, options(1));
  const setter = { configurable: true, set() { throw new Error("inherited setter"); } };
  let first, batch;
  try {
    for (const name of ["events", "change", "counter"]) Object.defineProperty(Object.prototype, name, setter);
    first = owner.assign(bytes(1));
    batch = owner.applyBatch([{ kind: "clear" }]);
  } finally {
    for (const name of ["events", "change", "counter"]) delete Object.prototype[name];
  }
  assert.equal(first.events[0].counter, 1n);
  assert.equal(batch.events[0].counter, 2n);
});

test("receipt allocation failure rolls back both the edit and its event allocation", () => {
  const reg = new MultiValueRegister(42n, options(1));
  const set = new ObservedSet(43n, options(1));
  reg.assign(bytes(1));
  set.insert(bytes(1));
  const snapshots = [reg.snapshot(), set.snapshot()];
  const Counters = BigUint64Array;
  try {
    // Simulate an undersized output buffer after native encoding succeeds.
    globalThis.BigUint64Array = class extends Counters { constructor() { super(0); } };
    assert.throws(() => reg.clear(), /invalid receipt buffer/);
    assert.throws(() => set.applyBatch([
      { kind: "remove", key: bytes(1) }, { kind: "insert", key: bytes(2) },
    ]), /invalid receipt buffer/);
  } finally {
    globalThis.BigUint64Array = Counters;
  }
  assert.deepEqual([reg.snapshot(), set.snapshot()], snapshots);
  assert.equal(reg.clear().events[0].counter, 2n);
  assert.equal(set.remove(bytes(1)).events[0].counter, 2n);
});
