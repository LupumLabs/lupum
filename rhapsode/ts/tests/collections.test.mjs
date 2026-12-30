// Collections at the JavaScript boundary. conformance.test.mjs covers their behaviour.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import { test } from "node:test";
import { MultiValueRegister, ObservedMap, ObservedSet, RhapsodeError, Text, peek } from "rhapsode";

const scope = { object: (1n << 128n) - 1n, domain: 1n << 100n, generation: (1n << 64n) - 1n };
const bytes = (...values) => Uint8Array.of(...values);
const options = (exclusiveStation, limits) => ({ exclusiveStation, limits });
const counters = applied => applied.events.map(event => event.counter);
const held = owner => [owner.snapshot(), owner.claim(), owner.limits];

/** Makes an edit by its method. */
const edit = (owner, { kind, ...operands }) => owner[kind](...Object.values(operands));

// The most bytes that the last payload of the addition can have.
for (const [Family, max, add, remove] of [
  [MultiValueRegister, 4_096, { kind: "assign", value: bytes(1) }, { kind: "clear" }],
  [ObservedSet, 4_096, { kind: "insert", key: bytes(1) }, { kind: "remove", key: bytes(1) }],
  [ObservedMap, 4_091, { kind: "put", key: bytes(1), value: bytes(2) }, { kind: "remove", key: bytes(1) }],
]) {
  test(`${Family.name} checks numbers, never rounds or clamps them`, () => {
    for (const object of [-1n, 1n << 128n]) {
      assert.throws(() => new Family(object, options(0)), RangeError);
      assert.throws(() => new Family({ ...scope, object }, options(0)), RangeError);
      assert.throws(() => new Family({ ...scope, domain: object }, options(0)), RangeError);
    }
    for (const generation of [-1n, 1n << 64n]) {
      assert.throws(() => new Family({ ...scope, generation }, options(0)), RangeError);
    }
    assert.throws(() => new Family(1, options(0)), TypeError);
    for (const station of [NaN, -1, 2 ** 32, 0.1]) {
      assert.throws(() => new Family(1n, options(station)), RangeError);
    }
    const owner = new Family(1n, options(0));
    for (const [name, usual, cap] of [
      ["maxLive", 16_384, 16_384], ["maxStations", 1_024, 4_096], ["maxRuns", 65_536, 65_536],
      ["maxKeys", 16_384, 16_384], ["maxVersions", 1_024, 16_384],
    ]) {
      assert.equal(owner.limits[name], usual);
      owner.setLimits({ [name]: cap });
      for (const wrong of [cap + 1, 0.5, -1]) {
        assert.throws(() => owner.setLimits({ [name]: wrong }), RangeError);
        assert.throws(() => new Family(1n, options(0, { [name]: wrong })), RangeError);
      }
      assert.throws(() => owner.setLimits({ [name]: null }), TypeError);
      assert.equal(owner.limits[name], cap);
    }
  });

  test(`${Family.name} reads a batch once and only if every edit is well-formed`, () => {
    // No edit is tried before all are counted and read, so having no room for one never shows.
    const owner = new Family(1n, options(0, { maxLive: 0 }));
    const before = held(owner), edits = [remove, add];
    const lying = new Proxy(edits, { get: (list, key) => key === "length" ? NaN : list[key] });
    for (const wrong of [lying, new Set(edits), undefined, ...[
      { kind: "bad" }, { ...add, extra: 1 }, { ...remove, extra: 1 }, { ...remove, value: bytes(1) }, { kind: add.kind },
      { ...add, kind: [add.kind] }, null,
    ].map(edit => [...edits, edit])]) {
      assert.throws(() => owner.applyBatch(wrong), TypeError);
    }
    assert.throws(() => owner.applyBatch(edits), { resource: "live", limit: 0, required: 1n });
    assert.deepEqual(held(owner), before);
    owner.setLimits({ maxLive: 1 });
    assert.deepEqual(counters(owner.applyBatch(edits)), [1n]);
    assert.deepEqual(owner.applyBatch([]).events, []);
  });

  test(`${Family.name} never reads payloads through other views, shared memory or a detached buffer`, () => {
    const owner = new Family(1n, options(1));
    const before = held(owner);
    const detached = bytes(1);
    structuredClone(detached, { transfer: [detached.buffer] });
    for (const wrong of [undefined, null, ["a"], detached, new Uint8Array(new SharedArrayBuffer(4))]) {
      for (const field of Object.keys(add).slice(1)) {
        assert.throws(() => edit(owner, { ...add, [field]: wrong }), TypeError);
        assert.throws(() => owner.applyBatch([add, { ...add, [field]: wrong }]), TypeError);
      }
      for (const read of ["has", "get", "additions"]) {
        if (read in owner) assert.throws(() => owner[read](wrong), TypeError);
      }
      for (const call of [
        () => owner.receive(wrong), () => owner.changesSince(wrong), () => Family.restore(wrong, options(2)),
      ]) assert.throws(call, TypeError);
    }
    assert.deepEqual(held(owner), before);
  });

  test(`${Family.name} takes payloads and frames up to their bounds`, () => {
    const owner = new Family(1n, options(1)), before = held(owner);
    const field = Object.keys(add).at(-1);
    const long = { ...add, [field]: new Uint8Array(max + 1) };
    assert.throws(() => edit(owner, long), RangeError);
    assert.throws(() => owner.applyBatch([add, long]), RangeError);
    // The README tells hosts to cap what they read at this length.
    assert.throws(() => owner.receive(new Uint8Array(70_336_572)), RangeError);
    assert.throws(() => owner.receive(new Uint8Array(70_336_571)), { code: "InvalidFormat" });
    assert.deepEqual(held(owner), before);
    long[field] = new Uint8Array(max);
    assert.deepEqual(counters(edit(owner, long)), [1n]);
    assert.deepEqual(held(Family.restore(owner.snapshot(), options(2))), held(owner));
  });

  test(`${Family.name} makes a failed edit or batch in no part`, () => {
    const owner = new Family(1n, options(1));
    edit(owner, add);
    edit(owner, remove);
    owner.setLimits({ maxLive: 0 });
    const before = held(owner);
    const refused = { code: "LimitExceeded", resource: "live", limit: 0, required: 1n };
    assert.throws(() => edit(owner, add), refused);
    assert.throws(() => owner.applyBatch([add, remove, add]), refused);
    assert.deepEqual(held(owner), before);
    owner.setLimits({ maxLive: 1 });
    assert.deepEqual(counters(edit(owner, add)), [3n]);
    const after = held(owner);
    assert.throws(() => owner.setLimits({ maxKeys: 5, maxVersions: 0 }), { resource: "versions", limit: 0, required: 1n });
    assert.deepEqual(held(owner), after);
  });

  test(`${Family.name} refuses an argument that it would ignore`, () => {
    const [owner, untried] = [1, 1].map(station => new Family(1n, options(station)));
    edit(owner, add);
    edit(untried, add);
    const before = held(owner);
    for (const limit of [0, 1, undefined]) {
      assert.throws(() => owner.applyBatch([add], limit), TypeError);
      assert.throws(() => owner.changesSince(owner.claim(), limit), TypeError);
    }
    assert.deepEqual(held(owner), before);
    assert.deepEqual(owner.applyBatch([add]), untried.applyBatch([add]));
  });

  test(`${Family.name} takes a batch of any length`, () => {
    const owner = new Family(scope, options(3));
    edit(owner, add);
    // The first edit ends what is there and adds, and no later one meets anything but its own.
    const { change, events } = owner.applyBatch(Array(5_000).fill([add, remove]).flat());
    const removal = Family === MultiValueRegister ? 0 : 1;
    assert.equal(events.length, 5_000 + removal);
    events.forEach((event, i) => assert.deepEqual(event, { scope, station: 3, counter: BigInt(i + 2) }));
    const peer = new Family(scope, options(4));
    assert.equal(peer.receive(owner.snapshot()), true);
    assert.equal(peer.receive(change), false);
    assert.deepEqual(held(peer), held(owner));
  });
}

test("iteration shows what was there at its start", () => {
  const set = new ObservedSet(1n, options(1)), map = new ObservedMap(1n, options(1));
  for (const key of [bytes(2), bytes(1)]) {
    set.insert(key);
    map.put(key, key);
  }
  const [keys, entries] = [set[Symbol.iterator](), map[Symbol.iterator]()];
  for (const owner of [set, map]) owner.remove(bytes(1));
  assert.deepEqual([...keys], [bytes(1), bytes(2)]);
  assert.deepEqual(Array.from(entries, ([key, read]) => [key, read.value]), [[bytes(1), bytes(1)], [bytes(2), bytes(2)]]);
  assert.deepEqual([[...set], [...map]], [[bytes(2)], [[bytes(2), map.get(bytes(2))]]]);
});

test("a refusal is an error of its own, with fields that describe it alone", () => {
  assert.throws(() => new Text(1n, { exclusiveStation: 1 }).insert(1, "x"), error => {
    assert.ok(error instanceof RhapsodeError && error instanceof Error);
    assert.deepEqual({ ...error }, { code: "InvalidRange", start: 1, end: 1, length: 0 });
    assert.match(error.stack, /^RhapsodeError: .+\n.+ at /);
    return error.name === "RhapsodeError" && !("station" in error) && !Object.hasOwn(error, "name");
  });
});

test("peek reads the start of any frame", () => {
  // Records have no type here, but a frame of a Rust peer can hold them. Nothing is verified.
  const header = Buffer.concat([Buffer.from("RHAP\x01\x05\x04", "latin1"), Buffer.alloc(39), Buffer.of(3)]);
  const told = { family: "records", kind: "abridged_claim", scope: { object: 0n, domain: 0n, generation: 3n } };
  for (const frame of [header, Buffer.concat([header, bytes(1)])]) assert.deepEqual(peek(frame), told);
  for (const wrong of [bytes(), header.subarray(0, 46), header.subarray(1)]) {
    assert.throws(() => peek(wrong), { code: "InvalidFormat" });
  }
  for (const wrong of [undefined, "RHAP", [...header]]) assert.throws(() => peek(wrong), TypeError);
});

// As a test runner does, while the addon stays loaded.
test("an error is a RhapsodeError to every load of the package", () => {
  const require = createRequire(import.meta.url), path = require.resolve("rhapsode"), first = require(path);
  delete require.cache[path];
  const again = require(path);
  require.cache[path].exports = first;
  assert.equal(first.RhapsodeError, RhapsodeError);
  assert.notEqual(again.RhapsodeError, RhapsodeError);
  const known = error => error instanceof RhapsodeError && error instanceof again.RhapsodeError;
  for (const load of [first, again]) {
    assert.throws(() => new load.Text(1n, { exclusiveStation: 1 }).delete(0, 1), known);
    assert.throws(() => load.peek(bytes()), known);
  }
  // Only a refusal has a code, so nothing else may pass for one.
  const { prototype } = RhapsodeError;
  for (const other of [undefined, null, "RhapsodeError", new Error(), new RhapsodeError("made"), prototype, Object.create(prototype)]) {
    assert.ok(!(other instanceof RhapsodeError) && !(other instanceof again.RhapsodeError));
  }
});

// In a fresh process, because the first load of the package settles where its errors are known.
test("no prototype can take the errors of the package", () => {
  execFileSync(process.execPath, ["-e", `
    const assert = require("node:assert"), path = process.argv[1];
    Object.defineProperty(Object.prototype, "refusals", { __proto__: null, get: () => [], set() {} });
    const loads = [0, 1].map(() => (delete require.cache[path], require(path)));
    for (const { Text } of loads) {
      assert.throws(() => new Text(1n, { exclusiveStation: 1 }).delete(0, 1),
        error => loads.every(({ RhapsodeError }) => error instanceof RhapsodeError));
    }
  `, createRequire(import.meta.url).resolve("rhapsode")]);
});

test("payloads are copied on the way in and out", () => {
  const register = new MultiValueRegister(1n, options(1));
  const data = Buffer.from([0, 1, 2]);
  register.assign(data.subarray(1)).change.fill(0);
  data.fill(3);
  register.read().value.fill(9);
  register.versions()[0].value.fill(9);
  assert.deepEqual(register.read().value, bytes(1, 2));
  const set = new ObservedSet(1n, options(1));
  set.insert(bytes(1));
  set.keys()[0].fill(9);
  assert.deepEqual(set.keys(), [bytes(1)]);
  const map = new ObservedMap(1n, options(1)), key = bytes(1);
  map.put(key, data);
  key.fill(9);
  data.fill(9);
  map.get(bytes(1)).value.fill(9);
  assert.deepEqual(map.get(bytes(1)).value, bytes(3, 3, 3));
});

test("a map keeps each key apart, and says who gave its value", () => {
  const map = new ObservedMap(scope, options(1)), peer = new ObservedMap(scope, options(2));
  const [key, value] = [bytes(1, 2), bytes(3)];
  // The spelling of an entry tells these from the next.
  assert.deepEqual(counters(map.put(key, value)), [1n]);
  peer.put(bytes(1), bytes(2, 3));
  assert.equal(map.receive(peer.snapshot()), true);
  assert.deepEqual(map.keys(), [bytes(1), key]);
  assert.equal(map.size, 2);
  assert.deepEqual(map.get(key), { kind: "one", versions: 1, element: { scope, station: 1, counter: 1n }, value });
  assert.deepEqual(map.versions(bytes(1)), [{ element: { scope, station: 2, counter: 1n }, value: bytes(2, 3) }]);
  assert.deepEqual(counters(map.remove(key)), [2n]);
  assert.deepEqual([map.has(key), map.has(bytes(1)), map.get(key)], [false, true, { kind: "empty", versions: 0 }]);
  assert.deepEqual(map.remove(key).events, []);
});

test("a key and its value share one bound", () => {
  const map = new ObservedMap(1n, options(1));
  for (const length of [0, 1, 4_092]) {
    const key = new Uint8Array(length), before = held(map);
    const put = extra => ({ kind: "put", key, value: new Uint8Array(4_092 - length + extra) });
    assert.throws(() => edit(map, put(1)), RangeError);
    assert.throws(() => map.applyBatch([put(0), put(1)]), RangeError);
    assert.deepEqual(held(map), before);
    edit(map, put(0));
  }
  assert.deepEqual(held(ObservedMap.restore(map.snapshot(), options(2))), held(map));
});

test("owners, their scope and their limits are frozen", () => {
  const owner = new ObservedSet(scope, options(1));
  for (const record of [owner, owner.scope, owner.limits]) assert.ok(Object.isFrozen(record));
});

test("options are plain records, so nothing misspelled or inherited selects a default", () => {
  assert.throws(() => new ObservedSet(1n, { exclusiveStation: 0, limit: 3 }), TypeError);
  assert.throws(() => new ObservedSet(1n, Object.create(options(0))), TypeError);
  assert.throws(() => new ObservedSet(1n, new Proxy(options(0), {})), TypeError);
  assert.throws(() => new ObservedSet(1n, { get exclusiveStation() { return 0; } }), TypeError);
  assert.throws(() => new MultiValueRegister(1n, options(0, Object.create({ maxLive: 0 }))), TypeError);
  // None of these is an `Object.prototype`, though each has no prototype or says that it is one.
  const hiding = { has: () => false, getPrototypeOf: () => null };
  const posing = { __proto__: null, limits: { maxLive: 0 }, constructor: Object };
  function Forged() {}
  Forged.prototype = posing;
  for (const prototype of [
    { __proto__: null }, new Proxy({ __proto__: null, limits: { maxLive: 0 } }, hiding), new Proxy(Object.prototype, hiding),
    posing, { ...posing, __proto__: null, constructor: Forged },
  ]) {
    assert.throws(() => new ObservedSet(1n, { __proto__: prototype, exclusiveStation: 0 }), /expected a plain record/);
  }
  assert.equal(new ObservedSet(1n, { __proto__: null, exclusiveStation: 0 }).limits.maxLive, 16_384);
  const set = new ObservedSet(1n, options(0));
  assert.throws(() => set.setLimits(Object.create({ maxStations: 0 })), TypeError);
  assert.equal(set.limits.maxStations, 1024);
  Object.prototype.limits = { maxLive: 0 };
  try {
    assert.throws(() => new ObservedSet(1n, { exclusiveStation: 0 }), TypeError);
  } finally {
    delete Object.prototype.limits;
  }
});

test("an undefined ceiling is an omitted one", () => {
  const owner = new ObservedSet(44n, options(0, { maxLive: 2, maxStations: undefined }));
  owner.setLimits({ maxLive: undefined, maxRuns: 3 });
  assert.deepEqual(owner.limits,
    { maxLive: 2, maxStations: 1_024, maxRuns: 3, maxKeys: 16_384, maxVersions: 1_024 });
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

test("no inherited setter takes a field of what the package returns or throws", () => {
  const limits = { maxLive: 2, maxStations: 3, maxRuns: 4, maxKeys: 5, maxVersions: 6 };
  const [map, peer, set, full, other] = [
    new ObservedMap(1n, { exclusiveStation: 1, limits }), new ObservedMap(1n, options(2)),
    new ObservedSet(1n, options(1)), new ObservedSet(1n, options(3, { maxLive: 0 })), new ObservedSet(2n, options(4)),
  ];
  const key = bytes(1), damaged = set.snapshot().fill(9, 40);
  map.put(key, bytes(2));
  set.insert(key);
  const thrown = act => {
    try { act(); } catch (error) { return { ...error }; }
    return assert.fail("nothing was thrown");
  };
  const show = () => [
    map.limits, new ObservedMap({ object: 1n, domain: 2n, generation: 3n }, options(9, limits)).scope,
    map.get(key), map.get(bytes(9)), map.versions(key), map.keys(), set.additions(key), peer.get(key), peer.versions(key),
    thrown(() => full.insert(key)), thrown(() => other.receive(set.snapshot())), thrown(() => set.receive(damaged)),
    thrown(() => new Text(1n, { exclusiveStation: 1 }).delete(0, 1)),
  ];
  peer.receive(map.snapshot());
  peer.receive(new ObservedMap(1n, options(5)).put(key, bytes(3)).change);
  const plain = show();
  const names = [
    ...Object.keys(limits), "kind", "versions", "element", "value", "scope", "object", "domain", "generation", "station", "counter",
    "code", "resource", "limit", "required", "expected", "received", "start", "end", "length", "0", "1",
  ];
  let kept;
  try {
    for (const name of names) Object.defineProperty(Object.prototype, name, { __proto__: null, configurable: true, set() {} });
    kept = show();
  } finally {
    for (const name of names) delete Object.prototype[name];
  }
  assert.deepEqual(kept, plain);
  assert.deepEqual(plain[0], limits);
  assert.equal(plain[7].versions, 2);
  assert.deepEqual(plain.slice(9).map(({ code }) => code), [
    "LimitExceeded", "ScopeMismatch", "ChecksumMismatch", "InvalidRange",
  ]);
});

test("without a receipt no edit is made", () => {
  const reg = new MultiValueRegister(42n, options(1));
  const set = new ObservedSet(43n, options(1));
  reg.assign(bytes(1));
  set.insert(bytes(1));
  const snapshots = [reg.snapshot(), set.snapshot()];
  const Counters = BigUint64Array;
  try {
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
