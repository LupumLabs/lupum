// Text at the JavaScript boundary. conformance.test.mjs covers its behaviour.
import assert from "node:assert/strict";
import { once } from "node:events";
import { createRequire } from "node:module";
import { test } from "node:test";
import { Worker } from "node:worker_threads";
import { MultiValueRegister, ObservedMap, ObservedSet, Text, peek } from "rhapsode";

const id = (1n << 128n) - 1n;
const options = exclusiveStation => ({ exclusiveStation });

const CRC32_TABLE = Uint32Array.from({ length: 256 }, (_, n) => {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  return c >>> 0;
});

function crc32(bytes) {
  let c = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) c = CRC32_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function envelope(version, family, kind, body = new Uint8Array()) {
  const out = new Uint8Array(7 + body.length + 4);
  out.set([0x52, 0x48, 0x41, 0x50, version, family, kind], 0);
  out.set(body, 7);
  new DataView(out.buffer).setUint32(7 + body.length, crc32(out.subarray(0, 7 + body.length)), false);
  return out;
}

test("numbers are checked, never rounded or clamped", () => {
  for (const document of [-1n, 1n << 128n]) assert.throws(() => new Text(document, options(0)), RangeError);
  assert.throws(() => new Text(1, options(0)), TypeError);
  assert.throws(() => new Text(id, options(1n)), TypeError);
  for (const maxRetained of [Text.MAX_RETAINED + 1, 0.5]) {
    assert.throws(() => new Text(id, { ...options(0), maxRetained }), RangeError);
  }
  const inherited = Object.assign(Object.create({ maxRetained: 0 }), options(0));
  assert.throws(() => new Text(id, inherited), TypeError);
  const doc = new Text(id, options(0));
  doc.insert(0, "abc");
  const before = doc.snapshot();
  for (const wrong of [0.5, -1, NaN, Infinity, 2 ** 32]) {
    assert.throws(() => new Text(id, options(wrong)), RangeError);
    assert.throws(() => doc.replace(wrong, 0, "x"), RangeError);
    assert.throws(() => doc.replace(0, wrong, "x"), RangeError);
  }
  assert.deepEqual(doc.snapshot(), before);
});

test("a string is well-formed UTF-16, measured in scalars", () => {
  const doc = new Text(id, options(0));
  doc.insert(0, "a🌗e\u0301\0");
  assert.equal(doc.length, 5);
  doc.replace(1, 2, "🐺");
  assert.equal(doc.text(), "a🐺e\u0301\0");
  const before = doc.snapshot();
  for (const value of ["\ud800", "\udc00", "a\ud800b", 3, null]) {
    assert.throws(() => doc.insert(0, value), TypeError);
  }
  assert.throws(() => doc.insert(0, "a".repeat(1_000_001)), RangeError);
  assert.deepEqual(doc.snapshot(), before);
  // Over a million UTF-16 units, but not over a million scalars.
  assert.throws(() => new Text(id, { ...options(1), maxRetained: 1 }).insert(0, "🦉".repeat(500_001)),
    { code: "LimitExceeded" });
});

test("frames are never read through other views, shared memory or a detached buffer", () => {
  const doc = new Text(id, options(1));
  const frame = doc.snapshot();
  const detached = frame.slice();
  structuredClone(detached, { transfer: [detached.buffer] });
  const shared = new Uint8Array(new SharedArrayBuffer(frame.length));
  shared.set(frame);
  for (const wrong of [undefined, null, [...frame], new DataView(frame.buffer), detached, shared]) {
    assert.throws(() => doc.receive(wrong), TypeError);
    assert.throws(() => doc.changesSince(wrong), TypeError);
    assert.throws(() => Text.restore(wrong, options(2)), TypeError);
  }
  assert.throws(() => doc.changesSince(new Uint8Array(28_000_035)), error => typeof error.code === "string");
  assert.throws(() => doc.changesSince(new Uint8Array(28_000_036)), RangeError);
  // A view is read from where it starts, not from the start of its buffer.
  assert.throws(() => doc.receive(frame.subarray(1)), { code: "InvalidFormat" });
  const damaged = frame.slice();
  damaged[8] ^= 1; // In the document, which no frame has until its checksum holds.
  assert.throws(() => doc.receive(damaged), { code: "ChecksumMismatch" });
  assert.deepEqual(doc.snapshot(), frame);
  const sent = new Text(id, options(2)).insert(0, "a"), padded = new Uint8Array(sent.length + 2);
  padded.set(sent, 1);
  doc.receive(padded.subarray(1, -1));
  assert.equal(Text.restore(Buffer.from(doc.snapshot()), options(3)).text(), "a");
});

test("a worker can restore and edit a transferred snapshot", async t => {
  const doc = new Text(1n, options(1));
  doc.insert(0, "one");
  const frame = doc.snapshot();
  const worker = new Worker(`
    const { parentPort, workerData } = require("node:worker_threads");
    const { Text } = require(workerData.module);
    const peer = Text.restore(workerData.frame, { exclusiveStation: 2 });
    peer.insert(peer.length, " two");
    parentPort.postMessage(peer.snapshot());
  `, {
    eval: true, workerData: { module: createRequire(import.meta.url).resolve("rhapsode"), frame },
    transferList: [frame.buffer],
  });
  t.after(() => worker.terminate());
  const [reply] = await once(worker, "message");
  assert.equal(doc.text(), "one");
  doc.receive(reply);
  assert.equal(doc.text(), "one two");
});

test("error codes, limit fields, and 28 MB claim ceiling match across Text and collections", () => {
  const CLAIM_MAX_BYTES = 28_000_035;
  const COLLECTION_FRAME_MAX_BYTES = 70_336_571;
  const doc = new Text(1n, { exclusiveStation: 1, maxRetained: 4 });
  const other = new Text(2n, { exclusiveStation: 2 });
  other.insert(0, "x");
  const set = new ObservedSet(1n, { exclusiveStation: 1 });

  // Frame errors across receive and peek.
  assert.throws(() => doc.receive(new Uint8Array()), { code: "InvalidFormat" });
  assert.throws(() => peek(new Uint8Array([0x52, 0x48])), { code: "InvalidFormat" });
  const damaged = doc.snapshot().slice();
  damaged[damaged.length - 1] ^= 1;
  assert.throws(() => doc.receive(damaged), { code: "ChecksumMismatch" });
  assert.throws(() => doc.receive(envelope(2, 4, 1)), { code: "UnknownVersion" });
  assert.throws(() => peek(envelope(2, 4, 1)), { code: "UnknownVersion" });
  assert.throws(() => doc.receive(envelope(1, 0x7f, 1)), { code: "UnknownFamily" });
  assert.throws(() => peek(envelope(1, 0x7f, 1)), { code: "UnknownFamily" });
  assert.throws(() => doc.receive(envelope(1, 4, 0x7f)), { code: "UnknownKind" });
  assert.throws(() => peek(envelope(1, 4, 0x7f)), { code: "UnknownKind" });
  assert.throws(() => doc.receive(doc.claim()), { code: "Unexpected" });
  assert.throws(() => doc.receive(set.snapshot()), { code: "Unexpected" });

  // Exact 28 MB claim ceiling on Text and frame ceiling on ObservedSet.
  assert.throws(() => doc.changesSince(new Uint8Array(CLAIM_MAX_BYTES)), { code: "InvalidFormat" });
  assert.throws(() => doc.changesSince(new Uint8Array(CLAIM_MAX_BYTES + 1)), RangeError);
  assert.throws(() => set.receive(new Uint8Array(COLLECTION_FRAME_MAX_BYTES)), { code: "InvalidFormat" });
  assert.throws(() => set.receive(new Uint8Array(COLLECTION_FRAME_MAX_BYTES + 1)), RangeError);

  // Text errors and structured fields.
  assert.throws(() => doc.delete(0, 2), { code: "InvalidRange", start: 0, end: 2, length: 0 });
  assert.throws(() => doc.insert(0, "12345"), { code: "LimitExceeded", limit: 4, required: 5n });
  assert.throws(() => doc.receive(other.snapshot()), { code: "DocumentMismatch" });

  const p1 = new Text(1n, { exclusiveStation: 10 });
  const p2 = new Text(1n, { exclusiveStation: 20 });
  const c1 = p1.insert(0, "a");
  const gap = p1.snapshot().slice();
  gap[38] = 2;
  new DataView(gap.buffer).setUint32(gap.length - 4, crc32(gap.subarray(0, gap.length - 4)), false);
  assert.throws(() => Text.restore(gap, { exclusiveStation: 2 }), { code: "HistoryGap", station: 10 });
  p2.receive(c1);
  const anchored = p2.insert(1, "c");
  assert.throws(() => doc.receive(anchored), { code: "Premature", station: 20, counter: 1n });

  const dupA = new Text(1n, { exclusiveStation: 30 }).insert(0, "a");
  const dupB = new Text(1n, { exclusiveStation: 30 }).insert(0, "b");
  doc.receive(dupA);
  assert.throws(() => doc.receive(dupB), { code: "Conflict" });

  const ahead = new Text(1n, { exclusiveStation: 1 }).insert(0, "z");
  assert.throws(() => doc.receive(ahead), { code: "WriterBehind", station: 1, held: 0n, incoming: 1n });

  // Collection errors across all 5 LimitExceeded resources plus scope/conflict/behind.
  const s1 = new ObservedSet({ object: 1n, domain: 0n, generation: 0n }, { exclusiveStation: 1 });
  const s2 = new ObservedSet({ object: 2n, domain: 0n, generation: 0n }, { exclusiveStation: 2 });
  assert.throws(() => s1.receive(s2.snapshot()), { code: "ScopeMismatch", expected: s1.scope, received: s2.scope });

  const aheadSet = new ObservedSet(s1.scope, { exclusiveStation: 1 }).insert(Uint8Array.of(1)).change;
  assert.throws(() => s1.receive(aheadSet), { code: "WriterBehind", station: 1, held: 0n, incoming: 1n });

  const k = Uint8Array.of(107);
  const ca = new ObservedMap(1n, { exclusiveStation: 5 }).put(k, Uint8Array.of(97)).change;
  const cb = new ObservedMap(1n, { exclusiveStation: 5 }).put(k, Uint8Array.of(98)).change;
  const m = new ObservedMap(1n, { exclusiveStation: 6 });
  m.receive(ca);
  assert.throws(() => m.receive(cb), { code: "Conflict", element: { scope: m.scope, station: 5, counter: 1n } });

  for (const [resource, limits] of [
    ["stations", { maxStations: 0 }],
    ["runs", { maxStations: 1, maxRuns: 0 }],
    ["live", { maxStations: 1, maxRuns: 1, maxLive: 0 }],
    ["keys", { maxStations: 1, maxRuns: 1, maxLive: 1, maxKeys: 0 }],
    ["versions", { maxStations: 1, maxRuns: 1, maxLive: 1, maxKeys: 1, maxVersions: 0 }],
  ]) {
    const bounded = new ObservedMap(1n, { exclusiveStation: 1, limits });
    assert.throws(() => bounded.put(k, Uint8Array.of(1)), { code: "LimitExceeded", resource, limit: 0, required: 1n });
  }

  // Register parity smoke check.
  const reg = new MultiValueRegister(1n, { exclusiveStation: 1, limits: { maxLive: 0 } });
  assert.throws(() => reg.assign(Uint8Array.of(1)), { code: "LimitExceeded", resource: "live", limit: 0, required: 1n });
});

test("non-zero byteOffset Uint8Array and Buffer.subarray views decode cleanly across all frames and items", () => {
  function paddedViews(bytes) {
    // Prefix and suffix with non-zero garbage so any raw .buffer read fails immediately.
    const prefix = 7;
    const suffix = 5;
    const raw = new Uint8Array(prefix + bytes.length + suffix);
    raw.fill(0xaa, 0, prefix);
    raw.set(bytes, prefix);
    raw.fill(0xbb, prefix + bytes.length);
    const u8 = raw.subarray(prefix, prefix + bytes.length);
    const buf = Buffer.from(raw).subarray(prefix, prefix + bytes.length);
    assert.equal(u8.byteOffset, prefix);
    assert.ok(buf.byteOffset >= prefix);
    return [u8, buf];
  }

  // 1. Text: peek, restore, receive, changesSince.
  const t1 = new Text(50n, options(1));
  const tChange = t1.insert(0, "a🦀b");
  const tSnap = t1.snapshot();
  const tClaim = t1.claim();
  for (const view of paddedViews(tSnap)) {
    const hdr = peek(view);
    assert.equal(hdr.family, "text");
    assert.equal(hdr.kind, "snapshot");
    assert.equal(Text.restore(view, options(2)).text(), "a🦀b");
  }
  for (const view of paddedViews(tChange)) {
    const dst = new Text(50n, options(3));
    assert.equal(dst.receive(view), true);
    assert.equal(dst.text(), "a🦀b");
  }
  for (const view of paddedViews(tClaim)) {
    const empty = new Text(50n, options(4));
    assert.deepEqual(t1.changesSince(view), t1.changesSince(tClaim));
    assert.deepEqual(empty.changesSince(view), empty.changesSince(tClaim));
  }

  // 2. MultiValueRegister: item input + peek + restore + receive + changesSince.
  const [regValU8, regValBuf] = paddedViews(Uint8Array.from([1, 2, 3, 4]));
  const r1 = new MultiValueRegister(51n, options(1));
  const rChg = r1.assign(regValU8).change;
  assert.deepEqual(r1.read().value, Uint8Array.from([1, 2, 3, 4]));
  r1.assign(regValBuf);
  assert.deepEqual(r1.read().value, Uint8Array.from([1, 2, 3, 4]));
  const rSnap = r1.snapshot();
  const rClaim = r1.claim();
  for (const view of paddedViews(rSnap)) {
    assert.equal(peek(view).family, "register");
    assert.deepEqual(MultiValueRegister.restore(view, options(2)).read().value, Uint8Array.from([1, 2, 3, 4]));
  }
  for (const view of paddedViews(rChg)) {
    const r2 = new MultiValueRegister(51n, options(3));
    assert.equal(r2.receive(view), true);
    assert.deepEqual(r2.read().value, Uint8Array.from([1, 2, 3, 4]));
  }
  for (const view of paddedViews(rClaim)) {
    assert.deepEqual(r1.changesSince(view), r1.changesSince(rClaim));
  }

  // 3. ObservedSet: item input + peek + restore + receive + changesSince.
  const [setKeyU8, setKeyBuf] = paddedViews(Uint8Array.from([9, 8, 7]));
  const s1 = new ObservedSet(52n, options(1));
  const sChg = s1.insert(setKeyU8).change;
  assert.equal(s1.has(setKeyBuf), true);
  const sSnap = s1.snapshot();
  const sClaim = s1.claim();
  for (const view of paddedViews(sSnap)) {
    assert.equal(peek(view).family, "set");
    assert.equal(ObservedSet.restore(view, options(2)).has(setKeyU8), true);
  }
  for (const view of paddedViews(sChg)) {
    const s2 = new ObservedSet(52n, options(3));
    assert.equal(s2.receive(view), true);
    assert.equal(s2.has(setKeyBuf), true);
  }
  for (const view of paddedViews(sClaim)) {
    assert.deepEqual(s1.changesSince(view), s1.changesSince(sClaim));
  }

  // 4. ObservedMap: key/value inputs + peek + restore + receive + changesSince.
  const [mkU8, mkBuf] = paddedViews(Uint8Array.from([0x11, 0x22]));
  const [mvU8, mvBuf] = paddedViews(Uint8Array.from([0x33, 0x44, 0x55]));
  const m1 = new ObservedMap(53n, options(1));
  const mChg = m1.put(mkU8, mvU8).change;
  assert.deepEqual(m1.get(mkBuf).value, Uint8Array.from([0x33, 0x44, 0x55]));
  m1.put(mkBuf, mvBuf);
  const mSnap = m1.snapshot();
  const mClaim = m1.claim();
  for (const view of paddedViews(mSnap)) {
    assert.equal(peek(view).family, "map");
    assert.deepEqual(ObservedMap.restore(view, options(2)).get(mkU8).value, Uint8Array.from([0x33, 0x44, 0x55]));
  }
  for (const view of paddedViews(mChg)) {
    const m2 = new ObservedMap(53n, options(3));
    assert.equal(m2.receive(view), true);
    assert.deepEqual(m2.get(mkBuf).value, Uint8Array.from([0x33, 0x44, 0x55]));
  }
  for (const view of paddedViews(mClaim)) {
    assert.deepEqual(m1.changesSince(view), m1.changesSince(mClaim));
  }
});
