import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import vm from "node:vm";
import {
  MultiValueRegister,
  ObservedMap,
  ObservedSet,
  RhapsodeError,
  Text,
  init,
  initSync,
  peek,
} from "../dist/index.js";

const WASM_BYTES = readFileSync(new URL("../dist/rhapsode_wasm.wasm", import.meta.url));

function applyDeltas(text, deltas) {
  const chars = Array.from(text);
  for (const d of deltas) {
    if (d.kind === "delete") chars.splice(d.start, d.end - d.start);
    else if (d.kind === "insert") chars.splice(d.offset, 0, ...Array.from(d.text));
    else throw new Error(`unexpected delta: ${JSON.stringify(d)}`);
  }
  return chars.join("");
}

test("async init rejects bad HTTP responses without poisoning retry and is idempotent", async () => {
  const origFetch = globalThis.fetch;
  globalThis.fetch = async () => new Response("missing", { status: 404 });
  try {
    await assert.rejects(
      init(new URL("https://example.invalid/missing.wasm")),
      /HTTP 404/,
    );
  } finally {
    globalThis.fetch = origFetch;
  }

  // Concurrent callers share one initialization and subsequent calls are idempotent.
  await Promise.all([init(WASM_BYTES), init(WASM_BYTES)]);
  initSync(WASM_BYTES);
  await init(new WebAssembly.Module(WASM_BYTES));
});

test("Text slice, receiveDelta, anchor, UTF-16/UTF-8/line-col coords, and compactSnapshot", () => {
  const a = new Text(101n, { exclusiveStation: 1 });
  const b = new Text(101n, { exclusiveStation: 2 });
  try {
    const c1 = a.insert(0, "a🚀\nb");
    const h = peek(c1);
    assert.equal(h.family, "text");
    assert.equal(h.kind, "change");
    assert.equal(h.scope.object, 101n);

    const deltas = b.receiveDelta(c1);
    assert.equal(applyDeltas("", deltas), "a🚀\nb");
    assert.equal(b.text(), "a🚀\nb");
    assert.deepEqual(b.receiveDelta(c1), []);
    assert.equal(b.slice(1, 3), "🚀\n");

    const cRep = a.replace(1, 3, "XY");
    const repDeltas = b.receiveDelta(cRep);
    assert.deepEqual(repDeltas, [
      { kind: "delete", start: 1, end: 3 },
      { kind: "insert", offset: 1, text: "XY" },
    ]);
    assert.equal(applyDeltas("a🚀\nb", repDeltas), "aXYb");

    b.receiveDelta(a.replace(1, 3, "🚀\n"));
    const left = b.anchorAt(1, "left");
    const right = b.anchorAt(1, "right");
    assert.equal(left.byteLength, 38);
    assert.equal(right.byteLength, 38);

    const c2 = a.insert(1, "Z");
    assert.equal(applyDeltas("a🚀\nb", b.receiveDelta(c2)), "aZ🚀\nb");
    assert.equal(b.resolveAnchor(left), 1);
    assert.equal(b.resolveAnchor(right), 2);

    // Unseen anchor returns null; wrong document refuses DocumentMismatch.
    const unseenPeer = new Text(101n, { exclusiveStation: 3 });
    unseenPeer.insert(0, "q");
    assert.equal(b.resolveAnchor(unseenPeer.anchorAt(1)), null);
    unseenPeer.close();

    const other = new Text(999n, { exclusiveStation: 1 });
    other.insert(0, "x");
    assert.throws(
      () => b.resolveAnchor(other.anchorAt(0)),
      e => e instanceof RhapsodeError && e.code === "DocumentMismatch",
    );
    other.close();

    // Coordinates on "aZ🚀\nb" (5 scalars, 6 UTF-16 units, 8 UTF-8 bytes, 2 lines).
    assert.equal(b.utf16Length, 6);
    assert.equal(b.utf8Length, 8);
    assert.equal(b.lineCount, 2);
    assert.equal(b.scalarToUtf16(3), 4);
    assert.equal(b.utf16ToScalar(4), 3);
    assert.throws(
      () => b.utf16ToScalar(3),
      e => e instanceof RhapsodeError && e.code === "InvalidUtf16Boundary",
    );
    assert.equal(b.scalarToUtf8(3), 6);
    assert.equal(b.utf8ToScalar(6), 3);
    assert.throws(
      () => b.utf8ToScalar(3),
      e => e instanceof RhapsodeError && e.code === "InvalidUtf8Boundary",
    );
    assert.deepEqual(b.offsetToLineCol(4), { line: 1, column: 0 });
    assert.equal(b.lineColToOffset(1, 1), 5);
    assert.throws(
      () => b.lineColToOffset(5, 0),
      e => e instanceof RhapsodeError && e.code === "LineOutOfBounds",
    );

    // Rollover compaction.
    b.delete(0, 1);
    const compacted = b.compactSnapshot(102n, { seedStation: 0 });
    const g2 = Text.restore(compacted, { exclusiveStation: 1 });
    try {
      assert.equal(g2.document, 102n);
      assert.equal(g2.text(), "Z🚀\nb");
    } finally {
      g2.close();
    }
    assert.throws(
      () => b.compactSnapshot(101n, { seedStation: 0 }),
      e => e instanceof RhapsodeError && e.code === "SameDocument",
    );
    assert.throws(
      () => b.compactSnapshot(102n, { seedStation: 0, maxRetained: 2 }),
      e => e instanceof RhapsodeError && e.code === "LimitExceeded" && e.limit === 2 && e.required === 4n,
    );
  } finally {
    a.close();
    b.close();
  }
});

test("ObservedSet and ObservedMap receiveDelta, cross-family rejection, and close lifecycle", () => {
  const s1 = new ObservedSet(201n, { exclusiveStation: 1 });
  const s2 = new ObservedSet(201n, { exclusiveStation: 2 });
  const m1 = new ObservedMap(202n, { exclusiveStation: 1 });
  const m2 = new ObservedMap(202n, { exclusiveStation: 2 });
  const r1 = new MultiValueRegister(203n, { exclusiveStation: 1 });
  try {
    const key = new Uint8Array([1, 2, 3]);
    const val = new Uint8Array([9, 8]);
    const sf = s1.insert(key).change;
    const sd = s2.receiveDelta(sf);
    assert.deepEqual(sd.added, [key]);
    assert.deepEqual(sd.removed, []);

    const mf = m1.put(key, val).change;
    const md = m2.receiveDelta(mf);
    assert.equal(md.changes.length, 1);
    assert.deepEqual(md.changes[0].key, key);
    assert.equal(md.changes[0].change.kind, "one");
    assert.deepEqual(md.changes[0].change.value, val);

    // Cross-family receiver calls reject cleanly without mutating.
    const setSnap = s2.snapshot();
    const mapSnap = m2.snapshot();
    const regSnap = r1.snapshot();
    assert.throws(() => ObservedSet.prototype.receiveDelta.call(m2, mf), TypeError);
    assert.throws(() => ObservedMap.prototype.receiveDelta.call(s2, sf), TypeError);
    assert.throws(() => ObservedSet.prototype.receiveDelta.call(r1, sf), TypeError);
    assert.throws(() => ObservedSet.prototype.remove.call(m2, key), TypeError);
    assert.throws(() => ObservedMap.prototype.remove.call(s2, key), TypeError);
    assert.throws(() => ObservedSet.prototype.insert.call(m2, key), TypeError);
    assert.throws(() => ObservedMap.prototype.put.call(s2, key, val), TypeError);
    assert.throws(() => MultiValueRegister.prototype.assign.call(s2, val), TypeError);
    assert.throws(() => MultiValueRegister.prototype.clear.call(m2), TypeError);
    assert.deepEqual(s2.snapshot(), setSnap);
    assert.deepEqual(m2.snapshot(), mapSnap);
    assert.deepEqual(r1.snapshot(), regSnap);
  } finally {
    s1.close();
    s2.close();
    m1.close();
    m2.close();
    r1.close();
  }

  // Closed handles refuse with Closed and are idempotent on repeated close().
  s1.close();
  assert.throws(() => s1.size, e => e instanceof RhapsodeError && e.code === "Closed");
});

test("non-zero byteOffset views, detached buffers, lone surrogates, and prototype pollution immunity", () => {
  const a = new Text(301n, { exclusiveStation: 1 });
  const b = new Text(301n, { exclusiveStation: 2 });
  try {
    const raw = a.insert(0, "hello🚀");
    const padded = new Uint8Array(raw.byteLength + 10);
    padded.set(raw, 5);
    const sub = padded.subarray(5, 5 + raw.byteLength);
    assert.equal(sub.byteOffset, 5);
    assert.equal(b.receive(sub), true);
    assert.equal(b.text(), "hello🚀");

    // Reject lone surrogates with TypeError (matching native ts/src/convert.rs).
    assert.throws(() => a.insert(0, "\ud800"), TypeError);
    assert.throws(() => a.insert(0, "\udc00"), TypeError);
    assert.throws(() => a.anchorAt(0, "\ud800"), TypeError);
    assert.throws(() => a.anchorAt(0, "left".repeat(200_000)), RangeError);
    assert.throws(() => a.anchorAt(0, "x".repeat(6) + "\ud800"), RangeError);

    // Reject detached and SharedArrayBuffer-backed views.
    const ab = new ArrayBuffer(16);
    const detached = new Uint8Array(ab);
    structuredClone(ab, { transfer: [ab] });
    assert.throws(() => b.receive(detached), TypeError);
    if (typeof SharedArrayBuffer === "function") {
      const sharedView = new Uint8Array(new SharedArrayBuffer(16));
      assert.throws(() => b.receive(sharedView), TypeError);
      assert.throws(() => peek(sharedView), TypeError);
    }

    // Prototype setter immunity (including Object.prototype.value for clear() / remove()).
    let fired = false;
    Object.defineProperty(Object.prototype, "kind", {
      configurable: true,
      set() { fired = true; },
    });
    Object.defineProperty(Object.prototype, "value", {
      configurable: true,
      get() { fired = true; return new Uint8Array([9]); },
      set() { fired = true; },
    });
    try {
      const h = peek(raw);
      assert.equal(fired, false);
      assert.equal(h.kind, "change");
      const rProto = new MultiValueRegister(109n, { exclusiveStation: 1 });
      const mProto = new ObservedMap(110n, { exclusiveStation: 1 });
      try {
        rProto.assign(new Uint8Array([1]));
        rProto.clear();
        mProto.put(new Uint8Array([1]), new Uint8Array([2]));
        mProto.remove(new Uint8Array([1]));
        assert.equal(fired, false);
      } finally {
        rProto.close();
        mProto.close();
      }
    } finally {
      delete Object.prototype.kind;
      delete Object.prototype.value;
    }
  } finally {
    a.close();
    b.close();
  }
});

test("repeated large allocations and replica closes reuse Wasm linear memory cleanly", () => {
  const chunk = "a".repeat(32_768);
  for (let i = 0; i < 20; i += 1) {
    const doc = new Text(BigInt(500 + i), { exclusiveStation: 1 });
    const frame = doc.insert(0, chunk);
    const copy = Text.restore(doc.snapshot(), { exclusiveStation: 2 });
    assert.equal(copy.length, 32_768);
    assert.ok(frame.byteLength > 32_768);
    copy.close();
    doc.close();
  }
});

test("Uint8Array subclass spoofing, WeakSet tampering, hard ceilings, and Symbol.dispose", () => {
  const a = new Text(601n, { exclusiveStation: 1 });
  const b = new Text(601n, { exclusiveStation: 2 });
  const s = new ObservedSet(602n, { exclusiveStation: 1 });
  try {
    // Subclass overriding byteLength/buffer cannot spoof genuine TypedArray slots.
    class SpoofBytes extends Uint8Array {
      get byteLength() { return 0; }
      get byteOffset() { return 999; }
      get buffer() { return new ArrayBuffer(0); }
    }
    const frame = a.insert(0, "real");
    const spoofed = new SpoofBytes(frame);
    assert.equal(b.receive(spoofed), true);
    assert.equal(b.text(), "real");

    // WeakSet.prototype tampering cannot break RhapsodeError construction or instanceof.
    const origAdd = WeakSet.prototype.add;
    const origHas = WeakSet.prototype.has;
    WeakSet.prototype.add = () => { throw new Error("tampered"); };
    WeakSet.prototype.has = () => false;
    try {
      assert.throws(
        () => b.slice(0, 999),
        e => e instanceof RhapsodeError && e.code === "InvalidRange",
      );
    } finally {
      WeakSet.prototype.add = origAdd;
      WeakSet.prototype.has = origHas;
    }

    // Hard ceilings reject with RangeError before Wasm dispatch; mixed over-scalar-limit +
    // lone surrogate within the 2,000,000 UTF-16 unit ceiling rejects with TypeError (native parity).
    assert.throws(() => a.insert(0, "a".repeat(1_000_001)), RangeError);
    assert.throws(() => a.insert(0, "a".repeat(1_000_001) + "\ud800"), TypeError);
    assert.throws(() => a.insert(0, "a".repeat(2_000_001) + "\ud800"), RangeError);
    assert.throws(() => a.changesSince(new Uint8Array(28_000_036)), RangeError);
    assert.throws(() => s.applyBatch(new Array(131_073)), RangeError);

    // Explicit dispose symbol closes the handle cleanly.
    const sym = Symbol.dispose ?? Symbol.for("Symbol.dispose");
    s[sym]();
    assert.throws(() => s.size, e => e instanceof RhapsodeError && e.code === "Closed");
  } finally {
    a.close();
    b.close();
    s.close();
  }
});

test("leading and interior U+FEFF BOM scalars are preserved across text, slice, receiveDelta, and restore", () => {
  const a = new Text(701n, { exclusiveStation: 1 });
  const b = new Text(701n, { exclusiveStation: 2 });
  try {
    const c1 = a.insert(0, "\ufeffX\ufeffY");
    assert.equal(a.length, 4);
    assert.equal(a.text(), "\ufeffX\ufeffY");
    assert.equal(a.slice(0, 2), "\ufeffX");
    assert.equal(a.slice(2, 4), "\ufeffY");

    const deltas = b.receiveDelta(c1);
    assert.equal(applyDeltas("", deltas), "\ufeffX\ufeffY");
    assert.equal(b.text(), "\ufeffX\ufeffY");

    const restored = Text.restore(a.snapshot(), { exclusiveStation: 3 });
    try {
      assert.equal(restored.length, 4);
      assert.equal(restored.text(), "\ufeffX\ufeffY");
    } finally {
      restored.close();
    }
  } finally {
    a.close();
    b.close();
  }
});

test("resized ArrayBuffer out-of-bounds views reject without mutating replicas", () => {
  const set = new ObservedSet(702n, { exclusiveStation: 1 });
  const map = new ObservedMap(703n, { exclusiveStation: 1 });
  const reg = new MultiValueRegister(704n, { exclusiveStation: 1 });
  const empty = new Uint8Array(0);
  try {
    set.insert(empty);
    map.put(empty, new Uint8Array([42]));
    reg.assign(new Uint8Array([7]));

    const ab = new ArrayBuffer(16, { maxByteLength: 32 });
    const view = new Uint8Array(ab, 8, 4);
    ab.resize(4); // `view` is now out-of-bounds while `ab` remains attached.

    assert.throws(() => set.has(view), TypeError);
    assert.throws(() => set.remove(view), TypeError);
    assert.throws(() => map.get(view), TypeError);
    assert.throws(() => map.put(view, empty), TypeError);
    assert.throws(() => reg.assign(view), TypeError);

    // Existing empty-key and register state must be completely intact.
    assert.equal(set.has(empty), true);
    assert.equal(map.get(empty).kind, "one");
    assert.equal(reg.read().kind, "one");
  } finally {
    set.close();
    map.close();
    reg.close();
  }
});

test("aggregate batch byte ceiling, custom iterators, strict record validation, and inherited Array.prototype numeric setters", () => {
  const set = new ObservedSet(705n, { exclusiveStation: 1 });
  const map = new ObservedMap(706n, { exclusiveStation: 1 });
  const reg = new MultiValueRegister(707n, { exclusiveStation: 1 });
  const t1 = new Text(708n, { exclusiveStation: 1 });
  const t2 = new Text(708n, { exclusiveStation: 2 });
  try {
    // 20,000 * 4,096 B (~82 MiB) exceeds MAX_IN_BYTES (72 MiB) and rejects BEFORE allocating any request ArrayBuffer.
    const bigKey = new Uint8Array(4_096);
    const hugeBatch = new Array(20_000).fill({ kind: "insert", key: bigKey });
    const abBefore = process.memoryUsage().arrayBuffers;
    assert.throws(() => set.applyBatch(hugeBatch), RangeError);
    const abDeltaMb = (process.memoryUsage().arrayBuffers - abBefore) / (1024 * 1024);
    assert.ok(abDeltaMb < 4, `oversized batch allocated ${abDeltaMb.toFixed(1)} MiB of ArrayBuffers before rejecting`);
    assert.equal(set.size, 0);

    // Custom Symbol.iterator on an edits array is ignored; only indexed 0..length entries apply.
    const customEdits = [{ kind: "insert", key: new Uint8Array([1]) }];
    customEdits[Symbol.iterator] = function* () {
      yield { kind: "insert", key: new Uint8Array([2]) };
      yield { kind: "insert", key: new Uint8Array([3]) };
    };
    set.applyBatch(customEdits);
    assert.equal(set.size, 1);
    assert.equal(set.has(new Uint8Array([1])), true);
    assert.equal(set.has(new Uint8Array([2])), false);

    // Strict record validation: reject non-enumerable keys, symbol keys, accessors (without invoking), and inherited options.
    let getterCalled = false;
    const withGetter = { exclusiveStation: 1 };
    Object.defineProperty(withGetter, "maxRetained", {
      enumerable: true,
      get() { getterCalled = true; return 10; },
    });
    assert.throws(() => new Text(709n, withGetter), TypeError);
    assert.equal(getterCalled, false);

    const withNonEnum = { exclusiveStation: 1 };
    Object.defineProperty(withNonEnum, "hidden", { value: 1, enumerable: false });
    assert.throws(() => new Text(709n, withNonEnum), TypeError);

    const withSym = { exclusiveStation: 1, [Symbol("extra")]: 1 };
    assert.throws(() => new Text(709n, withSym), TypeError);

    const withInherited = Object.assign(Object.create({ maxRetained: 10 }), { exclusiveStation: 1 });
    assert.throws(() => new Text(709n, withInherited), TypeError);

    const inheritedLimits = Object.assign(Object.create({ maxLive: 10 }), {});
    assert.throws(() => set.setLimits(inheritedLimits), TypeError);

    // Large unknown option key produces a short bounded diagnostic without echoing the key.
    const giantKey = "k".repeat(4096);
    assert.throws(
      () => new Text(709n, { exclusiveStation: 1, [giantKey]: 1 }),
      err => err instanceof TypeError && err.message.length < 120 && !err.message.includes(giantKey),
    );

    // Proxy hiding an explicit zero ceiling from ownKeys must be rejected rather than selecting defaults.
    const hiddenZeroText = new Proxy({ exclusiveStation: 1, maxRetained: 0 }, {
      ownKeys() { return ["exclusiveStation"]; },
    });
    assert.throws(() => new Text(709n, hiddenZeroText), TypeError);
    const hiddenZeroLimits = new Proxy({ maxLive: 0 }, {
      ownKeys() { return []; },
    });
    assert.throws(() => set.setLimits(hiddenZeroLimits), TypeError);

    // Reverse visibility mismatch: ownKeys lists an allowed ceiling while descriptor/has hide it.
    const ghostZeroText = new Proxy({ exclusiveStation: 1, maxRetained: 0 }, {
      getOwnPropertyDescriptor(target, prop) {
        return prop === "maxRetained" ? undefined : Reflect.getOwnPropertyDescriptor(target, prop);
      },
      has(target, prop) {
        return prop === "maxRetained" ? false : Reflect.has(target, prop);
      },
    });
    assert.throws(() => new Text(709n, ghostZeroText), TypeError);
    const ghostZeroLimits = new Proxy({ maxLive: 0 }, {
      getOwnPropertyDescriptor(target, prop) {
        return prop === "maxLive" ? undefined : Reflect.getOwnPropertyDescriptor(target, prop);
      },
      has(target, prop) {
        return prop === "maxLive" ? false : Reflect.has(target, prop);
      },
    });
    assert.throws(() => set.setLimits(ghostZeroLimits), TypeError);

    // Inherited numeric setter on Array.prototype must never swallow or break decoded result arrays.
    let setterFired = false;
    Object.defineProperty(Array.prototype, "0", {
      configurable: true,
      set() {
        setterFired = true;
        throw new Error("inherited numeric setter");
      },
    });
    try {
      const c = t1.insert(0, "hi");
      const td = t2.receiveDelta(c);
      assert.equal(td.length, 1);
      assert.equal(td[0].kind, "insert");

      const keys = set.keys();
      assert.equal(keys.length, 1);
      assert.deepEqual(keys[0], new Uint8Array([1]));

      const app = map.put(new Uint8Array([5]), new Uint8Array([6]));
      assert.equal(app.events.length, 1);
      const entries = [...map];
      assert.equal(entries.length, 1);
      const md = map.receiveDelta(app.change);
      assert.equal(md.changes.length, 0);

      const regApp = reg.assign(new Uint8Array([9]));
      assert.equal(regApp.events.length, 1);
      assert.equal(reg.versions().length, 1);

      assert.throws(() => t2.slice(0, 999), e => e instanceof RhapsodeError && e.code === "InvalidRange");
      assert.equal(setterFired, false);
    } finally {
      delete Array.prototype[0];
    }
  } finally {
    set.close();
    map.close();
    reg.close();
    t1.close();
    t2.close();
  }
});

test("Text.restore above default 100,000 maxRetained distinguishes LimitExceeded from corruption", () => {
  const big = new Text(710n, { exclusiveStation: 1, maxRetained: 150_000 });
  try {
    big.insert(0, "x".repeat(100_005));
    const snap = big.snapshot();
    // Default maxRetained (100,000) rejects over-limit snapshot with LimitExceeded.
    assert.throws(
      () => Text.restore(snap, { exclusiveStation: 2 }),
      e => e instanceof RhapsodeError && e.code === "LimitExceeded",
    );
    // An over-byte-ceiling snapshot with a damaged checksum returns LimitExceeded before CRC
    // verification (envelope length check runs first), then surfaces ChecksumMismatch when retried
    // under the configured ceiling.
    const medium = new Text(711n, { exclusiveStation: 1, maxRetained: 2_000 });
    try {
      medium.insert(0, "y".repeat(1_000));
      const damaged = medium.snapshot();
      damaged[damaged.byteLength - 1] ^= 0xff;
      assert.throws(
        () => Text.restore(damaged, { exclusiveStation: 2, maxRetained: 20 }),
        e => e instanceof RhapsodeError && e.code === "LimitExceeded",
      );
      assert.throws(
        () => Text.restore(damaged, { exclusiveStation: 2, maxRetained: 2_000 }),
        e => e instanceof RhapsodeError && e.code === "ChecksumMismatch",
      );
    } finally {
      medium.close();
    }
    // Passing the configured maxRetained on the intact snapshot restores cleanly.
    const restored = Text.restore(snap, { exclusiveStation: 2, maxRetained: 150_000 });
    try {
      assert.equal(restored.length, 100_005);
    } finally {
      restored.close();
    }
  } finally {
    big.close();
  }
});

test("proxy batch length validation, single-argument guards, numeric error parity, and peek abridged_claim", () => {
  const reg = new MultiValueRegister(801n, { exclusiveStation: 1 });
  const set = new ObservedSet(802n, { exclusiveStation: 1 });
  const map = new ObservedMap(803n, { exclusiveStation: 1 });
  const doc = new Text(804n, { exclusiveStation: 1 });
  try {
    // Malformed Proxy array lengths (NaN, -1, 1.5) must reject with RangeError without committing.
    for (const badLen of [Number.NaN, -1, 1.5, Number.POSITIVE_INFINITY]) {
      const proxy = new Proxy([], {
        get(target, key, receiver) {
          return key === "length" ? badLen : Reflect.get(target, key, receiver);
        },
      });
      assert.throws(() => reg.applyBatch(proxy), RangeError);
      assert.throws(() => set.applyBatch(proxy), RangeError);
      assert.throws(() => map.applyBatch(proxy), RangeError);
    }
    assert.equal(reg.read().kind, "empty");
    assert.equal(set.size, 0);
    assert.equal(map.size, 0);

    // Extra arguments to applyBatch and changesSince must reject with TypeError before mutating.
    const setSnapBefore = set.snapshot();
    const mapSnapBefore = map.snapshot();
    const regSnapBefore = reg.snapshot();
    const k = new Uint8Array([1]);
    const v = new Uint8Array([2]);
    assert.throws(() => reg.applyBatch([{ kind: "assign", value: v }], 0), TypeError);
    assert.throws(() => set.applyBatch([{ kind: "insert", key: k }], 0), TypeError);
    assert.throws(() => map.applyBatch([{ kind: "put", key: k, value: v }], 0), TypeError);
    assert.throws(() => set.changesSince(set.claim(), 0), TypeError);
    assert.deepEqual(reg.snapshot(), regSnapBefore);
    assert.deepEqual(set.snapshot(), setSnapBefore);
    assert.deepEqual(map.snapshot(), mapSnapBefore);

    // Fractional and non-finite numbers throw RangeError; non-numbers throw TypeError (matching native ts/).
    for (const badNum of [1.5, Number.NaN, Number.POSITIVE_INFINITY, -1]) {
      assert.throws(() => new Text(805n, { exclusiveStation: badNum }), RangeError);
      assert.throws(() => doc.slice(0, badNum), RangeError);
    }
    assert.throws(() => new Text(805n, { exclusiveStation: "1" }), TypeError);
    assert.throws(() => doc.slice("0", 0), TypeError);

    // peek() returns "abridged_claim" for records abridged-claim frames (matching Rust Kind::name and native ts/),
    // and inspects only the 47-byte prefix regardless of trailing payload size (even above collection frame ceiling).
    const header = new Uint8Array(47);
    header.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x05, 0x04]); // RHAP v1, family=records(5), kind=abridged_claim(4)
    header[22] = 7; // object = 7
    const expectedHeader = {
      family: "records",
      kind: "abridged_claim",
      scope: { object: 7n, domain: 0n, generation: 0n },
    };
    assert.deepEqual(peek(header), expectedHeader);
    const oversized = new Uint8Array(75 * 1024 * 1024);
    oversized.set(header, 0);
    assert.deepEqual(peek(oversized), expectedHeader);

    // resolveAnchor classifies every non-38-byte input as InvalidFormat (both below and above 64 bytes).
    for (const badLen of [0, 37, 39, 64, 65, 256]) {
      assert.throws(
        () => doc.resolveAnchor(new Uint8Array(badLen)),
        e => e instanceof RhapsodeError && e.code === "InvalidFormat",
      );
    }

    // Two-phase applyBatch: caller getters/proxies finish BEFORE byte validation and copying.
    // 1. Mutating a shared key while reading entry 1 produces consistent insert+remove of [2].
    const sharedKey = new Uint8Array([1]);
    const mutatingSetBatch = new Proxy(
      [{ kind: "insert", key: sharedKey }, { kind: "remove", key: sharedKey }],
      {
        getOwnPropertyDescriptor(target, prop) {
          if (prop === "1") sharedKey[0] = 2;
          return Reflect.getOwnPropertyDescriptor(target, prop);
        },
      },
    );
    set.applyBatch(mutatingSetBatch);
    assert.equal(set.size, 0, "mutated shared key must be read consistently across batch");

    // 2. Detaching an operand buffer while reading entry 1 rejects with TypeError without mutating.
    const detAb = new ArrayBuffer(4);
    const detKey = new Uint8Array(detAb);
    detKey.set([9, 9, 9, 9]);
    const detachingBatch = new Proxy(
      [{ kind: "put", key: detKey, value: detKey }, { kind: "remove", key: new Uint8Array([8]) }],
      {
        getOwnPropertyDescriptor(target, prop) {
          if (prop === "1") structuredClone(detAb, { transfer: [detAb] });
          return Reflect.getOwnPropertyDescriptor(target, prop);
        },
      },
    );
    assert.throws(() => map.applyBatch(detachingBatch), TypeError);
    assert.equal(map.size, 0);

    // 3. Shrinking a resizable ArrayBuffer while reading entry 1 rejects with TypeError without mutating.
    const resAb = new ArrayBuffer(8, { maxByteLength: 16 });
    const resVal = new Uint8Array(resAb, 4, 4);
    resVal.set([1, 2, 3, 4]);
    const shrinkingBatch = new Proxy(
      [{ kind: "assign", value: resVal }, { kind: "clear" }],
      {
        getOwnPropertyDescriptor(target, prop) {
          if (prop === "1") resAb.resize(2);
          return Reflect.getOwnPropertyDescriptor(target, prop);
        },
      },
    );
    assert.throws(() => reg.applyBatch(shrinkingBatch), TypeError);
    assert.equal(reg.read().kind, "empty");

    // Map put combined key+value ceiling (4,092 bytes = MAX_ITEM_BYTES - 4):
    // 4,092 succeeds; 4,093 and oversized batches reject with RangeError before Wasm dispatch.
    map.put(new Uint8Array(2_046), new Uint8Array(2_046));
    assert.equal(map.size, 1);
    assert.throws(() => map.put(new Uint8Array(2_046), new Uint8Array(2_047)), RangeError);
    const maxKey = new Uint8Array(4_096);
    const oversizedMapBatch = Array.from({ length: 9_000 }, () => ({ kind: "put", key: maxKey, value: maxKey }));
    assert.throws(() => map.applyBatch(oversizedMapBatch), RangeError);
    assert.equal(map.size, 1);

    // Cross-realm ArrayBuffer and WebAssembly.Module inputs are accepted by initSync / init.
    const foreignAb = vm.runInNewContext("new ArrayBuffer(src.byteLength)", { src: WASM_BYTES });
    new Uint8Array(foreignAb).set(WASM_BYTES);
    const foreignMod = vm.runInNewContext("new WebAssembly.Module(ab)", { ab: foreignAb });
    initSync(foreignMod);
    initSync(foreignAb);
  } finally {
    reg.close();
    set.close();
    map.close();
    doc.close();
  }
});
