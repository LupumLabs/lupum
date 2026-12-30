import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import {
  DurableText,
  ObservedMap,
  ObservedSet,
  RhapsodeError,
  Text,
} from "../dist/index.js";

function applyDeltas(before, deltas) {
  const chars = Array.from(before);
  for (const op of deltas) {
    if (op.kind === "delete") {
      chars.splice(op.start, op.end - op.start);
    } else if (op.kind === "insert") {
      chars.splice(op.offset, 0, ...Array.from(op.text));
    } else {
      throw new Error(`unexpected delta: ${JSON.stringify(op)}`);
    }
  }
  return chars.join("");
}

test("Text slice, receiveDelta, anchor, UTF-16/UTF-8/line-col coords, and compactSnapshot", () => {
  const a = new Text(101n, { exclusiveStation: 1 });
  const b = new Text(101n, { exclusiveStation: 2 });

  const c1 = a.insert(0, "a🚀\nb🦀");
  const d1 = b.receiveDelta(c1);
  assert.equal(applyDeltas("", d1), "a🚀\nb🦀");
  assert.equal(b.slice(1, 4), "🚀\nb");
  assert.deepEqual(b.receiveDelta(c1), []);

  // Anchor with left vs right bias across concurrent edit and tombstone.
  const left = b.anchorAt(1, "left");
  const right = b.anchorAt(1, "right");
  assert.equal(left.length, 38);
  b.receiveDelta(a.insert(1, "XY"));
  assert.equal(b.resolveAnchor(left), 1);
  assert.equal(b.resolveAnchor(right), 3);

  // Mixed delete + insert delta replay and deleted-anchor resolution.
  const onRocket = b.anchorAt(3, "right");
  a.delete(2, 4);
  a.insert(2, "Z");
  const mixed = a.changesSince(b.claim());
  const before = b.text();
  const mixedDeltas = b.receiveDelta(mixed);
  assert.ok(mixedDeltas.some(d => d.kind === "delete"));
  assert.ok(mixedDeltas.some(d => d.kind === "insert"));
  assert.equal(applyDeltas(before, mixedDeltas), b.text());
  assert.equal(b.text(), "aXZ\nb🦀");
  assert.equal(b.resolveAnchor(onRocket), 3);

  // Direct UTF-16 / UTF-8 / line-col helpers + surrogate boundary refusal.
  assert.equal(b.utf16Length, 7);
  assert.equal(b.utf8Length, 9);
  assert.equal(b.lineCount, 2);
  assert.equal(b.scalarToUtf16(6), 7);
  assert.equal(b.utf16ToScalar(7), 6);
  assert.throws(() => b.utf16ToScalar(6), { code: "InvalidUtf16Boundary" });
  assert.throws(() => b.utf8ToScalar(6), { code: "InvalidUtf8Boundary" });
  assert.deepEqual(b.offsetToLineCol(4), { line: 1, column: 0 });
  assert.equal(b.lineColToOffset(1, 2), 6);

  // Non-zero byteOffset Uint8Array view works for resolveAnchor and receiveDelta.
  const padded = new Uint8Array(left.length + 4);
  padded.set(left, 2);
  assert.equal(b.resolveAnchor(padded.subarray(2, 2 + left.length)), 1);

  // Compact rollover and cross-generation anchor rejection.
  assert.throws(() => b.compactSnapshot(101n, { seedStation: 0 }), { code: "SameDocument" });
  const baseG2 = b.compactSnapshot(102n, { seedStation: 1 });
  const g2 = Text.restore(baseG2, { exclusiveStation: 2 });
  assert.equal(g2.text(), b.text());
  assert.throws(() => g2.resolveAnchor(left), { code: "DocumentMismatch" });

  // Oversized / invalid bias rejected cleanly.
  assert.throws(() => b.anchorAt(0, /** @type {any} */ ("middle")), RangeError);
  assert.throws(() => b.anchorAt(0, /** @type {any} */ ("🚀".repeat(100_000))), RangeError);
  assert.throws(() => b.resolveAnchor(Uint8Array.of(1, 2, 3)), { code: "InvalidFormat" });
});

test("ObservedSet and ObservedMap receiveDelta + refusals", () => {
  const enc = new TextEncoder();
  const k = enc.encode("k");

  const sa = new ObservedSet(201n, { exclusiveStation: 1 });
  const sb = new ObservedSet(201n, { exclusiveStation: 2 });
  const ca = sa.insert(k).change;
  const cb = sb.insert(k).change;
  // Genuine concurrent insertion does not flip membership.
  assert.deepEqual(sb.receiveDelta(ca), { added: [], removed: [] });
  assert.deepEqual(sa.receiveDelta(cb), { added: [], removed: [] });
  const dRem = sb.receiveDelta(sa.remove(k).change);
  assert.deepEqual(dRem.added, []);
  assert.equal(dRem.removed.length, 1);
  assert.deepEqual(dRem.removed[0], k);

  const ma = new ObservedMap(202n, { exclusiveStation: 1 });
  const mb = new ObservedMap(202n, { exclusiveStation: 2 });
  mb.put(k, enc.encode("v1"));
  const md1 = mb.receiveDelta(ma.put(k, enc.encode("v2")).change);
  assert.equal(md1.changes.length, 1);
  assert.deepEqual(md1.changes[0].key, k);
  assert.equal(md1.changes[0].change.kind, "concurrent");
  assert.equal(md1.changes[0].change.versions, 2);

  ma.receive(mb.changesSince(ma.claim()));
  const md2 = mb.receiveDelta(ma.put(k, enc.encode("win")).change);
  assert.equal(md2.changes[0].change.kind, "one");
  assert.deepEqual(md2.changes[0].change.value, enc.encode("win"));

  const md3 = mb.receiveDelta(ma.remove(k).change);
  assert.equal(md3.changes[0].change.kind, "empty");

  // Refusals leave state untouched.
  const tight = new ObservedSet(203n, { exclusiveStation: 1, limits: { maxKeys: 1 } });
  const big = new ObservedSet(203n, { exclusiveStation: 2 });
  const batch = big.applyBatch([
    { kind: "insert", key: enc.encode("a") },
    { kind: "insert", key: enc.encode("b") },
  ]).change;
  assert.throws(() => tight.receiveDelta(batch), e => e instanceof RhapsodeError && e.code === "LimitExceeded");
  assert.equal(tight.size, 0);
});

test("DurableText usability methods and reopen", { skip: process.platform === "win32" }, () => {
  const dir = mkdtempSync(join(tmpdir(), "rhapsode-ts-usability-"));
  try {
    const manifest = {
      document: 301n,
      quotas: new Map([[1, 100], [2, 100]]),
      operationLimit: 16,
    };
    const peer = new Text(301n, { exclusiveStation: 2 });
    const c1 = peer.insert(0, "hi🚀\nend");
    const dt = DurableText.create(dir, manifest, {
      exclusiveStation: 1,
      maxCheckpointBytes: 1 << 20,
    });
    try {
      const deltas = dt.receiveDelta(c1);
      assert.equal(applyDeltas("", deltas), "hi🚀\nend");
      assert.equal(dt.slice(2, 5), "🚀\ne");
      const anchor = dt.anchorAt(3, "right");
      assert.equal(dt.resolveAnchor(anchor), 3);
      assert.equal(dt.utf16Length, 8);
      assert.equal(dt.lineCount, 2);
      assert.deepEqual(dt.offsetToLineCol(4), { line: 1, column: 0 });
      assert.equal(dt.lineColToOffset(1, 3), 7);
      const baseG2 = dt.compactSnapshot(302n, { seedStation: 0 });
      assert.equal(Text.restore(baseG2, { exclusiveStation: 2 }).text(), "hi🚀\nend");

      // Roll over into a new DurableText generation with seedStation enrolled at quota 0.
      const dirG2 = mkdtempSync(join(tmpdir(), "rhapsode-ts-usability-g2-"));
      try {
        const m2 = {
          document: 302n,
          quotas: new Map([[0, 0], [1, 100], [2, 100]]),
          operationLimit: 16,
          base: baseG2,
        };
        const dtG2 = DurableText.create(dirG2, m2, { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 });
        try {
          assert.equal(dtG2.text(), "hi🚀\nend");
          const op = dtG2.nextOperation();
          dtG2.insert(op, dtG2.viewVersion(), 7, "!");
          assert.equal(dtG2.text(), "hi🚀\nend!");
        } finally {
          dtG2.close();
        }
        const dtG2Open = DurableText.open(dirG2, m2, { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 });
        try {
          assert.equal(dtG2Open.text(), "hi🚀\nend!");
        } finally {
          dtG2Open.close();
        }
      } finally {
        rmSync(dirG2, { recursive: true, force: true });
      }
    } finally {
      dt.close();
    }

    const reopened = DurableText.open(dir, manifest, {
      exclusiveStation: 1,
      maxCheckpointBytes: 1 << 20,
    });
    try {
      assert.equal(reopened.text(), "hi🚀\nend");
      assert.deepEqual(reopened.receiveDelta(c1), []);
    } finally {
      reopened.close();
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("reentrant error construction does not trigger RefCell borrow conflicts", () => {
  const doc = new Text(401n, { exclusiveStation: 1 });
  doc.insert(0, "a🚀");
  const other = new Text(402n, { exclusiveStation: 2 });
  const wrongDocFrame = other.insert(0, "z");
  const setA = new ObservedSet(403n, { exclusiveStation: 1 });
  const setOther = new ObservedSet(404n, { exclusiveStation: 2 });
  const wrongSetFrame = setOther.insert(new Uint8Array([1])).change;
  const mapA = new ObservedMap(405n, { exclusiveStation: 1 });
  const mapOther = new ObservedMap(406n, { exclusiveStation: 2 });
  const wrongMapFrame = mapOther.put(new Uint8Array([1]), new Uint8Array([2])).change;

  const originalAdd = WeakSet.prototype.add;
  let callbacks = 0;
  try {
    WeakSet.prototype.add = function (value) {
      callbacks += 1;
      // Re-enter both reads and writes while the refusal is being tagged.
      assert.equal(doc.text(), "a🚀");
      doc.insert(doc.length, "");
      assert.equal(setA.size, 0);
      assert.equal(mapA.size, 0);
      return originalAdd.call(this, value);
    };
    assert.throws(() => doc.receiveDelta(wrongDocFrame), (e) => e instanceof RhapsodeError && e.code === "DocumentMismatch");
    assert.throws(() => doc.slice(0, 99), (e) => e instanceof RhapsodeError && e.code === "InvalidRange");
    assert.throws(() => doc.utf16ToScalar(2), (e) => e instanceof RhapsodeError && e.code === "InvalidUtf16Boundary");
    assert.throws(() => doc.anchorAt(99), (e) => e instanceof RhapsodeError && e.code === "InvalidRange");
    assert.throws(() => doc.compactSnapshot(401n, { seedStation: 0 }), (e) => e instanceof RhapsodeError && e.code === "SameDocument");
    assert.throws(() => setA.receiveDelta(wrongSetFrame), (e) => e instanceof RhapsodeError && e.code === "ScopeMismatch");
    assert.throws(() => mapA.receiveDelta(wrongMapFrame), (e) => e instanceof RhapsodeError && e.code === "ScopeMismatch");
    assert.ok(callbacks >= 7);
  } finally {
    WeakSet.prototype.add = originalAdd;
  }
});

test("cross-family receiveDelta rejects mismatched receivers before mutation", () => {
  const s1 = new ObservedSet(501n, { exclusiveStation: 1 });
  const s2 = new ObservedSet(501n, { exclusiveStation: 2 });
  const setFrame = s1.insert(new Uint8Array([9])).change;

  const m1 = new ObservedMap(502n, { exclusiveStation: 1 });
  const m2 = new ObservedMap(502n, { exclusiveStation: 2 });
  const mapFrame = m1.put(new Uint8Array([9]), new Uint8Array([7])).change;

  assert.throws(() => ObservedSet.prototype.receiveDelta.call(m2, mapFrame), TypeError);
  assert.equal(m2.size, 0);
  assert.throws(() => ObservedMap.prototype.receiveDelta.call(s2, setFrame), TypeError);
  assert.equal(s2.size, 0);
});

test("chunked delta arrays above 8192 items preserve order and bypass inherited setters", () => {
  const count = 9000;
  const s1 = new ObservedSet(601n, {
    exclusiveStation: 1,
    limits: { maxLive: count + 16, maxRuns: count + 16 },
  });
  const s2 = new ObservedSet(601n, {
    exclusiveStation: 2,
    limits: { maxLive: count + 16, maxRuns: count + 16 },
  });
  const edits = [];
  for (let i = 0; i < count; i += 1) {
    const key = new Uint8Array(2);
    key[0] = (i >> 8) & 0xff;
    key[1] = i & 0xff;
    edits.push({ kind: "insert", key });
  }
  const applied = s1.applyBatch(edits);

  let setterFired = false;
  Object.defineProperty(Array.prototype, "0", {
    configurable: true,
    set() { setterFired = true; },
  });
  Object.defineProperty(Array.prototype, "8192", {
    configurable: true,
    set() { setterFired = true; },
  });
  try {
    const delta = s2.receiveDelta(applied.change);
    assert.equal(setterFired, false);
    assert.equal(delta.added.length, count);
    assert.equal(delta.removed.length, 0);
    for (let i = 0; i < count; i += 1) {
      assert.equal((delta.added[i][0] << 8) | delta.added[i][1], i);
    }
  } finally {
    delete Array.prototype["0"];
    delete Array.prototype["8192"];
  }
});
