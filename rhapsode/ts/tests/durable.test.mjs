// Checkpoints at the JavaScript boundary. conformance.test.mjs covers their behaviour.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  mkdtempSync, readdirSync, readFileSync, renameSync, rmSync, statSync, symlinkSync, writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { DurableText, Text } from "rhapsode";

const unix = process.platform === "win32" ? test.skip : test;
const document = (1n << 128n) - 1n;
const code = code => ({ code });

const manifest = { document, quotas: new Map([[0, 8], [1, 8]]), operationLimit: 10, maxRetained: 16 };
const options = { exclusiveStation: 0, maxCheckpointBytes: 1 << 20 };

/** Starts writers, which close before their directory goes. */
function slot(t) {
  const directory = mkdtempSync(join(tmpdir(), "rhapsode-private-")), writers = [];
  t.after(() => {
    for (const writer of writers) writer.close();
    rmSync(directory, { recursive: true });
  });
  const start = (method, changes, path = directory) => {
    const writer = DurableText[method](path, manifest, { ...options, ...changes });
    writers.push(writer);
    return writer;
  };
  return { directory, start, create: changes => start("create", changes), open: changes => start("open", changes) };
}

unix("arguments are checked before the directory is touched", t => {
  const { directory } = slot(t);
  const history = new Text(document, { exclusiveStation: 1 }).snapshot();
  const other = new Text(1n, { exclusiveStation: 1 }).snapshot();
  class Config { get base() { return history; } }
  for (const start of [DurableText.create, DurableText.open]) {
    for (const [wrong, error] of [
      [{ document: 1n << 128n }, RangeError],
      [{ maxRetained: Text.MAX_RETAINED + 1 }, RangeError],
      [{ quotas: new Map() }, code("RosterSize")],
      [{ quotas: new Map(Array.from({ length: 65_537 }, (_, station) => [station, 0])) }, code("RosterSize")],
      [{ quotas: new Map([[0, 1.2]]) }, RangeError],
      [{ quotas: new Map([[2 ** 32, 0]]) }, RangeError],
      [{ quotas: new Map([["0", 1]]) }, TypeError],
      [{ quotas: [[0, 1]] }, TypeError],
      [{ quotas: { 0: 1 } }, TypeError],
      [{ quotas: undefined }, TypeError],
      [{ base: [...history] }, TypeError],
      [{ base: other }, code("DocumentMismatch")],
      [{ extra: 1 }, TypeError],
    ]) assert.throws(() => start(directory, { ...manifest, ...wrong }, options), error);
    for (const [wrong, error] of [
      [{ exclusiveStation: -1 }, RangeError],
      [{ exclusiveStation: 2 }, code("NotEnrolled")],
      [{ maxCheckpointBytes: 0 }, RangeError],
      [{ maxCheckpointBytes: (256 << 20) + 1 }, RangeError],
      [{ document }, TypeError],
    ]) assert.throws(() => start(directory, manifest, { ...options, ...wrong }), error);
    for (const wrong of ["", "\0", "a".repeat(4_097)]) {
      assert.throws(() => start(wrong, manifest, options), RangeError);
    }
    assert.throws(() => start(undefined, manifest, options), TypeError);
  }
  // An inherited base must not pass for a missing one.
  assert.throws(() => DurableText.create(directory, Object.assign(new Config(), manifest), options), TypeError);
  assert.deepEqual(readdirSync(directory), []);
});

unix("a roster is measured before it is copied", t => {
  const { directory } = slot(t);
  class Small extends Map { get size() { return 1; } }
  const quotas = new Small(Array.from({ length: 65_537 }, (_, station) => [station, 0]));
  const copied = t.mock.method(Map.prototype, "entries");
  assert.throws(() => DurableText.create(directory, { ...manifest, quotas }, options), code("RosterSize"));
  assert.equal(copied.mock.callCount(), 0);
});

unix("a closed writer still tells what it was", t => {
  const writer = slot(t).create();
  writer[Symbol.dispose]();
  assert.throws(() => writer.length, code("Closed"));
  writer.close();
  assert.deepEqual([writer.document, writer.station], [document, 0]);
});

// As a test runner does that gives each test file globals of its own, while the addon stays loaded.
unix("a package loaded in another realm takes the records that it returns, and closes at the end of `using`", t => {
  const path = createRequire(import.meta.url).resolve("rhapsode"), other = { exports: {} };
  const load = runInNewContext(`(function (module, exports, require) {${readFileSync(path, "utf8")}\n})`, { process });
  load(other, other.exports, createRequire(path));
  const { DurableText, ObservedSet } = other.exports;
  const { scope } = new ObservedSet(7n, { exclusiveStation: 0 });
  assert.deepEqual(new ObservedSet(scope, { exclusiveStation: 1 }).scope, scope);
  const writer = DurableText.create(slot(t).directory, manifest, options);
  assert.equal(writer.insert(1, writer.viewVersion(), 0, "a").debit, 1);
  writer[Symbol.dispose]();
  assert.throws(() => writer.length, code("Closed"));
  class Kept { object = 7n; }
  for (const wrong of [new Kept(), Object.create(scope), new Proxy(scope, {})]) {
    assert.throws(() => new ObservedSet(wrong, { exclusiveStation: 1 }), { name: "TypeError" });
  }
});

unix("edit arguments are checked, never rounded or replaced", t => {
  const writer = slot(t).create();
  const view = writer.viewVersion();
  for (const operation of [0, 1.5, -1, 2 ** 32, Infinity, NaN]) {
    assert.throws(() => writer.insert(operation, view, 0, "a"), RangeError);
  }
  for (const wrong of [{ revision: 1n << 64n }, { document: 1n << 128n }, { station: 0.5 }]) {
    assert.throws(() => writer.insert(1, { ...view, ...wrong }, 0, "a"), RangeError);
  }
  assert.throws(() => writer.insert(1, { ...view, revision: 0 }, 0, "a"), TypeError);
  assert.throws(() => writer.insert(1, Object.create(view), 0, "a"), TypeError);
  for (const [text, error] of [["\ud800", TypeError], ["a".repeat(1_000_001), RangeError]]) {
    assert.throws(() => writer.insert(1, view, 0, text), error);
    assert.throws(() => writer.receipt(1, view, 0, 0, text), error);
  }
  assert.throws(() => writer.receive(new Uint8Array(new SharedArrayBuffer(4))), TypeError);
  assert.throws(() => writer.changesSince(new Uint8Array(28_000_036)), RangeError);
  assert.deepEqual(writer.viewVersion(), view);
});

unix("errors show neither paths nor text", t => {
  const { directory, start, create, open } = slot(t);
  const checkpoint = join(directory, "checkpoint"), elsewhere = join(directory, "private");
  const redacted = (action, code) => assert.throws(action, error => {
    assert.equal(error.code, code);
    assert.ok(!error.message.includes(directory));
    assert.ok(!error.message.includes("private"));
    assert.equal(error.cause, undefined);
    return true;
  });
  redacted(() => start("open", {}, elsewhere), "OpenFailed");
  const writer = create();
  const view = writer.viewVersion();
  const bounded = open({ maxCheckpointBytes: statSync(checkpoint).size });
  redacted(() => bounded.insert(1, view, 0, "private"), "OutcomeUnknown");
  writer.insert(1, view, 0, "private");
  redacted(() => writer.insert(1, view, 0, "private2"), "OperationReused");
  const damaged = readFileSync(checkpoint);
  damaged[damaged.length - 1] ^= 1;
  writeFileSync(checkpoint, damaged);
  redacted(() => open(), "ChecksumMismatch");
  renameSync(checkpoint, elsewhere);
  symlinkSync(elsewhere, checkpoint);
  redacted(() => writer.reload(), "LoadFailed");
});

unix("durable error codes, limit fields, and 28 MB claim ceiling match across bindings", t => {
  const CLAIM_MAX_BYTES = 28_000_035;
  const seed = new Text(1n, { exclusiveStation: 1 });
  seed.insert(0, "abc");
  const emptyDir = slot(t).directory;
  const small = { document: 1n, quotas: new Map([[0, 2], [1, 1]]), operationLimit: 2, maxRetained: 8 };
  const opts = { exclusiveStation: 0, maxCheckpointBytes: 1 << 20 };

  assert.throws(() => DurableText.create(emptyDir, { ...small, quotas: new Map() }, opts), { code: "RosterSize" });
  assert.throws(() => DurableText.create(emptyDir, { ...small, operationLimit: 1_000_001 }, opts), { code: "OperationLimit" });
  assert.throws(
    () => DurableText.create(emptyDir, { ...small, maxRetained: 2, base: seed.snapshot() }, opts),
    { code: "LimitExceeded", limit: 2, required: 3n },
  );
  assert.throws(
    () => DurableText.create(emptyDir, { ...small, document: 2n, base: seed.snapshot() }, opts),
    { code: "DocumentMismatch" },
  );
  assert.throws(() => DurableText.open(emptyDir, small, opts), { code: "MissingCheckpoint" });
  assert.throws(() => DurableText.open(join(emptyDir, "missing"), small, opts), { code: "OpenFailed" });
  assert.throws(() => DurableText.create(emptyDir, small, { ...opts, exclusiveStation: 9 }), { code: "NotEnrolled" });

  const liveDir = slot(t).directory;
  const writer = DurableText.create(liveDir, small, opts);
  t.after(() => writer.close());
  assert.throws(() => DurableText.create(liveDir, small, opts), { code: "AlreadyInitialized" });
  assert.throws(
    () => DurableText.open(liveDir, { ...small, quotas: new Map([[0, 3], [1, 1]]) }, opts),
    { code: "ManifestMismatch" },
  );

  // Exact 28 MB claim ceiling on DurableText.changesSince.
  assert.throws(() => writer.changesSince(new Uint8Array(CLAIM_MAX_BYTES)), { code: "InvalidFormat" });
  assert.throws(() => writer.changesSince(new Uint8Array(CLAIM_MAX_BYTES + 1)), RangeError);

  const v0 = writer.viewVersion();
  assert.throws(() => writer.insert(1, { document: 2n, station: 0, revision: 0n }, 0, "a"), { code: "ViewMismatch" });
  assert.throws(() => writer.insert(1, v0, 0, "abc"), { code: "QuotaExhausted" });

  const stale = DurableText.open(liveDir, small, opts);
  t.after(() => stale.close());
  assert.throws(() => writer.insert(2, v0, 0, "a"), { code: "OutOfOrder" });
  writer.insert(1, v0, 0, "a");
  const behind = DurableText.open(liveDir, small, opts);
  t.after(() => behind.close());
  assert.throws(() => stale.insert(1, v0, 0, "a"), { code: "Stale" });
  assert.throws(() => writer.insert(2, v0, 0, "b"), { code: "ViewChanged" });
  assert.throws(() => writer.insert(1, v0, 0, "b"), { code: "OperationReused" });
  writer.insert(2, writer.viewVersion(), 1, "b");
  assert.throws(() => writer.insert(3, writer.viewVersion(), 2, ""), { code: "JournalFull" });

  const overQuota = new Text(1n, { exclusiveStation: 1 }).insert(0, "ab");
  assert.throws(() => writer.receive(overQuota), { code: "QuotaExceeded" });
  const unenrolled = new Text(1n, { exclusiveStation: 9 }).insert(0, "a");
  assert.throws(() => writer.receive(unenrolled), { code: "NotEnrolled" });

  assert.throws(() => behind.receive(writer.snapshot()), { code: "WriterBehind", station: 0, held: 1n, incoming: 2n });
  assert.throws(() => behind.insert(2, behind.viewVersion(), 0, ""), { code: "Inactive" });

  writer.close();
  assert.throws(() => writer.text(), { code: "Closed" });
});

unix("GC and repeated-refusal soak keeps state, RSS, and file descriptors bounded", t => {
  const dir = slot(t).directory;
  const modulePath = createRequire(import.meta.url).resolve("rhapsode");
  const script = `
    const assert = require("node:assert/strict");
    const fs = require("node:fs");
    const {
      DurableText, MultiValueRegister, ObservedMap, ObservedSet, Text, peek,
    } = require(process.argv[1]);
    const dir = process.argv[2];
    const openFds = () => fs.readdirSync(fs.existsSync("/dev/fd") ? "/dev/fd" : "/proc/self/fd").length;
    const rssMib = () => Math.floor(process.memoryUsage.rss() / (1024 * 1024));

    const text = new Text(1n, { exclusiveStation: 1, maxRetained: 64 });
    const reg = new MultiValueRegister(1n, { exclusiveStation: 1 });
    const set = new ObservedSet(1n, { exclusiveStation: 1 });
    const map = new ObservedMap(1n, { exclusiveStation: 1 });
    const boundedMap = new ObservedMap(1n, {
      exclusiveStation: 2,
      limits: { maxStations: 1, maxRuns: 1, maxLive: 1, maxKeys: 1, maxVersions: 0 },
    });
    const textBefore = [text.snapshot(), text.claim()];
    const boundedBefore = [boundedMap.snapshot(), boundedMap.claim()];
    const manifest = {
      document: 1n, quotas: new Map([[0, 10_000], [1, 10_000]]), operationLimit: 500, maxRetained: 20_000,
    };
    const durable = DurableText.create(dir, manifest, { exclusiveStation: 0, maxCheckpointBytes: 4 << 20 });
    const badFrame = new Uint8Array(71);
    badFrame.set([0x52, 0x48, 0x41, 0x50, 1, 4, 1], 0);
    const otherSet = new ObservedSet(2n, { exclusiveStation: 3 }).snapshot();
    let op = 0;

    const encoder = new TextEncoder();
    function runRounds(count) {
      for (let i = 0; i < count; i++) {
        const k = encoder.encode("k" + (i % 8));
        const v = encoder.encode("v" + i);
        reg.assign(v);
        set.insert(k);
        map.put(k, v);
        const hdr = peek(map.snapshot());
        assert.equal(hdr.family, "map");
        assert.equal(hdr.kind, "snapshot");

        assert.throws(() => text.delete(0, 5), { code: "InvalidRange", start: 0, end: 5, length: 0 });
        assert.throws(() => text.insert(0, "x".repeat(65)), { code: "LimitExceeded", limit: 64, required: 65n });
        assert.throws(() => text.receive(badFrame), { code: "ChecksumMismatch" });
        assert.throws(() => set.receive(otherSet), { code: "ScopeMismatch" });
        assert.throws(() => boundedMap.put(k, v), { code: "LimitExceeded", resource: "versions", limit: 0, required: 1n });

        const view = durable.viewVersion();
        if (i % 10 === 0) durable.insert(++op, view, durable.length, "a");
        assert.throws(() => durable.insert(op + 1, { document: 2n, station: 0, revision: 0n }, 0, "b"), { code: "ViewMismatch" });
        assert.throws(() => durable.changesSince(badFrame), { code: "ChecksumMismatch" });

        if (i % 40 === 0) global.gc();
      }
      global.gc();
      return [rssMib(), openFds()];
    }

    try {
      const [beforeRss, beforeFds] = runRounds(40);
      const [afterRss, afterFds] = runRounds(400);
      assert.ok(afterRss - beforeRss <= 32, "RSS grew by " + (afterRss - beforeRss) + " MiB");
      assert.ok(afterFds - beforeFds <= 4, "FDs grew from " + beforeFds + " to " + afterFds);
      assert.deepEqual([text.snapshot(), text.claim()], textBefore);
      assert.deepEqual([boundedMap.snapshot(), boundedMap.claim()], boundedBefore);
      assert.equal(durable.length, 44);
      assert.equal(set.keys().length, 8);
      assert.equal(map.keys().length, 8);
    } finally {
      durable.close();
    }
  `;
  execFileSync(process.execPath, ["--expose-gc", "-e", script, modulePath, dir], { stdio: "inherit" });
});

test("durable handles non-zero byteOffset views and astral scalar boundaries cleanly", { skip: process.platform === "win32" }, t => {
  function paddedViews(bytes) {
    const prefix = 9;
    const raw = new Uint8Array(prefix + bytes.length + 5);
    raw.fill(0xcc, 0, prefix);
    raw.set(bytes, prefix);
    raw.fill(0xdd, prefix + bytes.length);
    return [
      raw.subarray(prefix, prefix + bytes.length),
      Buffer.from(raw).subarray(prefix, prefix + bytes.length),
    ];
  }

  const baseDoc = new Text(77n, { exclusiveStation: 10 });
  baseDoc.insert(0, "x");
  const [baseU8] = paddedViews(baseDoc.snapshot());
  assert.equal(baseU8.byteOffset, 9);

  const dir = mkdtempSync(join(tmpdir(), "rhapsode-node-edge-"));
  let writer;
  t.after(() => {
    writer?.close();
    rmSync(dir, { recursive: true, force: true });
  });
  const manifest = {
    document: 77n,
    quotas: new Map([[1, 32], [2, 32], [10, 0]]),
    operationLimit: 16,
    maxRetained: 128,
    base: baseU8,
  };
  writer = DurableText.create(dir, manifest, { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 });

  assert.equal(writer.text(), "x");
  // Astral scalar range boundaries in DurableText (surrogate pairs count as 1 scalar each).
  const v0 = writer.viewVersion();
  writer.insert(1, v0, 1, "a🌗b🦉c");
  assert.equal(writer.length, 6);
  const v1 = writer.viewVersion();
  writer.replace(2, v1, 2, 3, "🦀");
  assert.equal(writer.text(), "xa🦀b🦉c");
  const v2 = writer.viewVersion();
  writer.delete(3, v2, 3, 5);
  assert.equal(writer.text(), "xa🦀c");

  // Unpaired UTF-16 surrogates are rejected with TypeError without mutating revision or op IDs.
  const v3 = writer.viewVersion();
  for (const bad of ["\ud800", "\udc00", "a\ud800b"]) {
    assert.throws(() => writer.insert(4, v3, 1, bad), TypeError);
  }
  assert.deepEqual(writer.viewVersion(), v3);
  assert.equal(writer.text(), "xa🦀c");
  // Operation 4 remains unspent and commits cleanly after the rejected surrogate inputs.
  const r4 = writer.insert(4, v3, 1, "!");
  assert.equal(r4.operation, 4);
  assert.equal(writer.text(), "x!a🦀c");

  // Padded Uint8Array.subarray and Buffer.subarray views work for receive and changesSince.
  const peer = Text.restore(baseDoc.snapshot(), { exclusiveStation: 2 });
  const peerChg1 = peer.insert(1, "1");
  const peerChg2 = peer.insert(2, "2");
  const [chg1U8] = paddedViews(peerChg1);
  const [, chg2Buf] = paddedViews(peerChg2);
  assert.equal(writer.receive(chg1U8), true);
  assert.equal(writer.receive(chg2Buf), true);
  for (const claimView of paddedViews(peer.claim())) {
    assert.deepEqual(writer.changesSince(claimView), writer.changesSince(peer.claim()));
  }
});
