import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { Worker } from "node:worker_threads";
import { once } from "node:events";
import { createRequire } from "node:module";
import { Text } from "rhapsode";

const id = (1n << 128n) - 1n;
const options = exclusiveStation => ({ exclusiveStation });

test("text counts scalars, preserves NUL and normalization, and checks half-open ranges", () => {
  const doc = new Text(id, options(0));
  doc.insert(0, "a🌗e\u0301\0");
  assert.equal(doc.length, 5);
  doc.replace(1, 2, "🐺");
  assert.equal(doc.text(), "a🐺e\u0301\0");
  doc.delete(2, 4);
  assert.equal(doc.text(), "a🐺\0");
  const before = doc.snapshot();
  for (const value of ["\ud800", "\udc00", "a\ud800b", 3, null]) {
    assert.throws(() => doc.insert(0, value), TypeError);
  }
  assert.throws(() => doc.insert(0, "a".repeat(1_000_001)), RangeError);
  // The limit counts scalars, not UTF-16 units.
  assert.throws(() => new Text(id, { exclusiveStation: 1, maxRetained: 1 }).insert(0, "🦉".repeat(500_001)),
    { code: "ERR_RHAPSODE_CAPACITY" });
  assert.throws(() => doc.delete(3, 2), {
    code: "ERR_RHAPSODE_INVALID_RANGE", start: 3, end: 2, length: 3,
  });
  for (const start of [0.5, -1, NaN, Infinity, 2 ** 32]) {
    assert.throws(() => doc.replace(start, 0, "x"), RangeError);
  }
  assert.deepEqual(doc.snapshot(), before);
});

test("concurrent inserts survive observed removal, repeated snapshots and restoration", () => {
  const alice = new Text(id, options(1));
  alice.insert(0, "ab");
  const original = alice.snapshot();
  const bob = Text.restore(original, options(2));
  assert.equal(bob.document, id);
  alice.delete(0, 2);
  bob.insert(1, "c");
  const a = alice.snapshot();
  const b = bob.snapshot();
  alice.receive(b);
  bob.receive(a);
  alice.receive(b);
  bob.receive(original);
  assert.equal(alice.text(), "c");
  assert.deepEqual(alice.snapshot(), bob.snapshot());
  const resumed = Text.restore(alice.snapshot(), options(1));
  resumed.insert(1, "!");
  bob.receive(resumed.snapshot());
  assert.equal(bob.text(), "c!");
});

test("retained limit includes tombstones and a refused join is inert", () => {
  const a = new Text(id, { ...options(1), maxRetained: 2 });
  const b = new Text(id, options(2));
  a.insert(0, "ab");
  a.delete(0, 2);
  b.insert(0, "c");
  const before = a.snapshot();
  const capacity = { code: "ERR_RHAPSODE_CAPACITY", limit: 2, required: 3n };
  assert.throws(() => a.insert(0, "!"), capacity);
  assert.throws(() => a.receive(b.snapshot()), capacity);
  assert.deepEqual(a.snapshot(), before);
  const restored = Text.restore(before, { ...options(1), maxRetained: 3 });
  restored.receive(b.snapshot());
  assert.equal(restored.text(), "c");
});

test("malformed, foreign and writer-ahead snapshots refuse before publication", () => {
  const a = new Text(id, options(1));
  const b = new Text(id, options(1));
  b.insert(0, "x");
  const before = a.snapshot();
  const frame = b.snapshot();
  assert.throws(() => a.receive(frame), { code: "ERR_RHAPSODE_WRITER_AHEAD", held: 0n, incoming: 1n });
  assert.throws(() => a.receive(new Text(3n, options(2)).snapshot()), { code: "ERR_RHAPSODE_DOCUMENT_MISMATCH" });
  assert.throws(() => a.receive(frame.subarray(1)), { code: "ERR_RHAPSODE_WIRE" });
  frame[8] ^= 1;
  assert.throws(() => a.receive(frame), { code: "ERR_RHAPSODE_CHECKSUM_MISMATCH" });
  assert.throws(() => a.receive(new Uint8Array(new SharedArrayBuffer(4))), TypeError);
  assert.deepEqual(a.snapshot(), before);
});

test("a worker can restore and edit a transferred snapshot independently", async t => {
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

test("nonempty v1 frame preserves a non-BMP character and its dot", () => {
  const frame = Buffer.from(
    "52484150534e5001000102030405060708090a0b0c0d0e0f0000003c" +
    "010000000000000001101112130000000000000001000100000000000000000001000010111213" +
    "010000000110111213000000000000000100000000" +
    "000000011011121300000000000000010001f43a53f0ccee", "hex");
  const doc = Text.restore(frame, options(5));
  assert.equal(doc.document, 0x000102030405060708090a0b0c0d0e0fn);
  assert.equal(doc.text(), "🐺");
  assert.deepEqual(Buffer.from(doc.snapshot()), frame);
});

test("golden frames match every binding", () => {
  const path = new URL("../../tests/fixtures/text-v1.txt", import.meta.url);
  const golden = Object.fromEntries(readFileSync(path, "utf8").trimEnd().split(/\r?\n/)
    .filter(line => !line.startsWith("#")).map(line => line.split(" ")));
  const document = 0x000102030405060708090a0b0c0d0e0fn;
  const ada = new Text(document, options(0x10111213));
  const bea = new Text(document, options(7));
  const frames = { insert: ada.insert(0, "a🐺") };
  bea.receive(frames.insert);
  frames.replace = ada.replace(1, 2, "e\u0301");
  frames.concurrent = bea.insert(0, "☕ ");
  bea.receive(frames.replace);
  ada.receive(frames.concurrent);
  assert.equal(ada.text(), "☕ ae\u0301");
  assert.equal(bea.text(), ada.text());
  frames.claim = bea.claim();
  frames.current = ada.changesSince(frames.claim);
  frames["fresh-claim"] = new Text(document, options(0)).claim();
  frames.history = ada.changesSince(frames["fresh-claim"]);
  frames.snapshot = ada.snapshot();
  const actual = Object.entries(frames).map(([name, frame]) => [name, Buffer.from(frame).toString("hex")]);
  assert.deepEqual(Object.fromEntries(actual), golden);
});

test("early changes are refused until a claim fetches their history", () => {
  const ada = new Text(id, options(1));
  const bea = new Text(id, options(2));
  ada.insert(0, "ab");
  const late = ada.delete(0, 1);
  const before = bea.snapshot();
  assert.throws(() => bea.receive(late), { code: "ERR_RHAPSODE_PREMATURE", station: 1, counter: 1n });
  assert.deepEqual(bea.snapshot(), before);
  bea.receive(ada.changesSince(bea.claim()));
  bea.receive(late);
  assert.equal(bea.text(), "b");
  assert.deepEqual(bea.snapshot(), ada.snapshot());
});

test("claims and changes are distinct checked frames", () => {
  const doc = new Text(id, options(1));
  const change = doc.insert(0, "x");
  const claim = doc.claim();
  const before = doc.snapshot();
  const small = new Text(id, { ...options(2), maxRetained: 0 });
  const flip = frame => frame.with(frame.length - 1, frame.at(-1) ^ 1);
  for (const [call, kind] of [
    [() => doc.receive(claim), "WIRE"],
    [() => doc.changesSince(change), "WIRE"],
    [() => doc.changesSince(before), "WIRE"],
    [() => doc.changesSince(new Text(3n, options(1)).claim()), "DOCUMENT_MISMATCH"],
    [() => doc.changesSince(flip(claim)), "CHECKSUM_MISMATCH"],
    [() => doc.receive(flip(change)), "CHECKSUM_MISMATCH"],
    [() => small.changesSince(before), "WIRE"],
    [() => small.changesSince(claim), "CAPACITY"],
    [() => small.receive(change), "CAPACITY"],
  ]) assert.throws(call, { code: "ERR_RHAPSODE_" + kind });
  assert.throws(() => doc.changesSince(new Uint8Array(new SharedArrayBuffer(4))), TypeError);
  assert.deepEqual(doc.snapshot(), before);
});
