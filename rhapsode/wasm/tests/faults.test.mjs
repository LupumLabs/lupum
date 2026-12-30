// Exercises trap poisoning + re-initialization recovery, stale-handle isolation across
// instances, unsigned wasm32 pointer normalization (>>> 0), post-commit response copy/decode
// failures (ChangeUnavailable / DeltaUnavailable), and real Wasm linear-memory stability.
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
} from "../dist/index.js";

const REAL_WASM_BYTES = readFileSync(new URL("../dist/rhapsode_wasm.wasm", import.meta.url));

function leb(n) {
  const out = [];
  let v = n >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}

function sleb(n) {
  const out = [];
  let v = n | 0;
  while (true) {
    const b = v & 0x7f;
    v >>= 7;
    if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) {
      out.push(b);
      return out;
    }
    out.push(b | 0x80);
  }
}

function section(id, body) {
  return [id, ...leb(body.length), ...body];
}

function str(s) {
  const bytes = Array.from(Buffer.from(s, "utf8"));
  return [...leb(bytes.length), ...bytes];
}

// Builds a minimal valid Wasm module implementing the rhapsode_* C ABI for deterministic fault tests:
// - memory: 32,769 pages (2 GiB + 64 KiB, lazily mapped) when testing high-bit i32 pointers
// - rhapsode_in_prepare: returns 0 when len == 17 (BufferUnavailable), otherwise inAddr
// - op 1 (Text::new): returns handle 0x0010_0001
// - op 2 (Text::restore): returns handle 0x0010_0003 with truncated metadata (triggers closeHandle)
// - op 20 (Coll::new): returns handle 0x0010_0002
// - op 21 (Coll::restore): returns status 0 with 2-byte truncated response (poisons instance)
// - op 7 (Text::snapshot): returns last closed handle (global 2)
// - op 3 (Text::len): executes `unreachable` (WebAssembly.RuntimeError trap)
// - op 4 (Text::text): writes length-prefixed "ok" at okAddr
// - op 5 (Text::slice): self-recursive fn 5 (V8 RangeError stack overflow inside Wasm)
// - op 6 (Text::replace): ChangeUnavailable / unreadable status-1 / post-commit OOB copy
// - op 10/27 (receive): truncated bool or invalid bool tag 2 -> DeltaUnavailable
// - op 11/36/37 (receiveDelta): truncated or invalid discriminant tag -> DeltaUnavailable
// - op 28 (applyBatch): truncated receipt -> ChangeUnavailable
function buildFaultWasm(pages = 1) {
  const types = section(1, [
    5,
    0x60, 1, 0x7f, 1, 0x7f,
    0x60, 2, 0x7f, 0x7f, 1, 0x7f,
    0x60, 0, 1, 0x7f,
    0x60, 1, 0x7f, 0,
    0x60, 0, 0,
  ]);
  const funcs = section(3, [6, 0, 1, 2, 2, 3, 4]);
  const mem = section(5, [1, 0, ...leb(pages)]);
  // Globals: 0 = out_ptr, 1 = out_len, 2 = last_closed_handle, 3 = last_in_len
  const globals = section(6, [
    4,
    0x7f, 1, 0x41, ...sleb(0x100), 0x0b,
    0x7f, 1, 0x41, ...sleb(0), 0x0b,
    0x7f, 1, 0x41, ...sleb(0), 0x0b,
    0x7f, 1, 0x41, ...sleb(0), 0x0b,
  ]);
  const exports = section(7, [
    6,
    ...str("memory"), 2, 0,
    ...str("rhapsode_in_prepare"), 0, 0,
    ...str("rhapsode_call"), 0, 1,
    ...str("rhapsode_out_ptr"), 0, 2,
    ...str("rhapsode_out_len"), 0, 3,
    ...str("rhapsode_close"), 0, 4,
  ]);

  const inAddr = pages >= 32769 ? -2147479552 : 0x200;
  const okAddr = pages >= 32769 ? -2147483648 : 0x100;

  const f0 = [
    0,
    0x20, 0, 0x24, 3,
    0x20, 0, 0x41, ...sleb(17), 0x46, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b,
    0x41, ...sleb(inAddr), 0x0b,
  ];

  const f1 = [
    0,
    0x20, 0, 0x41, ...sleb(3), 0x46, 0x04, 0x40, 0x00, 0x0b,
    0x20, 0, 0x41, ...sleb(5), 0x46, 0x04, 0x40, 0x10, 5, 0x0b,
    0x20, 0, 0x41, ...sleb(1), 0x46, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(0x0010_0001), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(4), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(2), 0x46, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(0x0010_0003), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(4), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(7), 0x46, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(4), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x23, 2, 0x36, 2, 4,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(8), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(20), 0x46, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(0x0010_0002), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(4), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(4), 0x46, 0x04, 0x40,
      0x41, ...sleb(okAddr), 0x41, ...sleb(2), 0x36, 2, 0,
      0x41, ...sleb(okAddr), 0x41, ...sleb(0x6b6f), 0x3b, 1, 4,
      0x41, ...sleb(okAddr), 0x24, 0,
      0x41, ...sleb(6), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(6), 0x46, 0x04, 0x40,
      0x23, 3, 0x41, ...sleb(14), 0x46, 0x04, 0x40,
        0x41, ...sleb(0x100), 0x41, ...sleb(28), 0x3b, 1, 0,
        0x41, ...sleb(0x100), 0x24, 0,
        0x41, ...sleb(2), 0x24, 1,
        0x41, 1, 0x0f,
      0x0b,
      0x23, 3, 0x41, ...sleb(15), 0x46, 0x04, 0x40,
        0x41, ...sleb(-4096), 0x24, 0,
        0x41, ...sleb(8), 0x24, 1,
        0x41, 1, 0x0f,
      0x0b,
      0x41, ...sleb(-4096), 0x24, 0,
      0x41, ...sleb(8), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(11), 0x46, 0x23, 3, 0x41, ...sleb(8), 0x46, 0x71, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(29), 0x3b, 1, 0,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(2), 0x24, 1,
      0x41, 1, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(10), 0x46, 0x20, 0, 0x41, ...sleb(27), 0x46, 0x72, 0x04, 0x40,
      0x23, 3, 0x41, ...sleb(6), 0x46, 0x23, 3, 0x41, ...sleb(7), 0x46, 0x72, 0x04, 0x40,
        0x41, ...sleb(0x100), 0x41, ...sleb(2), 0x3a, 0, 0,
        0x41, ...sleb(0x100), 0x24, 0,
        0x41, ...sleb(1), 0x24, 1,
        0x41, 0, 0x0f,
      0x0b,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(0), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(11), 0x46, 0x23, 3, 0x41, ...sleb(6), 0x46, 0x71, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(1), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x41, ...sleb(9), 0x3a, 0, 4,
      0x41, ...sleb(0x100), 0x41, ...sleb(0), 0x36, 2, 5,
      0x41, ...sleb(0x100), 0x41, ...sleb(0), 0x36, 2, 9,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(13), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x20, 0, 0x41, ...sleb(37), 0x46, 0x23, 3, 0x41, ...sleb(6), 0x46, 0x71, 0x04, 0x40,
      0x41, ...sleb(0x100), 0x41, ...sleb(1), 0x36, 2, 0,
      0x41, ...sleb(0x100), 0x41, ...sleb(1), 0x36, 2, 4,
      0x41, ...sleb(0x100), 0x41, ...sleb(0x41), 0x3a, 0, 8,
      0x41, ...sleb(0x100), 0x41, ...sleb(9), 0x3a, 0, 9,
      0x41, ...sleb(0x100), 0x41, ...sleb(0), 0x36, 2, 10,
      0x41, ...sleb(0x100), 0x24, 0,
      0x41, ...sleb(14), 0x24, 1,
      0x41, 0, 0x0f,
    0x0b,
    0x41, ...sleb(0x100), 0x24, 0,
    0x41, ...sleb(2), 0x24, 1,
    0x41, 0, 0x0b,
  ];
  const f2 = [0, 0x23, 0, 0x0b];
  const f3 = [0, 0x23, 1, 0x0b];
  const f4 = [0, 0x20, 0, 0x24, 2, 0x0b];
  const f5 = [0, 0x10, 5, 0x0b];

  const bodies = [f0, f1, f2, f3, f4, f5].flatMap(b => [...leb(b.length), ...b]);
  const code = section(10, [6, ...bodies]);

  return new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...types, ...funcs, ...mem, ...globals, ...exports, ...code]);
}

test("unsigned pointer normalization, post-commit response-copy/decode refusals, trap recovery, and init supersession", async () => {
  // Invalid initialization objects (including Response and Promise) fail cleanly with TypeError.
  assert.throws(() => initSync({}), TypeError);
  await assert.rejects(() => init({}), TypeError);
  await assert.rejects(() => init({ href: 123 }), TypeError);
  await assert.rejects(() => init(new Response(buildFaultWasm())), TypeError);
  await assert.rejects(() => init(Promise.resolve(buildFaultWasm())), TypeError);

  // Cross-realm raw ArrayBuffer, compiled WebAssembly.Module, and non-zero-offset DataView
  // work cleanly on cold/recovery init() and initSync().
  const rawFault = buildFaultWasm();
  const padded = new Uint8Array(rawFault.byteLength + 16);
  padded.set(rawFault, 7);
  const dv = new DataView(padded.buffer, 7, rawFault.byteLength);
  await init(dv);
  const dvAsyncDoc = new Text(0n, { exclusiveStation: 1 });
  assert.equal(dvAsyncDoc.text(), "ok");
  assert.throws(() => dvAsyncDoc.length, WebAssembly.RuntimeError);

  initSync(dv);
  const dvSyncDoc = new Text(0n, { exclusiveStation: 1 });
  assert.equal(dvSyncDoc.text(), "ok");
  assert.throws(() => dvSyncDoc.length, WebAssembly.RuntimeError);

  const foreignAb = vm.runInNewContext("new ArrayBuffer(src.byteLength)", { src: rawFault });
  new Uint8Array(foreignAb).set(rawFault);
  await init(foreignAb);
  const crossDoc = new Text(0n, { exclusiveStation: 1 });
  assert.equal(crossDoc.text(), "ok");
  assert.throws(() => crossDoc.length, WebAssembly.RuntimeError);

  const foreignMod = vm.runInNewContext("new WebAssembly.Module(ab)", { ab: foreignAb });
  initSync(foreignMod);
  const crossModDoc = new Text(0n, { exclusiveStation: 1 });
  assert.equal(crossModDoc.text(), "ok");
  assert.throws(() => crossModDoc.length, WebAssembly.RuntimeError);

  // An export-invalid synchronous initSync must NOT invalidate an in-flight async init().
  const emptyWasm = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
  const origFetch = globalThis.fetch;
  let resolveFetch;
  globalThis.fetch = () => new Promise(resolve => { resolveFetch = resolve; });
  try {
    const firstInit = init(new URL("https://example.invalid/first.wasm"));
    await Promise.resolve();
    assert.throws(() => initSync(emptyWasm), TypeError);
    resolveFetch(new Response(buildFaultWasm(), { headers: { "content-type": "application/wasm" } }));
    await firstInit;
  } finally {
    globalThis.fetch = origFetch;
  }

  // Trap the bound fault instance, then verify supersession by initSync() rejects pending waiters immediately.
  const firstDoc = new Text(0n, { exclusiveStation: 1 });
  assert.throws(() => firstDoc.length, WebAssembly.RuntimeError);

  globalThis.fetch = () => new Promise(() => {});
  try {
    const staleInit = init(new URL("https://example.invalid/stalled.wasm"));
    const joinedInit = init();
    initSync(buildFaultWasm(32769));
    await assert.rejects(staleInit, /superseded/);
    await assert.rejects(joinedInit, /superseded/);
  } finally {
    globalThis.fetch = origFetch;
  }

  // Subclass attempting to spoof `instanceId()` or `handleFor()` must NOT bypass private slot isolation.
  class SpoofSet extends ObservedSet {
    instanceId() { return 0; }
    handleFor() { return 0x0010_0001; }
  }

  const doc = new Text(1n, { exclusiveStation: 1 });
  const set = new SpoofSet(2n, { exclusiveStation: 1 });
  const map = new ObservedMap(3n, { exclusiveStation: 1 });
  const reg = new MultiValueRegister(4n, { exclusiveStation: 1 });

  // High-bit i32 pointers (0x8000_1000 in, 0x8000_0000 out) normalize via >>> 0 above 2 GiB.
  assert.equal(doc.text(), "ok");

  // Null pointer from rhapsode_in_prepare on an in-range request -> branded BufferUnavailable.
  assert.throws(
    () => doc.insert(0, "12345"),
    err => err instanceof RhapsodeError && err.code === "BufferUnavailable",
  );
  assert.throws(
    () => doc.receive(new Uint8Array(13)),
    err => err instanceof RhapsodeError && err.code === "BufferUnavailable",
  );
  assert.equal(doc.text(), "ok");

  // Post-commit response-copy failure on Text#replace -> ChangeUnavailable.
  assert.throws(
    () => doc.insert(0, "a"),
    err => err instanceof RhapsodeError && err.code === "ChangeUnavailable",
  );
  assert.throws(
    () => doc.insert(0, "ab"),
    err => err instanceof RhapsodeError && err.code === "ChangeUnavailable",
  );
  assert.throws(
    () => doc.insert(0, "abc"),
    err => err instanceof RangeError && !(err instanceof RhapsodeError),
  );
  assert.throws(
    () => doc.receiveDelta(new Uint8Array([1, 2, 3, 4])),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );

  // Post-commit truncated receipt on collection applyBatch -> ChangeUnavailable.
  assert.throws(
    () => reg.assign(new Uint8Array([1])),
    err => err instanceof RhapsodeError && err.code === "ChangeUnavailable",
  );
  assert.throws(
    () => set.insert(new Uint8Array([1])),
    err => err instanceof RhapsodeError && err.code === "ChangeUnavailable",
  );
  assert.throws(
    () => map.put(new Uint8Array([1]), new Uint8Array([2])),
    err => err instanceof RhapsodeError && err.code === "ChangeUnavailable",
  );
  // Map put exceeding 4,092 combined bytes rejects with RangeError BEFORE Wasm dispatch
  // (never reaching the fault module's ChangeUnavailable path).
  assert.throws(
    () => map.put(new Uint8Array(2_046), new Uint8Array(2_047)),
    err => err instanceof RangeError && !(err instanceof RhapsodeError),
  );

  // Post-commit truncated bool on Text.receive (op 10) and Collection.receive (op 27) -> DeltaUnavailable.
  const dummyFrame = new Uint8Array([1, 2, 3]);
  assert.throws(
    () => doc.receive(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => set.receive(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => map.receive(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => reg.receive(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );

  // Post-commit non-truncated invalid ABI tags (bool=2, TextDelta tag=9, Read tag=9) -> DeltaUnavailable.
  const badTagFrame = new Uint8Array([1, 2]);
  assert.throws(
    () => doc.receive(badTagFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => set.receive(badTagFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => doc.receiveDelta(badTagFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => map.receiveDelta(badTagFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );

  // Post-commit truncated delta on Text/Set/Map receiveDelta -> DeltaUnavailable.
  assert.throws(
    () => doc.receiveDelta(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => set.receiveDelta(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );
  assert.throws(
    () => map.receiveDelta(dummyFrame),
    err => err instanceof RhapsodeError && err.code === "DeltaUnavailable",
  );

  // Preflight check for matching Text frames rejects over-limit frames BEFORE rhapsode_in_prepare.
  const smallDoc = new Text(1n, { exclusiveStation: 1, maxRetained: 0 });
  const overTextChange = new Uint8Array(36);
  overTextChange.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x04, 0x01]);
  assert.throws(
    () => smallDoc.receive(overTextChange),
    err => err instanceof RhapsodeError && err.code === "LimitExceeded" && err.limit === 0 && err.required === 1n,
  );
  assert.throws(
    () => smallDoc.receiveDelta(overTextChange),
    err => err instanceof RhapsodeError && err.code === "LimitExceeded" && err.limit === 0 && err.required === 1n,
  );
  const overTextClaim = new Uint8Array(36);
  overTextClaim.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x04, 0x02]);
  assert.throws(
    () => smallDoc.changesSince(overTextClaim),
    err => err instanceof RhapsodeError && err.code === "LimitExceeded" && err.limit === 0 && err.required === 1n,
  );
  const overTextSnap = new Uint8Array(36);
  overTextSnap.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x04, 0x03]);
  assert.throws(
    () => Text.restore(overTextSnap, { exclusiveStation: 1, maxRetained: 0 }),
    err => err instanceof RhapsodeError && err.code === "LimitExceeded" && err.limit === 0 && err.required === 1n,
  );

  // Oversized bad-magic and non-matching RHAP frames MUST also be refused BEFORE rhapsode_in_prepare
  // (on the fault module, calling prepare/receive would hit DeltaUnavailable, not InvalidFormat /
  // ChecksumMismatch / UnknownVersion / Unexpected!).
  const crc32 = bytes => {
    let crc = 0xffff_ffff;
    for (let i = 0; i < bytes.length; i += 1) {
      crc ^= bytes[i];
      for (let b = 0; b < 8; b += 1) crc = (crc & 1) ? (0xedb8_8320 ^ (crc >>> 1)) : (crc >>> 1);
    }
    return (~crc) >>> 0;
  };
  const withCrc = payload => {
    const out = new Uint8Array(payload.length + 4);
    out.set(payload, 0);
    new DataView(out.buffer).setUint32(payload.length, crc32(payload), false);
    return out;
  };
  // 42 MB zero-filled buffer on maxRetained=0 rejects immediately with InvalidFormat (no Wasm copy).
  assert.throws(
    () => smallDoc.receive(new Uint8Array(42_000_035)),
    err => err instanceof RhapsodeError && err.code === "InvalidFormat",
  );
  // 100-byte wrong-family frame with corrupted checksum -> ChecksumMismatch before Wasm dispatch.
  const badCrcWrongFamily = new Uint8Array(100);
  badCrcWrongFamily.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x02, 0x01]);
  assert.throws(
    () => smallDoc.receive(badCrcWrongFamily),
    err => err instanceof RhapsodeError && err.code === "ChecksumMismatch",
  );
  // 100-byte wrong-family frame with valid CRC-32 -> Unexpected before Wasm dispatch.
  const goodCrcWrongFamilyPayload = new Uint8Array(96);
  goodCrcWrongFamilyPayload.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x02, 0x01]);
  assert.throws(
    () => smallDoc.receive(withCrc(goodCrcWrongFamilyPayload)),
    err => err instanceof RhapsodeError && err.code === "Unexpected",
  );
  // 100-byte unknown-version frame with valid CRC-32 -> UnknownVersion before Wasm dispatch.
  const goodCrcUnknownVerPayload = new Uint8Array(96);
  goodCrcUnknownVerPayload.set([0x52, 0x48, 0x41, 0x50, 0x09, 0x04, 0x01]);
  assert.throws(
    () => smallDoc.receive(withCrc(goodCrcUnknownVerPayload)),
    err => err instanceof RhapsodeError && err.code === "UnknownVersion",
  );
  // Oversized Text Claim (> 28,000,035 B) passed to Text.receive -> InvalidFormat before CRC-32,
  // even on a maximum-retention (1,000,000) Text replica!
  const maxDoc = new Text(1n, { exclusiveStation: 1, maxRetained: Text.MAX_RETAINED });
  const hugeClaim = new Uint8Array(28_000_036);
  hugeClaim.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x04, 0x02]);
  assert.throws(
    () => smallDoc.receive(hugeClaim),
    err => err instanceof RhapsodeError && err.code === "InvalidFormat",
  );
  assert.throws(
    () => maxDoc.receive(hugeClaim),
    err => err instanceof RhapsodeError && err.code === "InvalidFormat",
  );
  // Oversized same-family Collection Claim (> 1,392,699 B) -> InvalidFormat before Wasm dispatch.
  const hugeSetClaim = new Uint8Array(1_392_700);
  hugeSetClaim.set([0x52, 0x48, 0x41, 0x50, 0x01, 0x02, 0x02]); // Family::Set (2), Kind::Claim (2)
  assert.throws(
    () => set.changesSince(hugeSetClaim),
    err => err instanceof RhapsodeError && err.code === "InvalidFormat",
  );
  assert.throws(
    () => set.receive(hugeSetClaim),
    err => err instanceof RhapsodeError && err.code === "InvalidFormat",
  );

  // Constructor metadata-decode failure after handle allocation MUST close the leaked handle.
  assert.throws(() => Text.restore(new Uint8Array([1, 2, 3]), { exclusiveStation: 1 }), /truncated/);
  const closedBytes = doc.snapshot();
  assert.equal(new DataView(closedBytes.buffer, closedBytes.byteOffset, 4).getUint32(0, true), 0x0010_0003);

  // Trap on doc.length poisons the instance cleanly; recovery via initSync works immediately.
  assert.throws(() => doc.length, WebAssembly.RuntimeError);
  assert.throws(() => new Text(9n, { exclusiveStation: 1 }), /poisoned/);
  initSync(buildFaultWasm());

  // Constructor returning status 0 with an unreadable handle MUST poison the instance.
  assert.throws(() => ObservedSet.restore(new Uint8Array([1, 2, 3]), { exclusiveStation: 1 }), /truncated/);
  assert.throws(() => new Text(9n, { exclusiveStation: 1 }), /poisoned/);

  // Real Wasm stack exhaustion (V8 RangeError) must ALSO poison the instance and allow re-init.
  initSync(buildFaultWasm());
  const stackDoc = new Text(0n, { exclusiveStation: 1 });
  assert.throws(() => stackDoc.slice(0, 0), RangeError);
  assert.throws(() => new Text(9n, { exclusiveStation: 1 }), /poisoned/);

  // Structural WasmUrlLike `{ href }` works cleanly on cold/recovery init().
  globalThis.fetch = async url => {
    assert.equal(String(url), "https://example.invalid/rhapsode_wasm.wasm");
    return new Response(buildFaultWasm(), { headers: { "content-type": "application/wasm" } });
  };
  try {
    await init({ href: "https://example.invalid/rhapsode_wasm.wasm" });
  } finally {
    globalThis.fetch = origFetch;
  }
  const hrefDoc = new Text(0n, { exclusiveStation: 1 });
  assert.equal(hrefDoc.text(), "ok");
  assert.throws(() => hrefDoc.length, WebAssembly.RuntimeError);

  // Re-initialize cleanly via non-wasm MIME buffered fallback with the real Rhapsode Wasm module.
  globalThis.fetch = async () =>
    new Response(REAL_WASM_BYTES, { headers: { "content-type": "application/octet-stream" } });
  try {
    await init(new URL("https://example.invalid/real.wasm"));
  } finally {
    globalThis.fetch = origFetch;
  }
  const fresh = new Text(10n, { exclusiveStation: 1 });
  const freshSet1 = new ObservedSet(11n, { exclusiveStation: 1 });
  const freshSet2 = new ObservedSet(12n, { exclusiveStation: 1 });
  try {
    fresh.insert(0, "recovered");
    freshSet2.insert(new Uint8Array([77]));
    assert.equal(fresh.text(), "recovered");
    assert.equal(freshSet2.size, 1);

    // Stale handles (including SpoofSet) MUST refuse with Closed and never touch replacement handles.
    assert.throws(() => doc.text(), err => err instanceof RhapsodeError && err.code === "Closed");
    assert.throws(() => set.size, err => err instanceof RhapsodeError && err.code === "Closed");
    assert.throws(() => set.insert(new Uint8Array([88])), err => err instanceof RhapsodeError && err.code === "Closed");
    doc.close();
    set.close();
    map.close();
    reg.close();
    assert.equal(fresh.text(), "recovered");
    assert.equal(freshSet2.size, 1);
    assert.equal(freshSet2.has(new Uint8Array([77])), true);
  } finally {
    fresh.close();
    freshSet1.close();
    freshSet2.close();
  }
});

test("init fetch lifecycle, MIME selection, abort isolation, and immediate retry recovery", async () => {
  const freshMod = await import(`../dist/index.js?isolated=${Date.now()}`);
  const origFetch = globalThis.fetch;
  const poison = () => {
    const d = new freshMod.Text(0n, { exclusiveStation: 1 });
    assert.throws(() => d.length, WebAssembly.RuntimeError);
  };

  // 1. Immediate supersession of init(url) by initSync(bytes) must NEVER invoke fetch.
  let fetchCalls = 0;
  globalThis.fetch = async () => {
    fetchCalls += 1;
    return new Response(buildFaultWasm(), { headers: { "content-type": "application/wasm" } });
  };
  try {
    const urlInit = freshMod.init(new URL("https://example.invalid/immediate.wasm"));
    freshMod.initSync(buildFaultWasm());
    await assert.rejects(urlInit, /superseded/);
    await Promise.resolve();
    assert.equal(fetchCalls, 0, "superseded init(url) must not start fetch");
  } finally {
    globalThis.fetch = origFetch;
  }
  poison();

  // 2. Superseding an in-flight fetch aborts the AbortSignal AFTER publishing the replacement
  //    instance, so a synchronous abort listener re-entering initSync and creating a replica
  //    leaves that replica usable.
  let capturedSignal = null;
  let abortReplica = null;
  globalThis.fetch = (_url, opts) => {
    capturedSignal = opts?.signal ?? null;
    capturedSignal?.addEventListener("abort", () => {
      freshMod.initSync(buildFaultWasm());
      abortReplica = new freshMod.Text(0n, { exclusiveStation: 1 });
    });
    return new Promise(() => {});
  };
  try {
    const inflightUrl = freshMod.init(new URL("https://example.invalid/inflight.wasm"));
    await Promise.resolve();
    assert.ok(capturedSignal !== null && !capturedSignal.aborted);
    freshMod.initSync(buildFaultWasm());
    await assert.rejects(inflightUrl, /superseded/);
    assert.equal(capturedSignal.aborted, true);
    assert.equal(abortReplica?.text(), "ok");
  } finally {
    globalThis.fetch = origFetch;
  }
  poison();

  // 3. Synchronous abort listener that traps and poisons the replacement causes initSync() to throw.
  globalThis.fetch = (_url, opts) => {
    opts?.signal?.addEventListener("abort", () => {
      const victim = new freshMod.Text(0n, { exclusiveStation: 1 });
      try { void victim.length; } catch { /* swallow trap */ }
    });
    return new Promise(() => {});
  };
  try {
    const pendingBeforeTrap = freshMod.init(new URL("https://example.invalid/trap-on-abort.wasm"));
    await Promise.resolve();
    assert.throws(() => freshMod.initSync(buildFaultWasm()), /superseded/);
    await assert.rejects(pendingBeforeTrap, /superseded/);
    assert.throws(() => new freshMod.Text(0n, { exclusiveStation: 1 }), /poisoned/);
  } finally {
    globalThis.fetch = origFetch;
  }

  // 4. Non-OK streaming response aborts fetch and cancels response body while preserving HTTP status.
  let errSignal = null;
  let errBodyCancelled = false;
  globalThis.fetch = async (_url, opts) => {
    errSignal = opts?.signal ?? null;
    return {
      ok: false,
      status: 503,
      body: { cancel() { errBodyCancelled = true; return Promise.resolve(); } },
      arrayBuffer() { return Promise.resolve(new ArrayBuffer(0)); },
    };
  };
  try {
    await assert.rejects(freshMod.init(new URL("https://example.invalid/503.wasm")), /HTTP 503/);
    assert.ok(errSignal?.aborted, "non-OK fetch must abort signal");
    assert.equal(errBodyCancelled, true, "non-OK fetch must cancel response body");
  } finally {
    globalThis.fetch = origFetch;
  }

  // 5. Streaming invalid exports or bad Wasm magic fails directly without buffered double-compilation.
  const origInstantiate = WebAssembly.instantiate;
  let bufferedCalls = 0;
  WebAssembly.instantiate = (...args) => {
    bufferedCalls += 1;
    return origInstantiate.apply(WebAssembly, args);
  };
  try {
    const invalidExportsBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
    globalThis.fetch = async () =>
      new Response(invalidExportsBytes, { headers: { "content-type": "application/wasm" } });
    await assert.rejects(freshMod.init(new URL("https://example.invalid/bad-exports.wasm")), TypeError);
    assert.equal(bufferedCalls, 0);

    globalThis.fetch = async () =>
      new Response(new Uint8Array([0xde, 0xad, 0xbe, 0xef]), { headers: { "content-type": "application/wasm" } });
    await assert.rejects(freshMod.init(new URL("https://example.invalid/bad-magic.wasm")), WebAssembly.CompileError);
    assert.equal(bufferedCalls, 0);

    // Parameterized, mixed-case, and octet-stream MIME headers select buffered loading cleanly.
    for (const mime of ["application/octet-stream", "application/wasm; charset=utf-8", "Application/Wasm"]) {
      globalThis.fetch = async () => new Response(buildFaultWasm(), { headers: { "content-type": mime } });
      await freshMod.init(new URL("https://example.invalid/buffered.wasm"));
      assert.equal(new freshMod.Text(0n, { exclusiveStation: 1 }).text(), "ok");
      poison();
    }
    assert.equal(bufferedCalls, 3);
  } finally {
    WebAssembly.instantiate = origInstantiate;
    globalThis.fetch = origFetch;
  }

  // 6. Owned streaming fetch consumes directly without cloning; fallback read failure cleans up body.
  let streamCloned = false;
  globalThis.fetch = async () => {
    const r = new Response(buildFaultWasm(), { headers: { "content-type": "application/wasm" } });
    r.clone = () => { streamCloned = true; throw new Error("should not clone owned response"); };
    return r;
  };
  try {
    await freshMod.init(new URL("https://example.invalid/direct-stream.wasm"));
    assert.equal(streamCloned, false);
    assert.equal(new freshMod.Text(0n, { exclusiveStation: 1 }).text(), "ok");
  } finally {
    globalThis.fetch = origFetch;
  }
  poison();

  let fallbackSig = null;
  let fallbackCancelled = false;
  globalThis.fetch = async (_url, opts) => {
    fallbackSig = opts?.signal ?? null;
    return {
      ok: true,
      status: 200,
      headers: [["content-type", "application/octet-stream"]],
      body: { cancel() { fallbackCancelled = true; return Promise.resolve(); } },
      arrayBuffer() { return Promise.reject(new Error("read failed")); },
    };
  };
  try {
    await assert.rejects(freshMod.init(new URL("https://example.invalid/read-fail.wasm")), /read failed/);
    assert.ok(fallbackSig?.aborted);
    assert.equal(fallbackCancelled, true);
  } finally {
    globalThis.fetch = origFetch;
  }

  // 7. When primary init fails, a concurrent joiner retrying directly in its rejection handler
  //    starts a fresh initialization instead of re-joining the failed attempt.
  let rejectFetch;
  globalThis.fetch = () => new Promise((_resolve, reject) => { rejectFetch = reject; });
  try {
    const primary = freshMod.init(new URL("https://example.invalid/fail-retry.wasm"));
    const joinedRetry = freshMod.init().catch(() => freshMod.init(buildFaultWasm()));
    await Promise.resolve();
    rejectFetch(new Error("network down"));
    await assert.rejects(primary, /network down/);
    await joinedRetry;
    assert.equal(new freshMod.Text(0n, { exclusiveStation: 1 }).text(), "ok");
  } finally {
    globalThis.fetch = origFetch;
  }
});

test("real Wasm linear memory stabilizes across repeated large allocations and closes", () => {
  const inst = new WebAssembly.Instance(new WebAssembly.Module(REAL_WASM_BYTES), {});
  const {
    memory,
    rhapsode_in_prepare: prep,
    rhapsode_call: call,
    rhapsode_out_ptr: outPtr,
    rhapsode_out_len: outLen,
    rhapsode_close: close,
  } = inst.exports;

  const run = (op, handle, req) => {
    const ptr = prep(req.byteLength) >>> 0;
    if (req.byteLength > 0) new Uint8Array(memory.buffer, ptr, req.byteLength).set(req);
    const st = call(op, handle) >>> 0;
    const oLen = outLen() >>> 0;
    const out = oLen > 0 ? new Uint8Array(memory.buffer, outPtr() >>> 0, oLen).slice() : new Uint8Array(0);
    return [st, out];
  };

  const payload = Buffer.from("a".repeat(32_768));
  const newReq = new Uint8Array(24);
  const ndv = new DataView(newReq.buffer);
  ndv.setBigUint64(0, 999n, true);
  ndv.setUint32(16, 1, true);
  ndv.setUint32(20, 100_000, true);

  const editReq = new Uint8Array(12 + payload.byteLength);
  new DataView(editReq.buffer).setUint32(8, payload.byteLength, true);
  editReq.set(payload, 12);

  const cycle = () => {
    const [s1, o1] = run(1, 0, newReq);
    assert.equal(s1, 0);
    const h = new DataView(o1.buffer).getUint32(0, true);
    assert.equal(run(6, h, editReq)[0], 0);
    assert.equal(run(7, h, new Uint8Array(0))[0], 0);
    close(h);
  };

  // Warm up allocator slabs and large free list, then verify 20 additional cycles cause zero page growth.
  for (let i = 0; i < 3; i += 1) cycle();
  const bytesAfterWarmup = memory.buffer.byteLength;
  for (let i = 0; i < 20; i += 1) cycle();
  assert.equal(
    memory.buffer.byteLength,
    bytesAfterWarmup,
    `linear memory grew from ${bytesAfterWarmup} to ${memory.buffer.byteLength} across reuse cycles`,
  );
});
