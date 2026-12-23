import assert from "node:assert/strict";
import {
  mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { DurableText, Text } from "rhapsode";

const unix = process.platform === "win32" ? test.skip : test;
const document = (1n << 128n) - 1n;
const code = suffix => ({ code: "ERR_RHAPSODE_" + suffix });

function slot(t, changes = {}) {
  const directory = mkdtempSync(join(tmpdir(), "rhapsode-private-"));
  const handles = [];
  t.after(() => {
    for (const handle of handles) handle.close();
    rmSync(directory, { recursive: true, force: true });
  });
  const options = {
    directory, document, maxCheckpointBytes: 1 << 20, exclusiveStation: 0,
    maxRetained: 16, operationLimit: 10, quotas: [[0, 8], [1, 8]], ...changes,
  };
  function start(method, overrides) {
    const writer = DurableText[method]({ ...options, ...overrides });
    handles.push(writer);
    return writer;
  }
  return {
    directory, checkpoint: join(directory, "checkpoint"),
    create: overrides => start("create", overrides),
    open: overrides => start("open", overrides),
  };
}

unix("edits retain exact scalar intents and counters across close and reopen", t => {
  const store = slot(t);
  const writer = store.create();
  const initial = writer.viewVersion();
  assert.deepEqual(initial, { document, station: 0, revision: 0n });
  const value = "🎼e\u0301";
  assert.equal(writer.receipt(1, initial, 0, 0, value), null);
  const inserted = writer.insert(1, initial, 0, value);
  assert.deepEqual(inserted, { operation: 1, station: 0, debit: 3, firstCounter: 1n });
  const next = writer.viewVersion();
  writer.replace(2, next, 1, 3, "é");
  assert.equal(writer.text(), "🎼é");
  const deleted = writer.delete(3, writer.viewVersion(), 0, 2);
  assert.deepEqual(deleted, { operation: 3, station: 0, debit: 0, firstCounter: null });
  const bytes = writer.snapshot();
  const claim = writer.claim();
  writer.close();
  writer.close();
  for (const call of [
    () => writer.text(), () => writer.snapshot(), () => writer.viewVersion(),
    () => writer.reload(), () => writer.receive(bytes),
    () => writer.claim(), () => writer.changesSince(claim),
    () => writer.receipt(1, initial, 0, 0, value),
    () => writer.insert(1, initial, 0, value),
  ]) assert.throws(call, code("CLOSED"));

  const recovered = store.open({ quotas: [[1, 8], [0, 8]] });
  assert.equal(recovered.text(), "");
  assert.deepEqual(recovered.snapshot(), bytes);
  assert.deepEqual(recovered.receipt(1, initial, 0, 0, value), inserted);
  assert.deepEqual(recovered.insert(1, initial, 0, value), inserted);
  assert.equal(recovered.viewVersion().revision, 3n);
  for (const args of [[next, 0, 0, value], [initial, 0, 1, value], [initial, 0, 0, "🎼é"]]) {
    assert.throws(() => recovered.receipt(1, ...args), code("INTENT_CONFLICT"));
    assert.throws(() => recovered.replace(1, ...args), code("INTENT_CONFLICT"));
  }
  assert.equal(recovered.insert(4, recovered.viewVersion(), 0, "!").firstCounter, 5n);
});

unix("stale handles resolve the winning request only after reload", t => {
  const store = slot(t);
  assert.throws(() => store.open(), code("MISSING_CHECKPOINT"));
  const writer = store.create();
  assert.throws(() => store.create(), code("ALREADY_INITIALIZED"));
  assert.throws(() => store.open({ exclusiveStation: 1 }), code("IDENTITY_MISMATCH"));
  assert.throws(() => store.open({ operationLimit: 11 }), code("IDENTITY_MISMATCH"));
  const stale = store.open();
  const view = stale.viewVersion();
  const accepted = writer.insert(1, view, 0, "A");
  assert.throws(() => stale.insert(1, view, 0, "B"), code("STALE"));
  assert.equal(stale.text(), "");
  assert.throws(() => stale.receipt(1, view, 0, 0, "A"), code("INACTIVE"));
  assert.throws(() => stale.insert(1, view, 0, "B"), code("INACTIVE"));
  stale.reload();
  assert.equal(stale.text(), "A");
  assert.deepEqual(stale.receipt(1, view, 0, 0, "A"), accepted);
  assert.throws(() => stale.receipt(1, view, 0, 0, "B"), code("INTENT_CONFLICT"));
  assert.throws(() => stale.insert(2, view, 0, "B"), code("VIEW_CHANGED"));
});

unix("quota, journal, range and authority refusals leave the same next operation", t => {
  const writer = slot(t, { quotas: [[0, 1]], operationLimit: 2 }).create();
  const view = writer.viewVersion();
  assert.throws(() => writer.insert(2, view, 0, "a"), code("OUT_OF_ORDER"));
  assert.throws(() => writer.insert(1, view, 1, "a"), code("INVALID_RANGE"));
  assert.throws(() => writer.insert(1, view, 0, "ab"), code("NO_RIGHTS"));
  assert.throws(() => writer.insert(1, { ...view, station: 1 }, 0, "a"), code("VIEW_AUTHORITY"));
  assert.throws(() => writer.receipt(1, { ...view, document: 1n }, 0, 0, "a"), code("VIEW_AUTHORITY"));
  for (const id of [0, 1.5, -1, 2 ** 32, Infinity, NaN]) {
    assert.throws(() => writer.insert(id, view, 0, "a"), RangeError);
  }
  assert.throws(() => writer.insert(1, { ...view, revision: 1n << 64n }, 0, "a"), RangeError);
  assert.throws(() => writer.insert(1, view, 0, "\ud800"), TypeError);
  assert.throws(() => writer.insert(1, view, 0, "a".repeat(1_000_001)), RangeError);
  assert.throws(() => writer.receipt(1, view, 0, 0, "a".repeat(1_000_001)), RangeError);
  assert.deepEqual(writer.viewVersion(), view);
  const accepted = writer.insert(1, view, 0, "a");
  assert.throws(() => writer.insert(2, writer.viewVersion(), 0, "a"), code("NO_RIGHTS"));
  writer.delete(2, writer.viewVersion(), 0, 1);
  assert.throws(() => writer.delete(3, writer.viewVersion(), 0, 0), code("JOURNAL_FULL"));
  assert.deepEqual(writer.insert(1, view, 0, "a"), accepted);
  assert.equal(writer.text(), "");
});

unix("a manifest that overcommits its cap says by how much", t => {
  const seed = new Text(document, { exclusiveStation: 0 });
  seed.insert(0, "x");
  const store = slot(t);
  for (const changes of [{ quotas: [[0, 17]] }, { base: seed.snapshot() }]) {
    assert.throws(() => store.create(changes), { ...code("CAPACITY"), limit: 16, required: 17n });
  }
});

unix("a charged base and peer receives survive recovery without sharing decisions", t => {
  const seed = new Text(document, { exclusiveStation: 0 });
  seed.insert(0, "base");
  const base = seed.snapshot();
  const shared = { base, quotas: [[0, 1], [1, 1]], maxRetained: 6 };
  const store = slot(t, shared);
  const local = store.create();
  const peer = slot(t, { ...shared, exclusiveStation: 1 }).create();
  const prior = local.viewVersion();
  peer.insert(1, peer.viewVersion(), 4, "!");
  local.receive(peer.snapshot());
  local.receive(peer.snapshot());
  assert.equal(local.viewVersion().revision, 1n);
  assert.equal(local.text(), "base!");
  assert.equal(local.receipt(1, prior, 0, 0, "x"), null);
  assert.throws(() => local.insert(1, prior, 0, "x"), code("VIEW_CHANGED"));
  assert.equal(local.insert(1, local.viewVersion(), 0, "x").firstCounter, 5n);
  peer.receive(local.snapshot());
  assert.deepEqual(peer.snapshot(), local.snapshot());
  local.close();
  const resumed = store.open();
  assert.equal(resumed.text(), "xbase!");
  assert.throws(() => resumed.insert(2, resumed.viewVersion(), 0, "x"), code("NO_RIGHTS"));
  const other = slot(t, { document: 42n }).create();
  assert.throws(() => resumed.receive(other.snapshot()), code("DOCUMENT_MISMATCH"));
  assert.throws(() => resumed.receive(new Uint8Array()), code("WIRE"));
  assert.equal(resumed.viewVersion().revision, 2n);
});

unix("changes commit and fence like snapshots", t => {
  const store = slot(t);
  const local = store.create();
  const peer = slot(t, { exclusiveStation: 1 }).create();
  peer.insert(1, peer.viewVersion(), 0, "ab");
  const first = peer.changesSince(local.claim());
  const held = peer.claim();
  peer.delete(2, peer.viewVersion(), 0, 1);
  const second = peer.changesSince(held);
  assert.throws(() => local.receive(second), code("PREMATURE"));
  assert.equal(local.viewVersion().revision, 0n);
  local.receive(first);
  local.receive(first);
  assert.equal(local.text(), "ab");
  assert.equal(local.viewVersion().revision, 1n);
  local.receive(second);
  assert.deepEqual(local.snapshot(), peer.snapshot());

  const ahead = new Text(document, { exclusiveStation: 0 });
  assert.throws(() => local.receive(ahead.insert(0, "x")), code("WRITER_AHEAD"));
  assert.throws(() => local.changesSince(ahead.claim()), code("WRITER_AHEAD"));
  assert.throws(() => local.insert(1, local.viewVersion(), 0, "b"), code("INACTIVE"));
  assert.equal(store.open().text(), "b");
});

const witnesses = {
  snapshot: (writer, ahead) => writer.receive(ahead.snapshot()),
  change: (writer, _, change) => writer.receive(change),
  claim: (writer, ahead) => writer.changesSince(ahead.claim()),
};
for (const [kind, witness] of Object.entries(witnesses)) unix(`a writer prefix observed in a ${kind} must be recovered before allocation resumes`, t => {
  const store = slot(t);
  const writer = store.create();
  const ahead = new Text(document, { exclusiveStation: 0 });
  const change = ahead.insert(0, "a");
  assert.throws(() => witness(writer, ahead, change), code("WRITER_AHEAD"));
  assert.throws(() => writer.reload(), code("RECOVERY_BEHIND"));
  assert.throws(() => writer.insert(1, writer.viewVersion(), 0, "b"), code("INACTIVE"));
  const recovered = store.open();
  recovered.insert(1, recovered.viewVersion(), 0, "a");
  recovered.close();
  writer.reload();
  assert.equal(writer.insert(2, writer.viewVersion(), 1, "b").firstCounter, 2n);
});

unix("manifest and argument validation precedes even lock creation", t => {
  const store = slot(t);
  const other = slot(t, { document: 1n }).create();
  const seed = slot(t, { exclusiveStation: 1 }).create();
  seed.insert(1, seed.viewVersion(), 0, "x");
  for (const [options, error] of [
    [{ exclusiveStation: -1 }, RangeError],
    [{ exclusiveStation: 2 }, code("UNKNOWN_WRITER")],
    [{ maxCheckpointBytes: 0 }, RangeError],
    [{ maxCheckpointBytes: (256 << 20) + 1 }, RangeError],
    [{ quotas: [] }, code("ROSTER_SIZE")],
    [{ quotas: [[0, 1], [0, 2]] }, code("DUPLICATE_STATION")],
    [{ quotas: [[0, 1, 2]] }, TypeError],
    [{ quotas: [[0, 1.2]] }, RangeError],
    [{ quotas: [[2 ** 32, 0]] }, RangeError],
    [{ quotas: [[0, 17]] }, code("CAPACITY")],
    [{ operationLimit: 1_000_001 }, code("OPERATION_LIMIT")],
    [{ base: other.snapshot() }, code("DOCUMENT_MISMATCH")],
    [{ base: seed.snapshot(), quotas: [[0, 1]] }, code("BASE_STATION")],
    [{ base: seed.snapshot() }, code("CAPACITY")],
  ]) {
    assert.throws(() => store.create(options), error);
    assert.throws(() => store.open(options), error);
    assert.deepEqual(readdirSync(store.directory), []);
  }
});

unix("unknown commit and failed load keep the last confirmed view and redact diagnostics", t => {
  const store = slot(t);
  const writer = store.create();
  const bounded = store.open({ maxCheckpointBytes: statSync(store.checkpoint).size });
  const view = bounded.viewVersion();
  function redacted(action, suffix) {
    assert.throws(action, error => {
      assert.equal(error.code, "ERR_RHAPSODE_" + suffix);
      assert.ok(!error.message.includes(store.directory));
      assert.ok(!error.message.includes("private"));
      assert.equal(error.cause, undefined);
      return true;
    });
  }
  redacted(() => store.open({ directory: join(store.directory, "private") }), "STORE_OPEN");
  redacted(() => bounded.insert(1, view, 0, "private"), "OUTCOME_UNKNOWN");
  assert.throws(() => bounded.receipt(1, view, 0, 0, "private"), code("INACTIVE"));
  bounded.reload();
  assert.equal(bounded.receipt(1, view, 0, 0, "private"), null);
  writer.insert(1, view, 0, "private");
  redacted(() => bounded.reload(), "LOAD");
  assert.equal(bounded.text(), "");
  redacted(() => writer.insert(1, view, 0, "private2"), "INTENT_CONFLICT");
  writer.close();
  bounded.close();
  const corrupt = readFileSync(store.checkpoint);
  corrupt[corrupt.length - 1] ^= 1;
  writeFileSync(store.checkpoint, corrupt);
  redacted(() => store.open(), "CHECKSUM_MISMATCH");
});

unix("an inherited base snapshot is rejected before initializing the directory", t => {
  const { directory } = slot(t);
  const seed = new Text(document, { exclusiveStation: 1 });
  seed.insert(0, "charged history");
  class Config {
    directory = directory;
    document = document;
    maxCheckpointBytes = 1 << 20;
    exclusiveStation = 1;
    operationLimit = 3;
    quotas = [[1, 50]];
    get base() { return seed.snapshot(); }
  }
  assert.throws(() => DurableText.create(new Config()), TypeError);
  assert.deepEqual(readdirSync(directory), []);
});
