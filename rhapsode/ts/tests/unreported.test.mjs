// Edits whose change cannot be encoded, in a library that fails to encode any.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, cpSync, mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const options = { stdio: ["ignore", "pipe", "inherit"], encoding: "utf8", maxBuffer: 16 * 1024 ** 2 };
const cargo = (...args) => execFileSync("cargo", args, options).trimEnd().split("\n").map(line => JSON.parse(line));

/** The target folder of these builds alone, so that no other can take their library for the
 * usual one. A checkout elsewhere may lack the volume that Cargo is configured with. */
function targetIn(folder) {
  const [{ target_directory }] = cargo("metadata", "--no-deps", "--format-version=1");
  const target = join(target_directory, "unreported");
  try {
    mkdirSync(target, { recursive: true });
    return target;
  } catch {
    return join(folder, "target");
  }
}

/** Builds the package in this folder. */
function build(folder) {
  const { filenames } = cargo(
    "rustc", "--lib", "--locked", "--release",
    "--message-format=json-render-diagnostics", "--target-dir", targetIn(folder),
    "--", "--cfg", "unreported_edits",
  ).find(({ reason, target }) => reason === "compiler-artifact" && target.name === "rhapsode_node");
  cpSync("dist", folder, { recursive: true });
  copyFileSync(filenames.find(name => /\.(so|dll|dylib)$/.test(name)), join(folder, "rhapsode.node"));
}

function check({ DurableText, MultiValueRegister, ObservedMap, ObservedSet, RhapsodeError, Text }) {
  const refused = code => error => error instanceof RhapsodeError && error.code === code;
  const bytes = Uint8Array.of(1);
  for (const [Family, edit, kind] of [
    [MultiValueRegister, owner => owner.assign(bytes), { kind: "assign", value: bytes }],
    [ObservedSet, owner => owner.insert(bytes), { kind: "insert", key: bytes }],
    [ObservedMap, owner => owner.put(bytes, bytes), { kind: "put", key: bytes, value: bytes }],
  ]) {
    const owner = new Family(1n, { exclusiveStation: 1 });
    const before = [owner.snapshot(), owner.claim()];
    for (const made of [() => edit(owner), () => owner.applyBatch([kind])]) {
      assert.throws(made, refused("BufferUnavailable"));
      assert.deepEqual([owner.snapshot(), owner.claim()], before);
    }
  }
  const [ada, bea] = [1, 2].map(exclusiveStation => new Text(1n, { exclusiveStation }));
  const lost = edit => assert.throws(edit, refused("ChangeUnavailable"));
  lost(() => ada.insert(0, "a"));
  assert.equal(ada.text(), "a");
  const older = Text.restore(ada.snapshot(), { exclusiveStation: 1 });
  lost(() => ada.insert(1, "b"));
  assert.equal(ada.text(), "ab");
  // The second edit took the next counter.
  assert.throws(() => older.receive(ada.snapshot()),
    { code: "WriterBehind", station: 1, held: 1n, incoming: 2n });
  bea.receive(ada.changesSince(bea.claim()));
  assert.deepEqual(bea.snapshot(), ada.snapshot());

  // receiveDelta reports DeltaUnavailable after a successful merge.
  const normal = createRequire(import.meta.url)(fileURLToPath(new URL("../dist/index.js", import.meta.url)));
  const srcText = new normal.Text(11n, { exclusiveStation: 1 });
  const cText = srcText.insert(0, "hello");
  const dstText = new Text(11n, { exclusiveStation: 2 });
  assert.throws(() => dstText.receiveDelta(cText), refused("DeltaUnavailable"));
  assert.equal(dstText.text(), "hello");

  const srcSet = new normal.ObservedSet(12n, { exclusiveStation: 1 });
  const cSet = srcSet.insert(Uint8Array.of(7)).change;
  const dstSet = new ObservedSet(12n, { exclusiveStation: 2 });
  assert.throws(() => dstSet.receiveDelta(cSet), refused("DeltaUnavailable"));
  assert.equal(dstSet.has(Uint8Array.of(7)), true);

  const srcMap = new normal.ObservedMap(13n, { exclusiveStation: 1 });
  const cMap = srcMap.put(Uint8Array.of(7), Uint8Array.of(9)).change;
  const dstMap = new ObservedMap(13n, { exclusiveStation: 2 });
  assert.throws(() => dstMap.receiveDelta(cMap), refused("DeltaUnavailable"));
  assert.equal(dstMap.get(Uint8Array.of(7)).kind, "one");

  if (process.platform !== "win32") {
    const dir = mkdtempSync(join(tmpdir(), "rhapsode-unreported-durable-"));
    try {
      const manifest = { document: 14n, quotas: new Map([[1, 100], [2, 100]]), operationLimit: 8 };
      const peer = new normal.Text(14n, { exclusiveStation: 2 });
      const pc = peer.insert(0, "persisted");
      const dt = DurableText.create(dir, manifest, { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 });
      try {
        assert.throws(() => dt.receiveDelta(pc), refused("DeltaUnavailable"));
        assert.equal(dt.text(), "persisted");
      } finally {
        dt.close();
      }
      const reopened = DurableText.open(dir, manifest, { exclusiveStation: 1, maxCheckpointBytes: 1 << 20 });
      try {
        assert.equal(reopened.text(), "persisted");
      } finally {
        reopened.close();
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
}

// Windows removes a loaded library only once its process is gone, so another one loads it.
const loaded = process.argv[2];
if (loaded) {
  check(createRequire(import.meta.url)(join(loaded, "index.js")));
  process.stdout.write("checked");
} else {
  test("without its change an edit of a text stands, and one of a collection is not made", () => {
    const folder = mkdtempSync(join(tmpdir(), "rhapsode-unreported-"));
    try {
      build(folder);
      const shown = execFileSync(process.execPath, [fileURLToPath(import.meta.url), folder], options);
      assert.equal(shown, "checked");
    } finally {
      rmSync(folder, { recursive: true });
    }
  });
}
