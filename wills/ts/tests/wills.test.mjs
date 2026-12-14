import assert from "node:assert/strict";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { Worker } from "node:worker_threads";

import wills from "../index.js";

const { Workspace } = wills;

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const MERCI_ROOT = path.resolve(__dirname, "../../../merci");

test("loads committed marcellus workspace", () => {
  const ws = Workspace.open(MERCI_ROOT);
  assert.ok(ws.projects().includes("marcellus"));
  assert.equal(path.resolve(ws.root), MERCI_ROOT);

  const ev = ws.load("marcellus", { pointerWidth: 64 });
  assert.equal(ev.projectId, "marcellus");
  assert.equal(ev.pointerWidth, 64);
  assert.ok(ev.components.length > 0);
  assert.ok(ev.claims.length > 0);
  assert.ok(ev.evidence.length > 0);

  for (const eid of ev.evidence) {
    const st = ev.evidenceStatus(eid);
    assert.equal(st.id, eid);
    assert.equal(st.freshness, "current");
    assert.equal(st.pending, false);
  }

  for (const cid of ev.claims) {
    const ce = ev.claimStatus(cid);
    assert.equal(ce.id, cid);
    assert.ok(
      ["supported", "suspended", "open", "model only", "unsupported"].includes(
        ce.status,
      ),
    );
    for (const sup of ce.supports) {
      assert.ok(["checked", "via-model", "theorem"].includes(sup.kind));
    }
  }

  for (const comp of ev.components) {
    const relied = ev.reliedOn(comp);
    assert.ok(Array.isArray(relied));
  }

  const ev32 = ws.load("marcellus", { pointerWidth: 32 });
  assert.equal(ev32.pointerWidth, 32);

  const evUnconstrained = ws.load("marcellus");
  assert.equal(evUnconstrained.pointerWidth, null);

  assert.ok(Array.isArray(ev.blockers()));

  const cone = ev.cone(ev.claims[0]);
  assert.equal(cone.claim, ev.claims[0]);
  assert.ok(cone.claims.includes(ev.claims[0]));
  assert.equal(cone.settled, true);

  const unreached = ev.unreached();
  assert.equal(unreached.isWithheld, false);
  assert.deepEqual(ev.unsettledLean(), []);
});

test("pin move impact detects changed files and reruns", () => {
  const ws = Workspace.open(MERCI_ROOT);
  const ev = ws.load("marcellus");
  const pin = JSON.parse(ws.pinJson("marcellus"));

  const unchanged = ev.impact(JSON.stringify(pin));
  assert.deepEqual(unchanged.changed, []);
  assert.deepEqual(unchanged.rerun, []);

  const firstFile = Object.keys(pin.files)[0];
  const oldDigest = pin.files[firstFile];
  const newDigest = (oldDigest[0] !== "0" ? "0" : "1") + oldDigest.slice(1);
  pin.files[firstFile] = newDigest;

  const report = ev.impact(JSON.stringify(pin));
  assert.equal(report.changed.length, 1);
  assert.deepEqual(report.changed[0], {
    path: firstFile,
    before: oldDigest,
    after: newDigest,
  });
});

test("checkCommand quotes root and deduplicates evidence", () => {
  const ws = Workspace.open(MERCI_ROOT);
  const ev = ws.load("marcellus");
  const first = ev.evidence[0];

  const cmd = ev.checkCommand([first, first], { root: "/tmp/my 'ws'" });
  assert.ok(cmd.includes("cargo run --manifest-path "));
  assert.ok(
    cmd.endsWith(`-- --root '/tmp/my '\\''ws'\\''' check marcellus ${first}`),
  );

  const eqCmd = ev.checkCommand([first], { root: "=ls" });
  assert.ok(eqCmd.endsWith(`-- --root '=ls' check marcellus ${first}`));
});

test("validation and error handling", () => {
  assert.throws(() => Workspace.open(path.join(MERCI_ROOT, "nonexistent-dir")));

  const ws = Workspace.open(MERCI_ROOT);
  assert.throws(() => ws.load("marcellus", { pointerWidth: 128 }));
  assert.throws(() => ws.load("marcellus", { pointerWidth: 64.5 }));
  assert.throws(() => ws.load("marcellus", { pointerWidth: Number.NaN }));
  assert.throws(() => ws.load("../bad"));

  const ev = ws.load("marcellus");
  assert.throws(() => ev.claimStatus("NONEXISTENT"));
  assert.throws(() => ev.evidenceStatus("nonexistent"));
  assert.throws(() => ev.reliedOn("nonexistent"));
  assert.throws(() => ev.impact("{not valid json"));
});

test("loads cleanly inside a Node worker_thread", async () => {
  const indexPath = path.resolve(__dirname, "../index.js");
  const result = await new Promise((resolve, reject) => {
    const worker = new Worker(
      `
      const { parentPort, workerData } = require("node:worker_threads");
      const { Workspace } = require(workerData.indexPath);
      const ws = Workspace.open(workerData.merciRoot);
      const ev = ws.load("marcellus", { pointerWidth: 64 });
      parentPort.postMessage({
        projectId: ev.projectId,
        claimCount: ev.claims.length,
      });
      `,
      {
        eval: true,
        workerData: { indexPath, merciRoot: MERCI_ROOT },
      },
    );
    worker.on("message", resolve);
    worker.on("error", reject);
    worker.on("exit", (code) => {
      if (code !== 0) reject(new Error(`worker exited with code ${code}`));
    });
  });

  assert.equal(result.projectId, "marcellus");
  assert.ok(result.claimCount > 0);
});
