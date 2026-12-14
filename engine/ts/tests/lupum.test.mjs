import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import lupum from "../index.js";

const { Gateway } = lupum;

test("local gateway routes, deduplicates, optimizes, and compacts", async () => {
  const gw = Gateway.localDefaults();
  const m0 = await gw.metrics();
  assert.equal(m0.epoch, 1);
  assert.equal(m0.committedOffset, 0);
  assert.equal(m0.policyVersion, 1);
  assert.equal(m0.routes.length, 2);

  for (let i = 0; i < 4; i += 1) {
    const hint = i < 2 ? "local-fast" : "local-deep";
    const out = await gw.executeMessage({
      sessionId: 10,
      requestId: i,
      routeHint: hint,
      taskGroup: "prove-lemma",
      messages: [{ role: "user", content: `prove step ${i}` }],
    });
    assert.equal(out.deduplicated, false);
    assert.equal(out.episode.allVerifiersPassed, true);
    assert.equal(out.episode.routeId, hint);
  }

  // Idempotent replay of (sessionId=10, requestId=0).
  const replay = await gw.executeMessage({
    sessionId: 10,
    requestId: 0,
    messages: [{ role: "user", content: "prove step 0" }],
  });
  assert.equal(replay.deduplicated, true);
  assert.equal(replay.episode.logOffset, 0);

  const episodes = gw.listEpisodes(10);
  assert.equal(episodes.length, 4);

  const evalRes = gw.evaluateOptimizer(true);
  assert.equal(evalRes.groupCount, 1);
  assert.equal(evalRes.episodesAnalyzed, 4);
  assert.equal(evalRes.verifiedEpisodesAnalyzed, 4);
  assert.equal(evalRes.overallPassRateBps, 10000);

  const reclaimed = await gw.compactStorageBelow(2);
  assert.equal(reclaimed, 2);
});

test("gateway runs closed-loop autopilot end to end", async () => {
  const gw = Gateway.localDefaults();
  const report = await gw.runAutopilot({
    sessionId: 42,
    firstRequestId: 0,
    goal: "verify determinant identity",
    maxTurns: 3,
    maxTotalTokens: 4000,
    taskGroup: "auto-proof",
  });

  assert.equal(report.sessionId, 42);
  assert.equal(report.state, "completed");
  assert.equal(report.haltReason, undefined);
  assert.equal(report.turnsExecuted, 1);
  assert.ok(report.totalTokens > 0);
  assert.equal(report.episodeIds.length, 1);
  assert.ok(typeof report.finalReply === "string" && report.finalReply.length > 0);
});

test("file WAL config recovery and live HTTP server", async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lupum-ts-wal-"));
  const walDir = path.join(tmpDir, "wal");
  try {
    const cfgJson = JSON.stringify({
      policy_version: 1,
      storage: { kind: "file_wal", dir: walDir },
      providers: [{ kind: "local", name: "local", prefix: "ts-test" }],
      routes: [
        {
          route_id: "fast",
          provider: "local",
          model: "fast-v1",
          max_context_tokens: 8192,
          weight: 10,
        },
      ],
      verifiers: [{ kind: "non_empty", min_chars: 1 }],
    });

    const gw1 = Gateway.fromConfigJson(cfgJson);
    const srv = await gw1.startServer("127.0.0.1:0");
    assert.equal(srv.isRunning, true);
    try {
      const healthResp = await fetch(`${srv.url}/healthz`);
      assert.equal(healthResp.status, 200);
      const health = await healthResp.json();
      assert.equal(health.epoch, 1);
      assert.equal(health.committed_offset, 0);

      const msgResp = await fetch(`${srv.url}/v1/messages`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          session_id: 7,
          request_id: 0,
          messages: [{ role: "user", content: "hello over http" }],
        }),
      });
      assert.equal(msgResp.status, 200);
      const payload = await msgResp.json();
      assert.equal(payload.deduplicated, false);
      assert.equal(payload.episode.route_id, "fast");
    } finally {
      await srv.shutdown();
    }
    assert.equal(srv.isRunning, false);

    // Reopening the same WAL fences leadership to epoch 2 and preserves committed_offset == 1.
    const gw2 = Gateway.fromConfigJson(cfgJson);
    const m2 = await gw2.metrics();
    assert.equal(m2.epoch, 2);
    assert.equal(m2.committedOffset, 1);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("boundary validation rejects invalid numbers, JSON, and bind addresses", async () => {
  const gw = Gateway.localDefaults();

  await assert.rejects(
    gw.executeMessage({
      sessionId: -1,
      requestId: 0,
      messages: [{ role: "user", content: "hi" }],
    }),
    /non-negative safe integer/,
  );

  await assert.rejects(
    gw.executeMessage({
      sessionId: 1.5,
      requestId: 0,
      messages: [{ role: "user", content: "hi" }],
    }),
    /non-negative safe integer/,
  );

  assert.throws(() => Gateway.fromConfigJson("{bad json"), /invalid config JSON/i);

  await assert.rejects(gw.startServer("not-a-socket-addr"), /invalid bind address/);
});
