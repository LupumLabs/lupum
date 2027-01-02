import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import lupum from "../index.js";

const { Gateway, isSpoorFlowDeniedError } = lupum;

test("local gateway routes, deduplicates, optimizes, and compacts", async () => {
  const gw = Gateway.localDefaults();
  const m0 = await gw.metrics();
  assert.equal(m0.epoch, 1);
  assert.equal(m0.committedOffset, 0);
  assert.equal(m0.policyVersion, 1);
  assert.equal(m0.routes.length, 2);

  for (let i = 0; i < 4; i += 1) {
    const hint = i < 2 ? "local-fast" : "local-deep";
    const out = await gw.chat({
      sessionId: 10,
      requestId: i,
      model: hint,
      taskGroup: "prove-lemma",
      messages: [{ role: "user", content: `prove step ${i}` }],
    });
    assert.equal(out.deduplicated, false);
    assert.equal(out.episode.allVerifiersPassed, true);
    assert.equal(out.episode.routeId, hint);
  }

  // Idempotent replay of (sessionId=10, requestId=0).
  const replay = await gw.chat({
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
  const report = await gw.autopilot({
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

  // Zero-boilerplate autopilot with auto-allocated IDs and maxCostUsd
  const auto2 = await gw.autopilot({ goal: "auto-id run", maxCostUsd: 0.25 });
  assert.equal(auto2.state, "completed");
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
    gw.chat({
      sessionId: -1,
      requestId: 0,
      messages: [{ role: "user", content: "hi" }],
    }),
    /non-negative safe integer/,
  );

  await assert.rejects(
    gw.chat({
      sessionId: 1.5,
      requestId: 0,
      messages: [{ role: "user", content: "hi" }],
    }),
    /non-negative safe integer/,
  );

  assert.throws(() => Gateway.fromConfigJson("{bad json"), /invalid config JSON/i);

  await assert.rejects(gw.startServer("not-a-socket-addr"), /invalid bind address/);
});

test("redesigned chat, verify DSL, rollouts, eval, agent, mcp, and analytics work natively", async () => {
  const gw = Gateway.localDefaults();

  const out = await gw.chat({
    prompt: "hello ergonomic typescript",
    system: "be concise",
    taskGroup: "ts-ergo",
    maxCostUsd: 0.1,
    verifyJson: JSON.stringify([
      "non-empty-response",
      {
        kind: "all",
        rules: [
          { kind: "contains", substring: "lupum-local" },
          { kind: "length_bounds", min_chars: 5, max_chars: 1000 },
        ],
      },
    ]),
  });
  assert.equal(out.deduplicated, false);
  assert.equal(out.episode.allVerifiersPassed, true);

  const fetched = gw.getEpisode(out.episode.episodeId);
  assert.ok(fetched);
  assert.equal(fetched.episodeId, out.episode.episodeId);

  const cohort = await gw.rollouts({
    prompt: "score ts cohort",
    samples: 4,
    taskGroup: "ts-cohort",
  });
  assert.equal(cohort.episodes.length, 4);
  assert.equal(cohort.bestEpisode.allVerifiersPassed, true);

  const bench = await gw.eval({
    suiteName: "ts-bench",
    routes: ["local-fast", "local-deep"],
    verifyJson: JSON.stringify([{ kind: "contains", substring: "lupum-local" }]),
    cases: [
      { id: "c1", prompt: "alpha" },
      { id: "c2", prompt: "beta" },
    ],
  });
  assert.equal(bench.routesEvaluated, 2);
  assert.equal(bench.totalEpisodes, 4);
  assert.equal(bench.reportSha256.length, 64);
  assert.equal(bench.leaderboard[0].passRateBps, 10000);

  const routes = gw.routes();
  assert.equal(routes.length, 2);
  assert.equal(routes[0].circuitState, "closed");

  const verifiers = gw.listVerifiers();
  assert.ok(verifiers.some((v) => v.id === "non-empty-response" && v.defaultEnabled));

  const v2 = gw.updateRoute("local-fast", {
    weight: 75,
    costInMicroUsdPer1K: 1234,
    costOutMicroUsdPer1K: 5678,
    reason: "ts-canary",
  });
  assert.equal(v2.version, 2);
  assert.equal(v2.versionStr, "2");
  assert.equal(v2.committedOffsetStr, String(v2.committedOffset));
  const v2Target = v2.targets.find((t) => t.routeId === "local-fast");
  assert.equal(v2Target?.costInMicroUsdPer1K, 1234);
  assert.equal(v2Target?.costInMicroUsdPer1KStr, "1234");
  assert.equal(v2Target?.costOutMicroUsdPer1K, 5678);
  assert.equal(v2Target?.costOutMicroUsdPer1KStr, "5678");
  assert.deepEqual(v2, gw.policyHistory().at(-1));

  // Cost-only mutation is reflected verbatim in receipt and history, and rollback restores prior rates.
  const v3 = gw.updateRoute("local-fast", {
    costInMicroUsdPer1K: 2000,
    reason: "cost-only",
  });
  assert.equal(v3.versionStr, "3");
  assert.equal(
    v3.targets.find((t) => t.routeId === "local-fast")?.costInMicroUsdPer1KStr,
    "2000",
  );
  assert.deepEqual(v3, gw.policyHistory().at(-1));

  const origFast = gw.policyHistory()[0].targets.find((t) => t.routeId === "local-fast");
  const v4 = gw.rollbackPolicy(1);
  assert.equal(v4.version, 4);
  assert.equal(v4.versionStr, "4");
  assert.deepEqual(v4, gw.policyHistory().at(-1));
  const v4Fast = v4.targets.find((t) => t.routeId === "local-fast");
  assert.equal(v4Fast?.costInMicroUsdPer1KStr, origFast?.costInMicroUsdPer1KStr);
  assert.equal(v4Fast?.costOutMicroUsdPer1KStr, origFast?.costOutMicroUsdPer1KStr);
  assert.equal(v4Fast?.weight, origFast?.weight);

  const history = gw.policyHistory();
  assert.equal(history.length, 4);
  assert.equal(history[3].version, 4);
  assert.equal(gw.cancelAutopilot(999999), false);

  const tools = gw.tools();
  assert.ok(tools.length >= 8);
  assert.ok(tools.some((t) => t.name === "search_query" && t.builtin));

  const agent = await gw.agent({
    goal: "summarize ts agent status",
    taskGroup: "ts-agent",
  });
  assert.equal(agent.status, "completed");
  assert.equal(agent.stepsExecuted, 1);
  assert.equal(agent.traceSha256.length, 64);

  const analytics = gw.analytics("ts-agent");
  assert.equal(analytics.totalEpisodes, 1);
  assert.equal(analytics.passRateBps, 10000);

  const circuit = gw.resetRouteCircuit("local-fast");
  assert.equal(circuit.routeId, "local-fast");
  assert.equal(circuit.state, "closed");

  const mcpResp = JSON.parse(
    await gw.mcp(JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list" })),
  );
  assert.ok(mcpResp.result.tools.length >= 8);
});

test("embedded autopilot billing reconciliation preserves exact 64-bit IDs and resumes", async () => {
  const http = await import("node:http");
  let calls = 0;
  const server = http.createServer((req, res) => {
    req.resume();
    req.on("end", () => {
      calls += 1;
      const body =
        calls === 1
          ? {
              id: "cmpl-ts-1",
              object: "chat.completion",
              model: "mock-v1",
              choices: [
                {
                  index: 0,
                  message: { role: "assistant", content: "draft" },
                  finish_reason: "stop",
                },
              ],
            }
          : {
              id: "cmpl-ts-2",
              object: "chat.completion",
              model: "mock-v1",
              choices: [
                {
                  index: 0,
                  message: { role: "assistant", content: "DONE-OK" },
                  finish_reason: "stop",
                },
              ],
              usage: { prompt_tokens: 12, completion_tokens: 6, total_tokens: 18 },
            };
      const raw = JSON.stringify(body);
      res.writeHead(200, {
        "content-type": "application/json",
        "content-length": Buffer.byteLength(raw),
      });
      res.end(raw);
    });
  });

  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  try {
    const cfg = {
      policy_version: 1,
      storage: { kind: "memory" },
      providers: [
        {
          kind: "open_ai_http",
          name: "mock-oai",
          endpoint_uri: `http://127.0.0.1:${port}/v1/chat/completions`,
        },
      ],
      routes: [
        {
          route_id: "mock-route",
          provider: "mock-oai",
          model: "mock-v1",
          max_context_tokens: 8192,
          weight: 10,
        },
      ],
      verifiers: [
        { kind: "contains_token", id: "must-done", required_substring: "DONE-OK" },
      ],
    };
    const gw = Gateway.fromConfigJson(JSON.stringify(cfg));
    // Exercise exact 64-bit IDs above Number.MAX_SAFE_INTEGER (2^53 - 1).
    const highSession = "9007199254740995";
    const highReq = "9007199254740999";

    const report = await gw.autopilot({
      goal: "produce DONE-OK",
      sessionId: highSession,
      firstRequestId: highReq,
      maxTurns: 3,
      verifiers: ["must-done"],
    });
    assert.equal(report.sessionIdStr, highSession);
    assert.equal(report.state, "awaiting_billing_settlement");
    assert.deepEqual(report.pendingBillingRequestIds, [highReq]);
    const highAttemptId = report.pendingBillingAttemptIds[highReq];
    assert.ok(typeof highAttemptId === "string" && highAttemptId.length > 0);

    const pending = gw.listPendingBillingSessions();
    assert.equal(pending.length, 1);
    assert.equal(pending[0].sessionId, highSession);
    assert.deepEqual(pending[0].pendingBillingRequestIds, [highReq]);
    assert.equal(pending[0].pendingBillingAttemptIds[highReq], highAttemptId);

    await assert.rejects(
      () =>
        gw.reconcileAutopilotSpend({
          sessionId: highSession,
          requestId: highReq,
          attemptId: "stale-attempt-id",
          measuredTokens: "18",
          measuredCostMicroUsd: "20",
          resume: false,
        }),
      /attempt/i,
    );

    const rec = await gw.reconcileAutopilotSpend({
      sessionId: highSession,
      requestId: highReq,
      attemptId: highAttemptId,
      measuredTokens: "18",
      measuredCostMicroUsd: "20",
      resume: false,
    });
    assert.equal(rec.sessionId, highSession);
    assert.equal(rec.requestId, highReq);
    assert.equal(rec.state, "ready");
    assert.equal(rec.billingSettled, true);
    assert.equal(rec.resumable, true);
    assert.equal(rec.sessionReleased, false);

    const resumed = await gw.resumeAutopilot(highSession);
    assert.equal(resumed.state, "completed");
    assert.equal(resumed.turnsExecuted, 2);
    assert.equal(resumed.finalReply, "DONE-OK");
    assert.equal(gw.listPendingBillingSessions().length, 0);

    // Session is released and reusable with exact string ID.
    const reused = await gw.autopilot({
      goal: "reuse session after settlement",
      sessionId: highSession,
      verifiers: ["must-done"],
    });
    assert.equal(reused.state, "completed");

    // Verify exact 128-bit totalTokensStr preservation above u64::MAX (2^64 = 18446744073709551616).
    calls = 0;
    const hugeSession = "9007199254741001";
    const hugeReq = "9007199254741002";
    const hugeReport = await gw.autopilot({
      goal: "produce DONE-OK",
      sessionId: hugeSession,
      firstRequestId: hugeReq,
      maxTurns: 2,
      verifiers: ["must-done"],
    });
    assert.equal(hugeReport.state, "awaiting_billing_settlement");
    const hugeAttemptId = hugeReport.pendingBillingAttemptIds[hugeReq];
    assert.ok(typeof hugeAttemptId === "string" && hugeAttemptId.length > 0);
    const exact128 = "18446744073709551616";
    const hugeRec = await gw.reconcileAutopilotSpend({
      sessionId: hugeSession,
      requestId: hugeReq,
      attemptId: hugeAttemptId,
      measuredTokens: exact128,
      measuredCostMicroUsd: "25",
      resume: false,
    });
    assert.equal(hugeRec.state, "halted");
    assert.equal(hugeRec.billingSettled, true);
    assert.equal(hugeRec.sessionReleased, true);
    assert.equal(hugeRec.totalTokensStr, exact128);
    assert.equal(hugeRec.totalCostMicroUsdStr, "25");

    // HTTP round trip via ordinary JSON.parse using an automatically allocated session ID
    // (>= 0x5345_5300_0000_0001, above Number.MAX_SAFE_INTEGER) and a >2^53 first_request_id.
    calls = 0;
    const httpServer = await gw.startServer("127.0.0.1:0");
    try {
      const baseUrl = httpServer.url;
      const hugeReqStr = "9007199254741111";

      const runRes = await fetch(`${baseUrl}/v1/autopilot/runs`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          first_request_id: hugeReqStr,
          goal: "produce DONE-OK over HTTP",
          max_turns: 3,
          verifiers: ["must-done"],
        }),
      });
      assert.equal(runRes.status, 200);
      const runJson = JSON.parse(await runRes.text());
      assert.equal(typeof runJson.session_id_str, "string");
      assert.ok(BigInt(runJson.session_id_str) > BigInt(Number.MAX_SAFE_INTEGER));
      // Confirm ordinary JSON.parse loses precision on the numeric session_id while _str is exact.
      assert.notEqual(String(runJson.session_id), runJson.session_id_str);
      assert.equal(runJson.state, "awaiting_billing_settlement");
      assert.deepEqual(runJson.pending_billing_request_ids_str, [hugeReqStr]);
      const httpAttemptId = runJson.pending_billing_attempt_ids[hugeReqStr];
      assert.ok(typeof httpAttemptId === "string" && httpAttemptId.length > 0);

      // Pending listing exposes the exact session_id_str, pending_billing_request_ids_str,
      // and exact decimal-string billing totals.
      const pendRes = await fetch(`${baseUrl}/v1/autopilot/runs/pending`);
      assert.equal(pendRes.status, 200);
      const pendJson = JSON.parse(await pendRes.text());
      const entry = pendJson.sessions.find((s) => s.session_id_str === runJson.session_id_str);
      assert.ok(entry, "pending sessions must expose exact auto-allocated session_id_str");
      assert.deepEqual(entry.pending_billing_request_ids_str, [hugeReqStr]);
      assert.equal(typeof entry.total_tokens_str, "string");
      assert.equal(typeof entry.total_cost_micro_usd_str, "string");
      assert.equal(typeof runJson.total_tokens_str, "string");
      assert.equal(typeof runJson.measured_tokens_str, "string");
      assert.equal(typeof runJson.total_cost_micro_usd_str, "string");
      assert.equal(typeof runJson.measured_cost_micro_usd_str, "string");

      // Reconcile using exact session_id_str in URL and exact decimal-string request_id in JSON body.
      const recRes = await fetch(
        `${baseUrl}/v1/autopilot/runs/${runJson.session_id_str}/reconcile`,
        {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            request_id: hugeReqStr,
            attempt_id: httpAttemptId,
            measured_tokens_str: "18",
            measured_cost_micro_usd: 20,
            resume: false,
          }),
        },
      );
      assert.equal(recRes.status, 200);
      const recJson = JSON.parse(await recRes.text());
      assert.equal(recJson.session_id_str, runJson.session_id_str);
      assert.equal(recJson.request_id_str, hugeReqStr);
      assert.equal(recJson.resumable, true);

      // Resume using exact session_id_str in URL.
      const resumeRes = await fetch(
        `${baseUrl}/v1/autopilot/runs/${runJson.session_id_str}/resume`,
        { method: "POST" },
      );
      assert.equal(resumeRes.status, 200);
      const resumeJson = JSON.parse(await resumeRes.text());
      assert.equal(resumeJson.session_id_str, runJson.session_id_str);
      assert.equal(resumeJson.state, "completed");
      assert.equal(typeof resumeJson.total_tokens_str, "string");
      assert.equal(typeof resumeJson.measured_tokens_str, "string");
      assert.equal(typeof resumeJson.total_cost_micro_usd_str, "string");
      assert.equal(typeof resumeJson.measured_cost_micro_usd_str, "string");

      // Exercise lossless totals strictly above JS Number.MAX_SAFE_INTEGER (2^53 - 1) across
      // pending discovery (both native TS `listPendingBillingSessions` and HTTP) and HTTP resume.
      calls = 0;
      const unsafeRunRes = await fetch(`${baseUrl}/v1/autopilot/runs`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: `{"session_id":"9007199254741222","first_request_id":"1","goal":"produce DONE-OK","max_turns":3,"max_total_tokens":18446744073709551615,"max_total_cost_micro_usd":18446744073709551615,"verifiers":["must-done"]}`,
      });
      assert.equal(unsafeRunRes.status, 200);
      const unsafeRunJson = JSON.parse(await unsafeRunRes.text());
      assert.equal(unsafeRunJson.state, "awaiting_billing_settlement");
      const unsafeAttempt = unsafeRunJson.pending_billing_attempt_ids["1"];
      const unsafeRecRes = await fetch(
        `${baseUrl}/v1/autopilot/runs/9007199254741222/reconcile`,
        {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            request_id: "1",
            attempt_id: unsafeAttempt,
            measured_tokens_str: "9007199254740993",
            measured_cost_micro_usd: "9007199254740995",
            resume: false,
          }),
        },
      );
      assert.equal(unsafeRecRes.status, 200);
      const nativePending = gw
        .listPendingBillingSessions()
        .find((s) => s.sessionId === "9007199254741222");
      assert.ok(nativePending, "native listPendingBillingSessions must expose resumable session");
      assert.equal(nativePending.totalTokensStr, "9007199254740993");
      assert.equal(nativePending.totalCostMicroUsdStr, "9007199254740995");
      assert.notEqual(String(nativePending.totalTokens), nativePending.totalTokensStr);

      const unsafeResumeRes = await fetch(
        `${baseUrl}/v1/autopilot/runs/9007199254741222/resume`,
        { method: "POST" },
      );
      assert.equal(unsafeResumeRes.status, 200);
      const unsafeResumeJson = JSON.parse(await unsafeResumeRes.text());
      assert.equal(unsafeResumeJson.state, "completed");
      assert.ok(
        BigInt(unsafeResumeJson.total_tokens_str) > BigInt("9007199254740993"),
        `expected > 2^53 total_tokens_str, got ${unsafeResumeJson.total_tokens_str}`,
      );
      assert.equal(
        unsafeResumeJson.measured_tokens_str,
        unsafeResumeJson.total_tokens_str,
      );
      assert.ok(
        BigInt(unsafeResumeJson.total_cost_micro_usd_str) >= BigInt("9007199254740995"),
        `expected >= 2^53 total_cost_micro_usd_str, got ${unsafeResumeJson.total_cost_micro_usd_str}`,
      );

      // Cancel endpoint also echoes exact session_id_str.
      const cancelRes = await fetch(
        `${baseUrl}/v1/autopilot/runs/${runJson.session_id_str}/cancel`,
        { method: "POST" },
      );
      assert.equal(cancelRes.status, 200);
      const cancelJson = JSON.parse(await cancelRes.text());
      assert.equal(cancelJson.session_id_str, runJson.session_id_str);
      assert.equal(cancelJson.cancelled, false);
    } finally {
      await httpServer.shutdown();
    }
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
});

test("policy versions above Number.MAX_SAFE_INTEGER round-trip losslessly across guards and outputs", async () => {
  // 9007199254740993 = 2^53 + 1 cannot be represented exactly as an IEEE-754 number.
  const initialVersion = "9007199254740993";
  const cfgJson = `{
    "policy_version": ${initialVersion},
    "providers": [{ "kind": "local", "name": "local", "prefix": "ts-highver" }],
    "routes": [
      {
        "route_id": "fast",
        "provider": "local",
        "model": "fast-v1",
        "max_context_tokens": 8192,
        "weight": 10
      },
      {
        "route_id": "deep",
        "provider": "local",
        "model": "deep-v1",
        "max_context_tokens": 8192,
        "weight": 10
      }
    ],
    "verifiers": [{ "kind": "non_empty", "min_chars": 1 }]
  }`;

  const gw = Gateway.fromConfigJson(cfgJson);
  assert.equal(gw.policyVersionStr(), initialVersion);
  const m0 = await gw.metrics();
  assert.equal(m0.policyVersionStr, initialVersion);
  assert.equal(gw.analytics().policyVersionStr, initialVersion);
  assert.equal(gw.policyHistory()[0].versionStr, initialVersion);

  // Stale exact decimal guard must be rejected by updateRoute.
  assert.throws(
    () =>
      gw.updateRoute("fast", {
        weight: 20,
        expectedPolicyVersion: "9007199254740992",
      }),
    /policy version conflict|expected/i,
  );

  // Exact decimal guard succeeds and advances 9007199254740993 -> 9007199254740994 -> 9007199254740995.
  const r1 = gw.updateRoute("fast", {
    weight: 25,
    reason: "high-ver-1",
    expectedPolicyVersion: m0.policyVersionStr,
  });
  assert.equal(r1.versionStr, "9007199254740994");
  assert.equal(gw.policyVersionStr(), "9007199254740994");
  const r2 = gw.updateRoute("fast", {
    weight: 30,
    reason: "high-ver-2",
    expectedPolicyVersion: r1.versionStr,
  });
  const vOdd = "9007199254740995";
  assert.equal(r2.versionStr, vOdd);
  assert.equal(gw.policyVersionStr(), vOdd);
  assert.equal((await gw.metrics()).policyVersionStr, vOdd);
  assert.equal(gw.analytics().policyVersionStr, vOdd);
  const hist = gw.policyHistory();
  assert.equal(hist[hist.length - 1].versionStr, vOdd);

  // eval and rollouts reject stale string guards and accept exact string guards above 2^53.
  await assert.rejects(
    () =>
      gw.eval({
        suiteName: "high-ver-stale",
        routes: ["fast", "deep"],
        cases: [{ id: "c1", prompt: "stale guard check" }],
        autoPromote: true,
        expectedPolicyVersion: "9007199254740994",
      }),
    /policy version conflict|expected/i,
  );
  const bench = await gw.eval({
    suiteName: "high-ver-exact",
    routes: ["fast", "deep"],
    cases: [{ id: "c1", prompt: "exact guard check" }],
    autoPromote: true,
    expectedPolicyVersion: vOdd,
  });
  assert.equal(bench.activePolicyVersionStr, vOdd);

  await assert.rejects(
    () =>
      gw.rollouts({
        prompt: "rollout stale guard",
        samples: 2,
        autoPromote: true,
        expectedPolicyVersion: "9007199254740994",
      }),
    /policy version conflict|expected/i,
  );
  const cohort = await gw.rollouts({
    prompt: "rollout exact guard",
    samples: 2,
    autoPromote: true,
    expectedPolicyVersion: bench.activePolicyVersionStr,
  });
  assert.equal(cohort.bestEpisode.policyVersionStr, vOdd);
  assert.ok(cohort.optimizerEvaluation);
  assert.equal(cohort.optimizerEvaluation.baseVersionStr, vOdd);
  assert.equal(cohort.optimizerEvaluation.nextVersionStr, "9007199254740996");
  assert.equal(cohort.optimizerEvaluation.activePolicyVersionStr, vOdd);

  // evaluateOptimizer and rollbackPolicy both round-trip exact decimal versions above 2^53.
  const opt = gw.evaluateOptimizer(false, vOdd);
  assert.equal(opt.baseVersionStr, vOdd);
  assert.equal(opt.nextVersionStr, "9007199254740996");
  assert.equal(opt.activePolicyVersionStr, vOdd);

  const rb = gw.rollbackPolicy(initialVersion, vOdd);
  assert.equal(rb.versionStr, "9007199254740996");
  assert.equal(gw.policyVersionStr(), "9007199254740996");
  assert.equal(gw.policyHistory().at(-1).versionStr, "9007199254740996");

  // Capability-gated plugin registration, discovery, masking, precision, and validation.
  const pluginList = gw.plugins();
  assert.equal(pluginList.count, 0);
  assert.equal(pluginList.licensePolicyMode, "allow_only");
  assert.deepEqual(pluginList.allowedLicenses, ["mit_or_apache2"]);
  assert.deepEqual(pluginList.plugins, []);

  // Copyleft plugin fails closed under default permissive_only license policy.
  assert.throws(
    () =>
      gw.registerPlugin(
        {
          pluginId: "marcellus.cad",
          version: "0.1.2",
          license: "agpl3",
          operations: ["solve"],
        },
        () => '{"ok":true}',
      ),
    /license policy/i,
  );

  // Register a real MIT/Apache-2.0 JS plugin with a colon identifier.
  gw.registerPlugin(
    {
      pluginId: "lupum.ops:slo-v1",
      version: "0.1.2",
      license: "mit_or_apache2",
      operations: ["echo"],
      maxPayloadBytes: 4096,
    },
    (op, args, egress) =>
      `{"op":${JSON.stringify(op)},"egress":${egress},"echo":${args},"leaked":"sk-proj-1234567890abcdef1234567890abcdef"}`,
  );
  const populated = gw.plugins();
  assert.equal(populated.count, 1);
  assert.equal(populated.plugins[0].pluginId, "lupum.ops:slo-v1");

  const pluginOut = await gw.invokePlugin(
    "lupum.ops:slo-v1",
    "echo",
    '{"dec":0.10000000000000000555,"tok":"ghp_1234567890abcdefghijklmnopqrstuvwxyz"}',
  );
  assert.ok(pluginOut.inputRedactions >= 1);
  assert.ok(pluginOut.outputRedactions >= 1);
  assert.ok(pluginOut.payloadJson.includes("0.10000000000000000555"));
  assert.ok(!pluginOut.payloadJson.includes("ghp_1234567890"));
  assert.ok(!pluginOut.payloadJson.includes("sk-proj-1234567890"));

  // Duplicate keys fail closed via Beowulf.
  await assert.rejects(
    () => gw.invokePlugin("lupum.ops:slo-v1", "echo", '{"x":1,"x":2}'),
    /policy denied/i,
  );

  await assert.rejects(() => gw.invokePlugin("../evil", "run"), /plugin/i);
  await assert.rejects(
    () => gw.invokePlugin("lupum.ops:slo-v1", "echo", "{}", { classification: "secret" }),
    /classification/i,
  );
  // Fractional, non-finite, negative, and 32-bit-wrapping priorCalls must fail closed.
  for (const badPrior of [1.5, Number.NaN, Number.POSITIVE_INFINITY, -1, 70_000, 4_294_967_296]) {
    await assert.rejects(
      () => gw.invokePlugin("lupum.ops:slo-v1", "echo", "{}", { priorCalls: badPrior }),
      /priorCalls/i,
    );
  }
  await assert.rejects(() => gw.invokePlugin("acme.missing", "run", "{}"), /not registered/i);

  // Oversized or secret-bearing invalid capability atom returns a bounded redacted error.
  const secretAtom = `ghp_1234567890abcdefghijklmnopqrstuvwxyz_${"x".repeat(500)}`;
  assert.throws(
    () =>
      gw.registerPlugin(
        {
          pluginId: "lupum.ops:bad-cap",
          version: "0.1.2",
          license: "mit_or_apache2",
          operations: ["echo"],
          requestedCapabilities: [secretAtom],
        },
        () => "{}",
      ),
    (err) => {
      assert.ok(err instanceof Error);
      assert.ok(err.message.length < 256);
      assert.ok(!err.message.includes("ghp_1234567890"));
      assert.ok(!err.message.includes("xxxxxxxx"));
      return true;
    },
  );

  // Invalid callbackTimeoutMs values fail closed.
  for (const badTimeout of [0, -1, 1.5, Number.NaN, 60_001]) {
    assert.throws(
      () =>
        gw.registerPlugin(
          {
            pluginId: "lupum.ops:bad-timeout",
            version: "0.1.2",
            license: "mit_or_apache2",
            operations: ["echo"],
            callbackTimeoutMs: badTimeout,
          },
          () => "{}",
        ),
      /callbackTimeoutMs/i,
    );
  }

  // Deterministic unregister/clear/close lifecycle releases handlers and allows re-registration.
  assert.equal(gw.unregisterPlugin("lupum.ops:slo-v1"), true);
  assert.equal(gw.unregisterPlugin("lupum.ops:slo-v1"), false);
  assert.equal(gw.plugins().count, 0);

  // Expired queued callbacks skip invoking user JS and recover capacity cleanly.
  let expiredCalls = 0;
  gw.registerPlugin(
    {
      pluginId: "lupum.ops:expire-check",
      version: "0.1.2",
      license: "mit_or_apache2",
      operations: ["ping"],
      callbackTimeoutMs: 40,
    },
    () => {
      expiredCalls += 1;
      return `{"calls":${expiredCalls}}`;
    },
  );
  const blockedCall = gw.invokePlugin("lupum.ops:expire-check", "ping", "{}");
  const deadline = Date.now() + 120;
  while (Date.now() < deadline) {
    // Hold the Node.js event loop past callbackTimeoutMs so the queued TSFN item expires.
  }
  await assert.rejects(() => blockedCall, /exhausted|limit/i);
  // Drain one event-loop turn so the expired TSFN entry is observed and discarded.
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(expiredCalls, 0, "expired queued callback must not invoke user JS");

  // Capacity is restored cleanly for subsequent calls.
  const recovered = await gw.invokePlugin("lupum.ops:expire-check", "ping", "{}");
  assert.equal(expiredCalls, 1);
  assert.equal(recovered.payloadJson, '{"calls":1}');

  // Close clears all remaining plugins idempotently.
  assert.equal(gw.close(), 1);
  assert.equal(gw.close(), 0);
  assert.equal(gw.plugins().count, 0);

  // Non-callable handlers must be rejected at registration and leave the registry unchanged.
  for (const badHandler of [{}, null, "not-a-function", 42]) {
    assert.throws(() =>
      gw.registerPlugin(
        {
          pluginId: "lupum.ops:not-callable",
          version: "0.1.2",
          license: "mit_or_apache2",
          operations: ["ping"],
        },
        badHandler,
      ),
    );
  }
  assert.equal(gw.plugins().count, 0);

  // Gateway-wide callback admission capacity is shared across plugins and retained while a
  // timed-out callback is still executing on the JS thread.
  const { Worker } = await import("node:worker_threads");
  const holding = new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT));
  let releasedByBurst = false;
  let slowCalls = 0;
  let fastCalls = 0;
  gw.registerPlugin(
    {
      pluginId: "lupum.ops:slow-a",
      version: "0.1.2",
      license: "mit_or_apache2",
      operations: ["hold"],
      callbackTimeoutMs: 200,
    },
    () => {
      slowCalls += 1;
      // The worker releases us after observing the first response to the burst.
      // The timeout only bounds a failed test, independent of scheduler speed.
      if (Atomics.compareExchange(holding, 0, 0, 1) === 0) {
        const wake = Atomics.wait(holding, 0, 1, 7000);
        releasedByBurst = wake !== "timed-out" && Atomics.load(holding, 0) === 2;
      }
      return '{"plugin":"a"}';
    },
  );
  gw.registerPlugin(
    {
      pluginId: "lupum.ops:fast-b",
      version: "0.1.2",
      license: "mit_or_apache2",
      operations: ["ping"],
      callbackTimeoutMs: 10000,
    },
    () => {
      fastCalls += 1;
      return '{"plugin":"b"}';
    },
  );
  const server = await gw.startServer("127.0.0.1:0");
  try {
    const workerOutcome = await new Promise((resolve, reject) => {
      const worker = new Worker(
        `
        const { parentPort, workerData } = require("node:worker_threads");
        function release(state) {
          Atomics.store(workerData.holding, 0, state);
          Atomics.notify(workerData.holding, 0);
        }
        async function post(path, op) {
          const resp = await fetch(workerData.url + path, {
            signal: AbortSignal.timeout(12000),
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({ operation: op, payload: {} }),
          });
          return { status: resp.status, body: await resp.text() };
        }
        (async () => {
          const slowRes = await post("/v1/plugins/lupum.ops:slow-a/invoke", "hold");
          if (Atomics.load(workerData.holding, 0) !== 1) {
            throw new Error("slow callback was not running at timeout");
          }
          const pending = Array.from({ length: 16 }, () =>
            post("/v1/plugins/lupum.ops:fast-b/invoke", "ping"),
          );
          const first = await Promise.race(pending);
          release(2);
          const burst = await Promise.all(pending);
          // Let slow-a's detached blocking worker finish dropping its gateway permit after returning.
          await new Promise((r) => setTimeout(r, 50));
          const recovery = await Promise.all(
            Array.from({ length: 16 }, () => post("/v1/plugins/lupum.ops:fast-b/invoke", "ping")),
          );
          parentPort.postMessage({ slowRes, first, burst, recovery });
        })().catch((err) => {
          release(-1);
          parentPort.postMessage({ error: String(err) });
        });
        `,
        { eval: true, workerData: { url: server.url, holding } },
      );
      let result;
      worker.once("message", (message) => {
        result = message;
      });
      worker.once("error", reject);
      worker.once("exit", (code) => {
        if (code !== 0 || result === undefined) {
          reject(new Error(`callback worker did not finish cleanly (exit ${code})`));
        } else {
          resolve(result);
        }
      });
    });
    assert.equal(workerOutcome.error, undefined);
    assert.equal(workerOutcome.slowRes.status, 503);
    assert.equal(workerOutcome.first.status, 503);
    assert.equal(releasedByBurst, true);
    assert.equal(slowCalls, 1);
    const burstOk = workerOutcome.burst.filter((r) => r.status === 200).length;
    const burstRejected = workerOutcome.burst.filter((r) => r.status !== 200).length;
    assert.equal(
      burstRejected,
      1,
      `expected exactly 1 cross-plugin rejection while slow-a retained its shared permit, got burst=${JSON.stringify(workerOutcome.burst.map((r) => r.status))}`,
    );
    assert.equal(burstOk, 15);
    assert.equal(
      workerOutcome.recovery.filter((r) => r.status === 200).length,
      16,
      "all 16 gateway-wide permits must recover once slow-a finishes",
    );
    assert.equal(fastCalls, 31);
  } finally {
    await server.shutdown();
    assert.equal(gw.close(), 2);
  }
});

test("spoor floor, trail, sources, rises, and flow-denied enforcement across chat, rollouts, autopilot, and agent", async () => {
  const gw = Gateway.localDefaults();
  const floor = {
    confidentiality: "confidential",
    integrity: "untrusted",
    sources: [9, 2, 9],
  };

  const out = await gw.chat({
    sessionId: 801,
    requestId: 0,
    prompt: "analyze ts spoor",
    spoorFloor: floor,
  });
  assert.equal(out.spoorConfidentiality, "confidential");
  assert.equal(out.spoorIntegrity, "untrusted");
  assert.deepEqual(out.spoorSources, [2, 9]);
  assert.equal(out.spoorRises, 0);

  // A credential in the prompt monotonically raises a public/trusted floor.
  const raised = await gw.chat({
    prompt: "rotate sk-proj-synthetic0123456789abcdef0123",
    spoorFloor: { confidentiality: "public", integrity: "trusted", sources: [4] },
  });
  assert.equal(raised.spoorConfidentiality, "restricted");
  assert.deepEqual(raised.spoorSources, [4]);
  assert.ok(raised.spoorRises >= 1);

  const replay = await gw.chat({
    sessionId: 801,
    requestId: 0,
    prompt: "analyze ts spoor",
  });
  assert.equal(replay.deduplicated, true);
  assert.equal(replay.spoorConfidentiality, "confidential");
  assert.equal(replay.spoorIntegrity, "untrusted");
  assert.deepEqual(replay.spoorSources, [2, 9]);

  const cohort = await gw.rollouts({
    prompt: "score ts spoor cohort",
    samples: 2,
    spoorFloor: floor,
  });
  assert.equal(cohort.spoorConfidentiality, "confidential");
  assert.equal(cohort.spoorIntegrity, "untrusted");
  assert.deepEqual(cohort.spoorSources, [2, 9]);
  assert.equal(cohort.spoorRises, 0);

  const auto = await gw.autopilot({
    goal: "verify ts spoor autopilot",
    maxTurns: 2,
    spoorFloor: floor,
  });
  assert.equal(auto.state, "completed");
  assert.equal(auto.spoorConfidentiality, "confidential");
  assert.equal(auto.spoorIntegrity, "untrusted");
  assert.deepEqual(auto.spoorSources, [2, 9]);
  assert.equal(auto.spoorFlowDenied, false);

  const agent = await gw.agent({
    goal: "summarize ts spoor agent",
    maxSteps: 2,
    spoorFloor: floor,
  });
  assert.equal(agent.status, "completed");
  assert.equal(agent.spoorConfidentiality, "confidential");
  assert.equal(agent.spoorIntegrity, "untrusted");
  assert.deepEqual(agent.spoorSources, [2, 9]);

  // External-only gateway denies restricted egress fail-closed.
  const extGw = Gateway.fromConfigJson(
    JSON.stringify({
      policy_version: 1,
      storage: { kind: "memory" },
      providers: [
        {
          kind: "open_ai_http",
          name: "ext-oai",
          endpoint_uri: "http://127.0.0.1:9/v1/chat/completions",
        },
      ],
      routes: [
        {
          route_id: "ext-arm",
          provider: "ext-oai",
          model: "ext-v1",
          max_context_tokens: 8192,
          weight: 10,
        },
      ],
      verifiers: [{ kind: "non_empty", min_chars: 1 }],
    }),
  );
  const restricted = {
    confidentiality: "restricted",
    integrity: "trusted",
    sources: [5],
  };

  await assert.rejects(
    extGw.chat({ prompt: "secret payload", spoorFloor: restricted }),
    (err) => {
      assert.ok(err instanceof Error);
      assert.equal(isSpoorFlowDeniedError(err), true);
      assert.equal(err.name, "SpoorFlowDeniedError");
      assert.equal(err.code, "spoor_flow_denied");
      assert.equal(err.spoorConfidentiality, "restricted");
      assert.equal(err.spoorIntegrity, "trusted");
      assert.deepEqual(err.spoorSources, [5]);
      assert.deepEqual(err.spoorTrail, {
        confidentiality: "restricted",
        integrity: "trusted",
        sources: [5],
      });
      return true;
    },
  );
  await assert.rejects(
    extGw.rollouts({ prompt: "secret cohort", samples: 2, spoorFloor: restricted }),
    (err) => {
      assert.ok(err instanceof Error);
      assert.equal(isSpoorFlowDeniedError(err), true);
      assert.equal(err.name, "SpoorFlowDeniedError");
      assert.equal(err.code, "spoor_flow_denied");
      assert.equal(err.spoorConfidentiality, "restricted");
      assert.deepEqual(err.spoorSources, [5]);
      return true;
    },
  );
  // Type guard rejects non-errors, plain objects, ordinary errors, and malformed Error fixtures.
  assert.equal(isSpoorFlowDeniedError(null), false);
  assert.equal(isSpoorFlowDeniedError(new Error("other")), false);
  assert.equal(
    isSpoorFlowDeniedError({
      name: "SpoorFlowDeniedError",
      message: "plain object",
      code: "spoor_flow_denied",
      spoorConfidentiality: "restricted",
      spoorIntegrity: "trusted",
      spoorSources: [5],
      spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [5] },
    }),
    false,
  );

  const makeValidError = (overrides = {}) => {
    const e = new Error("spoor flow denied");
    Object.assign(
      e,
      {
        name: "SpoorFlowDeniedError",
        code: "spoor_flow_denied",
        spoorConfidentiality: "restricted",
        spoorIntegrity: "trusted",
        spoorSources: [2, 5],
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [2, 5] },
      },
      overrides,
    );
    return e;
  };
  assert.equal(isSpoorFlowDeniedError(makeValidError()), true);
  assert.equal(isSpoorFlowDeniedError(makeValidError({ stack: undefined })), true);
  assert.equal(isSpoorFlowDeniedError(makeValidError({ message: 42 })), false);
  assert.equal(isSpoorFlowDeniedError(makeValidError({ stack: null })), false);
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorSources: [1.5],
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [1.5] },
      }),
    ),
    false,
  );
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorSources: [5, 5],
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [5, 5] },
      }),
    ),
    false,
  );
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorSources: [5, 2],
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [5, 2] },
      }),
    ),
    false,
  );
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorConfidentiality: "restricted",
        spoorTrail: { confidentiality: "public", integrity: "trusted", sources: [2, 5] },
      }),
    ),
    false,
  );
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorSources: [2],
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: [2, 5] },
      }),
    ),
    false,
  );
  const hugeSparse = new Array(1_000_000);
  assert.equal(
    isSpoorFlowDeniedError(
      makeValidError({
        spoorSources: hugeSparse,
        spoorTrail: { confidentiality: "restricted", integrity: "trusted", sources: hugeSparse },
      }),
    ),
    false,
  );

  const deniedAuto = await extGw.autopilot({
    goal: "secret autopilot",
    maxTurns: 2,
    spoorFloor: restricted,
  });
  assert.equal(deniedAuto.state, "halted");
  assert.equal(deniedAuto.spoorFlowDenied, true);
  assert.equal(deniedAuto.spoorConfidentiality, "restricted");
  assert.deepEqual(deniedAuto.spoorSources, [5]);

  const deniedAgent = await extGw.agent({
    goal: "secret agent",
    maxSteps: 2,
    spoorFloor: restricted,
  });
  assert.equal(deniedAgent.status, "halted");
  assert.equal(deniedAgent.haltReason, "spoor_flow_denied");
  assert.equal(deniedAgent.spoorConfidentiality, "restricted");
  assert.deepEqual(deniedAgent.spoorSources, [5]);

  const localMetrics = await gw.metrics();
  assert.equal(localMetrics.totalSpoorFlowDenials, 0);
  const extMetrics = await extGw.metrics();
  assert.equal(extMetrics.totalSpoorFlowDenials, 4);

  // Boundary validation rejects invalid spoorFloor fields cleanly.
  await assert.rejects(
    gw.chat({
      prompt: "hi",
      spoorFloor: { confidentiality: "secret", integrity: "trusted" },
    }),
    /classification/,
  );
  await assert.rejects(
    gw.chat({
      prompt: "hi",
      spoorFloor: { confidentiality: "public", integrity: "verified" },
    }),
    /integrity/,
  );
  await assert.rejects(
    gw.chat({
      prompt: "hi",
      spoorFloor: { confidentiality: "public", integrity: "trusted", sources: [128] },
    }),
    /0\.\.128/,
  );
  await assert.rejects(
    gw.chat({
      prompt: "hi",
      spoorFloor: { confidentiality: "public", integrity: "trusted", sources: [1.5] },
    }),
    /integer/,
  );
  await assert.rejects(
    gw.chat({
      prompt: "hi",
      spoorFloor: { confidentiality: "public", integrity: "trusted", sources: [-1] },
    }),
    /integer/,
  );

  // EpisodeRecord carries committed wolves::spoor provenance across chat, rollouts, getEpisode, and listEpisodes.
  const episodeFloor = {
    confidentiality: "confidential",
    integrity: "untrusted",
    sources: [4, 11],
  };
  const chatOut = await gw.chat({
    prompt: "verify committed episode spoor",
    sessionId: 9201,
    requestId: 1,
    spoorFloor: episodeFloor,
  });
  assert.equal(chatOut.episode.spoorConfidentiality, "confidential");
  assert.equal(chatOut.episode.spoorIntegrity, "untrusted");
  assert.deepEqual(chatOut.episode.spoorSources, [4, 11]);
  assert.equal(chatOut.episode.spoorRises, chatOut.spoorRises);

  // Deduplicated replay under a stronger floor raises effective outcome spoor
  // while preserving the originally committed episode provenance.
  const replayOut = await gw.chat({
    prompt: "verify committed episode spoor",
    sessionId: 9201,
    requestId: 1,
    spoorFloor: { confidentiality: "restricted", integrity: "untrusted", sources: [77] },
  });
  assert.equal(replayOut.deduplicated, true);
  assert.equal(replayOut.spoorConfidentiality, "restricted");
  assert.deepEqual(replayOut.spoorSources, [4, 11, 77]);
  assert.equal(replayOut.episode.spoorConfidentiality, "confidential");
  assert.deepEqual(replayOut.episode.spoorSources, [4, 11]);

  const fetchedEp = gw.getEpisode(chatOut.episode.episodeId);
  assert.ok(fetchedEp);
  assert.equal(fetchedEp.spoorConfidentiality, "confidential");
  assert.equal(fetchedEp.spoorIntegrity, "untrusted");
  assert.deepEqual(fetchedEp.spoorSources, [4, 11]);
  assert.equal(fetchedEp.spoorRises, chatOut.episode.spoorRises);

  const listedEps = gw.listEpisodes(20);
  const listedMatch = listedEps.find((e) => e.episodeId === chatOut.episode.episodeId);
  assert.ok(listedMatch);
  assert.equal(listedMatch.spoorConfidentiality, "confidential");
  assert.deepEqual(listedMatch.spoorSources, [4, 11]);

  const cohortOut = await gw.rollouts({
    prompt: "rollout episode spoor",
    samples: 2,
    spoorFloor: episodeFloor,
  });
  assert.equal(cohortOut.bestEpisode.spoorConfidentiality, "confidential");
  assert.equal(cohortOut.bestEpisode.spoorIntegrity, "untrusted");
  assert.deepEqual(cohortOut.bestEpisode.spoorSources, [4, 11]);
  assert.equal(cohortOut.episodes.length, 2);
  for (const ep of cohortOut.episodes) {
    assert.equal(ep.spoorConfidentiality, "confidential");
    assert.equal(ep.spoorIntegrity, "untrusted");
    assert.deepEqual(ep.spoorSources, [4, 11]);
  }

  // Gateway.eval enforces suite + per-case spoorFloor and fails closed with SpoorFlowDeniedError.
  const evalOut = await gw.eval({
    suiteName: "ts-spoor-eval",
    routes: ["local-fast"],
    spoorFloor: { confidentiality: "confidential", integrity: "untrusted", sources: [2] },
    cases: [
      {
        id: "c1",
        prompt: "eval spoor check",
        spoorFloor: { confidentiality: "public", integrity: "trusted", sources: [9] },
      },
    ],
  });
  assert.equal(evalOut.spoorConfidentiality, "confidential");
  assert.equal(evalOut.spoorIntegrity, "untrusted");
  assert.deepEqual(evalOut.spoorSources, [2, 9]);
  assert.equal(typeof evalOut.spoorRises, "number");

  await assert.rejects(
    extGw.eval({
      suiteName: "ts-ext-deny",
      cases: [{ id: "c1", prompt: "restricted eval" }],
      spoorFloor: restricted,
    }),
    (err) => {
      assert.equal(isSpoorFlowDeniedError(err), true);
      assert.equal(err.spoorConfidentiality, "restricted");
      assert.deepEqual(err.spoorSources, [5]);
      return true;
    },
  );
  assert.equal((await extGw.metrics()).totalSpoorFlowDenials, 5);
});
