import {
  type AutopilotReconcileResult,
  type AutopilotRunReport,
  type EpisodeRecord,
  type EvalSuiteResult,
  Gateway,
  type GatewayMetrics,
  type GatewayServer,
  isSpoorFlowDeniedError,
  type OptimizerEvaluation,
  type PendingBillingSessionInfo,
  type PluginInvokeResult,
  type PluginListInfo,
  type RolloutCohortReport,
  type RoutedOutcome,
  type RouteTelemetryInfo,
  type SpoorFloorInput,
  type SpoorFlowDeniedError,
  type SpoorTrail,
} from "../index.js";

export async function typecheckApi(): Promise<{
  outcome: RoutedOutcome;
  report: AutopilotRunReport;
  bench: EvalSuiteResult;
  routes: RouteTelemetryInfo[];
  metrics: GatewayMetrics;
  episodes: EpisodeRecord[];
  evalRes: OptimizerEvaluation;
  server: GatewayServer;
}> {
  const gw = Gateway.localDefaults();

  const spoorFloor: SpoorFloorInput = {
    confidentiality: "confidential",
    integrity: "untrusted",
    sources: [3, 7],
  };

  const outcome = await gw.chat({
    sessionId: 1,
    requestId: 0,
    model: "local-fast",
    taskGroup: "typecheck",
    maxCostUsd: 0.05,
    messages: [{ role: "user", content: "hello" }],
    spoorFloor,
  });
  const _outSpoorConf: string = outcome.spoorConfidentiality;
  const _outSpoorInt: string = outcome.spoorIntegrity;
  const _outSpoorSources: Array<number> = outcome.spoorSources;
  const _outSpoorRises: number = outcome.spoorRises;
  void _outSpoorConf;
  void _outSpoorInt;
  void _outSpoorSources;
  void _outSpoorRises;

  const rollout: RolloutCohortReport = await gw.rollouts({
    prompt: "verify rollout",
    samples: 2,
    spoorFloor,
  });
  const _rolloutSpoorSources: Array<number> = rollout.spoorSources;
  const _rolloutSpoorRises: number = rollout.spoorRises;
  void _rolloutSpoorSources;
  void _rolloutSpoorRises;

  const report = await gw.autopilot({
    goal: "verify invariant",
    maxTurns: 3,
    spoorFloor,
  });
  const _reportSpoorSources: Array<number> = report.spoorSources;
  const _reportFlowDenied: boolean = report.spoorFlowDenied;
  void _reportSpoorSources;
  void _reportFlowDenied;
  const pending: PendingBillingSessionInfo[] = gw.listPendingBillingSessions();
  const _pendingTokStr: string | undefined = pending[0]?.totalTokensStr;
  const _pendingCostStr: string | undefined = pending[0]?.totalCostMicroUsdStr;
  const _pendingSpoorSources: Array<number> | undefined = pending[0]?.spoorSources;
  void _pendingTokStr;
  void _pendingCostStr;
  void _pendingSpoorSources;

  const agentRes = await gw.agent({
    goal: "check spoor",
    spoorFloor,
  });
  const _agentSpoorSources: Array<number> = agentRes.spoorSources;
  void _agentSpoorSources;
  const _handleDenied = (err: unknown): SpoorTrail | undefined => {
    if (isSpoorFlowDeniedError(err)) {
      const denied: SpoorFlowDeniedError = err;
      const _asErr: Error = denied;
      const _name: "SpoorFlowDeniedError" = denied.name;
      const _code: "spoor_flow_denied" = denied.code;
      const _conf: string = denied.spoorConfidentiality;
      const _integ: string = denied.spoorIntegrity;
      const _sources: Array<number> = denied.spoorSources;
      void _asErr;
      void _name;
      void _code;
      void _conf;
      void _integ;
      void _sources;
      return denied.spoorTrail;
    }
    return undefined;
  };
  void _handleDenied;
  const _reconcileFn: (
    input: Parameters<Gateway["reconcileAutopilotSpend"]>[0],
  ) => Promise<AutopilotReconcileResult> = (i) => gw.reconcileAutopilotSpend(i);
  void _reconcileFn;

  const bench = await gw.eval({
    suiteName: "ts-typecheck",
    cases: [{ id: "c1", prompt: "hi" }],
    expectedPolicyVersion: "9007199254740993",
  });
  const _benchVerStr: string = bench.activePolicyVersionStr;
  const _benchSpoorConf: string = bench.spoorConfidentiality;
  const _benchSpoorInteg: string = bench.spoorIntegrity;
  const _benchSpoorSources: Array<number> = bench.spoorSources;
  const _benchSpoorRises: number = bench.spoorRises;
  void _benchVerStr;
  void _benchSpoorConf;
  void _benchSpoorInteg;
  void _benchSpoorSources;
  void _benchSpoorRises;

  const routes = gw.routes();
  const metrics = await gw.metrics();
  const _metricsVerStr: string = metrics.policyVersionStr;
  const _liveVerStr: string = gw.policyVersionStr();
  const _histVerStr: string | undefined = gw.policyHistory()[0]?.versionStr;
  const _analyticsVerStr: string = gw.analytics().policyVersionStr;
  void _metricsVerStr;
  void _liveVerStr;
  void _histVerStr;
  void _analyticsVerStr;
  const episodes = gw.listEpisodes(10);
  const _epVerStr: string | undefined = episodes[0]?.policyVersionStr;
  const _epSpoorConf: string | undefined = episodes[0]?.spoorConfidentiality;
  const _epSpoorInteg: string | undefined = episodes[0]?.spoorIntegrity;
  const _epSpoorSources: Array<number> | undefined = episodes[0]?.spoorSources;
  const _epSpoorRises: number | undefined = episodes[0]?.spoorRises;
  void _epVerStr;
  void _epSpoorConf;
  void _epSpoorInteg;
  void _epSpoorSources;
  void _epSpoorRises;
  const evalRes = gw.evaluateOptimizer(false, "9007199254740993");
  const _optBaseStr: string = evalRes.baseVersionStr;
  const _optNextStr: string = evalRes.nextVersionStr;
  const _optActiveStr: string = evalRes.activePolicyVersionStr;
  void _optBaseStr;
  void _optNextStr;
  void _optActiveStr;
  const updReceipt = gw.updateRoute("local-fast", {
    weight: 10,
    expectedPolicyVersion: "9007199254740993",
  });
  const _updVerStr: string = updReceipt.versionStr;
  const _updOffsetStr: string = updReceipt.committedOffsetStr;
  const _updCostInStr: string | undefined = updReceipt.targets[0]?.costInMicroUsdPer1KStr;
  const _updCostOutStr: string | undefined = updReceipt.targets[0]?.costOutMicroUsdPer1KStr;
  const rbReceipt = gw.rollbackPolicy("9007199254740993", "9007199254740994");
  const _rbVerStr: string = rbReceipt.versionStr;
  void _updVerStr;
  void _updOffsetStr;
  void _updCostInStr;
  void _updCostOutStr;
  void _rbVerStr;
  const reclaimed: number = await gw.compactStorageBelow(1);
  void reclaimed;

  const mcpText: string = await gw.mcp(
    JSON.stringify({ jsonrpc: "2.0", id: 1, method: "ping" }),
  );
  void mcpText;

  const pluginList: PluginListInfo = gw.plugins();
  const _pluginMode: string = pluginList.licensePolicyMode;
  gw.registerPlugin(
    {
      pluginId: "lupum.ops:slo-v1",
      version: "0.1.2",
      license: "mit_or_apache2",
      operations: ["echo"],
      callbackTimeoutMs: 5000,
    },
    (op: string, args: string, egress: boolean) =>
      JSON.stringify({ op, args, egress }),
  );
  const _unreg: boolean = gw.unregisterPlugin("lupum.ops:slo-v1");
  const _cleared: number = gw.clearPlugins();
  const _closed: number = gw.close();
  void _unreg;
  void _cleared;
  void _closed;
  const _invokePluginFn: () => Promise<PluginInvokeResult> = () =>
    gw.invokePlugin("lupum.ops:slo-v1", "echo", "{}", {
      classification: "internal",
      isExternalEgress: false,
      priorCalls: 0,
    });
  void _pluginMode;
  void _invokePluginFn;

  const server = await gw.startServer("127.0.0.1:0");
  const _url: string = server.url;
  const _addr: string = server.address;
  const _running: boolean = server.isRunning;
  const _spoorDenials: number = metrics.totalSpoorFlowDenials;
  void _url;
  void _addr;
  void _running;
  void _spoorDenials;
  await server.shutdown();

  return { outcome, report, bench, routes, metrics, episodes, evalRes, server };
}
