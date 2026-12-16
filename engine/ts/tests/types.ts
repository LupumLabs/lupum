import {
  analyzeDocumentJson,
  analyzeMediaBytesJson,
  auditDecisionTextJson,
  type AutopilotRunReport,
  type EpisodeRecord,
  Gateway,
  type GatewayMetrics,
  type GatewayServer,
  inspectSecurityJson,
  type OptimizerEvaluation,
  reviewPatchJson,
  type RoutedOutcome,
} from "../index.js";

export async function typecheckApi(): Promise<{
  outcome: RoutedOutcome;
  report: AutopilotRunReport;
  metrics: GatewayMetrics;
  episodes: EpisodeRecord[];
  evalRes: OptimizerEvaluation;
  server: GatewayServer;
}> {
  const gw = Gateway.localDefaults();

  const outcome = await gw.executeMessage({
    sessionId: 1,
    requestId: 0,
    routeHint: "local-fast",
    taskGroup: "typecheck",
    messages: [{ role: "user", content: "hello" }],
  });

  const report = await gw.runAutopilot({
    sessionId: 2,
    firstRequestId: 0,
    goal: "verify invariant",
    maxTurns: 3,
  });

  const metrics = await gw.metrics();
  const episodes = gw.listEpisodes(10);
  const evalRes = gw.evaluateOptimizer(false);
  const reclaimed: number = await gw.compactStorageBelow(1);
  void reclaimed;

  const _docJson: string = analyzeDocumentJson("= Title\n", "brief.typ");
  const _mediaJson: string = analyzeMediaBytesJson("sample.png", Buffer.alloc(0));
  const _secJson: string = inspectSecurityJson("safe text");
  const _revJson: string = reviewPatchJson("");
  const _ethJson: string = auditDecisionTextJson("verified");
  void _docJson;
  void _mediaJson;
  void _secJson;
  void _revJson;
  void _ethJson;

  const server = await gw.startServer("127.0.0.1:0");
  const _url: string = server.url;
  const _addr: string = server.address;
  const _running: boolean = server.isRunning;
  void _url;
  void _addr;
  void _running;
  await server.shutdown();

  return { outcome, report, metrics, episodes, evalRes, server };
}
