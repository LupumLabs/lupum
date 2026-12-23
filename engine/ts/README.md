# lupum (TypeScript & Node.js)

`lupum` for TypeScript and Node.js is LUPUM's native Node-API SDK (`MIT OR Apache-2.0`) for embedded model routing, capability-gated JavaScript plugins, RLVR verification, lossless 64-bit/128-bit autopilot orchestration, and live HTTP/SSE serving. It ships complete TypeScript declarations (`index.d.ts`) and non-blocking native `Promise` APIs backed by Tokio.

## Install

```sh
npm install lupum
```

Prebuilt native addons are published for macOS on Apple silicon. On other platforms, install succeeds but the native addon cannot load until you build it from the [repository](https://github.com/LupumLabs/lupum/tree/main/engine/ts) as shown in [Build & Test Locally](#build--test-locally).

## Quickstart

### Routed Chat, Capability-Gated Plugins & Live Server

```ts
import { Gateway } from "lupum";

const gw = Gateway.localDefaults();

// Routed, verified turn with a USD cost ceiling
const outcome = await gw.chat({
  model: "local-fast",
  taskGroup: "prove-lemma",
  maxCostUsd: 0.05,
  messages: [{ role: "user", content: "verify invariant" }],
});
console.log(outcome.episode.routeId, outcome.episode.allVerifiersPassed);

// Register a JS handler behind wolves/beowulf capability and license checks
gw.registerPlugin(
  {
    pluginId: "lupum.ops:slo-v1",
    version: "0.1.2",
    license: "mit_or_apache2",
    operations: ["echo"],
    maxPayloadBytes: 4096,
  },
  (op, args, egress) => `{"op":${JSON.stringify(op)},"egress":${egress},"echo":${args}}`,
);

const result = await gw.invokePlugin("lupum.ops:slo-v1", "echo", '{"ok":true}');
console.log(result.payloadJson, result.inputRedactions, result.outputRedactions);

// Start the full HTTP/SSE gateway server with graceful shutdown
const server = await gw.startServer("127.0.0.1:0");
try {
  const res = await fetch(`${server.url}/healthz`);
  console.log(await res.json());
} finally {
  await server.shutdown();
  gw.close(); // deterministically release registered JS plugin handlers
}
```

### Exact 64-Bit & 128-Bit Policy Versions and Autopilot Totals

Fields that can exceed `Number.MAX_SAFE_INTEGER` (`2^53 - 1`) also expose exact base-10 string representations:

- **Policy versions, offsets, and route rates:** `expectedPolicyVersion` inputs and `policyVersionStr`, `versionStr`, `baseVersionStr`, `nextVersionStr`, `activePolicyVersionStr`, `committedOffsetStr`, `costInMicroUsdPer1KStr`, and `costOutMicroUsdPer1KStr` outputs across `updateRoute`, `rollbackPolicy`, `policyVersionStr`, `policyHistory`, `evaluateOptimizer`, `metrics`, `analytics`, `rollouts`, and `eval`.
- **Autopilot IDs and 128-bit billing totals:** `sessionId`, `firstRequestId`, `requestId`, `measuredTokens`, and `measuredCostMicroUsd` string inputs plus `sessionIdStr`, `unresolvedSpendRequestStr`, `pendingBillingRequestIds`, `totalTokensStr`, `measuredTokensStr`, `totalCostMicroUsdStr`, and `measuredCostMicroUsdStr` outputs across `autopilot`, `listPendingBillingSessions`, `reconcileAutopilotSpend`, and `resumeAutopilot`.
- Episode, rollout, and eval `sessionId` / `requestId` fields remain JS `number` values.

## Build & Test Locally

Requires Rust 1.98+ and Node.js 18+.

```sh
cd engine/ts
npm install
npm run build
npm run typecheck
npm test
```

## Documentation & Ecosystem

- Repository, Rust crates, Python/Ruby SDKs, and hosted console: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Docs and prebuilt binaries: [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
Distributions include both `LICENSE-APACHE` and `LICENSE-MIT`.
