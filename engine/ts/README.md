# lupum (TypeScript & Node.js)

`lupum` for TypeScript and Node.js is the LUPUM native Node-API SDK (`MIT OR Apache-2.0`) for embedded model routing, capability-gated JavaScript plugins, RLVR verification, lossless 64-bit/128-bit autopilot orchestration, and live HTTP/SSE serving. It ships complete TypeScript declarations (`index.d.ts`) and non-blocking native `Promise` APIs backed by Tokio.

## Install

```sh
npm install lupum
```

## Quickstart

### Routed Chat, Capability-Gated Plugins & Live Server

```ts
import { Gateway } from "lupum";

const gw = Gateway.localDefaults();

// Routed, verified turn with USD cost ceiling
const outcome = await gw.chat({
  model: "local-fast",
  taskGroup: "prove-lemma",
  maxCostUsd: 0.05,
  messages: [{ role: "user", content: "verify invariant" }],
});
console.log(outcome.episode.routeId, outcome.episode.allVerifiersPassed);

// Register a JS handler behind wolves/beowulf capability & license enforcement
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

Fields and inputs that can exceed `Number.MAX_SAFE_INTEGER` (`2^53 - 1`) expose exact base-10 string forms on the APIs that carry them:

- **Policy versions, offsets, and route rates:** `expectedPolicyVersion` inputs and `policyVersionStr`, `versionStr`, `baseVersionStr`, `nextVersionStr`, `activePolicyVersionStr`, `committedOffsetStr`, `costInMicroUsdPer1KStr`, and `costOutMicroUsdPer1KStr` outputs across `updateRoute`, `rollbackPolicy`, `policyVersionStr`, `policyHistory`, `evaluateOptimizer`, `metrics`, `analytics`, `rollouts`, and `eval`.
- **Autopilot IDs and 128-bit billing totals:** `sessionId`, `firstRequestId`, `requestId`, `measuredTokens`, and `measuredCostMicroUsd` string inputs plus `sessionIdStr`, `unresolvedSpendRequestStr`, `pendingBillingRequestIds`, `totalTokensStr`, `measuredTokensStr`, `totalCostMicroUsdStr`, and `measuredCostMicroUsdStr` outputs across `autopilot`, `listPendingBillingSessions`, `reconcileAutopilotSpend`, and `resumeAutopilot`.
- Episode, rollout, and eval `sessionId`/`requestId` fields remain JS `number` values.

## Build & Test Locally

Requires Rust 1.98+ and Node.js 18+.

```sh
cd engine/ts
npm install
npm run build
npm run typecheck
npm test
```

## Other Languages & Hosted Tools

The LUPUM gateway and SDKs are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`)
- **TypeScript / Node.js:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/ts) (`npm install lupum`)
- **Ruby:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/rb) (`gem install lupum`)
- **Hosted Console & Docs:** [lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)

## LUPUM Ecosystem Repositories

| Repository | License | Scope |
| --- | --- | --- |
| [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Core `#![no_std]` kernels (`loup`, `lupe`, `lupo`, `loopem`, `wolves`, `beowulf`, `lupum-plugin`), `lupum` gateway & CLI, `lupi` monitor, and Python/TypeScript/Ruby SDKs |
| [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0` | Agentic harness and related AGPL-3.0 execution kernels |
| [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) | Repository license | RL environments, physics/audio/domain verifiers, and related work |
| [`LupumLabs/merci`](https://github.com/LupumLabs/merci) | Repository license | CI/CD pipelines, proof/safety auditing, and verification gates |

## License

Dual-licensed under either the MIT License or the Apache License, Version 2.0, at your option.
Distributions include both `LICENSE-APACHE` and `LICENSE-MIT`.
