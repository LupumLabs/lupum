# Lupum for Node.js & TypeScript

Native Node-API bindings for `lupum`, a deterministic model-routing gateway with
metered execution, verification, and replayable logs.

Includes full TypeScript declarations (`index.d.ts`), non-blocking native `Promise`
APIs backed by Tokio, and an embeddable HTTP/SSE `GatewayServer` with graceful shutdown.

## Install

Once published to npm, install with:

```sh
npm install lupum
```

## Usage

```ts
import { Gateway } from "lupum";

const gw = Gateway.localDefaults();

const outcome = await gw.executeMessage({
  sessionId: 1,
  requestId: 0,
  routeHint: "local-fast",
  taskGroup: "prove-lemma",
  messages: [{ role: "user", content: "verify invariant" }],
});

console.log(outcome.episode.routeId, outcome.episode.allVerifiersPassed);

const server = await gw.startServer("127.0.0.1:0");
try {
  const res = await fetch(`${server.url}/healthz`);
  console.log(await res.json());
} finally {
  await server.shutdown();
}
```

## Build & test locally

Requires Rust 1.98+ and Node.js 18+.

```sh
cd engine/ts
npm install
npm run build
npm run typecheck
npm test
```

## Publish to npm

NAPI-RS ships prebuilt native binaries as platform-specific optional dependency
packages alongside the root `lupum` package:

```sh
cd engine/ts
npx napi create-npm-dirs
npx napi artifacts
npm publish --access public
```

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
Distributions include both `LICENSE-APACHE` and `LICENSE-MIT`.
