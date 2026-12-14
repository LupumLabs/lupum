# Wills for Node.js & TypeScript

Native Node-API bindings for the `wills` verification orchestrator: load pinned
projects, evaluate claims and evidence freshness under a target pointer width,
compute pin-move staleness impact, inspect Lean claim dependency cones and
`sorry` blockers, and render shell-escaped `merci check` repair commands.

Includes full TypeScript declarations (`index.d.ts`) and works in Node.js 18+
(including `worker_threads`).

## Install

Once published to npm, install with:

```sh
npm install wills
```

## Usage

```ts
import { Workspace } from "wills";

const ws = Workspace.open("/path/to/workspace");
const ev = ws.load("marcellus", { pointerWidth: 64 });

console.log(ev.projectId, ev.revision);
for (const claimId of ev.claims) {
  const status = ev.claimStatus(claimId);
  console.log(claimId, status.status);
}
```

## Build & test locally

Requires Rust 1.98+ and Node.js 20.17+ (or 22.13+ / 24+ / 26+).

```sh
cd wills/ts
npm install
npm run build
npm run typecheck
npm test
```

## Publish to npm

NAPI-RS ships prebuilt native binaries as platform-specific optional dependency
packages alongside the root `wills` package:

```sh
cd wills/ts
# Build native artifacts on each target platform (or in CI), place them under
# artifacts/, then generate and publish platform packages + the root package:
npx napi create-npm-dirs
npx napi artifacts
npm publish --access public
```

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
Distributions include both `LICENSE-APACHE` and `LICENSE-MIT`.
