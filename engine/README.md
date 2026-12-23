# engine

`engine/` groups the LUPUM deterministic `#![no_std]` kernels, the `wolfgang-mcp` stdio
firewall, the async I/O host (`lupum`), the terminal monitor (`lupi`), and the Python,
TypeScript/Node.js, and Ruby SDKs under one directory without pulling async/HTTP dependencies
into the root `Cargo.lock`.

## Layout

- `#![no_std]` deterministic kernels (members of root `Cargo.toml` / root `Cargo.lock`):
  - `engine/loup` (`loup`): partitioned log, leases, flow control, and model routing
    (plus zero-`alloc` `loup::extract` entrypoints).
  - `engine/lupe` (`lupe`): pre-commit metered step executor (`hce::WorkMeter`, `hce::BlockSignature`).
  - `engine/lupo` (`lupo`): exact group advantage estimation (`hce::ExactSum64`), cut planning,
    and safety-gated routing updates.
  - `engine/loopem` (`loopem`): deterministic closed-loop controller with lease fencing,
    spend ceilings, circuit breaking, and oscillation detection.
  - `engine/wolves` (`wolves`): fail-closed policy kernel (capability grants, data
    classification egress, tool rules, budgets) and `spoor` information-flow labels.
  - `engine/beowulf` (`beowulf`): policy enforcement, credential masking, and prompt-injection
    and exploit inspection over `wolves`.
  - `engine/lupum-plugin` (`lupum-plugin`): `MIT OR Apache-2.0` capability-gated plugin
    boundary, manifest schema, RAII settlement, and two-phase registry over `wolves` and `beowulf`.
- `engine/wolfgang-mcp` (`wolfgang-mcp`): std-only stdio firewall for MCP servers that labels
  server content with spoor, checks every egress, seals results, pins tool definitions, and
  shares labels across wrappers through a session ledger (root workspace member; no async
  dependencies).
- Standalone async host, monitor & HTTP firewall workspaces (isolated `Cargo.lock`s):
  - `engine/host` (`lupum`): deterministic model-routing gateway with metered execution,
    verification, `wolves::spoor` flow provenance and live denial streaming, crash-safe
    `FilePartitionStorage` WAL (`(S1)-(S5)`), and HTTP/SSE endpoints.
  - `engine/lupi` (`lupi`): terminal monitor and control client for `lupum` with live spoor
    trail columns and flow-denial alerts.
  - `engine/wolfgang-mcp-http` (`wolfgang-mcp-http`): Streamable HTTP/SSE transport proxy and
    tool-pinning runner for `wolfgang-mcp` with redirect-free HTTPS and write-before-reveal
    ledger commits.
- Language bindings & examples:
  - `engine/py`: Python (`maturin`) package `lupum`: the gateway at top level plus the
    `lupum.loup`, `lupum.lupe`, `lupum.lupo`, `lupum.loopem`, and `lupum.lupi` submodules,
    all from one native extension with shared domain classes.
  - `engine/ts`: Node.js / TypeScript (`napi-rs`) bindings for `lupum`.
  - `engine/rb`: zero-dependency Ruby SDK (`lupum` gem) and offline engineering toolkit.
  - `engine/examples`: `local-gateway.json`, `wal-gateway.json`, and `rlvr-proof-gateway.json`.

## Download & Install

Prebuilt release packages and checksums are available at
[lupum.io/downloads](https://lupum.io/downloads/), and packages are published to
public registries:

```sh
cargo install lupum   # crates.io
pip install lupum     # PyPI
npm install lupum     # npm
gem install lupum     # RubyGems
```

Try the hosted online gateway console at [lupum.io/console](https://lupum.io/console/),
read the full documentation at [lupum.io/docs](https://lupum.io/docs/), and review
release highlights in [CHANGELOG.md](CHANGELOG.md).

## LUPUM Ecosystem Repositories

| Repository | License | Scope |
| --- | --- | --- |
| [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Core `#![no_std]` kernels, `wolfgang-mcp` & `wolfgang-mcp-http` firewalls, `lupum` gateway & CLI, `lupi` monitor, and Python/TypeScript/Ruby SDKs |
| [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0` | Agentic harness and related AGPL-3.0 execution kernels |
| [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) | Repository license | RL environments, physics/audio/domain verifiers, and related work |
| [`LupumLabs/merci`](https://github.com/LupumLabs/merci) | Repository license | CI/CD pipelines, proof/safety auditing, and verification gates |

## Quick start

```sh
cargo +1.98.0 test --manifest-path engine/host/Cargo.toml
cargo +1.98.0 test --manifest-path engine/lupi/Cargo.toml
LUPUM_CONFIG=engine/examples/local-gateway.json cargo +1.98.0 run --manifest-path engine/host/Cargo.toml
cargo +1.98.0 run --manifest-path engine/lupi/Cargo.toml -- --url http://127.0.0.1:8080
```
