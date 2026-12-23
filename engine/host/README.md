# lupum

`lupum` is the LUPUM deterministic AI routing gateway, RLVR verification runtime, and capability-gated plugin host (`MIT OR Apache-2.0`, `#![forbid(unsafe_code)]`). Built on the `#![no_std]` kernels `loup`, `lupe`, `lupo`, `loopem`, `wolves`, `beowulf`, and `lupum-plugin`, it unifies multi-provider model routing, metered execution, crash-safe replayable WAL storage, closed-loop autopilot orchestration, and bidirectional security enforcement in a single binary and embeddable Rust library.

## Install

Install the CLI and gateway binary from crates.io, or download prebuilt archives and checksums from [lupum.io/downloads](https://lupum.io/downloads/):

```sh
cargo install lupum
```

Or add `lupum` as a library dependency:

```toml
[dependencies]
lupum = "0.1.2"
```

## Quickstart

### Run the Gateway or Proxy Locally

```sh
# Built-in deterministic defaults on 127.0.0.1:8080
lupum

# Local OpenAI-compatible (/v1/chat/completions) proxy & gateway with policy middleware
# (upstream provider adapters support OpenAI-compatible, Anthropic Messages, and Gemini APIs)
lupum proxy --local

# From the repository root: run an explicit JSON gateway configuration
LUPUM_BIND=127.0.0.1:8080 LUPUM_CONFIG=./engine/examples/local-gateway.json lupum

# Run a multi-route RLVR eval suite, offline SBOM extraction (Cargo.toml or package.json), or CI audit
lupum eval ./suite.json
lupum sbom ./engine/host/Cargo.toml
lupum ci-audit ./engine/host/src/lib.rs
```

### Embed in Rust with `LupumBuilder`

```rust
use lupum::LupumBuilder;

async fn build_gateway() -> Result<(), Box<dyn std::error::Error>> {
    let pipeline = LupumBuilder::new()
        .local_provider("local", "lupum-local")
        .route("local-fast", "local", "lupum-local-v1")
        .weight(50)
        .add()
        .max_concurrent_plugin_calls(16)
        .build()?;

    let snap = pipeline.metrics_snapshot().await;
    println!(
        "policy_version={} routes={}",
        snap.policy_version.get(),
        snap.routes.len()
    );
    Ok(())
}
```

## Core Architecture & HTTP / SSE API (`111` Paths, `116` Operations)

Inspect the full machine-readable OpenAPI 3.1 specification at `GET /v1/openapi.json` or interactively at [lupum.io/docs](https://lupum.io/docs/).

### Routing, RLVR Verification & Closed-Loop Autopilot
- `GET /healthz`, `GET /v1/metrics`, `GET /v1/stream`: partition epoch, committed WAL offset, active policy version, live telemetry, and Server-Sent Events.
- `POST /v1/messages` & `POST /v1/chat/completions`: routed, metered, verified turns with idempotent deduplication, USD/micro-USD cost ceilings, OpenAI SSE streaming, tool calling, and structured JSON mode.
- `POST /v1/rollouts` & `POST /v1/evals/run`: concurrent multi-sample RLVR rollouts and benchmark leaderboards with composable `verify` combinators.
- `POST /v1/autopilot/runs`, `GET /v1/autopilot/runs/pending`, `POST /v1/autopilot/runs/{session}/reconcile`, `POST /v1/autopilot/runs/{session}/resume`: monotonic-tick lease-fenced closed-loop execution with spend/failure/oscillation guards and lossless 128-bit billing settlement.
- `POST /v1/optimizer/evaluate`, `GET /v1/policy`, `PATCH /v1/routes/{route_id}`, `POST /v1/optimizer/rollback`: order-independent `ExactSum64` GRPO/RLOO advantage estimation (`lupo`) and safety-gated monotonic policy promotion.
- `GET /v1/episodes`, `GET /v1/episodes/export.jsonl`, `GET /v1/log`: crash-safe WAL episode replay and partitioned log range reads.

### Security, Capability-Gated Plugins & Agents
- `GET /v1/plugins` & `POST /v1/plugins/{plugin_id}/invoke`: host-enforced `lupum-plugin` discovery and invocation behind `LicensePolicy::permissive_only()`, monotonic `wolves` attenuation, bounded semaphore concurrency, and bidirectional `beowulf` JSON sanitization (defaulting to `WolfgangConfig::strict_preset()` when `GatewayConfig::wolfgang` is unset) preserving exact numeric tokens and duplicate-key rejection.
- `POST /v1/wolfgang/inspect`: linear-time sensitive-data masking (PEM keys, API tokens, JWTs, Luhn cards, SSNs), prompt-injection heuristics, and exploit signature scanning.
- `POST /v1/mcp` & `GET /v1/tools`: Model Context Protocol JSON-RPC 2.0 server and in-process trusted tool registry enforcing `wolves::spoor` clearances, host-attenuated `beowulf::PolicyEnforcer` tool/egress checks, and pre-serialization structural sanitization when `GatewayConfig::wolfgang` enables masking/scanning.
- `POST /v1/agents/run`: bounded multi-step tool-using agent loop with SHA-256 execution traces.
- `POST /v1/review/patch`: unified-diff parser and patch-safety verifier (`P0` security blockers and `P1` risk findings).
- `POST /v1/attest/sign`, `POST /v1/attest/verify`, `POST /v1/attest/sbom`, `POST /v1/ci/audit`: HMAC-SHA256 SLSA provenance envelopes, CycloneDX 1.5 SBOMs, and Lean 4 / Rust / SPDX CI audits.

### Built-In Domain Modules (`MIT OR Apache-2.0`)
- **Polis governance (`lupum::polis`):** Append-only hash-chained coordination fact ledger, declarative charter policies, multi-replica sync, and governed inquiry dispatch (`/v1/polis/*`).
- **Marcellus physics RLVR (`lupum::marcellus`):** Deterministic `max` circuit nodal/adjoint analysis, `navier` conservative transport, and `mhd` Hartmann channel RLVR campaigns (`/v1/marcellus/*`).
- **Helena audio & alerting (`lupum::helena`):** 4-band Walsh-Haar + MR-STFT waveform verification, PCM-16 WAV export, and live acoustic interaction/conflict cues (`/v1/helena/*`).
- **Ethos & Mary (`lupum::ethos`, `lupum::mary`):** Decision-audit ledgers, misalignment scoring, perceptual color adaptation, and causal world-model verification (`/v1/ethos/*`, `/v1/mary/*`).
- **Plethos S3/R2 & Kalos media (`lupum::plethos`, `lupum::kalos`):** Capability-gated Pinax archive, slim S3 API with optional Cloudflare R2 write-through LRU cache (`/v1/s3/*`, `/v1/plethos/*`), and bounded document/image/PDF/DOCX/MP4 inspection (`/v1/kalos/*`).
- **Ops, Data, Search, Atlantic, Finance, Fabric & Parliament:** Multi-window SRE SLO guards & chaos drills (`/v1/ops/*`), CSV ETL with PII pseudonymization (`/v1/data/*`), Wolfgang-masked Okapi BM25 RAG search (`/v1/search/*`), coastal actuation & Stokes replay (`/v1/atlantic/*`), GAAP/DCF finance (`/v1/finance/*`), accelerator routing (`/v1/fabric/*`), and quorum voting (`/v1/parliament/*`).

## Other Languages & Hosted Tools

The LUPUM gateway and SDKs are available across languages, with interactive documentation, hosted console, and prebuilt binaries at [lupum.io](https://lupum.io):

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
Commercial support and licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
