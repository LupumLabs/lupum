# lupum

`lupum` is LUPUM's deterministic AI routing gateway, RLVR verification runtime, and capability-gated plugin host (`MIT OR Apache-2.0`, `#![forbid(unsafe_code)]`). Built on the `#![no_std]` kernels `loup`, `lupe`, `lupo`, `loopem`, `wolves`, `beowulf`, and `lupum-plugin`, it combines multi-provider model routing, metered execution, crash-safe replayable WAL storage, closed-loop autopilot orchestration, and bidirectional security enforcement in one binary and embeddable Rust library.

## Install

Install the CLI and gateway binary from crates.io, or download prebuilt archives and checksums from [lupum.io/downloads](https://lupum.io/downloads/):

```sh
cargo install lupum
```

Or add `lupum` as a library dependency:

```toml
[dependencies]
lupum = "0.1.3"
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

Run only one process per WAL data directory (`--wal-dir`, or `file_wal` storage in a config file). Opening an active directory from a second process fences out the first, causing the original gateway to reject new turns until restarted. Because `lupum eval --config` opens the configured WAL directory the same way, evaluate a running gateway with `--url` instead.

The release archives also include:

- [`lupi`](https://crates.io/crates/lupi): terminal operations monitor and HTTP control client for the gateway.
- [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp): information-flow firewall for stdio Model Context Protocol servers that labels server output and blocks tool calls that would exfiltrate it.
- [`wolfgang-mcp-http`](https://crates.io/crates/wolfgang-mcp-http): the same firewall for remote MCP servers over Streamable HTTP.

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

## Core Architecture & HTTP / SSE API

Inspect the complete machine-readable OpenAPI 3.1 specification at `GET /v1/openapi.json` or browse it interactively at [lupum.io/docs](https://lupum.io/docs/).

### Routing, RLVR Verification & Closed-Loop Autopilot

- `GET /healthz`, `GET /v1/metrics`, `GET /v1/stream`: partition epoch, committed WAL offset, active policy version, live telemetry, and Server-Sent Events.
- `POST /v1/messages` & `POST /v1/chat/completions`: routed, metered, verified turns with idempotent deduplication, USD/micro-USD cost ceilings, OpenAI SSE streaming, tool calling, and structured JSON mode.
- `POST /v1/rollouts` & `POST /v1/evals/run`: concurrent multi-sample RLVR rollouts and benchmark leaderboards with composable `verify` combinators.
- `POST /v1/autopilot/runs`, `GET /v1/autopilot/runs/pending`, `POST /v1/autopilot/runs/{session}/reconcile`, `POST /v1/autopilot/runs/{session}/resume`: monotonic-tick lease-fenced closed-loop execution with spend, failure, and oscillation guards plus lossless 128-bit billing settlement. See [Governed Auto Mode](#governed-auto-mode) for bounding unproductive runs.
- `POST /v1/optimizer/evaluate`, `GET /v1/policy`, `PATCH /v1/routes/{route_id}`, `POST /v1/optimizer/rollback`: order-independent `ExactSum64` GRPO/RLOO advantage estimation (`lupo`) and safety-gated monotonic policy promotion.
- `GET /v1/episodes`, `GET /v1/episodes/export.jsonl`, `GET /v1/log`: crash-safe WAL episode replay and partitioned log range reads.

#### Governed Auto Mode

An embedding application can open a campaign for a session so every auto-mode run for that session (`/v1/autopilot/*` or `run_autopilot`) is bounded by explicit ceilings on review debt and stalled work, regardless of how the run starts:

```rust
use lupum::loopem::{CampaignLimits, CampaignPhase, CampaignState};
use lupum::{AutopilotRunRequest, ServicePipeline};

async fn run_cleared(
    pipeline: &ServicePipeline,
    request: AutopilotRunRequest,
) -> Result<(), Box<dyn std::error::Error>> {
    // Attests that red-team review and the owner have cleared this session for writes.
    let mut cleared = CampaignState::new(0);
    cleared.phase = CampaignPhase::Formalize;
    cleared.red_team_passed = true;
    pipeline.open_campaign(request.session, CampaignLimits::strict_research(0), cleared)?;
    let report = pipeline.run_governed_auto(request, None).await?;
    println!("{:?} {:?}", report.campaign.refusal, report.campaign.state);
    Ok(())
}
```

- **Trust boundary:** Incoming requests may tighten limits for their own run (`campaign_limits` on `POST /v1/autopilot/runs`), never loosen them, and cannot inject campaign state or roles. No HTTP endpoint or MCP tool can open, review, or unlock a campaign, so a latched campaign stays locked until the embedding program calls `open_campaign` again. The stock `lupum` binary opens no campaigns and rejects `campaign_limits` with HTTP `400`.
- **Turn accounting:** Each model reply counts as one entry of non-advancing work measured by line count. A passing verifier finishes the run but does not count as campaign progress, so under `strict_research` a campaign allows at most eight turns across all runs before the operator must reopen it. When `max_turn_loc` is smaller than `max_output_tokens_per_turn`, the campaign lowers the turn's token cap to match. Turns are dispatched only if a worst-case reply of one line per token would still fit within the remaining budget, and unknown replies (such as timeouts) are charged that conservative bound.
- **Scope and persistence:** Campaigns apply to auto-mode runs only and live in memory; restarts clear them, leaving sessions ungoverned until reopened. Open campaigns before serving traffic, and persist `pipeline.campaign(session)` if counters must survive restarts.

### Security, Capability-Gated Plugins & Agents

- `GET /v1/plugins` & `POST /v1/plugins/{plugin_id}/invoke`: host-enforced `lupum-plugin` discovery and invocation behind `LicensePolicy::permissive_only()`, monotonic `wolves` attenuation, bounded semaphore concurrency, and bidirectional `beowulf` JSON sanitization (defaulting to `WolfgangConfig::strict_preset()` when `GatewayConfig::wolfgang` is unset), preserving exact numeric tokens and rejecting duplicate keys.
- `POST /v1/wolfgang/inspect`: linear-time sensitive-data masking (PEM keys, API tokens, JWTs, Luhn cards, SSNs), prompt-injection heuristics, and exploit signature scanning.
- `POST /v1/mcp` & `GET /v1/tools`: Model Context Protocol JSON-RPC 2.0 server and in-process trusted tool registry enforcing `wolves::spoor` clearances, host-attenuated `beowulf::PolicyEnforcer` tool and egress checks, and pre-serialization sanitization when `GatewayConfig::wolfgang` enables masking or scanning.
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

## Other Languages & Documentation

- API reference: [docs.rs/lupum](https://docs.rs/lupum)
- Repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)
- **Python:** `pip install lupum` | **TypeScript / Node.js:** `npm install lupum` | **Ruby:** `gem install lupum`
- **Hosted Console, Docs & Prebuilt Binaries:** [lupum.io](https://lupum.io), [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
Commercial support and licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
