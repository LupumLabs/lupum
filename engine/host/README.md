# maximus

Route model turns across providers, enforce information-flow clearances, run
metered RLVR rollouts and closed-loop autopilots, and audit source trees from
one pure-Rust binary or embedded library. `maximus` hosts the
[LUPUM](https://lupum.io) HTTP/SSE gateway and ships the `lupum` CLI
(`#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`, Rust 1.98 or later).

The default `gateway` feature activates the Axum HTTP/SSE router, provider
adapters, durable WAL storage, plugin host, and `lupum` executable; importing
the library never opens a listener. Disable default features
(`default-features = false`) for `#![no_std]` re-exports of
[`lupum`](https://crates.io/crates/lupum) and
[`maximum`](https://crates.io/crates/maximum) with zero HTTP or async
dependencies.

## Install

```sh
# Install the `lupum` gateway CLI
cargo install --locked maximus
```

Or embed the gateway in Rust (`default = ["gateway"]`):

```toml
[dependencies]
maximus = "0.1.5"
```

To build directly from a `LupumLabs/lupum` checkout:

```sh
cargo build --locked --manifest-path engine/host/Cargo.toml --features gateway --bin lupum
```

## Quickstart

### Run the Gateway, Proxy, or Offline Audits

```sh
# Start with built-in deterministic defaults on 127.0.0.1:8080
lupum

# Local OpenAI-compatible (/v1/chat/completions) proxy with policy middleware
# (upstream adapters support OpenAI-compatible, Anthropic Messages, and Gemini APIs)
lupum proxy --local

# Run an explicit JSON gateway configuration from a LupumLabs/lupum checkout
LUPUM_BIND=127.0.0.1:8080 LUPUM_CONFIG=./engine/examples/local-gateway.json lupum

# Run a multi-route RLVR eval suite or offline CycloneDX SBOM extraction
lupum eval ./suite.json
lupum sbom ./engine/host/Cargo.toml
```

Run only one process per WAL data directory (`--wal-dir` or `file_wal`
storage): a second process opening an active directory fences out the first
until restart. Evaluate a running gateway with `lupum eval --url` rather than
`--config`.

### Guard a Release with `lupum ci-audit`

`lupum ci-audit` scans Rust sources, Lean proofs, `Cargo.toml`, and
`package.json` manifests for `unsafe`, secrets, copyleft mismatches, injection
markers, and unreadable files without executing build scripts. When
`--forbid-em-dashes` is enabled, folder traversal additionally scans `*.md` and
`*.adoc` files in text-only mode for Unicode em dashes only. With
`--fail-on-error`, it exits `3` on blockers and `1` if nothing could be
inspected:

```sh
lupum ci-audit . --fail-on-error --format summary
lupum ci-audit . --fail-on-error --forbid-em-dashes

# 1. From the trusted base checkout, record the known baseline outside the candidate tree
(cd /path/to/trusted-base && lupum ci-audit .) > /path/to/trusted/known.json
# 2. From the candidate checkout, fail only on findings introduced after the trusted base
(cd /path/to/candidate && lupum ci-audit . --fail-on-error --baseline /path/to/trusted/known.json)
```

Folder scans automatically skip `.git`, `.lake`, `node_modules`, and tagged
`target` cache directories (`CACHEDIR.TAG`); baselines match findings by rule,
severity, path, and SHA-256 declaration or whole-file `evidence` digest and
fail closed if corrupted or out of bounds. Keep baseline files outside the
untrusted candidate being audited. `ci-audit` reads text only and complements
`cargo deny`, `clippy`, and proof builds.

### Embed in Rust with `LupumBuilder`

```rust
use maximus::LupumBuilder;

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

## HTTP / SSE Gateway Surface

Inspect the live OpenAPI 3.1 schema at `GET /v1/openapi.json` or browse it at
[lupum.io/docs](https://lupum.io/docs/).

- **Telemetry and streaming:** `GET /healthz`, `GET /v1/metrics`,
  `GET /v1/stream` (partition epoch, committed WAL offset, policy version, SSE
  events).
- **Routed turns and RLVR:** `POST /v1/messages`, `POST /v1/chat/completions`,
  `POST /v1/rollouts`, `POST /v1/evals/run`, `POST /v1/optimizer/evaluate`,
  `GET /v1/policy`, `PATCH /v1/routes/{route_id}`,
  `POST /v1/optimizer/rollback`, plus WAL episode replay (`GET /v1/episodes`,
  `GET /v1/episodes/export.jsonl`, `GET /v1/log`).
- **Closed-loop autopilot:** `POST /v1/autopilot/runs`,
  `GET /v1/autopilot/runs/pending`,
  `POST /v1/autopilot/runs/{session}/reconcile`,
  `POST /v1/autopilot/runs/{session}/resume` (monotonic-tick lease fencing,
  spend and oscillation guards, lossless 128-bit billing settlement).
- **Security, MCP, plugins, and attestation:** `GET /v1/plugins`,
  `POST /v1/plugins/{plugin_id}/invoke` (`wolves` attenuation + `beowulf` JSON
  sanitization preserving exact numeric tokens), `POST /v1/wolfgang/inspect`,
  `POST /v1/mcp`, `GET /v1/tools`, `POST /v1/agents/run`,
  `POST /v1/review/patch`, and `/v1/attest/*` + `/v1/ci/audit`.
- **Built-in domain modules (`MIT OR Apache-2.0`):** Polis governance
  (`/v1/polis/*`), Marcellus physics RLVR (`/v1/marcellus/*`), Helena audio and
  alerting (`/v1/helena/*`), Ethos and Mary (`/v1/ethos/*`, `/v1/mary/*`),
  Plethos S3/R2 and Kalos media (`/v1/s3/*`, `/v1/plethos/*`, `/v1/kalos/*`),
  plus SRE ops, tabular ETL, BM25 RAG search, coastal actuation, finance,
  fabric routing, and parliament quorum voting.

### Governed Auto Mode

Embedding programs can open an in-memory campaign for a session so every
auto-mode run (`/v1/autopilot/*` or `run_autopilot`) obeys hard ceilings on
review debt and stalled turns:

```rust
use maximus::loopem::{CampaignLimits, CampaignPhase, CampaignState};
use maximus::{AutopilotRunRequest, ServicePipeline};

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

Incoming requests may tighten `campaign_limits`, never loosen them, and no HTTP
endpoint or MCP tool can open or release a latched campaign (the stock `lupum`
binary opens no campaigns and rejects `campaign_limits` with HTTP `400`).
Campaigns live in memory; persist `pipeline.campaign(session)` if counters must
survive restarts.

## Companion Binaries, SDKs, and Upgrading

- [`lupi`](https://crates.io/crates/lupi): terminal monitor and async HTTP
  control client for the gateway.
- [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp) and
  [`wolfgang-mcp-http`](https://crates.io/crates/wolfgang-mcp-http): stdio and
  Streamable HTTP information-flow firewalls for MCP servers.
- **Other languages:** Python (`pip install lupum`), TypeScript / Node.js
  (`npm install lupum`), Ruby (`gem install lupum`).
- **Upgrading from 0.1.3:** The CLI binary (`lupum`), config format, WAL layout,
  and HTTP paths keep the 0.1.x contract, while the Rust gateway API moved from
  `lupum` to `maximus` (`maximus::LupumBuilder`) in 0.1.4. To stay on the
  pre-split gateway crate, pin `lupum = "=0.1.3"` and `lupum-plugin = "=0.1.3"`.
  See the [Rust migration notes](https://github.com/LupumLabs/lupum/blob/main/engine/CHANGELOG.md#breaking-rust-migration-for-014).

API docs: [docs.rs/maximus](https://docs.rs/maximus) |
Source: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) |
Hosted console and binaries: [lupum.io](https://lupum.io),
[lupum.io/downloads](https://lupum.io/downloads/)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
Commercial support and licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
