# maximus

This development version hosts the LUPUM gateway and the `lupum` executable. The slim
`lupum` library supplies the framework. `maximum` provides reusable components.
The `gateway` feature opts into the
HTTP/SSE service, model routing, metered execution, durable storage and legacy plugin registry.
No listener starts on import.

Build from this checkout with Rust 1.98. The commands below assume the `lupum` binary is on `PATH`.

```sh
cargo build --locked --manifest-path engine/host/Cargo.toml --features gateway --bin lupum
```

For Rust consumers, select the `gateway` feature on the local `maximus` dependency and
import `maximus::LupumBuilder`. The CLI name, configuration, storage and versioned HTTP
paths retain the 0.1.x gateway contract. To keep the published gateway and standalone
plugin trait, pin both `lupum` and `lupum-plugin` to `=0.1.3`. See the
[Rust migration notes](https://github.com/LupumLabs/lupum/blob/main/engine/CHANGELOG.md#breaking-rust-migration-for-014).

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

### Guard a Release

With a folder or several paths, `lupum ci-audit` prints one report of all of them. With `--fail-on-error` it exits with 3 if there is a blocker, and with 1 if it could not check anything:

```sh
lupum ci-audit . --fail-on-error --format summary
lupum ci-audit --fail-on-error -- *.rs

# Fail only for what is new since a trusted earlier revision
# On the trusted base revision:
lupum ci-audit . > /path/to/trusted/known.json
# On the candidate revision:
lupum ci-audit . --fail-on-error --baseline /path/to/trusted/known.json

# Also fail for Unicode em dashes, including in docs
lupum ci-audit . --fail-on-error --forbid-em-dashes
```

In a folder it reads `*.rs`, `*.lean`, `*Cargo.toml` and `*package.json`, in upper or lower case. Inside a scanned folder it skips `.git`, `.lake`, `node_modules`, and any non-symlink `target` folder containing a regular (non-symlink) `CACHEDIR.TAG` file that starts with the 43-byte standard cache-directory signature (trusted regardless of who created it), and lists skipped folders in the JSON report. Explicitly naming an excluded folder on the command line still audits it. What it cannot read is a blocker named `check.unread`: a file of more than 512 KiB or not in UTF-8, an empty `package.json`, a link to a folder that is not one of the paths, and a link to a file that is in none of them. It lists up to 10,000 blockers and as many warnings, and says how many more there are. A file counts once for each of the paths that lead to it. Put `--` before paths that a shell fills in, so that a file whose name starts with `-` is no option.

JSON reports for a folder or with options include a SHA-256 `evidence` digest on each listed finding: a hash of the surrounding declaration (normalized to LF line endings and preserving internal blank lines and trailing horizontal whitespace, from a non-indented line preceded by a blank line to the next such line), or of the whole file for whole-file rules (`check.unread`, `license.unreadable_manifest`, `license.copyleft_detected`, `security.wolfgang_exploit_or_injection`) and files containing a secret. `evidence` is omitted for unreadable tree entries, files larger than 1 GiB, and paths altered by redaction, control-character sanitization, or non-UTF-8 lossy conversion.

`--forbid-em-dashes` blocks Unicode em dashes (U+2014). When enabled, folder traversal also reads `*.md`, `*.markdown`, `*.adoc`, and `*.asciidoc` (case-insensitively, under the same symlink, size, and UTF-8 rules) for `text.em_dash` only; explicitly naming a document on the command line still runs the full audit as well.

A `--baseline` file must be an earlier JSON report produced for a folder or with options (the unchanged single-file JSON report without options is rejected, and older reports without `evidence` fields suppress nothing). In CI, supply the baseline from a trusted revision or artifact rather than from the untrusted candidate being audited. A baseline filename starting with `-` must be written with a path prefix such as `./-known.json` so it is not mistaken for an option. A baseline matches a finding only when its rule, severity, shown path, and `evidence` digest match, and knows only the findings listed in it (at most 10,000 blockers and 10,000 warnings); findings without `evidence` (such as redacted/sanitized/non-UTF-8 paths, unreadable tree entries, or files over 1 GiB) are always new. The report lists what is new and records how many findings were suppressed in `known_findings` (and in summary output). Baseline files up to 64 MiB and 20,000 findings are accepted after structural validation (valid UTF-8 JSON report schema, consistent verdict/counts/`left_out` totals and blockers-before-warnings ordering, unique per-line rule occurrences among evidence-bearing findings, and consistent per-path whole-file/secret and per-line declaration SHA-256 digests; findings without evidence may share a displayed path and never suppress current findings); files exceeding these bounds or failing these checks fail closed. Because the baseline is a trusted CI artifact from a base revision rather than a cryptographic proof of producer output, keep it outside the untrusted candidate being audited.

The audit reads text and runs nothing. It does not take the place of `cargo deny`, `clippy` or a full build of the proofs.

Run only one process per WAL data directory (`--wal-dir`, or `file_wal` storage in a config file). Opening an active directory from a second process fences out the first, causing the original gateway to reject new turns until restarted. Because `lupum eval --config` opens the configured WAL directory the same way, evaluate a running gateway with `--url` instead.

The release archives also include:

- [`lupi`](https://crates.io/crates/lupi): terminal operations monitor and HTTP control client for the gateway.
- [`wolfgang-mcp`](https://crates.io/crates/wolfgang-mcp): information-flow firewall for stdio Model Context Protocol servers that labels server output and blocks tool calls that would exfiltrate it.
- [`wolfgang-mcp-http`](https://crates.io/crates/wolfgang-mcp-http): the same firewall for remote MCP servers over Streamable HTTP.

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

An embedding application can open a campaign via `maximus::loopem` (the closed-loop campaign controller) so every auto-mode run for that session (`/v1/autopilot/*` or `run_autopilot`) is bounded by explicit ceilings on review debt and stalled work, regardless of how the run starts:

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

- **Trust boundary:** Incoming requests may tighten limits for their own run (`campaign_limits` on `POST /v1/autopilot/runs`), never loosen them, and cannot inject campaign state or roles. No HTTP endpoint or MCP tool can open, review, or unlock a campaign, so a latched campaign stays locked until the embedding program calls `open_campaign` again. The stock `lupum` binary opens no campaigns and rejects `campaign_limits` with HTTP `400`.
- **Turn accounting:** Each model reply counts as one entry of non-advancing work measured by line count. A passing verifier finishes the run but does not count as campaign progress, so under `strict_research` a campaign allows at most eight turns across all runs before the operator must reopen it. When `max_turn_loc` is smaller than `max_output_tokens_per_turn`, the campaign lowers the turn's token cap to match. Turns are dispatched only if a worst-case reply of one line per token would still fit within the remaining budget, and unknown replies (such as timeouts) are charged that conservative bound.
- **Scope and persistence:** Campaigns apply to auto-mode runs only and live in memory; restarts clear them, leaving sessions ungoverned until reopened. Open campaigns before serving traffic, and persist `pipeline.campaign(session)` if counters must survive restarts.

### Security, Capability-Gated Plugins & Agents

- `GET /v1/plugins` & `POST /v1/plugins/{plugin_id}/invoke`: host-enforced 0.1.x plugin discovery and invocation behind `LicensePolicy::permissive_only()`, monotonic `wolves` attenuation, bounded semaphore concurrency, and bidirectional `beowulf` JSON sanitization (defaulting to `WolfgangConfig::strict_preset()` when `GatewayConfig::wolfgang` is unset), preserving exact numeric tokens and rejecting duplicate keys.
- `POST /v1/wolfgang/inspect`: linear-time sensitive-data masking (PEM keys, API tokens, JWTs, Luhn cards, SSNs), prompt-injection heuristics, and exploit signature scanning.
- `POST /v1/mcp` & `GET /v1/tools`: Model Context Protocol JSON-RPC 2.0 server and in-process trusted tool registry enforcing `wolves::spoor` information-flow clearances, host-attenuated `beowulf::PolicyEnforcer` tool and egress checks, and pre-serialization sanitization when `GatewayConfig::wolfgang` enables masking or scanning.
- `POST /v1/agents/run`: bounded multi-step tool-using agent loop with SHA-256 execution traces.
- `POST /v1/review/patch`: unified-diff parser and patch-safety verifier (`P0` security blockers and `P1` risk findings).
- `POST /v1/attest/sign`, `POST /v1/attest/verify`, `POST /v1/attest/sbom`, `POST /v1/ci/audit`: HMAC-SHA256 SLSA provenance envelopes, CycloneDX 1.5 SBOMs, and Lean 4 / Rust / SPDX CI audits.

### Built-In Domain Modules (`MIT OR Apache-2.0`)

- **Polis governance (`maximus::polis`):** Append-only hash-chained coordination fact ledger, declarative charter policies, multi-replica sync, and governed inquiry dispatch (`/v1/polis/*`).
- **Marcellus physics RLVR (`maximus::marcellus`):** Deterministic `max` circuit nodal/adjoint analysis, `navier` conservative transport, and `mhd` Hartmann channel RLVR campaigns (`/v1/marcellus/*`).
- **Helena audio & alerting (`maximus::helena`):** 4-band Walsh-Haar + MR-STFT waveform verification, PCM-16 WAV export, and live acoustic interaction/conflict cues (`/v1/helena/*`).
- **Ethos & Mary (`maximus::ethos`, `maximus::mary`):** Decision-audit ledgers, misalignment scoring, perceptual color adaptation, and causal world-model verification (`/v1/ethos/*`, `/v1/mary/*`).
- **Plethos S3/R2 & Kalos media (`maximus::plethos`, `maximus::kalos`):** Capability-gated Pinax archive, slim S3 API with optional Cloudflare R2 write-through LRU cache (`/v1/s3/*`, `/v1/plethos/*`), and bounded document/image/PDF/DOCX/MP4 inspection (`/v1/kalos/*`).
- **Ops, Data, Search, Finance & Specialized Verifiers:** Multi-window SRE SLO guards & chaos drills (`/v1/ops/*`), CSV ETL with PII pseudonymization (`/v1/data/*`), Wolfgang-masked Okapi BM25 RAG search (`/v1/search/*`), GAAP/DCF finance (`/v1/finance/*`), coastal actuation & Stokes replay (`/v1/atlantic/*`), accelerator routing (`/v1/fabric/*`), and quorum voting (`/v1/parliament/*`).

## Other Languages & Documentation

- Generate local Rust API docs with `cargo doc --manifest-path engine/host/Cargo.toml --features gateway --no-deps`.
- Repository: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)
- **Python:** `pip install lupum` | **TypeScript / Node.js:** `npm install lupum` | **Ruby:** `gem install lupum`
- **Hosted Console, Docs & Prebuilt Binaries:** [lupum.io](https://lupum.io), [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
Commercial support and licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
