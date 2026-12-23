# Changelog

All notable changes to the LUPUM engine crates, CLIs, MCP firewalls, and language SDKs
are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this
project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html) (pre-1.0:
minor releases may refine unstable contracts when noted below).

## [0.1.2] - 2026-12-20

LUPUM `v0.1.2` establishes deterministic information-flow security (`wolves::spoor`),
standalone stdio and Streamable HTTP MCP firewalls (`wolfgang-mcp` and
`wolfgang-mcp-http`), a `#![no_std]` `MIT OR Apache-2.0` capability-gated plugin
boundary (`lupum-plugin`), zero-config `lupum proxy` and CI-grade `lupum eval` CLIs,
shared `wolves::spoor` and observability support across the Rust, Python, TypeScript,
and Ruby SDKs, and a prerendered Leptos 0.8 hosted console at
[lupum.io/console](https://lupum.io/console/).

### Highlights

#### 1. Deterministic Information-Flow Control (`wolves::spoor` and `beowulf`)

- Extracted the `#![no_std]` `wolves` policy kernel (`engine/wolves`) for capability
  grants, data classification egress rules, tool policies, and budgets.
- Added `wolves::spoor`: monotonic `Confidentiality x Integrity x SourceSet` labels,
  provider/tool `Clearance` ceilings, raise-only `Trail` tracking, fail-closed
  `check_egress`, and structured `FlowDenial` diagnostics.
- Extracted the `#![no_std]` `beowulf` enforcement engine (`engine/beowulf`) for
  policy evaluation, credential/PII masking, and prompt-injection and exploit scanning
  over `wolves`.
- Enforced `wolves::spoor` trust boundaries end-to-end across `/v1/messages`,
  `/v1/chat/completions`, `/v1/rollouts`, `/v1/autopilot/runs`, `/v1/agents/run`,
  `/v1/evals/run`, `/v1/mcp`, and `/v1/plugins/{plugin_id}/invoke`.
- Added suite-level and per-case `spoor_floor` enforcement with `O(cases + routes)`
  exact-target preflight and single-target pinned routing policies in `/v1/evals/run`,
  plus cryptographic binding of `spoor_trail` and `spoor_rises` into
  `EvalSuiteReport` SHA-256 digests.
- Persisted committed episode spoor provenance in `lupum.episode.v1` WAL records and
  added live `spoor_flow_denied` SSE telemetry on `GET /v1/stream`.

#### 2. MCP Security Firewalls (`wolfgang-mcp` and `wolfgang-mcp-http`)

- Added `wolfgang-mcp` (`engine/wolfgang-mcp`), a std-only, `#![forbid(unsafe_code)]`
  stdio firewall for MCP servers with strict JSON-RPC framing, canonical digests,
  spoor labeling, fail-closed egress checks, sealed-den opaque handles, and signed
  receipts.
- Added tool-definition pinning (`wolfgang-mcp pin --policy` merge and drift reports),
  proactive `tools/list` refresh on `notifications/tools/list_changed` and cache miss,
  provenance-tracked MCP Tasks and sealed-tool task support, and single-use
  human-release elicitation for flow denials.
- Added an isolated Unix-socket `ledger-daemon` and `--ledger-socket` client to share
  monotonic spoor labels across sibling MCP wrappers without trusting server
  processes with direct ledger file writes.
- Added `wolfgang-mcp-http` (`engine/wolfgang-mcp-http`), reusing the sans-I/O
  Streamable HTTP/SSE transport codec and session driver for remote MCP servers with
  redirect-free HTTPS, tool pinning, and write-before-reveal ledger commits.

#### 3. Capability-Gated Plugins, Zero-Config CLIs, and Multi-Language SDKs

- Added `lupum-plugin` (`engine/lupum-plugin`), a `#![no_std]` `MIT OR Apache-2.0`
  capability-gated plugin boundary with manifest validation, RAII settlement, and a
  two-phase registry wired into `ServicePipeline`, `LupumBuilder`, `GET /v1/plugins`,
  and `POST /v1/plugins/{plugin_id}/invoke`.
- Added `lupum proxy` (zero-config local multi-provider gateway auto-detecting
  `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, and `GEMINI_API_KEY`, with Wolfgang enabled
  by default; `--local` adds deterministic local routes alongside any detected
  providers, and starts with local routes alone when none of those three keys are set)
  and `lupum eval` (CI-grade multi-route RLVR benchmark runner with
  `--spoor-confidentiality`, `--spoor-integrity`, `--spoor-source`,
  `--min-pass-rate-bps`, and table, Markdown, or JSON output).
- Modularized provider adapters, verifier crates, `FilePartitionStorage` WAL codecs,
  and `ServicePipeline` (`autopilot`, `policy`, `agent`, `telemetry`) across
  `engine/host`.
- Expanded the gateway OpenAPI 3.1 surface to **111 unique paths / 116 operations**
  and **20 baseline live checks** (21 when inactive targets are present) on
  `GET /v1/diagnostics/network`, with `If-Match` /
  `X-Lupum-Policy-Etag` optimistic concurrency and autopilot billing reconciliation
  (`/v1/autopilot/runs/{session}/{cancel,reconcile,resume}`).
- Extended all four language SDKs with shared `wolves::spoor` flow control, structured
  flow-denial errors, and live observability:
  - **Rust (`lupum`, `lupi`)**: `EvalBuilder::{spoor_floor, case_with_spoor}`,
    `ServicePipeline::{get,list,query}_episodes_with_spoor`, and `lupi` terminal
    monitor spoor columns and live flow-denial alerts.
  - **Python (`pip install lupum`)**: in-process `Gateway` with `spoor_floor` across
    chat, rollouts, autopilot, agents, and evals, structured `SpoorFlowDeniedError`,
    committed episode provenance, plugin listing/invocation, and `mypy --strict`
    typing stubs.
  - **TypeScript / Node.js (`npm install lupum`)**: native N-API bindings with
    `isSpoorFlowDeniedError`, in-process plugin registration and lifecycle management
    (`registerPlugin`, `unregisterPlugin`, `clearPlugins`, `invokePlugin`), mutation
    receipts, and eval/episode spoor provenance.
  - **Ruby (`gem install lupum`)**: zero-dependency HTTP client with `Client#metrics`,
    `Client#log`, bounded stdlib `Client#stream_events` (`SseParser` with strict
    byte bounds and `max_retries = 0`), `SpoorFlowDeniedError`, gateway plugin
    listing/invocation (`plugins`, `invoke_plugin`), and offline
    cybersecurity/SBOM/ETL/BM25/SLO tools.

#### 4. Prerendered Lazy-Hydrated Hosted Console (`lupum.io/console/`)

- Replaced the legacy single-file JS console with a prerendered, deferred
  intent/idle-hydrated Leptos 0.8 WASM islands application (`lupum-landing/console-app`)
  shipping zero render-blocking scripts, interactive `wolves::spoor` floor controls,
  live flow-denial banners, atomic hashed asset deployment, and real headless Chrome
  E2E verification.

### Quickstart: Stop the "Lethal Trifecta" in 15 Seconds

```sh
# Install the gateway, CLI, monitor, and MCP firewalls
cargo install lupum lupi wolfgang-mcp wolfgang-mcp-http

# Start a strictly offline local proxy (unset provider keys so no remote routes register)
env -u OPENAI_API_KEY -u ANTHROPIC_API_KEY -u GEMINI_API_KEY \
  lupum proxy --local --bind 127.0.0.1:8080

# Or run a self-contained RLVR eval suite from stdin under a restricted spoor floor
lupum eval - --local \
  --spoor-confidentiality restricted \
  --spoor-integrity untrusted \
  --spoor-source 7 \
  --min-pass-rate-bps 9000 \
  --format markdown <<'EOF'
{
  "suite_name": "spoor-quickstart",
  "cases": [
    {
      "id": "restricted-check",
      "prompt": "Summarize internal deployment controls without leaking secrets.",
      "verify": [
        {"kind": "non_empty", "min_chars": 8},
        {"kind": "not_contains", "substring": "sk-"}
      ]
    }
  ]
}
EOF
```

```sh
# Language SDKs
pip install lupum    # Python (PyPI)
npm install lupum    # Node.js / TypeScript (npm)
gem install lupum    # Ruby (RubyGems)
```

### Pre-1.0 Contract Notes

- **WAL continuity (`lupum.episode.v1`)**: committed episode spoor metadata is stored
  within `lupum.episode.v1` rather than bumping to a v2 format tag while pre-1.0.
- **Fail-closed eval provenance**: `EvalSuiteReport` and `EvalCaseOutcome` require
  `spoor_trail` on deserialization (missing or partial provenance fails closed
  instead of synthesizing `Public`/`Trusted`).
- **Backward episode pagination fix**: `ServicePipeline::query_episodes_with_spoor`
  now computes `next_cursor` from the oldest episode in the newest-window slice
  (`episodes.first()`) when `after_episode_id` is `None`.
- **Capability-gated plugin boundary**: `lupum-plugin` replaces ad-hoc plugin hooks
  with explicit capability manifests, host attenuation, and RAII settlement.
- **Workspace feature unification**: `wolfgang-mcp` enables
  `serde_json/arbitrary_precision` in the root Cargo workspace.

### Included Packages (`0.1.2`)

| Package | Distribution | Role |
| --- | --- | --- |
| `wolves` | crates.io (`#![no_std]`) | Fail-closed policy kernel and `spoor` information-flow lattice |
| `beowulf` | crates.io (`#![no_std]`) | Policy enforcement, secret masking, and injection/exploit inspection |
| `lupum-plugin` | crates.io (`#![no_std]`) | Capability-gated `MIT OR Apache-2.0` plugin boundary and registry |
| `loup`, `lupe`, `lupo`, `loopem` | crates.io (`#![no_std]`) | Routing/log, pre-commit metering, ExactSum64 GRPO/RLOO optimizer, autopilot controller |
| `wolfgang-mcp` | crates.io | Stdio MCP security firewall, tool pinning, sealed den, and `ledger-daemon` |
| `wolfgang-mcp-http` | crates.io | Streamable HTTP/SSE MCP security firewall and remote pin runner |
| `lupum` | crates.io, PyPI, npm, RubyGems, archives | Axum gateway, `lupum proxy`, `lupum eval`, offline security/media CLI, and SDKs |
| `lupi` | crates.io | Terminal monitor and control client with live spoor provenance and denial alerts |

## [0.1.1] - 2026-12-16

Initial public release of the `lupum` Axum gateway, `#![no_std]` RLVR kernels
(`loup`, `lupe`, `lupo`, `loopem`), `lupi` monitor, HTTPS/TLS support, offline CLI
commands (`inspect`, `scan`, `review`, `ci-audit`, `sbom`, `replay`), and Python,
TypeScript/Node.js, and Ruby SDKs.
