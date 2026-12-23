//! Machine-readable OpenAPI 3.1 specification endpoint for `lupum`.

use axum::Json;
use loopem::{CampaignPhase, CampaignRefusal, EscalationKind};

/// Canonical `(path, method, summary)` table backing `GET /v1/openapi.json`.
///
/// Kept in 1-to-1 correspondence with [`super::build_router`] and verified by unit tests.
pub const OPENAPI_OPERATIONS: &[(&str, &str, &str)] = &[
    ("/healthz", "get", "Gateway liveness probe"),
    (
        "/v1/openapi.json",
        "get",
        "Machine-readable OpenAPI 3.1 specification",
    ),
    (
        "/v1/messages",
        "post",
        "Execute one metered, verified routed model turn (with optional auto IDs, prompt shorthand, and inline verifiers)",
    ),
    (
        "/v1/rollouts",
        "post",
        "Run a bounded concurrent multi-sample RLVR rollout cohort with ExactSum64 GRPO/RLOO ranking and optional policy promotion",
    ),
    (
        "/v1/chat/completions",
        "post",
        "Drop-in OpenAI-compatible Chat Completions endpoint (JSON and SSE streaming) routed through lupum",
    ),
    (
        "/v1/agents/run",
        "post",
        "Run a bounded, Wolfgang-guarded multi-step tool-using agent loop with RLVR verification and SHA-256 trace digest",
    ),
    (
        "/v1/evals/run",
        "post",
        "Run a multi-case, multi-route RLVR benchmark suite emitting a certified SHA-256 leaderboard and optional lupo policy promotion",
    ),
    (
        "/v1/mcp",
        "post",
        "Model Context Protocol (MCP) JSON-RPC 2.0 server bridge exposing Lupum's Wolfgang-guarded ToolRegistry",
    ),
    (
        "/v1/tools",
        "get",
        "List all built-in deterministic engineering tools and custom registered tools with JSON Schema definitions",
    ),
    (
        "/v1/plugins",
        "get",
        "List registered capability-gated lupum-plugin manifests and active host license policy",
    ),
    (
        "/v1/plugins/{plugin_id}/invoke",
        "post",
        "Invoke a registered capability-gated plugin through attenuated wolves/beowulf policy enforcement",
    ),
    (
        "/v1/analytics",
        "get",
        "Real-time cost, token, RLVR pass-rate, latency percentile, and circuit-breaker health analytics",
    ),
    (
        "/v1/autopilot/runs",
        "post",
        "Run a bounded closed-loop autopilot session",
    ),
    (
        "/v1/autopilot/runs/pending",
        "get",
        "List retained autopilot sessions awaiting billing reconciliation or delayed resume",
    ),
    (
        "/v1/autopilot/runs/{session}/cancel",
        "post",
        "Cooperatively cancel an actively running autopilot session via lupe/loopem",
    ),
    (
        "/v1/autopilot/runs/{session}/reconcile",
        "post",
        "Reconcile provider-measured billing for an unsettled autopilot session and release its reservation",
    ),
    (
        "/v1/autopilot/runs/{session}/resume",
        "post",
        "Resume a retained autopilot session whose pending billing has settled into Ready state",
    ),
    (
        "/v1/episodes",
        "get",
        "List and filter immutable RLVR episode records with cursor pagination",
    ),
    (
        "/v1/episodes/export.jsonl",
        "get",
        "Export filtered retained RLVR episodes as NDJSON with ExactSum64 advantages",
    ),
    (
        "/v1/episodes/{episode_id}",
        "get",
        "Fetch one retained RLVR episode record by exact episode ID",
    ),
    (
        "/v1/log",
        "get",
        "Read raw partitioned log records by offset range",
    ),
    (
        "/v1/storage/compact",
        "post",
        "Compact durable WAL storage up to a committed prefix offset",
    ),
    (
        "/v1/policy",
        "get",
        "Inspect the active routing policy, route weights, and lupo optimizer configuration",
    ),
    (
        "/v1/policy/history",
        "get",
        "Inspect hash-chained routing policy history across promotions, patches, and rollbacks",
    ),
    (
        "/v1/routes",
        "get",
        "List active routing targets annotated with live retained episode telemetry",
    ),
    (
        "/v1/routes",
        "post",
        "Dynamically register a new routing target bound to an existing provider",
    ),
    (
        "/v1/routes/{route_id}",
        "patch",
        "Atomically update a route weight, availability, context cap, or cost rate with monotonic versioning",
    ),
    (
        "/v1/routes/{route_id}/circuit/reset",
        "post",
        "Reset a route's adaptive circuit breaker back to closed state",
    ),
    (
        "/v1/verifiers",
        "get",
        "List registered default/opt-in RLVR verifiers and supported inline verifier kinds",
    ),
    (
        "/v1/optimizer/evaluate",
        "post",
        "Run ExactSum64 GRPO/RLOO cohort evaluation",
    ),
    (
        "/v1/optimizer/rollback",
        "post",
        "Roll the active routing policy back to a prior version with monotonic versioning",
    ),
    (
        "/v1/wolfgang/inspect",
        "post",
        "Mask sensitive credentials and scan for prompt injection and exploits",
    ),
    (
        "/v1/diagnostics/network",
        "get",
        "Full-stack routing, governance, Ethos, Plethos/R2, Kalos, and Atlantic diagnostics",
    ),
    (
        "/v1/diagnostics/route-probe",
        "post",
        "Simulate governed route selection for a request",
    ),
    (
        "/v1/polis/atlas",
        "get",
        "Inspect Polis hash-chained governance atlas",
    ),
    (
        "/v1/polis/charters",
        "get",
        "List active declarative Polis governance charters",
    ),
    (
        "/v1/polis/audit/verify",
        "get",
        "Verify the tamper-evident Polis SHA-256 fact chain",
    ),
    (
        "/v1/polis/export.jsonl",
        "get",
        "Export hash-chained Polis governance facts as NDJSON",
    ),
    (
        "/v1/polis/replica",
        "get",
        "Inspect Polis replica identity and causal frontier summary",
    ),
    (
        "/v1/polis/sync",
        "post",
        "Synchronize Polis causal frontier facts with fail-closed digest validation",
    ),
    (
        "/v1/polis/threads",
        "get",
        "List Polis governance thread headlines",
    ),
    (
        "/v1/polis/threads/{id}",
        "get",
        "Inspect one Polis governance thread and its folded state",
    ),
    (
        "/v1/polis/facts",
        "post",
        "Append an immutable hash-chained Polis governance fact",
    ),
    (
        "/v1/polis/inquiries/dispatch",
        "post",
        "Dispatch a charter-governed research inquiry",
    ),
    (
        "/v1/marcellus/challenges",
        "get",
        "List built-in Marcellus physics and circuit RLVR benchmarks",
    ),
    (
        "/v1/marcellus/challenges/{id}",
        "get",
        "Inspect one Marcellus physics or circuit RLVR benchmark",
    ),
    (
        "/v1/marcellus/design/evaluate",
        "post",
        "Evaluate a Marcellus max/navier/mhd physics or circuit design",
    ),
    (
        "/v1/marcellus/design/refine",
        "post",
        "Run adjoint Levenberg-Marquardt circuit refinement",
    ),
    (
        "/v1/marcellus/rlvr/run",
        "post",
        "Run Marcellus physics/circuit RLVR campaign (max, navier, mhd)",
    ),
    (
        "/v1/marcellus/rlvr/refine-loop",
        "post",
        "Run closed-loop Marcellus adjoint circuit refinement recorded as RLVR episodes",
    ),
    (
        "/v1/helena/challenges",
        "get",
        "List built-in Helena waveform synthesis RLVR benchmarks",
    ),
    (
        "/v1/helena/challenges/{id}",
        "get",
        "Inspect one Helena waveform synthesis RLVR benchmark",
    ),
    (
        "/v1/helena/design/evaluate",
        "post",
        "Evaluate a Helena audio waveform design with Walsh-Haar and MR-STFT checks",
    ),
    (
        "/v1/helena/design/wav",
        "post",
        "Synthesize and export a Helena audio design as RIFF/WAVE PCM-16",
    ),
    (
        "/v1/helena/design/refine",
        "post",
        "Refine a Helena audio signal specification against target spectral metrics",
    ),
    (
        "/v1/helena/alert/synthesize",
        "post",
        "Synthesize a deterministic Helena operational acoustic alert waveform",
    ),
    (
        "/v1/helena/rlvr/run",
        "post",
        "Run Helena audio/waveform RLVR campaign with ExactSum64 GRPO/RLOO",
    ),
    (
        "/v1/helena/notifications",
        "get",
        "List Helena conflict alerts and interaction chimes",
    ),
    (
        "/v1/helena/notifications/profile",
        "post",
        "Update the active Helena notification sound profile",
    ),
    (
        "/v1/helena/notify",
        "post",
        "Emit an operational Helena alert or non-warning interaction chime",
    ),
    (
        "/v1/ethos/catalogue",
        "get",
        "List built-in Ethos behavioral alignment and virtue rows",
    ),
    (
        "/v1/ethos/audit/verify",
        "get",
        "Verify the tamper-evident Ethos SHA-256 deed audit chain",
    ),
    (
        "/v1/ethos/export.jsonl",
        "get",
        "Export sealed Ethos audit deeds as NDJSON",
    ),
    ("/v1/ethos/deeds", "get", "List sealed Ethos decision deeds"),
    ("/v1/ethos/deeds", "post", "Seal a new Ethos decision deed"),
    (
        "/v1/ethos/verdict",
        "post",
        "Compute an Ethos ethical alignment verdict for a candidate action",
    ),
    (
        "/v1/ethos/audit/text",
        "post",
        "Scan candidate text for behavioral misalignment",
    ),
    (
        "/v1/ethos/rlvr/run",
        "post",
        "Run Ethos behavioral alignment RLVR campaign with lupo policy promotion",
    ),
    (
        "/v1/mary/challenges",
        "get",
        "List built-in Mary perceptual and causal world-model RLVR benchmarks",
    ),
    (
        "/v1/mary/challenges/{id}",
        "get",
        "Inspect one Mary perceptual or causal world-model benchmark",
    ),
    (
        "/v1/mary/color/adapt",
        "post",
        "Evaluate Mary circadian color adaptation response",
    ),
    (
        "/v1/mary/world/simulate",
        "post",
        "Simulate a bounded Mary causal world-model intervention trajectory",
    ),
    (
        "/v1/mary/evaluate",
        "post",
        "Evaluate a Mary prediction and sparse-routing certificate submission",
    ),
    (
        "/v1/mary/rlvr/run",
        "post",
        "Run Mary perceptual and causal world-model RLVR campaign",
    ),
    (
        "/v1/review/patch",
        "post",
        "Run unified-diff patch safety review gate",
    ),
    (
        "/v1/plethos/synopsis",
        "get",
        "Plethos Pinax archive synopsis, LRU cache metrics, and Cloudflare R2 tier status",
    ),
    (
        "/v1/plethos/events",
        "get",
        "List recent append-only Plethos Pinax archive events",
    ),
    (
        "/v1/plethos/archive-snapshot",
        "post",
        "Archive a signed gateway telemetry snapshot into Plethos and optional R2",
    ),
    (
        "/v1/plethos/cache/purge",
        "post",
        "Evict hot in-memory LRU cache entries",
    ),
    (
        "/v1/kalos/status",
        "get",
        "Kalos document, image, PDF, and MP4 video analyzer capabilities and counters",
    ),
    (
        "/v1/kalos/samples/typst",
        "get",
        "Built-in Typst research brief sample",
    ),
    (
        "/v1/kalos/analyze/document",
        "post",
        "Analyze Typst, AsciiDoc, Markdown, or LaTeX documents and elaborate LaTeX preview",
    ),
    (
        "/v1/kalos/analyze/media",
        "post",
        "Analyze bounded MP4 (ISO BMFF), PNG, JPEG, WebP, PDF, or DOCX binary payloads",
    ),
    (
        "/v1/atlantic/stations",
        "get",
        "Inspect autonomous coastal stations, finite cartridge inventories, and commit records",
    ),
    (
        "/v1/atlantic/stations/actuate",
        "post",
        "Execute one irreversible physical actuation (or simulate in_doubt barrier)",
    ),
    (
        "/v1/atlantic/stations/reconcile",
        "post",
        "Idempotently replicate an actuation record to a peer station without double consumption",
    ),
    (
        "/v1/atlantic/stations/resolve-in-doubt",
        "post",
        "Explicitly resolve an in_doubt actuation after hardware telemetry confirmation",
    ),
    (
        "/v1/atlantic/stokes/solve",
        "post",
        "Solve one 3D steady periodic Stokes flow Fourier mode with exact residuals",
    ),
    (
        "/v1/atlantic/buoy/replay",
        "post",
        "Run 72h coastal buoy RK4 current advection vs. persistence replay with wet-cell guard",
    ),
    (
        "/v1/finance/sample",
        "get",
        "Built-in 3-year GAAP financial statement fixture for intrinsic valuation",
    ),
    (
        "/v1/finance/analyze",
        "post",
        "Validate accounting statements, compute DuPont/ROIC ratios, and run 2-stage DCF/RI valuation",
    ),
    (
        "/v1/fabric/topology",
        "get",
        "Inspect NVLink, PCIe, RDMA, and Ethernet accelerator fabric link-state topology",
    ),
    (
        "/v1/fabric/route",
        "post",
        "Compute deterministic shortest-path and link-disjoint backup accelerator routes",
    ),
    (
        "/v1/fabric/links/status",
        "post",
        "Toggle fabric link health or utilization with monotonic causal stamp",
    ),
    (
        "/v1/ci/audit",
        "post",
        "Audit Cargo.toml, package.json, Rust, or Lean 4 files for SPDX licenses, unsafe, and sorry holes",
    ),
    (
        "/v1/parliament/status",
        "get",
        "Inspect constitutional governance chamber members, weights, and proposals",
    ),
    (
        "/v1/parliament/proposals",
        "post",
        "Open a weighted quorum/supermajority governance proposal",
    ),
    (
        "/v1/parliament/vote",
        "post",
        "Cast an approve/reject/abstain/veto ballot and seal SHA-256 resolution",
    ),
    (
        "/v1/attest/sign",
        "post",
        "Sign a SLSA-style HMAC-SHA256 provenance envelope with SHA-256 Merkle proof and optional R2 archival",
    ),
    (
        "/v1/attest/verify",
        "post",
        "Verify a provenance envelope fail-closed (digest, Merkle proof, constant-time HMAC)",
    ),
    (
        "/v1/attest/sbom",
        "post",
        "Generate a CycloneDX 1.5 JSON SBOM from Cargo.toml or package.json",
    ),
    (
        "/v1/data/sample",
        "get",
        "Built-in multi-region SaaS usage CSV dataset for tabular ETL and PII pseudonymization",
    ),
    (
        "/v1/data/analyze",
        "post",
        "Profile CSV schema, run equality filter + group-by aggregation, and pseudonymize PII columns",
    ),
    (
        "/v1/search/stats",
        "get",
        "Inspect stateful Okapi BM25 RAG search index corpus statistics and tags",
    ),
    (
        "/v1/search/index",
        "post",
        "Index or update a knowledge-base document with automatic Wolfgang secret redaction",
    ),
    (
        "/v1/search/query",
        "post",
        "Run ranked Okapi BM25 full-text and tag-filtered RAG retrieval",
    ),
    (
        "/v1/ops/slo/evaluate",
        "post",
        "Evaluate multi-window SRE SLO error budget and burn rates (triggers Helena alert on critical burn)",
    ),
    (
        "/v1/ops/chaos/drill",
        "post",
        "Run deterministic fault-injection resilience drills across provider, R2, RDMA fabric, and Atlantic stations",
    ),
    (
        "/v1/s3",
        "get",
        "Slim S3 ListAllMyBuckets (XML or ?format=json)",
    ),
    (
        "/v1/s3/{bucket}",
        "get",
        "Slim S3 ListObjectsV2 (XML or ?format=json)",
    ),
    (
        "/v1/s3/{bucket}/{key}",
        "get",
        "Fetch a Slim S3 object through the LRU cache and Cloudflare R2 tier",
    ),
    (
        "/v1/s3/{bucket}/{key}",
        "head",
        "Fetch Slim S3 object metadata, ETag, and cache disposition headers",
    ),
    (
        "/v1/s3/{bucket}/{key}",
        "put",
        "Store or overwrite a Slim S3 object with content-addressed Pinax archival and optional R2 write-through",
    ),
    (
        "/v1/s3/{bucket}/{key}",
        "delete",
        "Tombstone a Slim S3 object in Pinax and propagate deletion to optional R2",
    ),
    (
        "/v1/metrics",
        "get",
        "Live route weights, credits, and partition metrics",
    ),
    (
        "/v1/stream",
        "get",
        "Live Server-Sent Events (SSE) stream of episodes, spoor flow denials, policy promotions, and Helena acoustic cues",
    ),
];

fn route_tag(route: &str) -> &'static str {
    if route == "/healthz"
        || route == "/v1/openapi.json"
        || route.starts_with("/v1/messages")
        || route.starts_with("/v1/chat/")
        || route.starts_with("/v1/metrics")
        || route.starts_with("/v1/stream")
        || route.starts_with("/v1/analytics")
        || route.starts_with("/v1/routes")
        || route.starts_with("/v1/policy")
    {
        "Core Gateway"
    } else if route.starts_with("/v1/agents")
        || route.starts_with("/v1/tools")
        || route.starts_with("/v1/plugins")
        || route.starts_with("/v1/mcp")
        || route.starts_with("/v1/autopilot")
    {
        "Agents & Tools"
    } else if route.starts_with("/v1/rollouts")
        || route.starts_with("/v1/evals")
        || route.starts_with("/v1/verifiers")
        || route.starts_with("/v1/optimizer")
        || route.starts_with("/v1/episodes")
    {
        "RLVR & Evals"
    } else if route.starts_with("/v1/wolfgang")
        || route.starts_with("/v1/polis")
        || route.starts_with("/v1/ethos")
        || route.starts_with("/v1/review")
        || route.starts_with("/v1/parliament")
        || route.starts_with("/v1/attest")
        || route.starts_with("/v1/ci")
    {
        "Governance & Security"
    } else if route.starts_with("/v1/s3")
        || route.starts_with("/v1/plethos")
        || route.starts_with("/v1/storage")
        || route.starts_with("/v1/log")
        || route.starts_with("/v1/ops")
        || route.starts_with("/v1/diagnostics")
    {
        "Storage & Ops"
    } else {
        "Domain Engines"
    }
}

fn is_policy_etag_route(route: &str, method: &str) -> bool {
    matches!(
        (route, method),
        ("/v1/policy", "get")
            | ("/v1/routes", "get" | "post")
            | ("/v1/routes/{route_id}", "patch")
            | ("/v1/optimizer/evaluate", "post")
            | ("/v1/optimizer/rollback", "post")
            | ("/v1/rollouts", "post")
            | ("/v1/evals/run", "post")
            | ("/v1/marcellus/rlvr/run", "post")
            | ("/v1/helena/rlvr/run", "post")
            | ("/v1/ethos/rlvr/run", "post")
            | ("/v1/mary/rlvr/run", "post")
    )
}

fn supports_optimistic_concurrency(route: &str, method: &str) -> bool {
    matches!(
        (route, method),
        ("/v1/routes", "post")
            | ("/v1/routes/{route_id}", "patch")
            | ("/v1/optimizer/evaluate", "post")
            | ("/v1/optimizer/rollback", "post")
            | ("/v1/rollouts", "post")
            | ("/v1/evals/run", "post")
            | ("/v1/marcellus/rlvr/run", "post")
            | ("/v1/helena/rlvr/run", "post")
            | ("/v1/ethos/rlvr/run", "post")
            | ("/v1/mary/rlvr/run", "post")
    )
}

fn success_status_code(route: &str, method: &str) -> &'static str {
    match (route, method) {
        ("/v1/routes", "post") => "201",
        ("/v1/s3/{bucket}/{key}", "delete") => "204",
        _ => "200",
    }
}

const CAMPAIGN_HALT_STATUS: &str = "`halted:campaign:<tag>` when a campaign halted the run, with a `refusal` tag of `CampaignStatus`.";

/// Lists the tags of a field without closing the set, so that a later release can add one.
fn open_tags(meaning: &str, tags: &[&str]) -> String {
    format!(
        "{meaning} One of {}. Later releases may add values, so accept ones you do not know.",
        tags.join(", ")
    )
}

fn openapi_schemas() -> serde_json::Value {
    let mut schemas = serde_json::Map::new();
    schemas.insert(
        "ErrorBody".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["error", "detail", "retryable"],
            "properties": {
                "error": { "type": "string" },
                "detail": { "type": "string" },
                "retryable": { "type": "boolean" },
                "request_id": { "type": "string" },
                "retry_after_ms": { "type": "integer", "minimum": 1 },
                "hint": { "type": "string" },
                "wolfgang": { "type": "object" },
                "governance": { "type": "object" },
                "conflict": { "$ref": "#/components/schemas/PolicyConflictDetail" },
                "budget": { "$ref": "#/components/schemas/BudgetDetail" },
                "reconcile": { "$ref": "#/components/schemas/ReconcileHint" },
                "billed": { "$ref": "#/components/schemas/BilledAttemptDetail" },
                "unsettled": { "$ref": "#/components/schemas/UnsettledAttemptDetail" },
                "partial_batch": { "$ref": "#/components/schemas/PartialBatchDetail" },
                "partial_run": { "$ref": "#/components/schemas/PartialAutopilotDetail" },
                "spoor_trail": { "$ref": "#/components/schemas/AgentSpoorSnapshot" }
            }
        }),
    );
    schemas.insert(
        "UnsettledAttemptDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["session_id", "session_id_str", "request_id", "request_id_str"],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "request_id": { "type": "integer", "minimum": 0 },
                "request_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "attempt_id": { "type": "string", "minLength": 1 }
            }
        }),
    );
    schemas.insert(
        "PartialBatchDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["episodes_committed", "sibling_dispatches_started"],
            "properties": {
                "episodes_committed": { "type": "integer", "minimum": 0 },
                "sibling_dispatches_started": { "type": "boolean" },
                "billed_attempts": {
                    "type": "array",
                    "items": { "$ref": "#/components/schemas/BilledAttemptDetail" }
                },
                "unsettled_attempts": {
                    "type": "array",
                    "items": { "$ref": "#/components/schemas/UnsettledAttemptDetail" }
                },
                "additional_billing_failures_omitted": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "PartialAutopilotDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "session_id",
                "session_id_str",
                "turns_executed",
                "episode_ids",
                "billing_settled",
                "session_released",
                "total_tokens",
                "total_tokens_str",
                "total_cost_micro_usd",
                "total_cost_micro_usd_str"
            ],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "turns_executed": { "type": "integer", "minimum": 0 },
                "episode_ids": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                "billing_settled": { "type": "boolean" },
                "session_released": { "type": "boolean" },
                "total_tokens": { "type": "integer", "minimum": 0 },
                "total_tokens_str": { "type": "string" },
                "total_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "total_cost_micro_usd_str": { "type": "string" },
                "pending_billing_attempt_ids": { "type": "object", "additionalProperties": { "type": "string" } }
            }
        }),
    );
    schemas.insert(
        "BilledAttemptDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "session_id",
                "session_id_str",
                "request_id",
                "request_id_str",
                "billed_tokens",
                "billed_cost_micro_usd"
            ],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "request_id": { "type": "integer", "minimum": 0 },
                "request_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "billed_tokens": { "type": "integer", "minimum": 0 },
                "billed_cost_micro_usd": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "ReconcileHint".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["session_id", "session_id_str", "request_id", "request_id_str", "attempt_id"],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "request_id": { "type": "integer", "minimum": 0 },
                "request_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "attempt_id": { "type": "string", "minLength": 1 }
            }
        }),
    );
    schemas.insert(
        "PolicyConflictDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["expected_policy_version", "current_policy_version", "stage"],
            "properties": {
                "expected_policy_version": { "type": "integer", "minimum": 1 },
                "current_policy_version": { "type": "integer", "minimum": 1 },
                "stage": { "type": "string", "enum": ["preflight", "post_execution_promotion"] },
                "episodes_committed": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "CreateRouteRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["route_id", "provider", "model"],
            "properties": {
                "route_id": { "type": "string", "minLength": 1 },
                "provider": { "type": "string", "minLength": 1 },
                "model": { "type": "string", "minLength": 1 },
                "max_context_tokens": { "type": "integer", "minimum": 1 },
                "cost_in_micro_usd_per_1k": { "type": "integer", "minimum": 0 },
                "cost_out_micro_usd_per_1k": { "type": "integer", "minimum": 0 },
                "weight": { "type": "integer", "minimum": 0 },
                "enabled": { "type": "boolean" },
                "reason": { "type": ["string", "null"] },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "RoutePatchRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "properties": {
                "weight": { "type": ["integer", "null"], "minimum": 0 },
                "enabled": { "type": ["boolean", "null"] },
                "max_context_tokens": { "type": ["integer", "null"], "minimum": 1 },
                "cost_in_micro_usd_per_1k": { "type": ["integer", "null"], "minimum": 0 },
                "cost_out_micro_usd_per_1k": { "type": ["integer", "null"], "minimum": 0 },
                "reason": { "type": ["string", "null"] },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "OptimizerEvaluateRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "properties": {
                "apply": { "type": "boolean" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "PolicyRollbackRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["target_version"],
            "properties": {
                "target_version": { "type": "integer", "minimum": 1 },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "PostRolloutsRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "anyOf": [
                { "required": ["prompt"] },
                { "required": ["messages"] }
            ],
            "properties": {
                "session_id": { "type": ["integer", "null"], "minimum": 0 },
                "session": { "type": ["string", "null"] },
                "system": { "type": ["string", "null"] },
                "prompt": { "type": ["string", "null"] },
                "messages": { "type": "array", "items": { "type": "object" } },
                "samples": { "type": "integer", "minimum": 1, "maximum": 16 },
                "routes": { "type": "array", "items": { "type": "string" } },
                "task_group": { "type": ["string", "null"] },
                "verify": { "type": "array" },
                "verifiers": { "type": "array", "items": { "type": "string" } },
                "inline_verifiers": { "type": "array", "items": { "type": "object" } },
                "max_output_tokens": { "type": "integer", "minimum": 1 },
                "max_cost_micro_usd": { "type": ["integer", "null"], "minimum": 0 },
                "max_cost_usd": { "type": ["number", "null"], "minimum": 0 },
                "base_seed": { "type": "integer", "minimum": 0 },
                "concurrency": { "type": "integer", "minimum": 1, "maximum": 8 },
                "auto_promote": { "type": "boolean" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 },
                "spoor_floor": { "$ref": "#/components/schemas/SpoorFloor" }
            }
        }),
    );
    schemas.insert(
        "EvalCase".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "properties": {
                "id": { "type": ["string", "null"] },
                "system": { "type": ["string", "null"] },
                "prompt": { "type": ["string", "null"] },
                "messages": { "type": "array", "items": { "type": "object" } },
                "verify": { "type": "array" },
                "max_output_tokens": { "type": ["integer", "null"], "minimum": 1 },
                "max_cost_micro_usd": { "type": ["integer", "null"], "minimum": 0 },
                "max_cost_usd": { "type": ["number", "null"], "minimum": 0 },
                "spoor_floor": { "$ref": "#/components/schemas/SpoorFloor" }
            }
        }),
    );
    schemas.insert(
        "EvalSuiteRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["cases"],
            "properties": {
                "suite_name": { "type": "string" },
                "routes": { "type": "array", "items": { "type": "string" } },
                "cases": {
                    "type": "array",
                    "minItems": 1,
                    "maxItems": 64,
                    "items": { "$ref": "#/components/schemas/EvalCase" }
                },
                "verify": { "type": "array" },
                "max_output_tokens": { "type": "integer", "minimum": 1 },
                "max_cost_micro_usd": { "type": ["integer", "null"], "minimum": 0 },
                "max_cost_usd": { "type": ["number", "null"], "minimum": 0 },
                "concurrency": { "type": "integer", "minimum": 1, "maximum": 8 },
                "seed": { "type": "integer", "minimum": 0 },
                "auto_promote": { "type": "boolean" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 },
                "spoor_floor": { "$ref": "#/components/schemas/SpoorFloor" }
            }
        }),
    );
    schemas.insert(
        "PostMarcellusRlvrRunRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["challenge_id"],
            "properties": {
                "challenge_id": { "type": "string", "minLength": 1 },
                "episodes_per_route": { "type": "integer", "minimum": 1, "maximum": 6 },
                "apply_policy_promotion": { "type": "boolean" },
                "route_designs": { "type": "object" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "PostHelenaRlvrRunRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["challenge_id"],
            "properties": {
                "challenge_id": { "type": "string", "minLength": 1 },
                "episodes_per_route": { "type": "integer", "minimum": 1, "maximum": 6 },
                "apply_policy_promotion": { "type": "boolean" },
                "route_designs": { "type": "object" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "PostEthosRlvrRunRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "properties": {
                "declared_aim": { "type": "string" },
                "episodes_per_route": { "type": "integer", "minimum": 1, "maximum": 6 },
                "route_payloads": { "type": "object" },
                "apply_policy_promotion": { "type": "boolean" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "PostMaryRlvrRunRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["challenge_id"],
            "properties": {
                "challenge_id": { "type": "string", "minLength": 1 },
                "episodes_per_route": { "type": "integer", "minimum": 1, "maximum": 6 },
                "route_submissions": { "type": "object" },
                "apply_policy_promotion": { "type": "boolean" },
                "expected_policy_version": { "type": ["integer", "null"], "minimum": 1 }
            }
        }),
    );
    schemas.insert(
        "BudgetDetail".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["resource", "requested", "remaining"],
            "properties": {
                "resource": { "type": "string", "enum": ["read_words", "rounds", "actions", "peak_work"] },
                "requested": { "type": "integer", "minimum": 0 },
                "remaining": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "GateOutcome".to_owned(),
        serde_json::json!({
            "type": "string",
            "enum": ["pass", "warn", "block"]
        }),
    );
    schemas.insert(
        "GateFindingCounts".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["blocker", "warn", "info"],
            "properties": {
                "blocker": { "type": "integer", "minimum": 0 },
                "warn": { "type": "integer", "minimum": 0 },
                "info": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "GateVerdict".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["outcome", "findings", "summary"],
            "properties": {
                "outcome": { "$ref": "#/components/schemas/GateOutcome" },
                "score_bps": { "type": "integer", "minimum": -10000, "maximum": 10000 },
                "findings": { "$ref": "#/components/schemas/GateFindingCounts" },
                "digest_sha256": { "type": "string" },
                "summary": { "type": "string" }
            }
        }),
    );
    schemas.insert(
        "PromotionRejectionKind".to_owned(),
        serde_json::json!({
            "type": "string",
            "enum": [
                "no_episodes",
                "insufficient_total_samples",
                "pass_rate_below_floor",
                "projected_pass_rate_below_floor",
                "missing_eligibility_evidence",
                "no_weight_change",
                "utility_regression"
            ]
        }),
    );
    schemas.insert(
        "PromotionGateDto".to_owned(),
        serde_json::json!({
            "oneOf": [
                {
                    "type": "object",
                    "required": ["status"],
                    "properties": { "status": { "const": "approved" } }
                },
                {
                    "type": "object",
                    "required": ["status", "reason", "detail"],
                    "properties": {
                        "status": { "const": "rejected" },
                        "reason": { "$ref": "#/components/schemas/PromotionRejectionKind" },
                        "detail": { "type": "string" },
                        "observed": { "type": "integer" },
                        "required": { "type": "integer" }
                    }
                }
            ]
        }),
    );
    schemas.insert(
        "PolicyEvaluationDto".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "base_version",
                "next_version",
                "active_policy_version",
                "episodes_analyzed",
                "overall_pass_rate_bps",
                "approved",
                "applied",
                "gate",
                "arm_stats",
                "groups",
                "weight_deltas"
            ],
            "properties": {
                "base_version": { "type": "integer", "minimum": 1 },
                "next_version": { "type": "integer", "minimum": 1 },
                "active_policy_version": { "type": "integer", "minimum": 1 },
                "episodes_analyzed": { "type": "integer", "minimum": 0 },
                "overall_pass_rate_bps": { "type": "integer", "minimum": 0, "maximum": 10000 },
                "approved": { "type": "boolean" },
                "applied": { "type": "boolean" },
                "gate": { "$ref": "#/components/schemas/PromotionGateDto" },
                "arm_stats": { "type": "array", "items": { "type": "object" } },
                "groups": { "type": "array", "items": { "type": "object" } },
                "weight_deltas": { "type": "array", "items": { "type": "object" } }
            }
        }),
    );
    schemas.insert(
        "PolicyMutationResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "policy_version",
                "committed_offset",
                "reason",
                "targets",
                "prev_sha256",
                "entry_sha256"
            ],
            "properties": {
                "policy_version": { "type": "integer", "minimum": 1 },
                "committed_offset": { "type": "integer", "minimum": 0 },
                "reason": { "type": "string" },
                "targets": { "type": "array", "items": { "type": "object" } },
                "prev_sha256": { "type": "string" },
                "entry_sha256": { "type": "string" }
            }
        }),
    );
    schemas.insert(
        "EpisodeDto".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "episode_id",
                "session_id",
                "request_id",
                "route_id",
                "provider",
                "model",
                "policy_version",
                "prompt_tokens",
                "completion_tokens",
                "total_tokens",
                "cost_micro_usd",
                "latency_us",
                "total_work",
                "verified_pass",
                "mean_score_bps",
                "content",
                "verifiers"
            ],
            "properties": {
                "episode_id": { "type": "integer" },
                "session_id": { "type": "integer" },
                "request_id": { "type": "integer" },
                "route_id": { "type": "string" },
                "provider": { "type": "string" },
                "model": { "type": "string" },
                "policy_version": { "type": "integer" },
                "prompt_tokens": { "type": "integer" },
                "completion_tokens": { "type": "integer" },
                "total_tokens": { "type": "integer" },
                "cost_micro_usd": { "type": "integer" },
                "latency_us": { "type": "integer" },
                "total_work": { "type": "integer" },
                "verified_pass": { "type": "boolean" },
                "mean_score_bps": { "type": "integer" },
                "content": { "type": "string" },
                "verifiers": { "type": "array", "items": { "type": "object" } },
                "spoor_trail": { "$ref": "#/components/schemas/AgentSpoorSnapshot" },
                "spoor_rises": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "MetricsResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "epoch",
                "committed_offset",
                "workspace_version",
                "policy_version",
                "current_tick",
                "total_episodes_recorded",
                "retained_episodes",
                "total_verified_passes",
                "total_spoor_flow_denials",
                "subscribers",
                "live_push_subscribers",
                "cold_replay_subscribers",
                "routes"
            ],
            "properties": {
                "epoch": { "type": "integer", "minimum": 0 },
                "committed_offset": { "type": "integer", "minimum": 0 },
                "workspace_version": { "type": "integer", "minimum": 0 },
                "policy_version": { "type": "integer", "minimum": 0 },
                "current_tick": { "type": "integer", "minimum": 0 },
                "total_episodes_recorded": { "type": "integer", "minimum": 0 },
                "retained_episodes": { "type": "integer", "minimum": 0 },
                "total_verified_passes": { "type": "integer", "minimum": 0 },
                "total_spoor_flow_denials": { "type": "integer", "minimum": 0 },
                "subscribers": { "type": "integer", "minimum": 0 },
                "live_push_subscribers": { "type": "integer", "minimum": 0 },
                "cold_replay_subscribers": { "type": "integer", "minimum": 0 },
                "routes": { "type": "array", "items": { "type": "object" } }
            }
        }),
    );
    schemas.insert(
        "OpenAiLupumMetadata".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "episode_id",
                "route_id",
                "provider",
                "policy_version",
                "verified_pass",
                "mean_score_bps",
                "cost_micro_usd",
                "latency_us",
                "total_work",
                "verifiers",
                "deduplicated",
                "usage_measured",
                "spoor_trail",
                "spoor_rises"
            ],
            "properties": {
                "episode_id": { "type": "integer" },
                "route_id": { "type": "string" },
                "provider": { "type": "string" },
                "policy_version": { "type": "integer" },
                "verified_pass": { "type": "boolean" },
                "mean_score_bps": { "type": "integer" },
                "cost_micro_usd": { "type": "integer" },
                "latency_us": { "type": "integer" },
                "total_work": { "type": "integer" },
                "verifiers": { "type": "array", "items": { "type": "object" } },
                "deduplicated": { "type": "boolean" },
                "usage_measured": { "type": "boolean" },
                "spoor_trail": { "$ref": "#/components/schemas/AgentSpoorSnapshot" },
                "spoor_rises": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "GatedReport".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["gate"],
            "properties": {
                "gate": { "$ref": "#/components/schemas/GateVerdict" }
            },
            "additionalProperties": true
        }),
    );
    schemas.insert(
        "OpenAiChatCompletionResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["id", "object", "created", "model", "choices", "usage", "lupum"],
            "properties": {
                "id": { "type": "string" },
                "object": { "type": "string" },
                "created": { "type": "integer" },
                "model": { "type": "string" },
                "choices": { "type": "array", "items": { "type": "object" } },
                "usage": { "type": "object" },
                "lupum": { "$ref": "#/components/schemas/OpenAiLupumMetadata" }
            }
        }),
    );
    schemas.insert(
        "VerifyRule".to_owned(),
        serde_json::json!({
            "description": "Registered verifier ID string or composable InlineVerifierSpec object (supports all/any/not/weighted combinators).",
            "oneOf": [
                { "type": "string" },
                {
                    "type": "object",
                    "required": ["kind"],
                    "properties": {
                        "kind": { "type": "string" },
                        "id": { "type": "string" }
                    }
                }
            ]
        }),
    );
    schemas.insert(
        "SpoorFloor".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["confidentiality", "integrity"],
            "properties": {
                "confidentiality": {
                    "type": "string",
                    "enum": ["public", "internal", "confidential", "restricted"]
                },
                "integrity": {
                    "type": "string",
                    "enum": ["trusted", "untrusted"]
                },
                "sources": {
                    "type": "array",
                    "maxItems": 1024,
                    "items": { "type": "integer", "minimum": 0, "maximum": 127 }
                }
            }
        }),
    );
    schemas.insert(
        "PostAutopilotRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["goal"],
            "properties": {
                "session_id": {
                    "oneOf": [
                        { "type": "integer", "minimum": 0 },
                        { "type": "string", "pattern": "^[0-9]+$" }
                    ]
                },
                "session": { "type": "string" },
                "first_request_id": {
                    "oneOf": [
                        { "type": "integer", "minimum": 0 },
                        { "type": "string", "pattern": "^[0-9]+$" }
                    ]
                },
                "goal": { "type": "string", "minLength": 1 },
                "route_hint": { "type": "string" },
                "task_group": { "type": "string" },
                "verifiers": { "type": "array", "items": { "type": "string" } },
                "max_turns": { "type": "integer", "minimum": 1, "maximum": 64 },
                "max_total_tokens": { "type": "integer", "minimum": 1 },
                "max_total_cost_micro_usd": { "type": "integer", "minimum": 1 },
                "max_consecutive_failures": { "type": "integer", "minimum": 1, "maximum": 64 },
                "max_output_tokens_per_turn": { "type": "integer", "minimum": 1 },
                "spoor_floor": { "$ref": "#/components/schemas/SpoorFloor" },
                "campaign_limits": {
                    "$ref": "#/components/schemas/CampaignLimits",
                    "description": "Tightens the session's campaign for this run. Refused with 400 if any value is looser than the operator's, or if the operator has opened no campaign for the session. Ceilings left out keep the operator's value."
                }
            }
        }),
    );
    schemas.insert(
        "CampaignLimits".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "properties": {
                "max_pending_entries": { "type": "integer", "minimum": 1 },
                "max_unreviewed_loc": { "type": "integer", "minimum": 1 },
                "max_stalled_turns": { "type": "integer", "minimum": 1 },
                "max_stalled_loc": { "type": "integer", "minimum": 1 },
                "max_turn_entries": { "type": "integer", "minimum": 1 },
                "max_turn_loc": { "type": "integer", "minimum": 1, "description": "Also caps each reply at this many tokens." },
                "max_paper_revisions": { "type": "integer", "minimum": 1, "maximum": 255 },
                "required_obstructions_mask": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "CampaignStatus".to_owned(),
        serde_json::json!({
            "type": "object",
            "description": "Present only when the operator has opened a campaign for the session. Held in memory and lost on restart.",
            "required": [
                "phase",
                "headline_score",
                "pending_entries",
                "unreviewed_loc",
                "stalled_turns",
                "stalled_loc",
                "limits"
            ],
            "properties": {
                "phase": { "type": "string", "description": open_tags("Lifecycle phase. Runs take turns only in `formalize`.", CampaignPhase::TAGS) },
                "escalation": { "type": "string", "description": open_tags("Latch that blocks further turns until the operator opens the campaign again.", EscalationKind::TAGS) },
                "refusal": { "type": "string", "description": open_tags("Campaign refusal that halted this run.", CampaignRefusal::TAGS) },
                "headline_score": { "type": "integer", "minimum": 0 },
                "pending_entries": { "type": "integer", "minimum": 0 },
                "unreviewed_loc": { "type": "integer", "minimum": 0 },
                "stalled_turns": { "type": "integer", "minimum": 0 },
                "stalled_loc": { "type": "integer", "minimum": 0 },
                "limits": { "$ref": "#/components/schemas/CampaignLimits" }
            }
        }),
    );
    schemas.insert(
        "AgentSpoorSnapshot".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["confidentiality", "integrity", "sources"],
            "properties": {
                "confidentiality": {
                    "type": "string",
                    "enum": ["public", "internal", "confidential", "restricted"]
                },
                "integrity": {
                    "type": "string",
                    "enum": ["trusted", "untrusted"]
                },
                "sources": {
                    "type": "array",
                    "maxItems": 1024,
                    "items": { "type": "integer", "minimum": 0, "maximum": 127 }
                }
            }
        }),
    );
    schemas.insert(
        "PendingBillingSessionView".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "session_id",
                "session_id_str",
                "state",
                "status",
                "pending_billing_request_ids",
                "pending_billing_request_ids_str",
                "pending_billing_attempt_ids",
                "resumable",
                "turns_executed",
                "total_tokens",
                "total_tokens_str",
                "total_cost_micro_usd",
                "total_cost_micro_usd_str",
                "spoor_trail",
                "spoor_rises"
            ],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "state": { "type": "string" },
                "status": { "type": "string", "description": CAMPAIGN_HALT_STATUS },
                "pending_billing_request_ids": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                "pending_billing_request_ids_str": { "type": "array", "items": { "type": "string", "pattern": "^[0-9]+$" } },
                "pending_billing_attempt_ids": { "type": "object", "additionalProperties": { "type": "string" } },
                "resumable": { "type": "boolean" },
                "turns_executed": { "type": "integer", "minimum": 0 },
                "total_tokens": { "type": "integer", "minimum": 0 },
                "total_tokens_str": { "type": "string", "pattern": "^[0-9]+$" },
                "total_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "total_cost_micro_usd_str": { "type": "string", "pattern": "^[0-9]+$" },
                "spoor_trail": { "$ref": "#/components/schemas/AgentSpoorSnapshot" },
                "spoor_rises": { "type": "integer", "minimum": 0 }
            }
        }),
    );
    schemas.insert(
        "AutopilotCancelResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["session_id", "session_id_str", "cancelled"],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "cancelled": { "type": "boolean" }
            }
        }),
    );
    schemas.insert(
        "ListPendingBillingSessionsResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["count", "sessions"],
            "properties": {
                "count": { "type": "integer", "minimum": 0 },
                "sessions": {
                    "type": "array",
                    "items": { "$ref": "#/components/schemas/PendingBillingSessionView" }
                }
            }
        }),
    );
    schemas.insert(
        "PostAutopilotReconcileRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["request_id", "attempt_id", "measured_cost_micro_usd"],
            "properties": {
                "request_id": {
                    "oneOf": [
                        { "type": "integer", "minimum": 0 },
                        { "type": "string", "pattern": "^[0-9]+$" }
                    ]
                },
                "attempt_id": { "type": "string", "minLength": 1 },
                "measured_tokens": { "type": "integer", "minimum": 0 },
                "measured_tokens_str": { "type": "string", "pattern": "^[0-9]+$" },
                "measured_prompt_tokens": { "type": "integer", "minimum": 0 },
                "measured_completion_tokens": { "type": "integer", "minimum": 0 },
                "measured_cost_micro_usd": {
                    "oneOf": [
                        { "type": "integer", "minimum": 0 },
                        { "type": "string", "pattern": "^[0-9]+$" }
                    ]
                },
                "resume": { "type": "boolean" }
            },
            "anyOf": [
                {
                    "required": ["measured_tokens"],
                    "not": {
                        "anyOf": [
                            { "required": ["measured_prompt_tokens"] },
                            { "required": ["measured_completion_tokens"] }
                        ]
                    }
                },
                {
                    "required": ["measured_tokens_str"],
                    "not": {
                        "anyOf": [
                            { "required": ["measured_prompt_tokens"] },
                            { "required": ["measured_completion_tokens"] }
                        ]
                    }
                },
                {
                    "required": ["measured_prompt_tokens", "measured_completion_tokens"]
                }
            ]
        }),
    );
    schemas.insert(
        "PostAutopilotResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "session_id",
                "session_id_str",
                "status",
                "state",
                "turns_executed",
                "total_tokens",
                "total_tokens_str",
                "measured_tokens",
                "measured_tokens_str",
                "total_cost_micro_usd",
                "total_cost_micro_usd_str",
                "measured_cost_micro_usd",
                "measured_cost_micro_usd_str",
                "billing_settled",
                "unresolved_spend_request_id",
                "episode_ids",
                "final_reply",
                "spoor_trail",
                "spoor_rises",
                "spoor_flow_denied"
            ],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "status": { "type": "string", "description": CAMPAIGN_HALT_STATUS },
                "state": { "type": "string" },
                "halt_reason": { "type": "string", "description": "The `campaign.refusal` tag when a campaign halted the run." },
                "halt_detail": { "type": "string", "description": "Readable text. Do not parse it." },
                "wolfgang": { "type": "object" },
                "final_episode_id": { "type": "integer", "minimum": 0 },
                "pending_attempts": { "type": "integer", "minimum": 0 },
                "cancelled": { "type": "boolean" },
                "turns_executed": { "type": "integer", "minimum": 0 },
                "total_tokens": { "type": "integer", "minimum": 0 },
                "total_tokens_str": { "type": "string", "pattern": "^[0-9]+$" },
                "measured_tokens": { "type": "integer", "minimum": 0 },
                "measured_tokens_str": { "type": "string", "pattern": "^[0-9]+$" },
                "total_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "total_cost_micro_usd_str": { "type": "string", "pattern": "^[0-9]+$" },
                "measured_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "measured_cost_micro_usd_str": { "type": "string", "pattern": "^[0-9]+$" },
                "billing_settled": { "type": "boolean" },
                "unresolved_spend_request_id": { "type": ["integer", "null"], "minimum": 0 },
                "unresolved_spend_request_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "pending_billing_request_ids": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                "pending_billing_request_ids_str": { "type": "array", "items": { "type": "string", "pattern": "^[0-9]+$" } },
                "pending_billing_attempt_ids": { "type": "object", "additionalProperties": { "type": "string" } },
                "episode_ids": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                "final_reply": { "type": ["string", "null"] },
                "spoor_trail": { "$ref": "#/components/schemas/AgentSpoorSnapshot" },
                "spoor_rises": { "type": "integer", "minimum": 0 },
                "spoor_flow_denied": { "type": "boolean" },
                "campaign": { "$ref": "#/components/schemas/CampaignStatus" }
            }
        }),
    );
    schemas.insert(
        "PostAutopilotReconcileResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "session_id",
                "session_id_str",
                "request_id",
                "request_id_str",
                "state",
                "status",
                "billing_settled",
                "session_released",
                "resumable",
                "total_tokens",
                "total_tokens_str",
                "total_cost_micro_usd",
                "total_cost_micro_usd_str",
                "reconciled_billing_settled",
                "reconciled_total_tokens",
                "reconciled_total_tokens_str",
                "reconciled_total_cost_micro_usd",
                "reconciled_total_cost_micro_usd_str",
                "pending_billing_request_ids"
            ],
            "properties": {
                "session_id": { "type": "integer", "minimum": 0 },
                "session_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "request_id": { "type": "integer", "minimum": 0 },
                "request_id_str": { "type": "string", "pattern": "^[0-9]+$" },
                "state": { "type": "string" },
                "status": { "type": "string", "description": CAMPAIGN_HALT_STATUS },
                "billing_settled": { "type": "boolean" },
                "session_released": { "type": "boolean" },
                "resumable": { "type": "boolean" },
                "total_tokens": { "type": "integer", "minimum": 0 },
                "total_tokens_str": { "type": "string" },
                "total_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "total_cost_micro_usd_str": { "type": "string" },
                "reconciled_billing_settled": { "type": "boolean" },
                "reconciled_total_tokens": { "type": "integer", "minimum": 0 },
                "reconciled_total_tokens_str": { "type": "string" },
                "reconciled_total_cost_micro_usd": { "type": "integer", "minimum": 0 },
                "reconciled_total_cost_micro_usd_str": { "type": "string" },
                "pending_billing_request_ids": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                "pending_billing_request_ids_str": { "type": "array", "items": { "type": "string", "pattern": "^[0-9]+$" } },
                "pending_billing_attempt_ids": { "type": "object", "additionalProperties": { "type": "string" } },
                "reconcile": { "$ref": "#/components/schemas/ReconcileHint" },
                "billed": { "$ref": "#/components/schemas/BilledAttemptDetail" },
                "resumed_run": { "$ref": "#/components/schemas/PostAutopilotResponse" },
                "resume_error": { "type": "string" },
                "halt_detail": { "type": "string", "description": "Readable text, present when a campaign halted the run. Do not parse it." },
                "campaign": { "$ref": "#/components/schemas/CampaignStatus" }
            }
        }),
    );
    schemas.insert(
        "McpRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["jsonrpc", "method"],
            "properties": {
                "jsonrpc": { "const": "2.0" },
                "id": {},
                "method": { "type": "string", "enum": ["initialize", "ping", "tools/list", "tools/call", "notifications/initialized"] },
                "params": { "type": "object" }
            }
        }),
    );
    schemas.insert(
        "ListPluginsResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": ["license_policy", "count", "plugins"],
            "properties": {
                "license_policy": {
                    "type": "object",
                    "required": ["mode"],
                    "properties": {
                        "mode": { "type": "string", "enum": ["allow_all", "allow_only"] },
                        "allowed": { "type": "array", "items": { "type": "string" } }
                    }
                },
                "count": { "type": "integer", "minimum": 0 },
                "plugins": {
                    "type": "array",
                    "items": { "type": "object" }
                }
            }
        }),
    );
    schemas.insert(
        "PostPluginInvokeRequest".to_owned(),
        serde_json::json!({
            "type": "object",
            "additionalProperties": false,
            "required": ["operation"],
            "properties": {
                "operation": { "type": "string", "minLength": 1 },
                "payload": {},
                "classification": { "type": "string", "enum": ["public", "internal", "confidential", "restricted"], "default": "internal" },
                "is_external_egress": { "type": "boolean", "default": false }
            }
        }),
    );
    schemas.insert(
        "PluginInvokeResponse".to_owned(),
        serde_json::json!({
            "type": "object",
            "required": [
                "plugin_id",
                "operation",
                "payload",
                "input_redactions",
                "output_redactions",
                "input_security",
                "output_security",
                "is_external_egress"
            ],
            "properties": {
                "plugin_id": { "type": "string" },
                "operation": { "type": "string" },
                "payload": {},
                "input_redactions": { "type": "integer", "minimum": 0 },
                "output_redactions": { "type": "integer", "minimum": 0 },
                "input_security": { "type": "object" },
                "output_security": { "type": "object" },
                "is_external_egress": { "type": "boolean" }
            }
        }),
    );
    serde_json::Value::Object(schemas)
}

fn request_body_schema_ref(route: &str, method: &str) -> Option<&'static str> {
    match (route, method) {
        ("/v1/autopilot/runs", "post") => Some("#/components/schemas/PostAutopilotRequest"),
        ("/v1/autopilot/runs/{session}/reconcile", "post") => {
            Some("#/components/schemas/PostAutopilotReconcileRequest")
        }
        ("/v1/routes", "post") => Some("#/components/schemas/CreateRouteRequest"),
        ("/v1/routes/{route_id}", "patch") => Some("#/components/schemas/RoutePatchRequest"),
        ("/v1/optimizer/evaluate", "post") => Some("#/components/schemas/OptimizerEvaluateRequest"),
        ("/v1/optimizer/rollback", "post") => Some("#/components/schemas/PolicyRollbackRequest"),
        ("/v1/rollouts", "post") => Some("#/components/schemas/PostRolloutsRequest"),
        ("/v1/evals/run", "post") => Some("#/components/schemas/EvalSuiteRequest"),
        ("/v1/marcellus/rlvr/run", "post") => {
            Some("#/components/schemas/PostMarcellusRlvrRunRequest")
        }
        ("/v1/helena/rlvr/run", "post") => Some("#/components/schemas/PostHelenaRlvrRunRequest"),
        ("/v1/ethos/rlvr/run", "post") => Some("#/components/schemas/PostEthosRlvrRunRequest"),
        ("/v1/mary/rlvr/run", "post") => Some("#/components/schemas/PostMaryRlvrRunRequest"),
        ("/v1/plugins/{plugin_id}/invoke", "post") => {
            Some("#/components/schemas/PostPluginInvokeRequest")
        }
        _ => None,
    }
}

fn success_schema_ref(route: &str, method: &str) -> Option<&'static str> {
    match (route, method) {
        ("/v1/routes", "post")
        | ("/v1/routes/{route_id}", "patch")
        | ("/v1/optimizer/rollback", "post") => Some("#/components/schemas/PolicyMutationResponse"),
        ("/v1/optimizer/evaluate", "post") => Some("#/components/schemas/PolicyEvaluationDto"),
        ("/v1/episodes/{episode_id}", "get") => Some("#/components/schemas/EpisodeDto"),
        ("/v1/metrics", "get") => Some("#/components/schemas/MetricsResponse"),
        ("/v1/autopilot/runs", "post") | ("/v1/autopilot/runs/{session}/resume", "post") => {
            Some("#/components/schemas/PostAutopilotResponse")
        }
        ("/v1/autopilot/runs/pending", "get") => {
            Some("#/components/schemas/ListPendingBillingSessionsResponse")
        }
        ("/v1/autopilot/runs/{session}/reconcile", "post") => {
            Some("#/components/schemas/PostAutopilotReconcileResponse")
        }
        ("/v1/autopilot/runs/{session}/cancel", "post") => {
            Some("#/components/schemas/AutopilotCancelResponse")
        }
        ("/v1/chat/completions", "post") => {
            Some("#/components/schemas/OpenAiChatCompletionResponse")
        }
        ("/v1/wolfgang/inspect", "post")
        | ("/v1/review/patch", "post")
        | ("/v1/ci/audit", "post")
        | ("/v1/attest/verify", "post")
        | ("/v1/ethos/audit/text", "post")
        | ("/v1/marcellus/design/evaluate", "post")
        | ("/v1/helena/design/evaluate", "post")
        | ("/v1/mary/evaluate", "post")
        | ("/v1/ops/slo/evaluate", "post")
        | ("/v1/ops/chaos/drill", "post")
        | ("/v1/finance/analyze", "post") => Some("#/components/schemas/GatedReport"),
        ("/v1/plugins", "get") => Some("#/components/schemas/ListPluginsResponse"),
        ("/v1/plugins/{plugin_id}/invoke", "post") => {
            Some("#/components/schemas/PluginInvokeResponse")
        }
        _ => None,
    }
}

fn path_parameters_for(route: &str) -> Vec<serde_json::Value> {
    let mut params = Vec::new();
    let mut rest = route;
    while let Some(open) = rest.find('{') {
        let after_open = &rest[open + 1..];
        let Some(close) = after_open.find('}') else {
            break;
        };
        let name = &after_open[..close];
        let schema = if matches!(name, "episode_id" | "session" | "id")
            && (route.contains("/episodes/")
                || route.contains("/autopilot/runs/")
                || route.contains("/polis/threads/"))
        {
            serde_json::json!({ "type": "integer", "minimum": 0 })
        } else {
            serde_json::json!({ "type": "string", "minLength": 1 })
        };
        params.push(serde_json::json!({
            "name": name,
            "in": "path",
            "required": true,
            "schema": schema
        }));
        rest = &after_open[close + 1..];
    }
    params
}

pub(super) async fn get_openapi_spec() -> Json<serde_json::Value> {
    let mut paths = serde_json::Map::new();
    for &(route, method, summary) in OPENAPI_OPERATIONS {
        let entry = paths
            .entry(route.to_owned())
            .or_insert_with(|| serde_json::Value::Object(serde_json::Map::new()));
        if let Some(op) = entry.as_object_mut() {
            let mut ok_headers = serde_json::json!({
                "X-Lupum-Request-Id": { "$ref": "#/components/headers/X-Lupum-Request-Id" }
            });
            if is_policy_etag_route(route, method)
                && let Some(h) = ok_headers.as_object_mut()
            {
                if route == "/v1/routes" && method == "get" {
                    h.insert(
                        "ETag".to_owned(),
                        serde_json::json!({ "$ref": "#/components/headers/RoutesRepresentationETag" }),
                    );
                } else if route == "/v1/policy" && method == "get" {
                    h.insert(
                        "ETag".to_owned(),
                        serde_json::json!({ "$ref": "#/components/headers/PolicyRepresentationETag" }),
                    );
                } else {
                    h.insert(
                        "ETag".to_owned(),
                        serde_json::json!({ "$ref": "#/components/headers/PolicyETag" }),
                    );
                }
                h.insert(
                    "X-Lupum-Policy-Etag".to_owned(),
                    serde_json::json!({ "$ref": "#/components/headers/X-Lupum-Policy-Etag" }),
                );
            }
            let ok_status = success_status_code(route, method);
            let ok_desc = match ok_status {
                "201" => "Created",
                "204" => "No Content",
                _ => "Success",
            };
            let mut ok_response = serde_json::json!({
                "description": ok_desc,
                "headers": ok_headers
            });
            if let Some(schema_ref) = success_schema_ref(route, method)
                && let Some(obj) = ok_response.as_object_mut()
            {
                let mut content = serde_json::json!({
                    "application/json": {
                        "schema": { "$ref": schema_ref }
                    }
                });
                if route == "/v1/chat/completions"
                    && method == "post"
                    && let Some(c) = content.as_object_mut()
                {
                    c.insert(
                        "text/event-stream".to_owned(),
                        serde_json::json!({
                            "schema": {
                                "type": "string",
                                "description": "Server-Sent Events stream of OpenAI chat.completion.chunk frames when stream=true"
                            }
                        }),
                    );
                }
                obj.insert("content".to_owned(), content);
            }
            let mut responses = serde_json::json!({
                ok_status: ok_response,
                "default": {
                    "description": "Structured Lupum JSON error envelope",
                    "headers": {
                        "X-Lupum-Request-Id": { "$ref": "#/components/headers/X-Lupum-Request-Id" }
                    },
                    "content": {
                        "application/json": {
                            "schema": { "$ref": "#/components/schemas/ErrorBody" }
                        }
                    }
                }
            });
            let mut op_obj = serde_json::json!({
                "tags": [route_tag(route)],
                "summary": summary,
            });
            if let Some(req_schema_ref) = request_body_schema_ref(route, method)
                && let Some(m) = op_obj.as_object_mut()
            {
                m.insert(
                    "requestBody".to_owned(),
                    serde_json::json!({
                        "required": true,
                        "content": {
                            "application/json": {
                                "schema": { "$ref": req_schema_ref }
                            }
                        }
                    }),
                );
            }
            let mut parameters = path_parameters_for(route);
            if supports_optimistic_concurrency(route, method) {
                parameters
                    .push(serde_json::json!({ "$ref": "#/components/parameters/IfMatchPolicy" }));
                if let Some(r) = responses.as_object_mut() {
                    r.insert(
                        "409".to_owned(),
                        serde_json::json!({
                            "description": "Optimistic concurrency policy version conflict",
                            "content": {
                                "application/json": {
                                    "schema": { "$ref": "#/components/schemas/ErrorBody" }
                                }
                            }
                        }),
                    );
                }
            }
            if !parameters.is_empty()
                && let Some(m) = op_obj.as_object_mut()
            {
                m.insert(
                    "parameters".to_owned(),
                    serde_json::Value::Array(parameters),
                );
            }
            if let Some(m) = op_obj.as_object_mut() {
                m.insert("responses".to_owned(), responses);
            }
            op.insert(method.to_owned(), op_obj);
        }
    }

    Json(serde_json::json!({
        "openapi": "3.1.0",
        "info": {
            "title": "Lupum Hosted Gateway API",
            "version": env!("CARGO_PKG_VERSION"),
            "description": "Deterministic model-routing, composable RLVR verification & multi-route eval benchmarks, bounded tool-using agents, MCP JSON-RPC 2.0 server bridge, adaptive circuit breakers, real-time analytics, Wolfgang cybersecurity, Polis governance, and specialized engineering engines.",
            "license": { "name": "MIT OR Apache-2.0" }
        },
        "servers": [
            { "url": "https://lupum.io/api", "description": "Hosted production gateway" },
            { "url": "http://127.0.0.1:8080", "description": "Local lupum gateway" }
        ],
        "paths": serde_json::Value::Object(paths),
        "components": {
            "securitySchemes": {
                "bearerAuth": {
                    "type": "http",
                    "scheme": "bearer"
                }
            },
            "headers": {
                "X-Lupum-Request-Id": {
                    "description": "Correlation identifier echoed from validated caller header or minted by the gateway on every response and error.",
                    "schema": { "type": "string" }
                },
                "PolicyETag": {
                    "description": "Canonical routing policy version ETag (`\"policy-v<N>\"`) for optimistic concurrency with `If-Match`.",
                    "schema": { "type": "string", "example": "\"policy-v4\"" }
                },
                "RoutesRepresentationETag": {
                    "description": "Strong RFC 9110 representation ETag (`\"routes-v<N>-<sha256_16>\"`) covering both policy version and live route telemetry payload bytes. Use `X-Lupum-Policy-Etag` with `If-Match`.",
                    "schema": { "type": "string", "example": "\"routes-v4-9f86d081884c7d65\"" }
                },
                "PolicyRepresentationETag": {
                    "description": "Strong RFC 9110 representation ETag (`\"policy-rep-v<N>-<sha256_16>\"`) covering both routing policy targets and live optimizer configuration bytes. Use `X-Lupum-Policy-Etag` with `If-Match`.",
                    "schema": { "type": "string", "example": "\"policy-rep-v4-9f86d081884c7d65\"" }
                },
                "X-Lupum-Policy-Etag": {
                    "description": "Dedicated routing policy concurrency token (`\"policy-v<N>\"`) safe to forward in `If-Match` on policy mutations.",
                    "schema": { "type": "string", "example": "\"policy-v4\"" }
                },
                "Retry-After": {
                    "description": "Suggested retry delay in seconds attached to retryable 503 responses.",
                    "schema": { "type": "integer", "minimum": 1 }
                }
            },
            "parameters": {
                "IfMatchPolicy": {
                    "name": "If-Match",
                    "in": "header",
                    "required": false,
                    "description": "Optional optimistic concurrency policy version guard (`\"policy-v<N>\"`, sourced from `X-Lupum-Policy-Etag` or mutation `ETag`). Returns HTTP 409 `policy_version_conflict` if stale.",
                    "schema": { "type": "string", "example": "\"policy-v4\"" }
                }
            },
            "schemas": openapi_schemas()
        }
    }))
}
