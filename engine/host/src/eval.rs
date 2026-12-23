//! Multi-route RLVR benchmark and evaluation harness (`POST /v1/evals/run`).
//!
//! Runs declarative multi-case benchmark suites concurrently across any subset of active
//! routes/models, ranks every route by verified pass rate, mean RLVR score, cost, and latency,
//! emits a deterministic SHA-256 certificate digest, and optionally promotes winners via `lupo`.

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::sync::Arc;

use loup::{ChatRequest, ModelMessage, PipelineStage, Role, RoutingPolicy, ValidatedName};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tokio::sync::Semaphore;
use tokio::task::JoinSet;

use crate::pipeline::{
    PipelineError, PolicyConflictStage, ServicePipeline, TurnInputSpoor, record_spoor_rise,
    response_preview,
};
use crate::provider::CompletionOptions;
use crate::tools::AgentSpoorSnapshot;
use crate::verifier::{VerifyRule, split_verify_rules};

/// Maximum evaluation cases permitted in a single benchmark suite.
pub const MAX_EVAL_CASES: usize = 64;

/// Maximum distinct routes evaluated in a single benchmark suite.
pub const MAX_EVAL_ROUTES: usize = 16;

/// Maximum concurrent dispatches inside an evaluation run.
pub const MAX_EVAL_CONCURRENCY: usize = 8;

/// Converts a finite non-negative USD dollar amount (e.g. `0.05`) into exact integer micro-USD.
pub fn usd_to_micro_usd(usd: f64) -> Result<u64, String> {
    if !usd.is_finite() || usd < 0.0 {
        return Err("max_cost_usd must be a finite non-negative number".to_owned());
    }
    let scaled = (usd * 1_000_000.0).round();
    if scaled > u64::MAX as f64 {
        return Err("max_cost_usd overflows u64 micro-USD".to_owned());
    }
    Ok(scaled as u64)
}

/// Resolves optional `(max_cost_micro_usd, max_cost_usd)` into a single exact micro-USD ceiling.
///
/// When both are provided, returns the stricter (minimum) ceiling.
pub fn resolve_cost_ceiling(
    max_cost_micro_usd: Option<u64>,
    max_cost_usd: Option<f64>,
) -> Result<Option<u64>, String> {
    let from_usd = max_cost_usd.map(usd_to_micro_usd).transpose()?;
    Ok(match (max_cost_micro_usd, from_usd) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    })
}

/// Serializable message item used inside [`EvalCase`].
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EvalMessage {
    /// Role string (`"system"`, `"user"`, `"assistant"`, `"tool"`).
    pub role: String,
    /// Message text content.
    pub content: String,
}

/// One evaluation test case inside [`EvalSuiteRequest`].
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EvalCase {
    /// Optional stable case identifier (defaults to `case-1`, `case-2`, ...).
    #[serde(default)]
    pub id: Option<String>,
    /// Optional system prompt prepended for this case.
    #[serde(default)]
    pub system: Option<String>,
    /// Shorthand user prompt (appended after `messages` when present).
    #[serde(default)]
    pub prompt: Option<String>,
    /// Optional explicit multi-turn conversation messages.
    #[serde(default)]
    pub messages: Vec<EvalMessage>,
    /// Case-specific unified verification rules (merged with suite-level `verify`).
    #[serde(default)]
    pub verify: Vec<VerifyRule>,
    /// Optional per-case output token cap override.
    #[serde(default)]
    pub max_output_tokens: Option<u32>,
    /// Optional per-case micro-USD cost cap.
    #[serde(default)]
    pub max_cost_micro_usd: Option<u64>,
    /// Optional per-case USD cost cap (e.g. `0.02`).
    #[serde(default)]
    pub max_cost_usd: Option<f64>,
    /// Optional per-case `wolves::spoor` information-flow floor (monotonically joined with the
    /// suite-level `spoor_floor`; a case can raise sensitivity/sources, never weaken the suite floor).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spoor_floor: Option<AgentSpoorSnapshot>,
}

/// Request specification for running a multi-route RLVR benchmark suite (`POST /v1/evals/run`).
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EvalSuiteRequest {
    /// Human-readable suite name (also seeds the RLVR `task_group`).
    #[serde(default = "default_suite_name")]
    pub suite_name: String,
    /// Explicit route IDs or model names to benchmark (empty = all currently enabled routes).
    #[serde(default)]
    pub routes: Vec<String>,
    /// Ordered evaluation cases (`1..=64`).
    pub cases: Vec<EvalCase>,
    /// Suite-level default [`VerifyRule`]s applied to every case in addition to case-level rules.
    #[serde(default)]
    pub verify: Vec<VerifyRule>,
    /// Default maximum output tokens per case (`>= 1`, default `1024`).
    #[serde(default = "default_eval_max_output_tokens")]
    pub max_output_tokens: u32,
    /// Optional default per-case micro-USD cost ceiling.
    #[serde(default)]
    pub max_cost_micro_usd: Option<u64>,
    /// Optional default per-case USD cost ceiling.
    #[serde(default)]
    pub max_cost_usd: Option<f64>,
    /// Maximum concurrent model evaluations (`1..=8`, default `4`).
    #[serde(default = "default_eval_concurrency")]
    pub concurrency: usize,
    /// Deterministic base routing seed.
    #[serde(default = "default_eval_seed")]
    pub seed: u64,
    /// When `true`, evaluates `lupo` immediately after the suite and promotes approved weight updates.
    #[serde(default)]
    pub auto_promote: bool,
    /// Optional optimistic-concurrency policy version guard enforced when `auto_promote` is true.
    #[serde(default)]
    pub expected_policy_version: Option<u64>,
    /// Optional suite-wide minimum `wolves::spoor` information-flow floor applied to every case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spoor_floor: Option<AgentSpoorSnapshot>,
}

fn default_suite_name() -> String {
    "eval-suite".to_owned()
}
const fn default_eval_max_output_tokens() -> u32 {
    1_024
}
const fn default_eval_concurrency() -> usize {
    4
}
const fn default_eval_seed() -> u64 {
    1
}

/// Per-(case, route) evaluation outcome inside [`EvalSuiteReport`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct EvalCaseOutcome {
    /// Case identifier.
    pub case_id: String,
    /// Route that executed this case.
    pub route_id: String,
    /// Provider name.
    pub provider: String,
    /// Upstream model name.
    pub model: String,
    /// Committed immutable `loup` episode identifier.
    pub episode_id: u64,
    /// Whether all verifiers passed.
    pub verified_pass: bool,
    /// Mean RLVR verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total tokens billed.
    pub total_tokens: u64,
    /// Micro-USD cost billed.
    pub cost_micro_usd: u64,
    /// Execution stage latency in microseconds.
    pub latency_us: u64,
    /// Truncated response preview.
    pub response_preview: String,
    /// Committed pre-masking `wolves::spoor` trail snapshot recorded for this case episode.
    pub spoor_trail: AgentSpoorSnapshot,
    /// Number of strict upward transitions recorded on this case episode's `wolves::spoor` trail.
    pub spoor_rises: u32,
}

/// Ranked leaderboard entry for one route evaluated in [`EvalSuiteReport`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct EvalRouteLeaderboardRow {
    /// 1-based rank ordered by pass rate, mean RLVR score, cost, and median latency.
    pub rank: usize,
    /// Route identifier.
    pub route_id: String,
    /// Provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Number of cases run on this route.
    pub cases_run: u64,
    /// Number of cases passing all verifiers.
    pub passed_cases: u64,
    /// Verified pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Mean RLVR verifier score in basis points.
    pub mean_score_bps: i32,
    /// Median (p50) latency in microseconds.
    pub p50_latency_us: u64,
    /// 95th percentile (p95) latency in microseconds.
    pub p95_latency_us: u64,
    /// Mean latency in microseconds.
    pub mean_latency_us: u64,
    /// Cumulative tokens billed across all cases on this route.
    pub total_tokens: u64,
    /// Cumulative cost in micro-USD across all cases on this route.
    pub total_cost_micro_usd: u64,
    /// Formatted USD cost string (`6` decimal places).
    pub total_cost_usd: String,
}

/// Complete certified benchmark report emitted by [`ServicePipeline::run_eval`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct EvalSuiteReport {
    /// Suite name.
    pub suite_name: String,
    /// Shared RLVR `task_group` tagging every benchmark episode.
    pub task_group: String,
    /// Session identifier assigned to this benchmark run.
    pub session_id: u64,
    /// Number of distinct routes benchmarked.
    pub routes_evaluated: usize,
    /// Number of cases executed per route.
    pub cases_per_route: usize,
    /// Total committed RLVR episodes (`routes_evaluated * cases_per_route`).
    pub total_episodes: usize,
    /// Top-ranked winning route ID (if at least one route completed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub winner_route_id: Option<String>,
    /// Ranked route leaderboard.
    pub leaderboard: Vec<EvalRouteLeaderboardRow>,
    /// Every individual `(case, route)` outcome in deterministic `(case_idx, route_idx)` order.
    pub results: Vec<EvalCaseOutcome>,
    /// `true` when `auto_promote` was enabled and `lupo` promoted a new policy version.
    pub optimizer_promoted: bool,
    /// Routing policy version snapshot against which every benchmark case was executed.
    pub evaluated_policy_version: u64,
    /// Active routing policy version represented by this report (`evaluated_policy_version` when
    /// `auto_promote` is false, or the post-promotion live version when `auto_promote` is true).
    pub active_policy_version: u64,
    /// Aggregate `wolves::spoor` trail joined monotonically across the suite floor, all case
    /// floors/inputs, and every executed `(case, route)` episode in deterministic order.
    pub spoor_trail: AgentSpoorSnapshot,
    /// Total strict upward transitions recorded on the suite's `wolves::spoor` trail.
    pub spoor_rises: u32,
    /// Deterministic SHA-256 hex digest committing the leaderboard, ordered episode outcomes,
    /// and `wolves::spoor` provenance.
    pub report_sha256: String,
}

fn parse_eval_role(raw: &str) -> Result<Role, PipelineError> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        other => Err(PipelineError::InvalidInput(format!(
            "unsupported eval message role {other:?}"
        ))),
    }
}

fn sanitize_task_group_slug(raw: &str, session_id: u64) -> Result<ValidatedName, PipelineError> {
    let mut slug = String::from("eval-");
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' || ch == '.' {
            slug.push(ch.to_ascii_lowercase());
        } else if ch.is_whitespace() {
            slug.push('-');
        }
        if slug.len() >= 48 {
            break;
        }
    }
    if slug == "eval-" {
        slug = format!("eval-{session_id}");
    }
    ValidatedName::new(slug).map_err(|e| PipelineError::InvalidInput(e.to_string()))
}

fn summarize_sorted(samples: &[u64]) -> (u64, u64, u64) {
    if samples.is_empty() {
        return (0, 0, 0);
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let sum: u128 = sorted.iter().map(|&v| u128::from(v)).sum();
    let mean = (sum / sorted.len() as u128) as u64;
    let pct = |p: usize| -> u64 {
        let idx = (sorted.len().saturating_mul(p))
            .div_ceil(100)
            .saturating_sub(1)
            .min(sorted.len() - 1);
        sorted[idx]
    };
    (pct(50), pct(95), mean)
}

fn hash_spoor_snapshot(hasher: &mut Sha256, snap: &AgentSpoorSnapshot, rises: u32) {
    hasher.update(b":spoor=");
    hasher.update(snap.confidentiality_str().as_bytes());
    hasher.update(b"/");
    hasher.update(snap.integrity.as_str().as_bytes());
    hasher.update(b"[");
    hasher.update((snap.sources.len() as u64).to_be_bytes());
    for &src in &snap.sources {
        hasher.update([src]);
    }
    hasher.update(b"]r=");
    hasher.update(rises.to_be_bytes());
}

fn compute_eval_report_sha256(
    suite_name: &str,
    task_group: &str,
    leaderboard: &[EvalRouteLeaderboardRow],
    results: &[EvalCaseOutcome],
    spoor_trail: &AgentSpoorSnapshot,
    spoor_rises: u32,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum-eval-v1:");
    hasher.update(suite_name.as_bytes());
    hasher.update(b":");
    hasher.update(task_group.as_bytes());
    hash_spoor_snapshot(&mut hasher, spoor_trail, spoor_rises);
    for row in leaderboard {
        hasher.update(b"|rank:");
        hasher.update((row.rank as u64).to_be_bytes());
        hasher.update(b":");
        hasher.update(row.route_id.as_bytes());
        hasher.update(b":pass=");
        hasher.update(row.pass_rate_bps.to_be_bytes());
        hasher.update(b":score=");
        hasher.update(row.mean_score_bps.to_be_bytes());
    }
    for res in results {
        hasher.update(b"|ep:");
        hasher.update(res.episode_id.to_be_bytes());
        hasher.update(b":");
        hasher.update(res.case_id.as_bytes());
        hasher.update(b":");
        hasher.update(res.route_id.as_bytes());
        hasher.update(b":pass=");
        hasher.update([u8::from(res.verified_pass)]);
        hash_spoor_snapshot(&mut hasher, &res.spoor_trail, res.spoor_rises);
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

impl ServicePipeline {
    /// Executes a declarative multi-case, multi-route RLVR benchmark suite (`POST /v1/evals/run`).
    pub async fn run_eval(&self, req: EvalSuiteRequest) -> Result<EvalSuiteReport, PipelineError> {
        if req.cases.is_empty() || req.cases.len() > MAX_EVAL_CASES {
            return Err(PipelineError::InvalidInput(format!(
                "eval suite requires 1..={MAX_EVAL_CASES} cases"
            )));
        }
        if req.max_output_tokens == 0 {
            return Err(PipelineError::InvalidInput(
                "max_output_tokens must be >= 1".into(),
            ));
        }
        let guarded_policy = Arc::new(self.routing_policy_snapshot());
        if let Some(expected) = req.expected_policy_version {
            let current = guarded_policy.version.get();
            if current != expected {
                return Err(PipelineError::PolicyVersionConflict {
                    expected,
                    current,
                    stage: PolicyConflictStage::Preflight,
                    episodes_committed: 0,
                });
            }
        }
        let suite_cost_cap = resolve_cost_ceiling(req.max_cost_micro_usd, req.max_cost_usd)
            .map_err(PipelineError::InvalidInput)?;
        let suite_floor = match req.spoor_floor {
            Some(ref snap) => snap.try_into_spoor().map_err(PipelineError::InvalidInput)?,
            None => wolves::Spoor::PRISTINE,
        };

        let (suite_reg_verifiers, suite_inline_verifiers) =
            split_verify_rules(req.verify).map_err(PipelineError::InvalidInput)?;

        let session = self.allocate_session_id();
        let suite_name = if req.suite_name.trim().is_empty() {
            default_suite_name()
        } else {
            req.suite_name.trim().to_owned()
        };
        let task_group = sanitize_task_group_slug(&suite_name, session.get())?;

        // Pre-validate and compile every case (including inline verifier specs and spoor floors)
        // before resolving routes, allocating request leases, or dispatching any billable call.
        struct PreparedCase {
            case_id: String,
            messages: Vec<ModelMessage>,
            reg_verifiers: Vec<ValidatedName>,
            compiled_inline: Vec<Arc<dyn crate::verifier::RlvrVerifier>>,
            max_output_tokens: u32,
            max_cost_micro_usd: Option<u64>,
            input_spoor: TurnInputSpoor,
            blocks_external: bool,
        }
        let default_opts = CompletionOptions::default();

        let mut prepared = Vec::with_capacity(req.cases.len());
        let mut suite_trail = wolves::Trail::new(suite_floor);
        let mut suite_rises = 0u32;
        let mut first_blocking_spoor: Option<wolves::Spoor> = None;
        for (idx, case) in req.cases.into_iter().enumerate() {
            let case_id = case
                .id
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("case-{}", idx + 1));
            let case_floor = match case.spoor_floor {
                Some(ref snap) => {
                    let parsed = snap.try_into_spoor().map_err(PipelineError::InvalidInput)?;
                    suite_floor.join(parsed)
                }
                None => suite_floor,
            };
            let mut msgs = Vec::with_capacity(
                case.messages.len()
                    + usize::from(case.system.is_some())
                    + usize::from(case.prompt.is_some()),
            );
            if let Some(sys) = case.system
                && !sys.trim().is_empty()
            {
                msgs.push(ModelMessage::new(Role::System, sys));
            }
            for m in case.messages {
                msgs.push(ModelMessage::new(parse_eval_role(&m.role)?, m.content));
            }
            if let Some(p) = case.prompt {
                if p.trim().is_empty() {
                    return Err(PipelineError::InvalidInput(format!(
                        "eval case `{case_id}` prompt must not be empty"
                    )));
                }
                msgs.push(ModelMessage::new(Role::User, p));
            }
            if msgs.is_empty() {
                return Err(PipelineError::InvalidInput(format!(
                    "eval case `{case_id}` requires a non-empty prompt or messages"
                )));
            }
            let (mut reg, mut inl) =
                split_verify_rules(case.verify).map_err(PipelineError::InvalidInput)?;
            for v in &suite_reg_verifiers {
                if !reg.contains(v) {
                    reg.push(v.clone());
                }
            }
            let mut merged_inline = suite_inline_verifiers.clone();
            merged_inline.append(&mut inl);
            let compiled_inline = crate::pipeline::compile_inline_verifiers(&merged_inline)?;
            let max_out = case.max_output_tokens.unwrap_or(req.max_output_tokens);
            if max_out == 0 {
                return Err(PipelineError::InvalidInput(format!(
                    "eval case `{case_id}` max_output_tokens must be >= 1"
                )));
            }
            let case_cost = resolve_cost_ceiling(case.max_cost_micro_usd, case.max_cost_usd)
                .map_err(PipelineError::InvalidInput)?
                .or(suite_cost_cap);
            let input_spoor = self.classify_turn_inputs(
                Some(case_floor),
                &msgs,
                Some(&task_group),
                &default_opts,
            )?;
            {
                let mut raiser = suite_trail.raiser();
                record_spoor_rise(&mut raiser, input_spoor.trail.current(), &mut suite_rises);
            }
            let blocks_external = self.spoor_blocks_external(
                input_spoor.trail.current(),
                input_spoor.require_local_for_confidential,
            );
            if blocks_external && first_blocking_spoor.is_none() {
                first_blocking_spoor = Some(input_spoor.trail.current());
            }
            prepared.push(PreparedCase {
                case_id,
                messages: msgs,
                reg_verifiers: reg,
                compiled_inline,
                max_output_tokens: max_out,
                max_cost_micro_usd: case_cost,
                input_spoor,
                blocks_external,
            });
        }

        // Resolve exact target routes in O(cases + routes) without cloning policies per pair,
        // and pin each resolved route to a single-target RoutingPolicy so route_id and model
        // namespaces can never collide during preflight or worker dispatch.
        struct ResolvedEvalRoute {
            route_id: ValidatedName,
            pinned_policy: Option<Arc<RoutingPolicy>>,
        }
        let external_disabled_policy = if first_blocking_spoor.is_some() {
            Some(Arc::new(
                self.policy_with_external_disabled(&guarded_policy),
            ))
        } else {
            None
        };
        let target_routes: Vec<ResolvedEvalRoute> = if req.routes.is_empty() {
            let mut had_any_enabled = false;
            let mut admissible = Vec::new();
            for target in &guarded_policy.targets {
                if !target.enabled || target.weight == 0 {
                    continue;
                }
                had_any_enabled = true;
                if first_blocking_spoor.is_some()
                    && self.is_external_provider(target.provider.as_str())
                {
                    continue;
                }
                if admissible.len() >= MAX_EVAL_ROUTES {
                    return Err(PipelineError::InvalidInput(format!(
                        "eval suite requires 1..={MAX_EVAL_ROUTES} target routes"
                    )));
                }
                admissible.push(ResolvedEvalRoute {
                    route_id: target.route_id.clone(),
                    pinned_policy: Some(Arc::new(RoutingPolicy {
                        version: guarded_policy.version,
                        targets: vec![target.clone()],
                    })),
                });
            }
            if !had_any_enabled {
                return Err(PipelineError::InvalidInput(format!(
                    "eval suite requires 1..={MAX_EVAL_ROUTES} target routes"
                )));
            }
            if admissible.is_empty() {
                let denied_spoor = first_blocking_spoor.unwrap_or_else(|| suite_trail.current());
                return Err(self.spoor_denied_and_record(
                    "eval",
                    Some(session.get()),
                    denied_spoor,
                    None,
                ));
            }
            admissible
        } else {
            let mut resolved: Vec<ResolvedEvalRoute> =
                Vec::with_capacity(req.routes.len().min(MAX_EVAL_ROUTES));
            for hint in &req.routes {
                let trimmed = hint.trim();
                let (route_id, exact_target) = if let Some(exact) = guarded_policy
                    .targets
                    .iter()
                    .find(|t| t.route_id.as_str() == trimmed)
                {
                    (exact.route_id.clone(), Some(exact))
                } else if first_blocking_spoor.is_some()
                    && let Some(local_model_match) = guarded_policy.targets.iter().find(|t| {
                        t.enabled
                            && t.weight > 0
                            && !self.is_external_provider(t.provider.as_str())
                            && t.model.as_str() == trimmed
                    })
                {
                    (local_model_match.route_id.clone(), Some(local_model_match))
                } else {
                    let name =
                        crate::pipeline::resolve_route_or_model_in_policy(&guarded_policy, hint)?
                            .ok_or_else(|| {
                            PipelineError::InvalidInput(format!(
                                "eval route {hint:?} must resolve to a specific route ID or model"
                            ))
                        })?;
                    let exact = guarded_policy.targets.iter().find(|t| t.route_id == name);
                    (name, exact)
                };
                if resolved.iter().any(|r| r.route_id == route_id) {
                    continue;
                }
                if resolved.len() >= MAX_EVAL_ROUTES {
                    return Err(PipelineError::InvalidInput(format!(
                        "eval suite requires 1..={MAX_EVAL_ROUTES} target routes"
                    )));
                }
                let pinned_policy = exact_target.map(|t| {
                    Arc::new(RoutingPolicy {
                        version: guarded_policy.version,
                        targets: vec![t.clone()],
                    })
                });
                resolved.push(ResolvedEvalRoute {
                    route_id,
                    pinned_policy,
                });
            }
            if resolved.is_empty() {
                return Err(PipelineError::InvalidInput(format!(
                    "eval suite requires 1..={MAX_EVAL_ROUTES} target routes"
                )));
            }
            if let Some(blocking_spoor) = first_blocking_spoor {
                for route in &resolved {
                    if let Some(exact) = guarded_policy
                        .targets
                        .iter()
                        .find(|t| t.route_id == route.route_id)
                        && exact.enabled
                        && exact.weight > 0
                        && self.is_external_provider(exact.provider.as_str())
                    {
                        return Err(self.spoor_denied_and_record(
                            "eval",
                            Some(session.get()),
                            blocking_spoor,
                            Some(&route.route_id),
                        ));
                    }
                }
            }
            resolved
        };

        let cases_per_route = prepared.len();
        let routes_evaluated = target_routes.len();
        let total_jobs = cases_per_route * routes_evaluated;
        let concurrency = req
            .concurrency
            .clamp(1, MAX_EVAL_CONCURRENCY)
            .min(total_jobs.max(1));
        let semaphore = Arc::new(Semaphore::new(concurrency));
        let prepared = Arc::new(prepared);
        let stop_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let started_count = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let any_dispatched_failed = Arc::new(std::sync::atomic::AtomicBool::new(false));

        // Preallocate all bounded eval request leases BEFORE spawning any worker so an
        // allocator exhaustion error never leaves partially committed episodes unguarded.
        let mut request_leases = Vec::with_capacity(total_jobs);
        for _ in 0..total_jobs {
            request_leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = request_leases.into_iter();

        type EvalWorkerErr = (
            loup::SessionId,
            loup::RequestId,
            crate::pipeline::TurnDispatchProgress,
            PipelineError,
        );
        type EvalWorkerOutput =
            Result<Option<(usize, usize, EvalCaseOutcome, wolves::Spoor)>, EvalWorkerErr>;
        let panicked_workers: crate::pipeline::PanickedWorkerLog =
            Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut join_set: JoinSet<EvalWorkerOutput> = JoinSet::new();
        for case_idx in 0..cases_per_route {
            for (route_idx, resolved_route) in target_routes.iter().enumerate() {
                let pipe = self.clone();
                let sem = Arc::clone(&semaphore);
                let cases_ref = Arc::clone(&prepared);
                let route = resolved_route.route_id.clone();
                let worker_policy = match &resolved_route.pinned_policy {
                    Some(pinned) => Arc::clone(pinned),
                    None => {
                        if prepared[case_idx].blocks_external {
                            Arc::clone(
                                external_disabled_policy
                                    .as_ref()
                                    .expect("external_disabled_policy built when blocking"),
                            )
                        } else {
                            Arc::clone(&guarded_policy)
                        }
                    }
                };
                let tg = task_group.clone();
                let request_lease = lease_iter.next().expect("preallocated eval lease");
                let request_id = request_lease.id();
                let seed = req
                    .seed
                    .wrapping_add((case_idx as u64) * 1_000 + route_idx as u64);
                let stop = Arc::clone(&stop_flag);
                let started = Arc::clone(&started_count);
                let dispatched_failed = Arc::clone(&any_dispatched_failed);
                let panic_log = Arc::clone(&panicked_workers);
                join_set.spawn(async move {
                    let req_lease = request_lease;
                    let _permit = sem.acquire_owned().await.map_err(|_| {
                        (
                            session,
                            request_id,
                            crate::pipeline::TurnDispatchProgress::PreDispatch,
                            PipelineError::Internal("eval semaphore closed".into()),
                        )
                    })?;
                    if stop.load(std::sync::atomic::Ordering::Acquire) {
                        return Ok(None);
                    }
                    // Declared AFTER `_permit` so on any error or panic `stop_guard` publishes
                    // `stop = true` BEFORE `_permit` drops and wakes queued workers.
                    let mut stop_guard = crate::pipeline::BatchStopGuard::new(Arc::clone(&stop));
                    started.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
                    let c = &cases_ref[case_idx];
                    let prompt_bound =
                        RoutingPolicy::byte_level_token_upper_bound(&c.messages, 16, 16);
                    let chat_req = ChatRequest {
                        session,
                        request_id,
                        route_hint: Some(route),
                        messages: c.messages.clone(),
                        max_output_tokens: c.max_output_tokens,
                        max_cost_micro_usd: c.max_cost_micro_usd,
                        routing_seed: seed,
                        task_group: Some(tg),
                        prompt_tokens_upper_bound: prompt_bound,
                    };
                    let opts = CompletionOptions::default();
                    let worker_progress = Arc::new(std::sync::Mutex::new(
                        crate::pipeline::TurnDispatchProgress::PreDispatch,
                    ));
                    let mut panic_guard = crate::pipeline::WorkerPanicGuard::new(
                        session,
                        request_id,
                        Arc::clone(&worker_progress),
                        panic_log,
                        Arc::clone(&dispatched_failed),
                    );
                    let res = pipe
                        .execute_message_with_lease_tracked(
                            chat_req,
                            &c.reg_verifiers,
                            &c.compiled_inline,
                            &opts,
                            None,
                            None,
                            None,
                            None,
                            Some(worker_policy.as_ref()),
                            None,
                            Some(worker_progress.as_ref()),
                            None,
                            Some(&req_lease),
                            Some((c.input_spoor.trail.current(), c.input_spoor.rises)),
                        )
                        .await;
                    panic_guard.disarm();
                    let (outcome, _) = match res {
                        Ok(ok) => ok,
                        Err(err) => {
                            let captured = worker_progress.lock().map(|g| *g).unwrap_or(
                                crate::pipeline::TurnDispatchProgress::DispatchedIndeterminate,
                            );
                            if !matches!(
                                captured,
                                crate::pipeline::TurnDispatchProgress::PreDispatch
                            ) {
                                dispatched_failed.store(true, std::sync::atomic::Ordering::Release);
                            }
                            return Err((session, request_id, captured, err));
                        }
                    };
                    let ep = &outcome.episode;
                    let latency_us = ep
                        .stages
                        .iter()
                        .find(|s| s.stage == PipelineStage::Execute)
                        .map_or_else(
                            || ep.stages.iter().map(|s| s.elapsed_us).sum(),
                            |s| s.elapsed_us,
                        );
                    let (spoor_trail, spoor_rises) = match outcome.committed_spoor() {
                        Some(committed) => (committed.trail.clone(), committed.rises),
                        None => (outcome.spoor_trail.clone(), outcome.spoor_rises),
                    };
                    let outcome_spoor = spoor_trail
                        .to_spoor()
                        .unwrap_or_else(|| c.input_spoor.trail.current())
                        .join(outcome.raw_completion_spoor)
                        .join(outcome.raw_verifier_spoor);
                    stop_guard.disarm();
                    Ok(Some((
                        case_idx,
                        route_idx,
                        EvalCaseOutcome {
                            case_id: c.case_id.clone(),
                            route_id: ep.route_id.as_str().to_owned(),
                            provider: ep.response.provider.as_str().to_owned(),
                            model: ep.response.model.as_str().to_owned(),
                            episode_id: ep.episode_id.get(),
                            verified_pass: ep.all_verifiers_passed(),
                            mean_score_bps: ep.mean_score_bps(),
                            total_tokens: ep.total_tokens(),
                            cost_micro_usd: ep.cost_micro_usd,
                            latency_us,
                            response_preview: response_preview(&ep.response, 160),
                            spoor_trail,
                            spoor_rises,
                        },
                        outcome_spoor,
                    )))
                });
            }
        }

        let mut indexed = Vec::with_capacity(total_jobs);
        let mut first_err: Option<PipelineError> = None;
        let mut any_billing_uncertain = false;
        let mut billed_attempts = Vec::new();
        let mut unsettled_attempts = Vec::new();
        let mut additional_billing_failures_omitted = 0usize;
        while let Some(joined) = join_set.join_next().await {
            match joined {
                Ok(Ok(Some(item))) => indexed.push(item),
                Ok(Ok(None)) => {}
                Ok(Err((w_session, w_req_id, w_progress, err))) => {
                    stop_flag.store(true, std::sync::atomic::Ordering::Release);
                    if err.may_have_incurred_billing()
                        || !matches!(
                            w_progress,
                            crate::pipeline::TurnDispatchProgress::PreDispatch
                        )
                    {
                        any_billing_uncertain = true;
                    }
                    PipelineError::record_worker_billing_evidence(
                        w_session,
                        w_req_id,
                        w_progress,
                        &err,
                        &mut billed_attempts,
                        &mut unsettled_attempts,
                        &mut additional_billing_failures_omitted,
                    );
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
                Err(e) => {
                    stop_flag.store(true, std::sync::atomic::Ordering::Release);
                    any_billing_uncertain = true;
                    if first_err.is_none() {
                        first_err = Some(PipelineError::Internal(format!(
                            "eval worker panicked: {e}"
                        )));
                    }
                }
            }
        }
        for (p_session, p_req_id, p_progress) in panicked_workers
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default()
        {
            let panic_err = PipelineError::Internal("eval worker panicked".into());
            PipelineError::record_worker_billing_evidence(
                p_session,
                p_req_id,
                p_progress,
                &panic_err,
                &mut billed_attempts,
                &mut unsettled_attempts,
                &mut additional_billing_failures_omitted,
            );
        }
        if let Some(err) = first_err {
            let committed = indexed.len();
            let sibling_started = started_count.load(std::sync::atomic::Ordering::Acquire) > 1;
            let provider_dispatched =
                any_dispatched_failed.load(std::sync::atomic::Ordering::Acquire);
            let total_receipts = billed_attempts.len()
                + unsettled_attempts.len()
                + additional_billing_failures_omitted;
            let single_terminal_billing = err.is_single_attempt_terminal_billing_error()
                && committed == 0
                && !sibling_started
                && total_receipts <= 1;
            if !single_terminal_billing
                && (committed > 0
                    || provider_dispatched
                    || !billed_attempts.is_empty()
                    || !unsettled_attempts.is_empty()
                    || (sibling_started && any_billing_uncertain))
            {
                return Err(PipelineError::BatchPartialFailure {
                    episodes_committed: committed,
                    sibling_dispatches_started: sibling_started,
                    billed_attempts,
                    unsettled_attempts,
                    additional_billing_failures_omitted,
                    cause: Box::new(err),
                });
            }
            return Err(err);
        }
        indexed.sort_by_key(|(c, r, _, _)| (*c, *r));
        let mut results = Vec::with_capacity(indexed.len());
        {
            let mut raiser = suite_trail.raiser();
            for (_, _, outcome, outcome_spoor) in indexed {
                record_spoor_rise(&mut raiser, outcome_spoor, &mut suite_rises);
                results.push(outcome);
            }
        }
        let spoor_trail = AgentSpoorSnapshot::from_spoor(suite_trail.current());

        // Aggregate per-route leaderboard.
        #[derive(Default)]
        struct RouteAcc {
            provider: String,
            model: String,
            cases_run: u64,
            passed_cases: u64,
            score_sum: i128,
            total_tokens: u64,
            total_cost_micro_usd: u64,
            latencies: Vec<u64>,
        }
        let mut by_route: BTreeMap<String, RouteAcc> = BTreeMap::new();
        for res in &results {
            let entry = by_route.entry(res.route_id.clone()).or_default();
            entry.provider = res.provider.clone();
            entry.model = res.model.clone();
            entry.cases_run = entry.cases_run.saturating_add(1);
            if res.verified_pass {
                entry.passed_cases = entry.passed_cases.saturating_add(1);
            }
            entry.score_sum += i128::from(res.mean_score_bps);
            entry.total_tokens = entry.total_tokens.saturating_add(res.total_tokens);
            entry.total_cost_micro_usd = entry
                .total_cost_micro_usd
                .saturating_add(res.cost_micro_usd);
            entry.latencies.push(res.latency_us);
        }

        let mut leaderboard: Vec<EvalRouteLeaderboardRow> = by_route
            .into_iter()
            .map(|(route_id, acc)| {
                let pass_rate_bps = if acc.cases_run > 0 {
                    ((u128::from(acc.passed_cases) * 10_000) / u128::from(acc.cases_run)) as u32
                } else {
                    0
                };
                let mean_score_bps = if acc.cases_run > 0 {
                    (acc.score_sum / i128::from(acc.cases_run)) as i32
                } else {
                    0
                };
                let (p50_latency_us, p95_latency_us, mean_latency_us) =
                    summarize_sorted(&acc.latencies);
                let total_cost_usd = format!(
                    "{}.{:06}",
                    acc.total_cost_micro_usd / 1_000_000,
                    acc.total_cost_micro_usd % 1_000_000
                );
                EvalRouteLeaderboardRow {
                    rank: 0,
                    route_id,
                    provider: acc.provider,
                    model: acc.model,
                    cases_run: acc.cases_run,
                    passed_cases: acc.passed_cases,
                    pass_rate_bps,
                    mean_score_bps,
                    p50_latency_us,
                    p95_latency_us,
                    mean_latency_us,
                    total_tokens: acc.total_tokens,
                    total_cost_micro_usd: acc.total_cost_micro_usd,
                    total_cost_usd,
                }
            })
            .collect();

        leaderboard.sort_by_key(|row| {
            (
                Reverse(row.pass_rate_bps),
                Reverse(row.mean_score_bps),
                row.total_cost_micro_usd,
                row.p50_latency_us,
                row.route_id.clone(),
            )
        });
        for (idx, row) in leaderboard.iter_mut().enumerate() {
            row.rank = idx + 1;
        }
        let winner_route_id = leaderboard.first().map(|r| r.route_id.clone());

        let evaluated_policy_version = guarded_policy.version.get();
        let (optimizer_promoted, active_policy_version) = if req.auto_promote {
            let eval = self
                .evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
                .map_err(|err| match err {
                    PipelineError::PolicyVersionConflict {
                        expected, current, ..
                    } => PipelineError::PolicyVersionConflict {
                        expected,
                        current,
                        stage: PolicyConflictStage::PostExecutionPromotion,
                        episodes_committed: results.len(),
                    },
                    other => PipelineError::batch_partial_from_cause(results.len(), false, other),
                })?;
            (eval.applied, eval.active_policy_version.get())
        } else {
            // Non-promoting evaluations executed deterministically against `guarded_policy`;
            // preserve that evaluated snapshot version for both the report and HTTP ETag so
            // stale-result optimistic concurrency guards reject edits against a newer live policy.
            (false, evaluated_policy_version)
        };

        let report_sha256 = compute_eval_report_sha256(
            &suite_name,
            task_group.as_str(),
            &leaderboard,
            &results,
            &spoor_trail,
            suite_rises,
        );

        Ok(EvalSuiteReport {
            suite_name,
            task_group: task_group.as_str().to_owned(),
            session_id: session.get(),
            routes_evaluated,
            cases_per_route,
            total_episodes: results.len(),
            winner_route_id,
            leaderboard,
            results,
            optimizer_promoted,
            evaluated_policy_version,
            active_policy_version,
            spoor_trail,
            spoor_rises: suite_rises,
            report_sha256,
        })
    }
}

#[cfg(test)]
mod tests {
    use wolves::{DataClassification, Integrity, SourceId, SourceSet, Spoor};

    use super::*;

    #[test]
    fn compute_eval_report_sha256_commits_suite_and_outcome_spoor_independently() {
        let row = EvalRouteLeaderboardRow {
            rank: 1,
            route_id: "r-local".to_owned(),
            provider: "local-det".to_owned(),
            model: "local-fast".to_owned(),
            cases_run: 1,
            passed_cases: 1,
            pass_rate_bps: 10_000,
            mean_score_bps: 10_000,
            p50_latency_us: 100,
            p95_latency_us: 100,
            mean_latency_us: 100,
            total_tokens: 10,
            total_cost_micro_usd: 0,
            total_cost_usd: "0.000000".to_owned(),
        };
        let pristine = AgentSpoorSnapshot::from_spoor(Spoor::PRISTINE);
        let outcome = EvalCaseOutcome {
            case_id: "c1".to_owned(),
            route_id: "r-local".to_owned(),
            provider: "local-det".to_owned(),
            model: "local-fast".to_owned(),
            episode_id: 1,
            verified_pass: true,
            mean_score_bps: 10_000,
            total_tokens: 10,
            cost_micro_usd: 0,
            latency_us: 100,
            response_preview: "ok".to_owned(),
            spoor_trail: pristine.clone(),
            spoor_rises: 0,
        };

        let base = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome),
            &pristine,
            0,
        );

        let diff_suite_conf = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome),
            &AgentSpoorSnapshot::from_spoor(Spoor::new(
                DataClassification::Internal,
                Integrity::Trusted,
                SourceSet::EMPTY,
            )),
            0,
        );
        let diff_suite_integ = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome),
            &AgentSpoorSnapshot::from_spoor(Spoor::new(
                DataClassification::Public,
                Integrity::Untrusted,
                SourceSet::EMPTY,
            )),
            0,
        );
        let diff_suite_src = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome),
            &AgentSpoorSnapshot::from_spoor(Spoor::new(
                DataClassification::Public,
                Integrity::Trusted,
                SourceSet::single(SourceId::new(3).unwrap()),
            )),
            0,
        );
        let diff_suite_rises = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome),
            &pristine,
            1,
        );

        let mut outcome_diff_trail = outcome.clone();
        outcome_diff_trail.spoor_trail = AgentSpoorSnapshot::from_spoor(Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::EMPTY,
        ));
        let diff_outcome_trail = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome_diff_trail),
            &pristine,
            0,
        );

        let mut outcome_diff_rises = outcome;
        outcome_diff_rises.spoor_rises = 2;
        let diff_outcome_rises = compute_eval_report_sha256(
            "suite",
            "eval-suite",
            std::slice::from_ref(&row),
            std::slice::from_ref(&outcome_diff_rises),
            &pristine,
            0,
        );

        let all = [
            &base,
            &diff_suite_conf,
            &diff_suite_integ,
            &diff_suite_src,
            &diff_suite_rises,
            &diff_outcome_trail,
            &diff_outcome_rises,
        ];
        for i in 0..all.len() {
            assert_eq!(all[i].len(), 64);
            for j in (i + 1)..all.len() {
                assert_ne!(
                    all[i], all[j],
                    "digest collision between variants {i} and {j}"
                );
            }
        }
    }

    #[test]
    fn eval_report_deserialization_rejects_missing_suite_or_outcome_spoor_provenance() {
        let legacy_report = serde_json::json!({
            "suite_name": "legacy-suite",
            "task_group": "eval-legacy",
            "session_id": 1,
            "routes_evaluated": 1,
            "cases_per_route": 1,
            "total_episodes": 1,
            "winner_route_id": "r-local",
            "leaderboard": [],
            "results": [{
                "case_id": "c1",
                "route_id": "r-local",
                "provider": "local-det",
                "model": "local-fast",
                "episode_id": 1,
                "verified_pass": true,
                "mean_score_bps": 10000,
                "total_tokens": 10,
                "cost_micro_usd": 0,
                "latency_us": 50,
                "response_preview": "ok"
            }],
            "optimizer_promoted": false,
            "evaluated_policy_version": 1,
            "active_policy_version": 1,
            "report_sha256": "0".repeat(64)
        });
        assert!(
            serde_json::from_value::<EvalSuiteReport>(legacy_report).is_err(),
            "legacy report missing spoor_trail/spoor_rises must fail closed"
        );

        let missing_aggregate = serde_json::json!({
            "suite_name": "partial-suite",
            "task_group": "eval-partial",
            "session_id": 1,
            "routes_evaluated": 1,
            "cases_per_route": 1,
            "total_episodes": 1,
            "winner_route_id": "r-local",
            "leaderboard": [],
            "results": [{
                "case_id": "c1",
                "route_id": "r-local",
                "provider": "local-det",
                "model": "local-fast",
                "episode_id": 1,
                "verified_pass": true,
                "mean_score_bps": 10000,
                "total_tokens": 10,
                "cost_micro_usd": 0,
                "latency_us": 50,
                "response_preview": "ok",
                "spoor_trail": {
                    "confidentiality": "restricted",
                    "integrity": "untrusted",
                    "sources": [4]
                },
                "spoor_rises": 1
            }],
            "optimizer_promoted": false,
            "evaluated_policy_version": 1,
            "active_policy_version": 1,
            "report_sha256": "0".repeat(64)
        });
        assert!(
            serde_json::from_value::<EvalSuiteReport>(missing_aggregate).is_err(),
            "report omitting aggregate spoor_trail despite restricted outcome must fail closed"
        );

        let missing_outcome_spoor = serde_json::json!({
            "suite_name": "partial-outcome",
            "task_group": "eval-partial-outcome",
            "session_id": 1,
            "routes_evaluated": 1,
            "cases_per_route": 1,
            "total_episodes": 1,
            "winner_route_id": "r-local",
            "leaderboard": [],
            "results": [{
                "case_id": "c1",
                "route_id": "r-local",
                "provider": "local-det",
                "model": "local-fast",
                "episode_id": 1,
                "verified_pass": true,
                "mean_score_bps": 10000,
                "total_tokens": 10,
                "cost_micro_usd": 0,
                "latency_us": 50,
                "response_preview": "ok"
            }],
            "optimizer_promoted": false,
            "evaluated_policy_version": 1,
            "active_policy_version": 1,
            "spoor_trail": {
                "confidentiality": "public",
                "integrity": "trusted",
                "sources": []
            },
            "spoor_rises": 0,
            "report_sha256": "0".repeat(64)
        });
        assert!(
            serde_json::from_value::<EvalSuiteReport>(missing_outcome_spoor).is_err(),
            "report omitting per-case spoor_trail/spoor_rises must fail closed"
        );
    }
}
