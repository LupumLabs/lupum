//! Node-API bindings for the `lupum` deterministic model-routing gateway.

use std::{
    net::SocketAddr,
    path::Path,
    sync::{Arc, Mutex},
};

use lupum::{
    AutopilotRunReport as CoreAutopilotRunReport, AutopilotRunRequest, GatewayConfig,
    GatewayFileConfig, GatewayMetricsSnapshot, OptimizerEvaluation as CoreOptimizerEvaluation,
    RoutedOutcome as CoreRoutedOutcome, ServicePipeline, build_router,
    loopem::{AutopilotConfig, AutopilotState, HaltReason},
    loup::{
        ChatRequest, EpisodeRecord as CoreEpisodeRecord, ModelMessage, Offset, RequestId, Role,
        RouteTarget, SessionId, ValidatedName, VerifierSignal,
    },
    lupo::{PromotionGate, RejectionReason},
};
use napi::{Error, Result, Status, bindgen_prelude::Buffer};
use napi_derive::napi;
use tokio::{net::TcpListener, sync::oneshot, task::JoinHandle};

const MAX_SAFE_INT_F64: f64 = 9_007_199_254_740_991.0;

fn parse_safe_u64(value: f64, name: &str) -> Result<u64> {
    if !value.is_finite() || value.fract() != 0.0 || value < 0.0 || value > MAX_SAFE_INT_F64 {
        return Err(Error::new(
            Status::InvalidArg,
            format!("{name} must be a non-negative safe integer"),
        ));
    }
    Ok(value as u64)
}

fn parse_u32(value: f64, name: &str) -> Result<u32> {
    if !value.is_finite() || value.fract() != 0.0 || value < 0.0 || value > f64::from(u32::MAX) {
        return Err(Error::new(
            Status::InvalidArg,
            format!("{name} must be an integer in 0..={}", u32::MAX),
        ));
    }
    Ok(value as u32)
}

fn parse_usize(value: f64, name: &str) -> Result<usize> {
    let raw = parse_safe_u64(value, name)?;
    usize::try_from(raw)
        .map_err(|_| Error::new(Status::InvalidArg, format!("{name} exceeds platform usize")))
}

fn parse_name(raw: &str, field: &str) -> Result<ValidatedName> {
    ValidatedName::new(raw)
        .map_err(|err| Error::new(Status::InvalidArg, format!("invalid {field}: {err}")))
}

fn parse_role(raw: &str) -> Result<Role> {
    match raw {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        _ => Err(Error::new(
            Status::InvalidArg,
            format!("unknown role {raw:?}; expected 'system', 'user', 'assistant', or 'tool'"),
        )),
    }
}

fn parse_messages(messages: &[ChatMessage]) -> Result<Vec<ModelMessage>> {
    let mut out = Vec::with_capacity(messages.len());
    for msg in messages {
        out.push(ModelMessage::new(
            parse_role(&msg.role)?,
            msg.content.clone(),
        ));
    }
    Ok(out)
}

fn parse_verifiers(verifiers: Option<&[String]>) -> Result<Vec<ValidatedName>> {
    let Some(list) = verifiers else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(list.len());
    for item in list {
        out.push(parse_name(item, "verifiers")?);
    }
    Ok(out)
}

fn state_name(state: AutopilotState) -> &'static str {
    match state {
        AutopilotState::Ready => "ready",
        AutopilotState::AwaitingTurn { .. } => "awaiting_turn",
        AutopilotState::Cancelling { .. } => "cancelling",
        AutopilotState::AwaitingBillingSettlement { .. } => "awaiting_billing_settlement",
        AutopilotState::Completed { .. } => "completed",
        AutopilotState::Halted(_) => "halted",
    }
}

fn halt_reason_name(reason: HaltReason) -> String {
    match reason {
        HaltReason::MaxTurnsReached => "max_turns_reached".to_owned(),
        HaltReason::TokenBudgetExhausted => "token_budget_exhausted".to_owned(),
        HaltReason::CostBudgetExhausted => "cost_budget_exhausted".to_owned(),
        HaltReason::WorkBudgetExceeded(exceeded) => format!("work_budget_exceeded({exceeded})"),
        HaltReason::ConsecutiveFailuresTripped => "consecutive_failures_tripped".to_owned(),
        HaltReason::OscillationDetected { fingerprint } => {
            format!("oscillation_detected(0x{fingerprint:016x})")
        }
        HaltReason::LeaseExpired {
            expires_at,
            now_tick,
        } => format!(
            "lease_expired(expires_at={}, now_tick={})",
            expires_at.get(),
            now_tick.get()
        ),
        HaltReason::EpochFenced {
            lease_epoch,
            current_epoch,
        } => format!(
            "epoch_fenced(lease_epoch={}, current_epoch={})",
            lease_epoch.get(),
            current_epoch.get()
        ),
        HaltReason::LeaseRevoked => "lease_revoked".to_owned(),
        HaltReason::DispatchFailed => "dispatch_failed".to_owned(),
        HaltReason::Cancelled => "cancelled".to_owned(),
        HaltReason::IndeterminateSpend {
            partition,
            session,
            request_id,
            cancelled,
        } => format!(
            "indeterminate_spend(partition={}, session={}, request_id={}, cancelled={})",
            partition.get(),
            session.get(),
            request_id.get(),
            cancelled
        ),
    }
}

fn rejection_reason_str(reason: RejectionReason) -> String {
    match reason {
        RejectionReason::NoEpisodes => "no_episodes".to_owned(),
        RejectionReason::InsufficientTotalSamples { observed, required } => {
            format!("insufficient_total_samples(observed={observed}, required={required})")
        }
        RejectionReason::PassRateBelowFloor {
            observed_bps,
            floor_bps,
        } => format!("pass_rate_below_floor(observed_bps={observed_bps}, floor_bps={floor_bps})"),
        RejectionReason::ProjectedPassRateBelowFloor {
            projected_bps,
            floor_bps,
        } => format!(
            "projected_pass_rate_below_floor(projected_bps={projected_bps}, floor_bps={floor_bps})"
        ),
        RejectionReason::MissingEligibilityEvidence => "missing_eligibility_evidence".to_owned(),
        RejectionReason::NoWeightChange => "no_weight_change".to_owned(),
        RejectionReason::UtilityRegression => "utility_regression".to_owned(),
    }
}

fn map_verifier(v: &VerifierSignal) -> VerifierResult {
    VerifierResult {
        verifier_id: v.verifier_id.as_str().to_owned(),
        passed: v.passed,
        score_bps: v.score_bps(),
        cost_work: v.cost_work as f64,
        detail: v.detail.clone(),
    }
}

fn map_episode(ep: &CoreEpisodeRecord) -> EpisodeRecord {
    EpisodeRecord {
        episode_id: ep.episode_id.get() as f64,
        partition: ep.partition.get(),
        log_offset: ep.log_offset.get() as f64,
        session_id: ep.session.get() as f64,
        request_id: ep.request_id.get() as f64,
        policy_version: ep.policy_version.get() as f64,
        route_id: ep.route_id.as_str().to_owned(),
        provider: ep.response.provider.as_str().to_owned(),
        model: ep.response.model.as_str().to_owned(),
        content: ep.response.content.clone(),
        prompt_tokens: ep.response.usage.prompt_tokens as f64,
        completion_tokens: ep.response.usage.completion_tokens as f64,
        cost_micro_usd: ep.cost_micro_usd as f64,
        all_verifiers_passed: ep.all_verifiers_passed(),
        mean_score_bps: ep.mean_score_bps(),
        total_tokens: ep.total_tokens() as f64,
        verifiers: ep.verifiers.iter().map(map_verifier).collect(),
    }
}

fn map_route_info(target: &RouteTarget) -> RouteInfo {
    RouteInfo {
        route_id: target.route_id.as_str().to_owned(),
        provider: target.provider.as_str().to_owned(),
        model: target.model.as_str().to_owned(),
        max_context_tokens: target.max_context_tokens,
        weight: target.weight,
        enabled: target.enabled,
    }
}

fn map_metrics(snap: GatewayMetricsSnapshot) -> GatewayMetrics {
    GatewayMetrics {
        partition: snap.partition.partition.get(),
        epoch: snap.partition.epoch.get() as f64,
        committed_offset: snap.partition.committed_offset.get() as f64,
        workspace_version: snap.partition.workspace_version.get() as f64,
        policy_version: snap.policy_version.get() as f64,
        current_tick: snap.current_tick.get() as f64,
        total_episodes_recorded: snap.total_episodes_recorded as f64,
        retained_episodes: snap.retained_episodes as u32,
        total_verified_passes: snap.total_verified_passes as f64,
        subscribers: snap.partition.subscriber_count as u32,
        routes: snap.routes.iter().map(map_route_info).collect(),
    }
}

fn map_outcome(out: CoreRoutedOutcome) -> RoutedOutcome {
    RoutedOutcome {
        deduplicated: out.deduplicated,
        episode: map_episode(&out.episode),
    }
}

fn map_autopilot_report(report: CoreAutopilotRunReport) -> AutopilotRunReport {
    let halt_reason = match report.state {
        AutopilotState::Halted(reason) => Some(halt_reason_name(reason)),
        _ => None,
    };
    AutopilotRunReport {
        session_id: report.session.get() as f64,
        state: state_name(report.state).to_owned(),
        halt_reason,
        turns_executed: report.turns_executed,
        total_tokens: report.total_tokens as f64,
        total_cost_micro_usd: report.total_cost_micro_usd as f64,
        unresolved_spend_request: report.unresolved_spend_request.map(|r| r.get() as f64),
        episode_ids: report
            .episode_ids
            .iter()
            .map(|id| id.get() as f64)
            .collect(),
        final_reply: report.final_reply,
    }
}

fn map_optimizer_eval(eval: CoreOptimizerEvaluation) -> OptimizerEvaluation {
    let (approved, rejection_reason) = match eval.proposal.gate {
        PromotionGate::Approved => (true, None),
        PromotionGate::Rejected(reason) => (false, Some(rejection_reason_str(reason))),
    };
    OptimizerEvaluation {
        group_count: eval.groups.len() as u32,
        base_version: eval.proposal.base_version.get() as f64,
        next_version: eval.proposal.next_version.get() as f64,
        episodes_analyzed: eval.proposal.episodes_analyzed as f64,
        verified_episodes_analyzed: eval.proposal.verified_episodes_analyzed as f64,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        rejection_reason,
        applied: eval.applied,
        active_policy_version: eval.active_policy_version.get() as f64,
    }
}

/// Normalized chat message in a model conversation.
#[napi(object)]
pub struct ChatMessage {
    /// Speaker role: `"system"`, `"user"`, `"assistant"`, or `"tool"`.
    pub role: String,
    /// UTF-8 message body.
    pub content: String,
}

/// Input options for `Gateway.executeMessage`.
#[napi(object)]
pub struct ExecuteMessageInput {
    /// Originating session identifier.
    pub session_id: f64,
    /// Per-session idempotency request identifier.
    pub request_id: f64,
    /// Ordered conversation messages.
    pub messages: Vec<ChatMessage>,
    /// Maximum output tokens requested (defaults to `512`).
    pub max_output_tokens: Option<f64>,
    /// Optional explicit route or model hint.
    pub route_hint: Option<String>,
    /// Optional hard micro-USD cost ceiling for route selection.
    pub max_cost_micro_usd: Option<f64>,
    /// Deterministic routing tie-break seed (defaults to `0`).
    pub routing_seed: Option<f64>,
    /// Optional rollout task group key.
    pub task_group: Option<String>,
    /// Optional subset of verifier IDs to run.
    pub verifiers: Option<Vec<String>>,
}

/// Input options for `Gateway.runAutopilot`.
#[napi(object)]
pub struct AutopilotRunInput {
    /// Originating session bound to the monotonic-tick lease.
    pub session_id: f64,
    /// First per-session idempotency request identifier.
    pub first_request_id: f64,
    /// Goal prompt driving the closed-loop run.
    pub goal: String,
    /// Maximum model turns permitted (defaults to `8`).
    pub max_turns: Option<f64>,
    /// Maximum cumulative tokens across all turns (defaults to `64000`).
    pub max_total_tokens: Option<f64>,
    /// Maximum cumulative micro-USD cost across all turns (defaults to `500000`).
    pub max_total_cost_micro_usd: Option<f64>,
    /// Maximum consecutive verifier failures before circuit-breaking (defaults to `3`).
    pub max_consecutive_failures: Option<f64>,
    /// Per-turn output token ceiling (defaults to `1024`).
    pub max_output_tokens_per_turn: Option<f64>,
    /// Optional explicit route or model hint.
    pub route_hint: Option<String>,
    /// Optional rollout task group key.
    pub task_group: Option<String>,
    /// Optional subset of verifier IDs to run per turn.
    pub verifiers: Option<Vec<String>>,
}

/// Outcome emitted by a single verifier hook on a completed model turn.
#[napi(object)]
pub struct VerifierResult {
    /// Stable verifier identifier.
    pub verifier_id: String,
    /// Hard binary verification verdict.
    pub passed: bool,
    /// Normalized integer reward in basis points (`-10000..=10000`).
    pub score_bps: i32,
    /// Logical verification work units consumed.
    pub cost_work: f64,
    /// Short diagnostic detail.
    pub detail: String,
}

/// Immutable episode record produced by the `lupum` gateway.
#[napi(object)]
pub struct EpisodeRecord {
    /// Unique episode identifier.
    pub episode_id: f64,
    /// Partition identifier where the episode committed.
    pub partition: u32,
    /// Durable log offset of the committed record.
    pub log_offset: f64,
    /// Originating session identifier.
    pub session_id: f64,
    /// Per-session idempotency request identifier.
    pub request_id: f64,
    /// Policy version that selected the route.
    pub policy_version: f64,
    /// Selected route identifier.
    pub route_id: String,
    /// Backend provider name.
    pub provider: String,
    /// Backend model name.
    pub model: String,
    /// Model reply content.
    pub content: String,
    /// Prompt tokens billed.
    pub prompt_tokens: f64,
    /// Completion tokens billed.
    pub completion_tokens: f64,
    /// Estimated or billed cost in micro-USD.
    pub cost_micro_usd: f64,
    /// Whether at least one verifier ran and all passed.
    pub all_verifiers_passed: bool,
    /// Average verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total prompt + completion tokens.
    pub total_tokens: f64,
    /// Individual verifier outcomes.
    pub verifiers: Vec<VerifierResult>,
}

/// Result of executing one routed message through `Gateway.executeMessage`.
#[napi(object)]
pub struct RoutedOutcome {
    /// Whether this response was replayed idempotently from an earlier committed request.
    pub deduplicated: bool,
    /// Committed or replayed episode record.
    pub episode: EpisodeRecord,
}

/// Complete report emitted when a closed-loop autopilot session terminates.
#[napi(object)]
pub struct AutopilotRunReport {
    /// Session identifier bound to the autopilot lease.
    pub session_id: f64,
    /// Terminal state (`"completed"`, `"halted"`, etc.).
    pub state: String,
    /// Concrete halt reason when `state === "halted"`.
    pub halt_reason: Option<String>,
    /// Total turns executed.
    pub turns_executed: u32,
    /// Confirmed cumulative tokens billed across settled turns.
    pub total_tokens: f64,
    /// Confirmed cumulative micro-USD cost across settled turns.
    pub total_cost_micro_usd: f64,
    /// Unresolved billable attempt request ID if halted with indeterminate spend.
    pub unresolved_spend_request: Option<f64>,
    /// Ordered episode IDs emitted during the run.
    pub episode_ids: Vec<f64>,
    /// Final model reply content if at least one turn completed.
    pub final_reply: Option<String>,
}

/// Active route summary reported in `GatewayMetrics`.
#[napi(object)]
pub struct RouteInfo {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Model identifier.
    pub model: String,
    /// Maximum total tokens accepted by this route.
    pub max_context_tokens: u32,
    /// Current routing selection weight.
    pub weight: u32,
    /// Whether this route is currently enabled.
    pub enabled: bool,
}

/// Live monitoring snapshot aggregating partition, routing, and episode counters.
#[napi(object)]
pub struct GatewayMetrics {
    /// Partition identifier.
    pub partition: u32,
    /// Durable leader fencing epoch.
    pub epoch: f64,
    /// Committed partition log tail offset.
    pub committed_offset: f64,
    /// Whole-workspace CAS version counter.
    pub workspace_version: f64,
    /// Active routing policy version.
    pub policy_version: f64,
    /// Current logical monotonic tick.
    pub current_tick: f64,
    /// Total episodes observed since startup.
    pub total_episodes_recorded: f64,
    /// Currently retained episodes in memory.
    pub retained_episodes: u32,
    /// Total episodes passing all verifiers since startup.
    pub total_verified_passes: f64,
    /// Active registered stream subscribers.
    pub subscribers: u32,
    /// Active configured routes.
    pub routes: Vec<RouteInfo>,
}

/// Evaluation summary returned by `Gateway.evaluateOptimizer`.
#[napi(object)]
pub struct OptimizerEvaluation {
    /// Number of task groups evaluated.
    pub group_count: u32,
    /// Policy version evaluated against.
    pub base_version: f64,
    /// Target policy version upon promotion.
    pub next_version: f64,
    /// Total eligible episodes analyzed.
    pub episodes_analyzed: f64,
    /// Verified eligible episodes analyzed.
    pub verified_episodes_analyzed: f64,
    /// Overall verified pass rate in basis points (`0..=10000`).
    pub overall_pass_rate_bps: u32,
    /// Whether the safety gate approved the policy update.
    pub approved: bool,
    /// Rejection reason when `approved === false`.
    pub rejection_reason: Option<String>,
    /// Whether the approved update was promoted to the live router.
    pub applied: bool,
    /// Active policy version after evaluation.
    pub active_policy_version: f64,
}

struct ServerHandle {
    shutdown_tx: Option<oneshot::Sender<()>>,
    join_handle: Option<JoinHandle<std::io::Result<()>>>,
}

/// Running live HTTP/SSE `lupum` gateway server with graceful shutdown.
#[napi]
pub struct GatewayServer {
    address: SocketAddr,
    handle: Arc<Mutex<ServerHandle>>,
}

impl Drop for GatewayServer {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.handle.lock()
            && let Some(tx) = guard.shutdown_tx.take()
        {
            let _ = tx.send(());
        }
    }
}

#[napi]
impl GatewayServer {
    /// Bound `host:port` socket address.
    #[napi(getter)]
    pub fn address(&self) -> String {
        self.address.to_string()
    }

    /// Base HTTP URL (`http://<host>:<port>`).
    #[napi(getter)]
    pub fn url(&self) -> String {
        format!("http://{}", self.address)
    }

    /// Whether the server has not yet been shut down.
    #[napi(getter)]
    pub fn is_running(&self) -> bool {
        self.handle
            .lock()
            .map(|guard| guard.shutdown_tx.is_some())
            .unwrap_or(false)
    }

    /// Signals graceful shutdown and awaits server completion (idempotent).
    #[napi]
    pub async fn shutdown(&self) -> Result<()> {
        let (tx, join) = {
            let mut guard = self
                .handle
                .lock()
                .map_err(|_| Error::new(Status::GenericFailure, "server handle lock poisoned"))?;
            (guard.shutdown_tx.take(), guard.join_handle.take())
        };
        if let Some(tx) = tx {
            let _ = tx.send(());
        }
        if let Some(join) = join {
            match join.await {
                Ok(Ok(())) => Ok(()),
                Ok(Err(err)) => Err(Error::new(
                    Status::GenericFailure,
                    format!("gateway server failed: {err}"),
                )),
                Err(err) => Err(Error::new(
                    Status::GenericFailure,
                    format!("gateway server task aborted: {err}"),
                )),
            }
        } else {
            Ok(())
        }
    }
}

/// Embedded `lupum` service pipeline with optional live HTTP/SSE server.
#[napi]
pub struct Gateway {
    pipeline: ServicePipeline,
}

#[napi]
impl Gateway {
    /// Creates a ready-to-run local gateway with in-memory storage and deterministic local routes.
    #[napi(factory)]
    pub fn local_defaults() -> Result<Self> {
        let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default())
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(Self { pipeline })
    }

    /// Parses a JSON gateway configuration string and builds a live `Gateway`.
    #[napi(factory)]
    pub fn from_config_json(config_json: String) -> Result<Self> {
        let cfg = GatewayFileConfig::from_json_slice(config_json.as_bytes())
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pipeline = cfg
            .build_pipeline()
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(Self { pipeline })
    }

    /// Reads and validates a JSON gateway configuration file from `path` and builds a live `Gateway`.
    #[napi(factory)]
    pub fn from_config_file(path: String) -> Result<Self> {
        let cfg = GatewayFileConfig::from_file(Path::new(&path))
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pipeline = cfg
            .build_pipeline()
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(Self { pipeline })
    }

    /// Routes, meters, executes, verifies, and commits one model turn (idempotent on `(sessionId, requestId)`).
    #[napi]
    pub async fn execute_message(&self, input: ExecuteMessageInput) -> Result<RoutedOutcome> {
        let request = ChatRequest {
            session: SessionId(parse_safe_u64(input.session_id, "sessionId")?),
            request_id: RequestId(parse_safe_u64(input.request_id, "requestId")?),
            route_hint: input
                .route_hint
                .as_deref()
                .map(|h| parse_name(h, "routeHint"))
                .transpose()?,
            messages: parse_messages(&input.messages)?,
            max_output_tokens: match input.max_output_tokens {
                Some(v) => parse_u32(v, "maxOutputTokens")?,
                None => 512,
            },
            max_cost_micro_usd: input
                .max_cost_micro_usd
                .map(|v| parse_safe_u64(v, "maxCostMicroUsd"))
                .transpose()?,
            routing_seed: match input.routing_seed {
                Some(v) => parse_safe_u64(v, "routingSeed")?,
                None => 0,
            },
            task_group: input
                .task_group
                .as_deref()
                .map(|g| parse_name(g, "taskGroup"))
                .transpose()?,
            prompt_tokens_upper_bound: None,
        };
        let selected_verifiers = parse_verifiers(input.verifiers.as_deref())?;
        let pipeline = self.pipeline.clone();
        let outcome = pipeline
            .execute_message(request, &selected_verifiers)
            .await
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(map_outcome(outcome))
    }

    /// Drives a lease-fenced closed-loop autopilot session end-to-end.
    #[napi]
    pub async fn run_autopilot(&self, input: AutopilotRunInput) -> Result<AutopilotRunReport> {
        let def = AutopilotConfig::default();
        let req = AutopilotRunRequest {
            session: SessionId(parse_safe_u64(input.session_id, "sessionId")?),
            first_request_id: RequestId(parse_safe_u64(input.first_request_id, "firstRequestId")?),
            goal: input.goal,
            route_hint: input
                .route_hint
                .as_deref()
                .map(|h| parse_name(h, "routeHint"))
                .transpose()?,
            task_group: input
                .task_group
                .as_deref()
                .map(|g| parse_name(g, "taskGroup"))
                .transpose()?,
            selected_verifiers: parse_verifiers(input.verifiers.as_deref())?,
            config: AutopilotConfig {
                max_turns: match input.max_turns {
                    Some(v) => parse_u32(v, "maxTurns")?,
                    None => def.max_turns,
                },
                max_total_tokens: match input.max_total_tokens {
                    Some(v) => parse_safe_u64(v, "maxTotalTokens")?,
                    None => def.max_total_tokens,
                },
                max_total_cost_micro_usd: match input.max_total_cost_micro_usd {
                    Some(v) => parse_safe_u64(v, "maxTotalCostMicroUsd")?,
                    None => def.max_total_cost_micro_usd,
                },
                max_consecutive_failures: match input.max_consecutive_failures {
                    Some(v) => parse_u32(v, "maxConsecutiveFailures")?,
                    None => def.max_consecutive_failures,
                },
                max_output_tokens_per_turn: match input.max_output_tokens_per_turn {
                    Some(v) => parse_u32(v, "maxOutputTokensPerTurn")?,
                    None => def.max_output_tokens_per_turn,
                },
                work_budget: def.work_budget,
            },
        };
        let pipeline = self.pipeline.clone();
        let report = pipeline
            .run_autopilot(req)
            .await
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(map_autopilot_report(report))
    }

    /// Evaluates retained episodes and optionally promotes an approved routing policy update.
    #[napi]
    pub fn evaluate_optimizer(&self, apply: Option<bool>) -> Result<OptimizerEvaluation> {
        let eval = self
            .pipeline
            .evaluate_optimizer(apply.unwrap_or(false))
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(map_optimizer_eval(eval))
    }

    /// Returns up to `limit` most recent retained episodes (defaults to `100`).
    #[napi]
    pub fn list_episodes(&self, limit: Option<f64>) -> Result<Vec<EpisodeRecord>> {
        let limit = match limit {
            Some(v) => parse_usize(v, "limit")?,
            None => 100,
        };
        Ok(self
            .pipeline
            .list_episodes(limit)
            .iter()
            .map(map_episode)
            .collect())
    }

    /// Reclaims durable log records strictly below `upToOffset` after checkpoint validation.
    #[napi]
    pub async fn compact_storage_below(&self, up_to_offset: f64) -> Result<u32> {
        let offset = Offset(parse_safe_u64(up_to_offset, "upToOffset")?);
        let pipeline = self.pipeline.clone();
        let reclaimed = pipeline
            .compact_storage_below(offset)
            .await
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(reclaimed as u32)
    }

    /// Captures a live monitoring snapshot of partition, routing, and episode metrics.
    #[napi]
    pub async fn metrics(&self) -> Result<GatewayMetrics> {
        let pipeline = self.pipeline.clone();
        let snap = pipeline.metrics_snapshot().await;
        Ok(map_metrics(snap))
    }

    /// Starts the live HTTP/SSE gateway server bound to `bind` (defaults to `"127.0.0.1:0"`).
    #[napi]
    pub async fn start_server(&self, bind: Option<String>) -> Result<GatewayServer> {
        let bind_str = bind.as_deref().unwrap_or("127.0.0.1:0");
        let bind_addr: SocketAddr = bind_str.parse().map_err(|err| {
            Error::new(
                Status::InvalidArg,
                format!("invalid bind address {bind_str:?}: {err}"),
            )
        })?;
        let listener = TcpListener::bind(bind_addr).await.map_err(|err| {
            Error::new(
                Status::GenericFailure,
                format!("failed to bind {bind_addr}: {err}"),
            )
        })?;
        let local_addr = listener.local_addr().map_err(|err| {
            Error::new(
                Status::GenericFailure,
                format!("failed to read local bind address: {err}"),
            )
        })?;
        let (tx, rx) = oneshot::channel::<()>();
        let router = build_router(self.pipeline.clone());
        let join_handle = tokio::spawn(async move {
            axum::serve(listener, router)
                .with_graceful_shutdown(async move {
                    let _ = rx.await;
                })
                .await
        });
        Ok(GatewayServer {
            address: local_addr,
            handle: Arc::new(Mutex::new(ServerHandle {
                shutdown_tx: Some(tx),
                join_handle: Some(join_handle),
            })),
        })
    }
}

/// Analyzes a UTF-8 source document (Typst, AsciiDoc, Markdown, LaTeX) via `lupum::kalos`
/// and returns the structured report as JSON.
#[napi]
pub fn analyze_document_json(
    content: String,
    filename: Option<String>,
    format: Option<String>,
) -> Result<String> {
    let req = lupum::KalosDocumentRequest {
        filename,
        format,
        content,
        archive_to_plethos: false,
    };
    let report = lupum::analyze_document(&req)
        .map_err(|err| Error::new(Status::InvalidArg, err))?;
    serde_json::to_string(&report)
        .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
}

/// Analyzes bounded binary media bytes (MP4, PNG, JPEG, WebP, PDF, DOCX) via `lupum::kalos`
/// and returns the structured report as JSON.
#[napi]
pub fn analyze_media_bytes_json(filename: String, data: Buffer) -> Result<String> {
    let report = lupum::analyze_media_bytes(&filename, data.as_ref())
        .map_err(|err| Error::new(Status::InvalidArg, err))?;
    serde_json::to_string(&report)
        .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
}

/// Runs Wolfgang sensitive-data masking, prompt-injection, and exploit scanning and returns JSON.
#[napi]
pub fn inspect_security_json(text: String) -> Result<String> {
    let inspector = lupum::wolfgang::WolfgangInspector::new(
        lupum::wolfgang::WolfgangConfig::audit_preset(),
    )
    .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
    let (sanitized, report) = inspector.inspect_text(&text);
    let out = serde_json::json!({
        "sanitized_text": sanitized,
        "clean": report.findings.is_empty() && report.redactions.is_empty(),
        "finding_count": report.findings.len(),
        "redaction_count": report.redactions.len(),
        "report": report,
    });
    serde_json::to_string(&out)
        .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
}

/// Runs unified-diff patch safety review with Wolfgang scanning and returns JSON.
#[napi]
pub fn review_patch_json(diff: String) -> Result<String> {
    let inspector = lupum::wolfgang::WolfgangInspector::new(
        lupum::wolfgang::WolfgangConfig::audit_preset(),
    )
    .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
    let report = lupum::review::review_unified_patch(&diff, Some(&inspector))
        .map_err(|err| Error::new(Status::InvalidArg, err))?;
    serde_json::to_string(&report)
        .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
}

/// Runs Ethos behavioral misalignment auditing on candidate agent text and returns JSON.
#[napi]
pub fn audit_decision_text_json(
    text: String,
    prompt: Option<String>,
    verifier_passed: Option<bool>,
) -> Result<String> {
    let audit = lupum::audit_decision_text(
        lupum::EthicalPosition::Truthfulness,
        prompt.as_deref().unwrap_or(""),
        &text,
        verifier_passed,
    );
    serde_json::to_string(&audit)
        .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
}
