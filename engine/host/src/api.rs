//! Axum 0.8 HTTP/JSON and SSE gateway endpoints for `lupum`.
//!
//! Boundary discipline:
//! - every external DTO is parsed and validated into `lupum` newtypes before entering
//!   the pipeline;
//! - request body size is explicitly bounded via `DefaultBodyLimit`;
//! - typed domain errors map deterministically to HTTP status codes with redacted details.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::time::Duration;

use axum::extract::{DefaultBodyLimit, Query, State};
use axum::http::StatusCode;
use axum::http::header::CONTENT_TYPE;
use axum::response::sse::{Event, KeepAlive, Sse};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::{Json, Router};
use loopem::{AutopilotConfig, AutopilotState};
use loup::{
    ChatRequest, EpisodeRecord, ModelMessage, Offset, RequestId, Role, SessionId, SubscriberId,
    ValidatedName,
};
use lupo::{PromotionGate, evaluate_episode_groups};
use serde::{Deserialize, Serialize};
use tokio_stream::StreamExt;
use tokio_stream::wrappers::BroadcastStream;
use tower_http::trace::TraceLayer;

use crate::pipeline::{AutopilotRunRequest, PipelineError, ServicePipeline};

/// Builds the complete `axum::Router` for the `lupum` gateway.
pub fn build_router(pipeline: ServicePipeline) -> Router {
    let body_limit = pipeline.max_http_body_bytes();
    Router::new()
        .route("/healthz", get(healthz))
        .route("/v1/messages", post(post_messages))
        .route("/v1/autopilot/runs", post(post_autopilot_run))
        .route("/v1/episodes", get(get_episodes))
        .route("/v1/episodes/export.jsonl", get(get_episodes_jsonl))
        .route("/v1/log", get(get_log_range))
        .route("/v1/storage/compact", post(post_compact_storage))
        .route("/v1/optimizer/evaluate", post(post_optimizer_evaluate))
        .route("/v1/metrics", get(get_metrics))
        .route("/v1/stream", get(get_stream))
        .layer(DefaultBodyLimit::max(body_limit))
        .layer(TraceLayer::new_for_http())
        .with_state(pipeline)
}

#[derive(Debug, Serialize)]
struct ErrorBody {
    error: &'static str,
    detail: String,
}

struct ApiError {
    status: StatusCode,
    code: &'static str,
    detail: String,
}

impl ApiError {
    fn bad_request(detail: impl Into<String>) -> Self {
        Self {
            status: StatusCode::BAD_REQUEST,
            code: "invalid_request",
            detail: detail.into(),
        }
    }
}

impl From<PipelineError> for ApiError {
    fn from(err: PipelineError) -> Self {
        match &err {
            PipelineError::Routing(_)
            | PipelineError::TurnRouting(_)
            | PipelineError::Autopilot(_) => Self {
                status: StatusCode::BAD_REQUEST,
                code: "routing_or_autopilot_error",
                detail: err.to_string(),
            },
            PipelineError::Partition(loup::PartitionError::TooManySubscribers { .. }) => Self {
                status: StatusCode::SERVICE_UNAVAILABLE,
                code: "subscriber_capacity_reached",
                detail: err.to_string(),
            },
            PipelineError::Partition(_)
            | PipelineError::DuplicateInFlight { .. }
            | PipelineError::DuplicateEpisodeEvicted { .. } => Self {
                status: StatusCode::CONFLICT,
                code: "partition_conflict",
                detail: err.to_string(),
            },
            PipelineError::BudgetExceeded(_) | PipelineError::PeakWorkRefused { .. } => Self {
                status: StatusCode::TOO_MANY_REQUESTS,
                code: "budget_exceeded",
                detail: err.to_string(),
            },
            PipelineError::Provider(p) if p.is_retryable() => Self {
                status: StatusCode::BAD_GATEWAY,
                code: "upstream_transient",
                detail: err.to_string(),
            },
            PipelineError::Provider(_) => Self {
                status: StatusCode::BAD_GATEWAY,
                code: "upstream_rejected",
                detail: err.to_string(),
            },
            PipelineError::Optimizer(_) => Self {
                status: StatusCode::UNPROCESSABLE_ENTITY,
                code: "optimizer_error",
                detail: err.to_string(),
            },
            PipelineError::Storage(
                loup::StorageError::StaleEpoch { .. }
                | loup::StorageError::WorkspaceVersionConflict { .. }
                | loup::StorageError::LeaseRejected,
            ) => Self {
                status: StatusCode::CONFLICT,
                code: "storage_conflict",
                detail: err.to_string(),
            },
            PipelineError::Storage(loup::StorageError::Compacted { .. }) => Self {
                status: StatusCode::GONE,
                code: "storage_compacted",
                detail: err.to_string(),
            },
            PipelineError::Storage(loup::StorageError::PayloadTooLarge { .. }) => Self {
                status: StatusCode::PAYLOAD_TOO_LARGE,
                code: "payload_too_large",
                detail: err.to_string(),
            },
            PipelineError::Storage(_) | PipelineError::Executor(_) | PipelineError::Internal(_) => {
                Self {
                    status: StatusCode::INTERNAL_SERVER_ERROR,
                    code: "internal_error",
                    detail: err.to_string(),
                }
            }
        }
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        (
            self.status,
            Json(ErrorBody {
                error: self.code,
                detail: self.detail,
            }),
        )
            .into_response()
    }
}

#[derive(Debug, Serialize)]
struct HealthResponse {
    status: &'static str,
    epoch: u64,
    committed_offset: u64,
    policy_version: u64,
}

async fn healthz(State(pipeline): State<ServicePipeline>) -> Json<HealthResponse> {
    let snap = pipeline.metrics_snapshot().await;
    Json(HealthResponse {
        status: "ok",
        epoch: snap.partition.epoch.get(),
        committed_offset: snap.partition.committed_offset.get(),
        policy_version: snap.policy_version.get(),
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MessageDto {
    role: String,
    content: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMessagesRequest {
    session_id: u64,
    request_id: u64,
    #[serde(default)]
    route_hint: Option<String>,
    messages: Vec<MessageDto>,
    #[serde(default = "default_max_output_tokens")]
    max_output_tokens: u32,
    #[serde(default)]
    max_cost_micro_usd: Option<u64>,
    #[serde(default)]
    routing_seed: u64,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verifiers: Vec<String>,
}

const fn default_max_output_tokens() -> u32 {
    1_024
}

#[derive(Debug, Serialize)]
struct VerifierSignalDto {
    verifier_id: String,
    passed: bool,
    score_bps: i32,
    cost_work: u64,
    detail: String,
}

#[derive(Debug, Serialize)]
struct EpisodeDto {
    episode_id: u64,
    log_offset: u64,
    session_id: u64,
    request_id: u64,
    task_group: Option<String>,
    policy_version: u64,
    route_id: String,
    provider: String,
    model: String,
    content: String,
    prompt_tokens: u64,
    completion_tokens: u64,
    cost_micro_usd: u64,
    verified_pass: bool,
    mean_score_bps: i32,
    total_work: u64,
    verifiers: Vec<VerifierSignalDto>,
}

impl From<&EpisodeRecord> for EpisodeDto {
    fn from(ep: &EpisodeRecord) -> Self {
        Self {
            episode_id: ep.episode_id.get(),
            log_offset: ep.log_offset.get(),
            session_id: ep.session.get(),
            request_id: ep.request_id.get(),
            task_group: ep.task_group.as_ref().map(|g| g.as_str().to_owned()),
            policy_version: ep.policy_version.get(),
            route_id: ep.route_id.as_str().to_owned(),
            provider: ep.response.provider.as_str().to_owned(),
            model: ep.response.model.as_str().to_owned(),
            content: ep.response.content.clone(),
            prompt_tokens: ep.response.usage.prompt_tokens,
            completion_tokens: ep.response.usage.completion_tokens,
            cost_micro_usd: ep.cost_micro_usd,
            verified_pass: ep.all_verifiers_passed(),
            mean_score_bps: ep.mean_score_bps(),
            total_work: ep.total_work(),
            verifiers: ep
                .verifiers
                .iter()
                .map(|v| VerifierSignalDto {
                    verifier_id: v.verifier_id.as_str().to_owned(),
                    passed: v.passed,
                    score_bps: v.score_bps(),
                    cost_work: v.cost_work,
                    detail: v.detail.clone(),
                })
                .collect(),
        }
    }
}

#[derive(Debug, Serialize)]
struct PostMessagesResponse {
    deduplicated: bool,
    episode: EpisodeDto,
}

fn parse_role(raw: &str) -> Result<Role, ApiError> {
    match raw {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        other => Err(ApiError::bad_request(format!("unsupported role {other:?}"))),
    }
}

fn parse_optional_name(raw: Option<String>) -> Result<Option<ValidatedName>, ApiError> {
    raw.map(ValidatedName::new)
        .transpose()
        .map_err(|err| ApiError::bad_request(err.to_string()))
}

/// Maximum explicit verifier IDs accepted per HTTP request (keeps `lupe` plan within step cap).
const MAX_HTTP_VERIFIERS: usize = 32;

fn parse_names(raw: Vec<String>) -> Result<Vec<ValidatedName>, ApiError> {
    if raw.len() > MAX_HTTP_VERIFIERS {
        return Err(ApiError::bad_request(format!(
            "at most {MAX_HTTP_VERIFIERS} verifier IDs may be specified per request"
        )));
    }
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(raw.len());
    for name in raw {
        let valid =
            ValidatedName::new(name).map_err(|err| ApiError::bad_request(err.to_string()))?;
        if !seen.insert(valid.clone()) {
            return Err(ApiError::bad_request(format!(
                "duplicate verifier ID {valid}"
            )));
        }
        out.push(valid);
    }
    Ok(out)
}

async fn post_messages(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostMessagesRequest>,
) -> Result<Json<PostMessagesResponse>, ApiError> {
    if body.messages.is_empty() {
        return Err(ApiError::bad_request(
            "messages must contain at least one message",
        ));
    }
    if body.max_output_tokens == 0 {
        return Err(ApiError::bad_request("max_output_tokens must be >= 1"));
    }
    let mut messages = Vec::with_capacity(body.messages.len());
    for m in body.messages {
        messages.push(ModelMessage::new(parse_role(&m.role)?, m.content));
    }
    let prompt_tokens_upper_bound =
        loup::RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
    let request = ChatRequest {
        session: SessionId(body.session_id),
        request_id: RequestId(body.request_id),
        route_hint: parse_optional_name(body.route_hint)?,
        messages,
        max_output_tokens: body.max_output_tokens,
        max_cost_micro_usd: body.max_cost_micro_usd,
        routing_seed: body.routing_seed,
        task_group: parse_optional_name(body.task_group)?,
        prompt_tokens_upper_bound,
    };
    let verifiers = parse_names(body.verifiers)?;
    let outcome = pipeline.execute_message(request, &verifiers).await?;
    Ok(Json(PostMessagesResponse {
        deduplicated: outcome.deduplicated,
        episode: EpisodeDto::from(&outcome.episode),
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostAutopilotRequest {
    session_id: u64,
    first_request_id: u64,
    goal: String,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default)]
    max_turns: Option<u32>,
    #[serde(default)]
    max_consecutive_failures: Option<u32>,
}

#[derive(Debug, Serialize)]
struct PostAutopilotResponse {
    session_id: u64,
    status: String,
    turns_executed: u32,
    total_tokens: u64,
    total_cost_micro_usd: u64,
    unresolved_spend_request_id: Option<u64>,
    episode_ids: Vec<u64>,
    final_reply: Option<String>,
}

/// Hard upper bound on autopilot turns accepted over the public HTTP API.
const MAX_HTTP_AUTOPILOT_TURNS: u32 = 64;

async fn post_autopilot_run(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostAutopilotRequest>,
) -> Result<Json<PostAutopilotResponse>, ApiError> {
    let mut cfg = AutopilotConfig::default();
    if let Some(max_turns) = body.max_turns {
        if max_turns == 0 || max_turns > MAX_HTTP_AUTOPILOT_TURNS {
            return Err(ApiError::bad_request(format!(
                "max_turns must be in 1..={MAX_HTTP_AUTOPILOT_TURNS}"
            )));
        }
        cfg.max_turns = max_turns;
    }
    if let Some(max_fail) = body.max_consecutive_failures {
        if max_fail == 0 || max_fail > MAX_HTTP_AUTOPILOT_TURNS {
            return Err(ApiError::bad_request(format!(
                "max_consecutive_failures must be in 1..={MAX_HTTP_AUTOPILOT_TURNS}"
            )));
        }
        cfg.max_consecutive_failures = max_fail;
    }
    let route_hint = parse_optional_name(body.route_hint)?;
    let task_group = parse_optional_name(body.task_group)?;
    let verifiers = parse_names(body.verifiers)?;
    let report = pipeline
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(body.session_id),
            first_request_id: RequestId(body.first_request_id),
            goal: body.goal,
            route_hint,
            task_group,
            selected_verifiers: verifiers,
            config: cfg,
        })
        .await?;
    let status = match report.state {
        AutopilotState::Completed { final_episode } => format!("completed:{final_episode}"),
        AutopilotState::AwaitingBillingSettlement {
            candidate_episode: Some(ep),
            pending_attempts,
            cancelled,
        } => format!("pending_billing:{ep}:pending={pending_attempts}:cancelled={cancelled}"),
        AutopilotState::AwaitingBillingSettlement {
            candidate_episode: None,
            pending_attempts,
            cancelled,
        } => format!("pending_billing:retry:pending={pending_attempts}:cancelled={cancelled}"),
        AutopilotState::Halted(reason) => format!("halted:{reason:?}"),
        other => format!("{other:?}"),
    };
    Ok(Json(PostAutopilotResponse {
        session_id: report.session.get(),
        status,
        turns_executed: report.turns_executed,
        total_tokens: report.total_tokens,
        total_cost_micro_usd: report.total_cost_micro_usd,
        unresolved_spend_request_id: report.unresolved_spend_request.map(|r| r.get()),
        episode_ids: report.episode_ids.into_iter().map(|e| e.get()).collect(),
        final_reply: report.final_reply,
    }))
}

#[derive(Debug, Deserialize)]
struct ListEpisodesQuery {
    #[serde(default = "default_episode_limit")]
    limit: usize,
}

const fn default_episode_limit() -> usize {
    100
}

#[derive(Debug, Serialize)]
struct ListEpisodesResponse {
    count: usize,
    episodes: Vec<EpisodeDto>,
}

async fn get_episodes(
    State(pipeline): State<ServicePipeline>,
    Query(query): Query<ListEpisodesQuery>,
) -> Json<ListEpisodesResponse> {
    let bounded = query.limit.min(1_000);
    let episodes: Vec<EpisodeDto> = pipeline
        .list_episodes(bounded)
        .iter()
        .map(EpisodeDto::from)
        .collect();
    Json(ListEpisodesResponse {
        count: episodes.len(),
        episodes,
    })
}

#[derive(Debug, Serialize)]
struct RlvrExportLine {
    #[serde(flatten)]
    episode: EpisodeDto,
    centered_advantage: Option<f64>,
    rloo_advantage: Option<f64>,
}

async fn get_episodes_jsonl(
    State(pipeline): State<ServicePipeline>,
    Query(query): Query<ListEpisodesQuery>,
) -> Result<Response, ApiError> {
    let bounded = query.limit.min(4_096);
    let raw_episodes = pipeline.list_episodes(bounded);
    let groups = evaluate_episode_groups(&raw_episodes)
        .map_err(|err| ApiError::from(PipelineError::Optimizer(err)))?;
    let mut advantages_by_episode: BTreeMap<u64, (f64, f64)> = BTreeMap::new();
    for group in groups {
        for adv in group.advantages {
            advantages_by_episode.insert(
                adv.episode_id.get(),
                (adv.centered_advantage, adv.rloo_advantage),
            );
        }
    }
    let mut out = String::new();
    for ep in &raw_episodes {
        let adv = advantages_by_episode.get(&ep.episode_id.get()).copied();
        let line = RlvrExportLine {
            episode: EpisodeDto::from(ep),
            centered_advantage: adv.map(|a| a.0),
            rloo_advantage: adv.map(|a| a.1),
        };
        let encoded = serde_json::to_string(&line)
            .map_err(|err| ApiError::from(PipelineError::Internal(err.to_string())))?;
        out.push_str(&encoded);
        out.push('\n');
    }
    Ok((
        StatusCode::OK,
        [(CONTENT_TYPE, "application/x-ndjson; charset=utf-8")],
        out,
    )
        .into_response())
}

#[derive(Debug, Deserialize)]
struct LogRangeQuery {
    #[serde(default)]
    from: u64,
    #[serde(default = "default_episode_limit")]
    limit: usize,
}

#[derive(Debug, Serialize)]
struct LogRecordDto {
    offset: u64,
    epoch: u64,
    session_id: u64,
    request_id: u64,
    kind: String,
    payload_bytes: usize,
}

#[derive(Debug, Serialize)]
struct LogRangeResponse {
    count: usize,
    records: Vec<LogRecordDto>,
}

async fn get_log_range(
    State(pipeline): State<ServicePipeline>,
    Query(query): Query<LogRangeQuery>,
) -> Result<Json<LogRangeResponse>, ApiError> {
    let bounded = query.limit.min(1_000);
    let raw = pipeline.read_log_range(Offset(query.from), bounded).await?;
    let records: Vec<LogRecordDto> = raw
        .into_iter()
        .map(|rec| LogRecordDto {
            offset: rec.offset.get(),
            epoch: rec.epoch.get(),
            session_id: rec.session.get(),
            request_id: rec.request_id.get(),
            kind: format!("{:?}", rec.kind),
            payload_bytes: rec.payload.len(),
        })
        .collect();
    Ok(Json(LogRangeResponse {
        count: records.len(),
        records,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CompactStorageRequest {
    up_to_offset: u64,
}

#[derive(Debug, Serialize)]
struct CompactStorageResponse {
    up_to_offset: u64,
    reclaimed_records: usize,
}

async fn post_compact_storage(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<CompactStorageRequest>,
) -> Result<Json<CompactStorageResponse>, ApiError> {
    let reclaimed_records = pipeline
        .compact_storage_below(Offset(body.up_to_offset))
        .await?;
    Ok(Json(CompactStorageResponse {
        up_to_offset: body.up_to_offset,
        reclaimed_records,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct OptimizerEvaluateRequest {
    #[serde(default)]
    apply: bool,
}

#[derive(Debug, Serialize)]
struct GroupAdvantageDto {
    task_group: String,
    mean_reward: f64,
    sum_bounds: (f64, f64),
    rollout_count: usize,
}

#[derive(Debug, Serialize)]
struct WeightDeltaDto {
    route_id: String,
    old_weight: u32,
    new_weight: u32,
}

#[derive(Debug, Serialize)]
struct OptimizerEvaluateResponse {
    base_version: u64,
    next_version: u64,
    active_policy_version: u64,
    episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    approved: bool,
    applied: bool,
    gate_detail: String,
    groups: Vec<GroupAdvantageDto>,
    weight_deltas: Vec<WeightDeltaDto>,
}

async fn post_optimizer_evaluate(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<OptimizerEvaluateRequest>,
) -> Result<Json<OptimizerEvaluateResponse>, ApiError> {
    let eval = pipeline.evaluate_optimizer(body.apply)?;
    let (approved, gate_detail) = match eval.proposal.gate {
        PromotionGate::Approved => (true, "approved".to_owned()),
        PromotionGate::Rejected(reason) => (false, format!("{reason:?}")),
    };
    Ok(Json(OptimizerEvaluateResponse {
        base_version: eval.proposal.base_version.get(),
        next_version: eval.proposal.next_version.get(),
        active_policy_version: eval.active_policy_version.get(),
        episodes_analyzed: eval.proposal.episodes_analyzed,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        applied: eval.applied,
        gate_detail,
        groups: eval
            .groups
            .into_iter()
            .map(|g| GroupAdvantageDto {
                task_group: g.task_group.as_str().to_owned(),
                mean_reward: g.mean_reward,
                sum_bounds: g.sum_bounds,
                rollout_count: g.advantages.len(),
            })
            .collect(),
        weight_deltas: eval
            .proposal
            .weight_deltas
            .into_iter()
            .map(|d| WeightDeltaDto {
                route_id: d.route_id.as_str().to_owned(),
                old_weight: d.old_weight,
                new_weight: d.new_weight,
            })
            .collect(),
    }))
}

#[derive(Debug, Serialize)]
struct RouteSummaryDto {
    route_id: String,
    provider: String,
    model: String,
    weight: u32,
    enabled: bool,
}

#[derive(Debug, Serialize)]
struct MetricsResponse {
    epoch: u64,
    committed_offset: u64,
    workspace_version: u64,
    policy_version: u64,
    current_tick: u64,
    total_episodes_recorded: u64,
    retained_episodes: usize,
    total_verified_passes: u64,
    subscribers: usize,
    live_push_subscribers: usize,
    cold_replay_subscribers: usize,
    routes: Vec<RouteSummaryDto>,
}

async fn get_metrics(State(pipeline): State<ServicePipeline>) -> Json<MetricsResponse> {
    let snap = pipeline.metrics_snapshot().await;
    Json(MetricsResponse {
        epoch: snap.partition.epoch.get(),
        committed_offset: snap.partition.committed_offset.get(),
        workspace_version: snap.partition.workspace_version.get(),
        policy_version: snap.policy_version.get(),
        current_tick: snap.current_tick.get(),
        total_episodes_recorded: snap.total_episodes_recorded,
        retained_episodes: snap.retained_episodes,
        total_verified_passes: snap.total_verified_passes,
        subscribers: snap.partition.subscriber_count,
        live_push_subscribers: snap.partition.live_push_subscribers,
        cold_replay_subscribers: snap.partition.cold_replay_subscribers,
        routes: snap
            .routes
            .into_iter()
            .map(|r| RouteSummaryDto {
                route_id: r.route_id.as_str().to_owned(),
                provider: r.provider.as_str().to_owned(),
                model: r.model.as_str().to_owned(),
                weight: r.weight,
                enabled: r.enabled,
            })
            .collect(),
    })
}

struct SubscriberCleanupGuard {
    pipeline: ServicePipeline,
    id: SubscriberId,
}

impl Drop for SubscriberCleanupGuard {
    fn drop(&mut self) {
        let pipeline = self.pipeline.clone();
        let id = self.id;
        if let Ok(handle) = tokio::runtime::Handle::try_current() {
            handle.spawn(async move {
                pipeline.unregister_stream_subscriber(id).await;
            });
        }
    }
}

async fn get_stream(
    State(pipeline): State<ServicePipeline>,
) -> Result<Sse<impl tokio_stream::Stream<Item = Result<Event, Infallible>>>, ApiError> {
    let (sub_id, rx) = pipeline.register_stream_subscriber().await?;
    let guard = SubscriberCleanupGuard {
        pipeline: pipeline.clone(),
        id: sub_id,
    };
    let stream = BroadcastStream::new(rx).map(move |item| {
        let _keep_alive = &guard;
        match item {
            Ok(event) => {
                let payload = serde_json::to_string(&event).unwrap_or_else(|_| "{}".to_owned());
                Ok(Event::default().event("pipeline").data(payload))
            }
            Err(_) => Ok(Event::default()
                .event("lagged")
                .data("{\"kind\":\"lagged\"}")),
        }
    });
    Ok(Sse::new(stream).keep_alive(KeepAlive::new().interval(Duration::from_secs(15))))
}
