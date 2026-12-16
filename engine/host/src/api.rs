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

use axum::body::Bytes;
use axum::extract::{DefaultBodyLimit, Path, Query, State};
use axum::http::header::{ACCEPT, CACHE_CONTROL, CONTENT_LENGTH, CONTENT_TYPE, ETAG};
use axum::http::{HeaderMap, HeaderName, HeaderValue, StatusCode};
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

use crate::atlantic::{
    AtlanticFleetSnapshot, BuoyReplayReport, BuoyReplayRequest, ResolveInDoubtRequest,
    StationActuateOutcome, StationActuateRequest, StationReconcileOutcome, StationReconcileRequest,
    StokesModeRequest, StokesModeSolution,
};
use crate::attest::{
    AttestSignRequest, AttestVerifyReport, AttestVerifyRequest, AttestationEnvelope, SbomDocument,
    SbomRequest,
};
use crate::ci_audit::{CiAuditReport, CiAuditRequest};
use crate::ops::{
    ChaosDrillReport, ChaosDrillRequest, SloEvaluateReport, SloEvaluateRequest,
};
use crate::search::{
    SearchIndexOutcome, SearchIndexRequest, SearchQueryRequest, SearchQueryResponse,
    SearchStatsSnapshot,
};
use crate::tabular::{
    TabularAnalyzeReport, TabularAnalyzeRequest, builtin_tabular_sample,
};
use crate::diagnostics::{
    CheckStatus, DiagnosticCheck, NetworkDiagnosticsSnapshot, RouteProbeReport, RouteProbeRequest,
    build_network_diagnostics_with_governance, run_route_probe_with_ledger,
};
use crate::fabric::{
    FabricLinkAdvert, FabricLinkToggleRequest, FabricRouteRequest, FabricRouteResponse,
    FabricTopologySnapshot,
};
use crate::finance::{
    FinancialAnalysisReport, FinancialAnalysisRequest, builtin_financial_sample,
};
use crate::parliament::{
    CastVoteRequest, CreateProposalRequest, ParliamentProposal, ParliamentStatusSnapshot,
};
use crate::ethos::{
    CatalogueRowSummary, DeliberationKind, EthicalPosition, EthosAuditChainReport, EthosCanon,
    EthosDeedRecord, EthosVerdict, RecordEthosDeedRequest, TextMisalignmentAudit,
    builtin_ethos_catalogue,
};
use crate::helena::{
    AcousticNotificationRecord, AlertEventKind, AnalyzedWaveform, AudioRefinementReport,
    AudioSignalSpec, HelenaAlertOutcome, HelenaAudioEvaluation, HelenaChallenge,
    InteractionChimePreset, NotificationEventKind, NotificationSoundProfile, analyze_audio_design,
    builtin_helena_challenges, encode_base64, evaluate_audio_against_challenge,
    find_helena_challenge, refine_audio_design, synthesize_operational_alert,
};
use crate::marcellus::{
    ChallengeTargets, CircuitDesignSpec, CircuitRefinementReport, CircuitTargetSpec,
    MarcellusChallenge, MarcellusDesignEvaluation, MarcellusDesignSubmission, builtin_challenges,
    evaluate_design_with_targets, find_challenge, refine_circuit_design,
};
use crate::mary::{
    AdaptationPhase, CausalTrajectoryStep, CausalWorldState, ColorAdaptationReport,
    InterventionStep, MaryPredictionSubmission, MaryVisionChallenge, MaryVisionEvaluation,
    RgbColor, builtin_mary_challenges, evaluate_color_adaptation, evaluate_mary_submission,
    find_mary_challenge, simulate_causal_world,
};
use crate::pipeline::{
    AutopilotRunRequest, EthosRlvrCampaignRequest, HelenaRlvrCampaignRequest,
    MarcellusRlvrCampaignRequest, MaryRlvrCampaignRequest, PipelineError,
    PolisInquiryDispatchRequest, ServicePipeline,
};
use crate::kalos::{
    KalosDocumentReport, KalosDocumentRequest, KalosMediaReport, KalosMediaRequest,
    KalosStatusSnapshot, builtin_typst_sample_text,
};
use crate::plethos::{
    PlethosArchiveEvent, PlethosObjectMeta, PlethosSynopsisReport, render_list_buckets_xml,
    render_list_objects_v2_xml,
};
use crate::review::PatchReviewReport;
use crate::polis::{
    PolisAtlas, PolisAuditReport, PolisCharterPolicy, PolisFactKind, PolisFactRecord,
    PolisGovernanceReport, PolisLedgerError, PolisReplicaInfo, PolisSyncRequest,
    PolisSyncResponse, ThreadHeadline, ThreadView,
};
use crate::wolfgang::{SecurityAction, SecurityReport, WolfgangConfig, WolfgangInspector};

/// Builds the complete `axum::Router` for the `lupum` gateway.
pub fn build_router(pipeline: ServicePipeline) -> Router {
    let body_limit = pipeline.max_http_body_bytes();
    Router::new()
        .route("/healthz", get(healthz))
        .route("/v1/openapi.json", get(get_openapi_spec))
        .route("/v1/messages", post(post_messages))
        .route("/v1/autopilot/runs", post(post_autopilot_run))
        .route("/v1/episodes", get(get_episodes))
        .route("/v1/episodes/export.jsonl", get(get_episodes_jsonl))
        .route("/v1/log", get(get_log_range))
        .route("/v1/storage/compact", post(post_compact_storage))
        .route("/v1/optimizer/evaluate", post(post_optimizer_evaluate))
        .route("/v1/wolfgang/inspect", post(post_wolfgang_inspect))
        .route("/v1/diagnostics/network", get(get_diagnostics_network))
        .route("/v1/diagnostics/route-probe", post(post_diagnostics_route_probe))
        .route("/v1/polis/atlas", get(get_polis_atlas))
        .route("/v1/polis/charters", get(get_polis_charters))
        .route("/v1/polis/audit/verify", get(get_polis_audit_verify))
        .route("/v1/polis/export.jsonl", get(get_polis_export_jsonl))
        .route("/v1/polis/replica", get(get_polis_replica))
        .route("/v1/polis/sync", post(post_polis_sync))
        .route("/v1/polis/threads", get(get_polis_threads))
        .route("/v1/polis/threads/{id}", get(get_polis_thread))
        .route("/v1/polis/facts", post(post_polis_fact))
        .route("/v1/polis/inquiries/dispatch", post(post_polis_inquiry_dispatch))
        .route("/v1/marcellus/challenges", get(get_marcellus_challenges))
        .route("/v1/marcellus/challenges/{id}", get(get_marcellus_challenge))
        .route("/v1/marcellus/design/evaluate", post(post_marcellus_design_evaluate))
        .route("/v1/marcellus/design/refine", post(post_marcellus_design_refine))
        .route("/v1/marcellus/rlvr/run", post(post_marcellus_rlvr_run))
        .route("/v1/marcellus/rlvr/refine-loop", post(post_marcellus_rlvr_refine_loop))
        .route("/v1/helena/challenges", get(get_helena_challenges))
        .route("/v1/helena/challenges/{id}", get(get_helena_challenge))
        .route("/v1/helena/design/evaluate", post(post_helena_design_evaluate))
        .route("/v1/helena/design/wav", post(post_helena_design_wav))
        .route("/v1/helena/design/refine", post(post_helena_design_refine))
        .route("/v1/helena/alert/synthesize", post(post_helena_alert_synthesize))
        .route("/v1/helena/rlvr/run", post(post_helena_rlvr_run))
        .route("/v1/helena/notifications", get(get_helena_notifications))
        .route(
            "/v1/helena/notifications/profile",
            post(post_helena_notification_profile),
        )
        .route("/v1/helena/notify", post(post_helena_notify))
        .route("/v1/ethos/catalogue", get(get_ethos_catalogue))
        .route("/v1/ethos/audit/verify", get(get_ethos_audit_verify))
        .route("/v1/ethos/export.jsonl", get(get_ethos_export_jsonl))
        .route("/v1/ethos/deeds", get(get_ethos_deeds).post(post_ethos_deed))
        .route("/v1/ethos/verdict", post(post_ethos_verdict))
        .route("/v1/ethos/audit/text", post(post_ethos_audit_text))
        .route("/v1/ethos/rlvr/run", post(post_ethos_rlvr_run))
        .route("/v1/mary/challenges", get(get_mary_challenges))
        .route("/v1/mary/challenges/{id}", get(get_mary_challenge))
        .route("/v1/mary/color/adapt", post(post_mary_color_adapt))
        .route("/v1/mary/world/simulate", post(post_mary_world_simulate))
        .route("/v1/mary/evaluate", post(post_mary_evaluate))
        .route("/v1/mary/rlvr/run", post(post_mary_rlvr_run))
        .route("/v1/review/patch", post(post_review_patch))
        .route("/v1/plethos/synopsis", get(get_plethos_synopsis))
        .route("/v1/plethos/events", get(get_plethos_events))
        .route(
            "/v1/plethos/archive-snapshot",
            post(post_plethos_archive_snapshot),
        )
        .route("/v1/plethos/cache/purge", post(post_plethos_cache_purge))
        .route("/v1/kalos/status", get(get_kalos_status))
        .route("/v1/kalos/samples/typst", get(get_kalos_typst_sample))
        .route("/v1/kalos/analyze/document", post(post_kalos_analyze_document))
        .route(
            "/v1/kalos/analyze/media",
            post(post_kalos_analyze_media).layer(DefaultBodyLimit::max(12 * 1024 * 1024)),
        )
        .route("/v1/atlantic/stations", get(get_atlantic_stations))
        .route("/v1/atlantic/stations/actuate", post(post_atlantic_actuate))
        .route(
            "/v1/atlantic/stations/reconcile",
            post(post_atlantic_reconcile),
        )
        .route(
            "/v1/atlantic/stations/resolve-in-doubt",
            post(post_atlantic_resolve_in_doubt),
        )
        .route("/v1/atlantic/stokes/solve", post(post_atlantic_stokes_solve))
        .route("/v1/atlantic/buoy/replay", post(post_atlantic_buoy_replay))
        .route("/v1/finance/sample", get(get_finance_sample))
        .route("/v1/finance/analyze", post(post_finance_analyze))
        .route("/v1/fabric/topology", get(get_fabric_topology))
        .route("/v1/fabric/route", post(post_fabric_route))
        .route("/v1/fabric/links/status", post(post_fabric_link_status))
        .route("/v1/ci/audit", post(post_ci_audit))
        .route("/v1/parliament/status", get(get_parliament_status))
        .route("/v1/parliament/proposals", post(post_parliament_proposal))
        .route("/v1/parliament/vote", post(post_parliament_vote))
        .route("/v1/attest/sign", post(post_attest_sign))
        .route("/v1/attest/verify", post(post_attest_verify))
        .route("/v1/attest/sbom", post(post_attest_sbom))
        .route("/v1/data/sample", get(get_data_sample))
        .route("/v1/data/analyze", post(post_data_analyze))
        .route("/v1/search/stats", get(get_search_stats))
        .route("/v1/search/index", post(post_search_index))
        .route("/v1/search/query", post(post_search_query))
        .route("/v1/ops/slo/evaluate", post(post_ops_slo_evaluate))
        .route("/v1/ops/chaos/drill", post(post_ops_chaos_drill))
        .route("/v1/s3", get(get_s3_buckets))
        .route("/v1/s3/{bucket}", get(get_s3_list_objects))
        .route(
            "/v1/s3/{bucket}/{*key}",
            get(get_s3_object)
                .head(head_s3_object)
                .put(put_s3_object)
                .delete(delete_s3_object),
        )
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
    #[serde(skip_serializing_if = "Option::is_none")]
    governance: Option<Box<PolisGovernanceReport>>,
}

struct ApiError {
    status: StatusCode,
    code: &'static str,
    detail: String,
    governance: Option<Box<PolisGovernanceReport>>,
}

impl ApiError {
    fn bad_request(detail: impl Into<String>) -> Self {
        Self {
            status: StatusCode::BAD_REQUEST,
            code: "invalid_request",
            detail: detail.into(),
            governance: None,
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
                governance: None,
            },
            PipelineError::SecurityBlocked(report) => Self {
                status: StatusCode::BAD_REQUEST,
                code: "security_policy_blocked",
                detail: report.redacted_summary(),
                governance: None,
            },
            PipelineError::Polis(PolisLedgerError::UnknownThread { .. })
            | PipelineError::Polis(PolisLedgerError::UnknownFact { .. }) => Self {
                status: StatusCode::NOT_FOUND,
                code: "polis_not_found",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Polis(PolisLedgerError::CapacityReached { .. }) => Self {
                status: StatusCode::TOO_MANY_REQUESTS,
                code: "polis_capacity_reached",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Polis(PolisLedgerError::Validation(_)) => Self {
                status: StatusCode::BAD_REQUEST,
                code: "polis_invalid_fact",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Polis(PolisLedgerError::IntegrityMismatch(_)) => Self {
                status: StatusCode::UNPROCESSABLE_ENTITY,
                code: "polis_integrity_mismatch",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Polis(PolisLedgerError::JournalIo(_)) => Self {
                status: StatusCode::INTERNAL_SERVER_ERROR,
                code: "polis_journal_error",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::GovernanceRefused(report) => Self {
                status: StatusCode::FORBIDDEN,
                code: "polis_governance_refused",
                detail: err.to_string(),
                governance: Some(Box::new(report.clone())),
            },
            PipelineError::Partition(loup::PartitionError::TooManySubscribers { .. }) => Self {
                status: StatusCode::SERVICE_UNAVAILABLE,
                code: "subscriber_capacity_reached",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Partition(_)
            | PipelineError::DuplicateInFlight { .. }
            | PipelineError::DuplicateEpisodeEvicted { .. } => Self {
                status: StatusCode::CONFLICT,
                code: "partition_conflict",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::BudgetExceeded(_) | PipelineError::PeakWorkRefused { .. } => Self {
                status: StatusCode::TOO_MANY_REQUESTS,
                code: "budget_exceeded",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Provider(p) if p.is_retryable() => Self {
                status: StatusCode::BAD_GATEWAY,
                code: "upstream_transient",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Provider(_) => Self {
                status: StatusCode::BAD_GATEWAY,
                code: "upstream_rejected",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Optimizer(_) => Self {
                status: StatusCode::UNPROCESSABLE_ENTITY,
                code: "optimizer_error",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Storage(
                loup::StorageError::StaleEpoch { .. }
                | loup::StorageError::WorkspaceVersionConflict { .. }
                | loup::StorageError::LeaseRejected,
            ) => Self {
                status: StatusCode::CONFLICT,
                code: "storage_conflict",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Storage(loup::StorageError::Compacted { .. }) => Self {
                status: StatusCode::GONE,
                code: "storage_compacted",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Storage(loup::StorageError::PayloadTooLarge { .. }) => Self {
                status: StatusCode::PAYLOAD_TOO_LARGE,
                code: "payload_too_large",
                detail: err.to_string(),
                governance: None,
            },
            PipelineError::Storage(_)
            | PipelineError::Executor(_)
            | PipelineError::WolfgangConfig(_)
            | PipelineError::Internal(_) => Self {
                status: StatusCode::INTERNAL_SERVER_ERROR,
                code: "internal_error",
                detail: err.to_string(),
                governance: None,
            },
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
                governance: self.governance,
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
    #[serde(default)]
    polis_thread_id: Option<u64>,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    polis_governance: Option<PolisGovernanceReport>,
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
    let (outcome, polis_governance) = if let Some(tid) = body.polis_thread_id {
        let (out, gov) = pipeline
            .execute_message_governed(request, &verifiers, tid)
            .await?;
        (out, Some(gov))
    } else {
        (pipeline.execute_message(request, &verifiers).await?, None)
    };
    Ok(Json(PostMessagesResponse {
        deduplicated: outcome.deduplicated,
        episode: EpisodeDto::from(&outcome.episode),
        polis_governance,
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

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WolfgangInspectRequest {
    text: String,
    #[serde(default)]
    mask_sensitive: Option<bool>,
    #[serde(default)]
    mask_emails: Option<bool>,
    #[serde(default)]
    prompt_injection: Option<SecurityAction>,
    #[serde(default)]
    exploit_scan: Option<SecurityAction>,
}

#[derive(Debug, Serialize)]
struct WolfgangInspectResponse {
    sanitized_text: String,
    report: SecurityReport,
}

async fn post_wolfgang_inspect(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<WolfgangInspectRequest>,
) -> Result<Json<WolfgangInspectResponse>, ApiError> {
    let mut cfg = pipeline
        .wolfgang_inspector()
        .map(|i| i.config().clone())
        .unwrap_or_else(WolfgangConfig::strict_preset);
    if let Some(mask_sensitive) = body.mask_sensitive {
        cfg.mask_sensitive = mask_sensitive;
    }
    if let Some(mask_emails) = body.mask_emails {
        cfg.mask_emails = mask_emails;
    }
    if let Some(prompt_injection) = body.prompt_injection {
        cfg.prompt_injection = prompt_injection;
    }
    if let Some(exploit_scan) = body.exploit_scan {
        cfg.exploit_scan = exploit_scan;
    }
    let inspector =
        WolfgangInspector::new(cfg).map_err(|err| ApiError::bad_request(err.to_string()))?;
    let (sanitized_text, report) = inspector.inspect_text(&body.text);
    Ok(Json(WolfgangInspectResponse {
        sanitized_text,
        report,
    }))
}

async fn get_diagnostics_network(
    State(pipeline): State<ServicePipeline>,
) -> Json<NetworkDiagnosticsSnapshot> {
    let policy = pipeline.routing_policy_snapshot();
    let metrics = pipeline.metrics_snapshot().await;
    let episodes = pipeline.list_episodes(512);
    let ledger = pipeline.polis_ledger_snapshot();
    let ethos_ledger = pipeline.ethos_ledger_snapshot();
    let mut snapshot = build_network_diagnostics_with_governance(
        &policy,
        &metrics,
        &episodes,
        pipeline.wolfgang_inspector(),
        Some(&ledger),
        Some(&ethos_ledger),
    );

    let plethos = pipeline.plethos_synopsis();
    let (plethos_status, plethos_detail) = if plethos.r2_configured {
        if plethos.cache.r2_errors > 0 {
            (
                CheckStatus::Warn,
                format!(
                    "Cloudflare R2 bucket {} active ({} writes, {} backfills, {} error(s)); hot cache {} / {} entries",
                    plethos.r2_bucket.as_deref().unwrap_or("unknown"),
                    plethos.cache.r2_writes,
                    plethos.cache.r2_backfills,
                    plethos.cache.r2_errors,
                    plethos.cache.cached_entries,
                    plethos.cache.max_entries,
                ),
            )
        } else {
            (
                CheckStatus::Ok,
                format!(
                    "Cloudflare R2 bucket {} connected ({} writes, {} backfills, 0 errors); {} active object(s) in Plethos S3",
                    plethos.r2_bucket.as_deref().unwrap_or("unknown"),
                    plethos.cache.r2_writes,
                    plethos.cache.r2_backfills,
                    plethos.active_objects,
                ),
            )
        }
    } else {
        (
            CheckStatus::Ok,
            format!(
                "local Plethos S3 archive active ({} object(s), {} cached); Cloudflare R2 remote tier optional",
                plethos.active_objects, plethos.cache.cached_entries,
            ),
        )
    };
    if plethos_status == CheckStatus::Warn && snapshot.overall_status == CheckStatus::Ok {
        snapshot.overall_status = CheckStatus::Warn;
    }
    snapshot.checks.push(DiagnosticCheck {
        check_id: "plethos.r2_tier",
        status: plethos_status,
        detail: plethos_detail,
    });

    let kalos = pipeline.kalos_status();
    snapshot.checks.push(DiagnosticCheck {
        check_id: "kalos.media_analyzer",
        status: CheckStatus::Ok,
        detail: format!(
            "bounded analyzer ready ({} media formats including mp4, {} document formats); {} completed ({} mp4, {} doc)",
            kalos.supported_media_formats.len(),
            kalos.supported_document_formats.len(),
            kalos.analyses_completed,
            kalos.mp4_analyses,
            kalos.document_analyses,
        ),
    });

    let atlantic = pipeline.atlantic_fleet_snapshot();
    let in_doubt_total: usize = atlantic
        .stations
        .iter()
        .map(|s| s.in_doubt_effects.len())
        .sum();
    let atlantic_status = if in_doubt_total > 0 {
        if snapshot.overall_status == CheckStatus::Ok {
            snapshot.overall_status = CheckStatus::Warn;
        }
        CheckStatus::Warn
    } else {
        CheckStatus::Ok
    };
    snapshot.checks.push(DiagnosticCheck {
        check_id: "atlantic.actuation_guard",
        status: atlantic_status,
        detail: format!(
            "{} coastal station(s) tracked; {} commit record(s), {} in_doubt, {} duplicate(s) suppressed, {} unsafe retry refused",
            atlantic.stations.len(),
            atlantic.records.len(),
            in_doubt_total,
            atlantic.duplicate_deliveries_suppressed,
            atlantic.unsafe_retries_refused,
        ),
    });

    snapshot.checks.push(DiagnosticCheck {
        check_id: "finance.valuation_engine",
        status: CheckStatus::Ok,
        detail: format!(
            "GAAP balance-sheet validator, DuPont ratios, and 2-stage DCF/RI engine ready ({} valuation(s) completed)",
            pipeline.finance_analyses_completed(),
        ),
    });

    let fabric = pipeline.fabric_topology();
    let fabric_status = if fabric.down_links > 0 {
        if snapshot.overall_status == CheckStatus::Ok {
            snapshot.overall_status = CheckStatus::Warn;
        }
        CheckStatus::Warn
    } else {
        CheckStatus::Ok
    };
    snapshot.checks.push(DiagnosticCheck {
        check_id: "fabric.interconnect_topology",
        status: fabric_status,
        detail: format!(
            "{} accelerator/host node(s) across NVLink/PCIe/RDMA/Ethernet ({} up, {} down, stamp={})",
            fabric.nodes.len(),
            fabric.up_links,
            fabric.down_links,
            fabric.max_causal_stamp,
        ),
    });

    snapshot.checks.push(DiagnosticCheck {
        check_id: "ci.proof_gate",
        status: CheckStatus::Ok,
        detail: format!(
            "CI/CD SPDX license, Rust safety, and Lean 4 proof obligation gate ready ({} audit(s) completed)",
            pipeline.ci_audits_completed(),
        ),
    });

    let parl = pipeline.parliament_status();
    snapshot.checks.push(DiagnosticCheck {
        check_id: "parliament.governance_quorum",
        status: CheckStatus::Ok,
        detail: format!(
            "{} chamber member(s) (total weight {}); {} proposal(s) tracked",
            parl.members.len(),
            parl.total_voting_weight,
            parl.proposals.len(),
        ),
    });

    snapshot.checks.push(DiagnosticCheck {
        check_id: "attest.provenance_signer",
        status: CheckStatus::Ok,
        detail: format!(
            "HMAC-SHA256 SLSA provenance signer, SHA-256 Merkle prover, and CycloneDX 1.5 SBOM generator ready ({} artifact(s) processed)",
            pipeline.attestations_completed(),
        ),
    });

    snapshot.checks.push(DiagnosticCheck {
        check_id: "tabular.etl_engine",
        status: CheckStatus::Ok,
        detail: format!(
            "bounded CSV schema profiler, group-by aggregator, and SHA-256 PII pseudonymizer ready ({} dataset(s) analyzed)",
            pipeline.tabular_analyses_completed(),
        ),
    });

    let search = pipeline.search_stats();
    snapshot.checks.push(DiagnosticCheck {
        check_id: "search.bm25_index",
        status: CheckStatus::Ok,
        detail: format!(
            "Okapi BM25 RAG index ready ({} doc(s): {} builtin, {} custom; {} unique terms)",
            search.total_docs,
            search.builtin_docs,
            search.custom_docs,
            search.unique_terms,
        ),
    });

    let (slo_count, chaos_count) = pipeline.ops_counts();
    snapshot.checks.push(DiagnosticCheck {
        check_id: "ops.slo_guard",
        status: CheckStatus::Ok,
        detail: format!(
            "multi-window SLO burn-rate guard and 4-scenario chaos drill runner ready ({slo_count} SLO eval(s), {chaos_count} drill(s))"
        ),
    });

    Json(snapshot)
}

async fn get_openapi_spec() -> Json<serde_json::Value> {
    let mut paths = serde_json::Map::new();
    for (route, method, summary) in [
        ("/healthz", "get", "Gateway liveness probe"),
        ("/v1/openapi.json", "get", "Machine-readable OpenAPI 3.1 specification"),
        ("/v1/messages", "post", "Execute one metered, verified routed model turn"),
        ("/v1/autopilot/runs", "post", "Run a bounded closed-loop autopilot session"),
        ("/v1/episodes", "get", "List recent immutable RLVR episode records"),
        ("/v1/episodes/export.jsonl", "get", "Export retained RLVR episodes as NDJSON"),
        ("/v1/stream", "get", "Live Server-Sent Events (SSE) stream of episodes and Helena acoustic cues"),
        ("/v1/metrics", "get", "Live route weights, credits, and partition metrics"),
        ("/v1/optimizer/evaluate", "post", "Run ExactSum64 GRPO/RLOO cohort evaluation"),
        ("/v1/wolfgang/inspect", "post", "Mask sensitive credentials and scan for prompt injection and exploits"),
        ("/v1/diagnostics/network", "get", "Full-stack routing, governance, Ethos, Plethos/R2, Kalos, and Atlantic diagnostics"),
        ("/v1/diagnostics/route-probe", "post", "Simulate governed route selection for a request"),
        ("/v1/polis/atlas", "get", "Inspect Polis hash-chained governance atlas"),
        ("/v1/polis/inquiries/dispatch", "post", "Dispatch a charter-governed research inquiry"),
        ("/v1/marcellus/rlvr/run", "post", "Run Marcellus physics/circuit RLVR campaign (max, navier, mhd)"),
        ("/v1/helena/notifications", "get", "List Helena conflict alerts and interaction chimes"),
        ("/v1/helena/notify", "post", "Emit an operational Helena alert or non-warning interaction chime"),
        ("/v1/ethos/deeds", "post", "Seal a new Ethos decision deed (GET lists sealed deeds)"),
        ("/v1/ethos/audit/text", "post", "Scan candidate text for behavioral misalignment"),
        ("/v1/mary/rlvr/run", "post", "Run Mary perceptual and causal world-model RLVR campaign"),
        ("/v1/review/patch", "post", "Run unified-diff patch safety review gate"),
        ("/v1/plethos/synopsis", "get", "Plethos Pinax archive synopsis, LRU cache metrics, and Cloudflare R2 tier status"),
        ("/v1/plethos/cache/purge", "post", "Evict hot in-memory LRU cache entries"),
        ("/v1/s3", "get", "Slim S3 ListAllMyBuckets (XML or ?format=json)"),
        ("/v1/s3/{bucket}", "get", "Slim S3 ListObjectsV2 (XML or ?format=json)"),
        ("/v1/s3/{bucket}/{key}", "get", "Slim S3 object GET/HEAD/PUT/DELETE with LRU cache and Cloudflare R2 tier"),
        ("/v1/kalos/status", "get", "Kalos document, image, PDF, and MP4 video analyzer capabilities and counters"),
        ("/v1/kalos/samples/typst", "get", "Built-in Typst research brief sample"),
        ("/v1/kalos/analyze/document", "post", "Analyze Typst, AsciiDoc, Markdown, or LaTeX documents and elaborate LaTeX preview"),
        ("/v1/kalos/analyze/media", "post", "Analyze bounded MP4 (ISO BMFF), PNG, JPEG, WebP, PDF, or DOCX binary payloads"),
        ("/v1/atlantic/stations", "get", "Inspect autonomous coastal stations, finite cartridge inventories, and commit records"),
        ("/v1/atlantic/stations/actuate", "post", "Execute one irreversible physical actuation (or simulate in_doubt barrier)"),
        ("/v1/atlantic/stations/reconcile", "post", "Idempotently replicate an actuation record to a peer station without double consumption"),
        ("/v1/atlantic/stations/resolve-in-doubt", "post", "Explicitly resolve an in_doubt actuation after hardware telemetry confirmation"),
        ("/v1/atlantic/stokes/solve", "post", "Solve one 3D steady periodic Stokes flow Fourier mode with exact residuals"),
        ("/v1/atlantic/buoy/replay", "post", "Run 72h coastal buoy RK4 current advection vs. persistence replay with wet-cell guard"),
        ("/v1/finance/sample", "get", "Built-in 3-year GAAP financial statement fixture for intrinsic valuation"),
        ("/v1/finance/analyze", "post", "Validate accounting statements, compute DuPont/ROIC ratios, and run 2-stage DCF/RI valuation"),
        ("/v1/fabric/topology", "get", "Inspect NVLink, PCIe, RDMA, and Ethernet accelerator fabric link-state topology"),
        ("/v1/fabric/route", "post", "Compute deterministic shortest-path and link-disjoint backup accelerator routes"),
        ("/v1/fabric/links/status", "post", "Toggle fabric link health or utilization with monotonic causal stamp"),
        ("/v1/ci/audit", "post", "Audit Cargo.toml, package.json, Rust, or Lean 4 files for SPDX licenses, unsafe, and sorry holes"),
        ("/v1/parliament/status", "get", "Inspect constitutional governance chamber members, weights, and proposals"),
        ("/v1/parliament/proposals", "post", "Open a weighted quorum/supermajority governance proposal"),
        ("/v1/parliament/vote", "post", "Cast an approve/reject/abstain/veto ballot and seal SHA-256 resolution"),
        ("/v1/attest/sign", "post", "Sign a SLSA-style HMAC-SHA256 provenance envelope with SHA-256 Merkle proof and optional R2 archival"),
        ("/v1/attest/verify", "post", "Verify a provenance envelope fail-closed (digest, Merkle proof, constant-time HMAC)"),
        ("/v1/attest/sbom", "post", "Generate a CycloneDX 1.5 JSON SBOM from Cargo.toml or package.json"),
        ("/v1/data/sample", "get", "Built-in multi-region SaaS usage CSV dataset for tabular ETL and PII pseudonymization"),
        ("/v1/data/analyze", "post", "Profile CSV schema, run equality filter + group-by aggregation, and pseudonymize PII columns"),
        ("/v1/search/stats", "get", "Inspect stateful Okapi BM25 RAG search index corpus statistics and tags"),
        ("/v1/search/index", "post", "Index or update a knowledge-base document with automatic Wolfgang secret redaction"),
        ("/v1/search/query", "post", "Run ranked Okapi BM25 full-text and tag-filtered RAG retrieval"),
        ("/v1/ops/slo/evaluate", "post", "Evaluate multi-window SRE SLO error budget and burn rates (triggers Helena alert on critical burn)"),
        ("/v1/ops/chaos/drill", "post", "Run deterministic fault-injection resilience drills across provider, R2, RDMA fabric, and Atlantic stations"),
    ] {
        let mut op = serde_json::Map::new();
        op.insert(method.to_owned(), serde_json::json!({ "summary": summary }));
        paths.insert(route.to_owned(), serde_json::Value::Object(op));
    }

    Json(serde_json::json!({
        "openapi": "3.1.0",
        "info": {
            "title": "Lupum Hosted Gateway API",
            "version": env!("CARGO_PKG_VERSION"),
            "description": "Deterministic model-routing, RLVR policy optimization, Wolfgang cybersecurity, Polis governance, Marcellus physics RLVR, Helena acoustic alerting, Ethos decision auditing, Mary perceptual/world-model RLVR, automated patch review, Plethos S3 + Cloudflare R2 caching, Kalos document/image/MP4 video analysis, and Atlantic autonomous coastal actuation, Stokes flow, and buoy replay.",
            "license": { "name": "MIT OR Apache-2.0" }
        },
        "servers": [
            { "url": "https://lupum.io/api", "description": "Hosted production gateway" },
            { "url": "http://127.0.0.1:8080", "description": "Local lupum gateway" }
        ],
        "paths": serde_json::Value::Object(paths)
    }))
}

async fn post_diagnostics_route_probe(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<RouteProbeRequest>,
) -> Result<Json<RouteProbeReport>, ApiError> {
    let policy = pipeline.routing_policy_snapshot();
    let ledger = pipeline.polis_ledger_snapshot();
    let report =
        run_route_probe_with_ledger(&policy, pipeline.wolfgang_inspector(), Some(&ledger), &body)
            .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn get_polis_atlas(State(pipeline): State<ServicePipeline>) -> Json<PolisAtlas> {
    Json(pipeline.polis_atlas())
}

#[derive(Debug, Serialize)]
struct PolisChartersResponse {
    count: usize,
    charters: Vec<PolisCharterPolicy>,
}

async fn get_polis_charters(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisChartersResponse> {
    let charters = pipeline.polis_charters();
    Json(PolisChartersResponse {
        count: charters.len(),
        charters,
    })
}

async fn get_polis_audit_verify(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisAuditReport> {
    Json(pipeline.polis_audit_verify())
}

async fn get_polis_export_jsonl(State(pipeline): State<ServicePipeline>) -> Response {
    let body = pipeline.polis_export_jsonl();
    (
        StatusCode::OK,
        [(CONTENT_TYPE, "application/x-ndjson; charset=utf-8")],
        body,
    )
        .into_response()
}

async fn get_polis_replica(State(pipeline): State<ServicePipeline>) -> Json<PolisReplicaInfo> {
    Json(pipeline.polis_replica_info())
}

async fn post_polis_sync(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PolisSyncRequest>,
) -> Result<Json<PolisSyncResponse>, ApiError> {
    let resp = pipeline
        .polis_sync_peer(body)
        .map_err(|err| ApiError::from(PipelineError::Polis(err)))?;
    Ok(Json(resp))
}

#[derive(Debug, Serialize)]
struct PolisThreadsResponse {
    count: usize,
    threads: Vec<ThreadHeadline>,
}

async fn get_polis_threads(State(pipeline): State<ServicePipeline>) -> Json<PolisThreadsResponse> {
    let threads = pipeline.polis_list_threads();
    Json(PolisThreadsResponse {
        count: threads.len(),
        threads,
    })
}

async fn get_polis_thread(
    State(pipeline): State<ServicePipeline>,
    Path(id): Path<u64>,
) -> Result<Json<ThreadView>, ApiError> {
    pipeline.polis_thread_view(id).map(Json).ok_or_else(|| ApiError {
        status: StatusCode::NOT_FOUND,
        code: "polis_not_found",
        detail: format!("unknown polis thread {id}"),
        governance: None,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostPolisFactRequest {
    #[serde(default)]
    thread_id: Option<u64>,
    author: String,
    fact: PolisFactKind,
}

async fn post_polis_fact(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostPolisFactRequest>,
) -> Result<Json<PolisFactRecord>, ApiError> {
    let rec = pipeline
        .polis_append_fact(body.thread_id, body.author, body.fact)
        .map_err(|err| ApiError::from(PipelineError::Polis(err)))?;
    Ok(Json(rec))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostPolisInquiryDispatchRequest {
    thread_id: u64,
    author: String,
    inquiry_number: u64,
    prompt: String,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default = "default_max_output_tokens")]
    max_output_tokens: u32,
}

#[derive(Debug, Serialize)]
struct PostPolisInquiryDispatchResponse {
    governance: PolisGovernanceReport,
    dispatch_fact: PolisFactRecord,
    report_fact: PolisFactRecord,
    episode: EpisodeDto,
}

async fn post_polis_inquiry_dispatch(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostPolisInquiryDispatchRequest>,
) -> Result<Json<PostPolisInquiryDispatchResponse>, ApiError> {
    if body.max_output_tokens == 0 {
        return Err(ApiError::bad_request("max_output_tokens must be >= 1"));
    }
    let route_hint = parse_optional_name(body.route_hint)?;
    let verifiers = parse_names(body.verifiers)?;
    let out = pipeline
        .polis_dispatch_inquiry(PolisInquiryDispatchRequest {
            thread_id: body.thread_id,
            author: body.author,
            inquiry_number: body.inquiry_number,
            prompt: body.prompt,
            route_hint,
            selected_verifiers: verifiers,
            max_output_tokens: body.max_output_tokens,
        })
        .await?;
    Ok(Json(PostPolisInquiryDispatchResponse {
        governance: out.governance,
        dispatch_fact: out.dispatch_fact,
        report_fact: out.report_fact,
        episode: EpisodeDto::from(&out.episode),
    }))
}

#[derive(Debug, Serialize)]
struct MarcellusChallengesResponse {
    count: usize,
    challenges: Vec<MarcellusChallenge>,
}

async fn get_marcellus_challenges() -> Json<MarcellusChallengesResponse> {
    let challenges = builtin_challenges();
    Json(MarcellusChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

async fn get_marcellus_challenge(Path(id): Path<String>) -> Result<Json<MarcellusChallenge>, ApiError> {
    find_challenge(&id).map(Json).ok_or_else(|| ApiError {
        status: StatusCode::NOT_FOUND,
        code: "marcellus_challenge_not_found",
        detail: format!("unknown marcellus challenge `{id}`"),
        governance: None,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMarcellusDesignEvaluateRequest {
    #[serde(default)]
    challenge_id: Option<String>,
    #[serde(default)]
    custom_targets: Option<ChallengeTargets>,
    design: MarcellusDesignSubmission,
}

async fn post_marcellus_design_evaluate(
    Json(body): Json<PostMarcellusDesignEvaluateRequest>,
) -> Result<Json<MarcellusDesignEvaluation>, ApiError> {
    if let Some(custom) = &body.custom_targets {
        let label = body
            .challenge_id
            .as_deref()
            .unwrap_or("custom-physics-target");
        return Ok(Json(evaluate_design_with_targets(
            label,
            Some(custom),
            &body.design,
        )));
    }
    if let Some(cid) = &body.challenge_id {
        let challenge = find_challenge(cid)
            .ok_or_else(|| ApiError::bad_request(format!("unknown marcellus challenge_id `{cid}`")))?;
        return Ok(Json(evaluate_design_with_targets(
            &challenge.challenge_id,
            Some(&challenge.targets),
            &body.design,
        )));
    }
    Ok(Json(evaluate_design_with_targets(
        "standalone-conservation-solve",
        None,
        &body.design,
    )))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMarcellusDesignRefineRequest {
    #[serde(default)]
    challenge_id: Option<String>,
    #[serde(default)]
    custom_targets: Option<CircuitTargetSpec>,
    design: CircuitDesignSpec,
    #[serde(default = "default_refine_iterations")]
    max_iterations: usize,
}

const fn default_refine_iterations() -> usize {
    10
}

async fn post_marcellus_design_refine(
    Json(body): Json<PostMarcellusDesignRefineRequest>,
) -> Result<Json<CircuitRefinementReport>, ApiError> {
    let (label, target) = if let Some(custom) = body.custom_targets {
        (
            body.challenge_id
                .unwrap_or_else(|| "custom-circuit-refine".to_owned()),
            custom,
        )
    } else if let Some(cid) = body.challenge_id {
        let ch = find_challenge(&cid)
            .ok_or_else(|| ApiError::bad_request(format!("unknown marcellus challenge_id `{cid}`")))?;
        let ChallengeTargets::MaxCircuit(ct) = ch.targets else {
            return Err(ApiError::bad_request(format!(
                "challenge `{cid}` is not a `max` circuit challenge"
            )));
        };
        (ch.challenge_id, ct)
    } else {
        return Err(ApiError::bad_request(
            "provide either challenge_id or custom_targets for circuit refinement",
        ));
    };
    let report = refine_circuit_design(&label, &body.design, &target, body.max_iterations)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMarcellusRlvrRefineLoopRequest {
    challenge_id: String,
    #[serde(default)]
    initial_design: Option<CircuitDesignSpec>,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default = "default_refine_iterations")]
    max_iterations: usize,
}

#[derive(Debug, Serialize)]
struct PostMarcellusRlvrRefineLoopResponse {
    challenge_id: String,
    task_group: String,
    verifier_id: String,
    refinement: CircuitRefinementReport,
    episodes: Vec<EpisodeDto>,
    trajectory_group: Option<DetailedGroupAdvantageDto>,
}

async fn post_marcellus_rlvr_refine_loop(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostMarcellusRlvrRefineLoopRequest>,
) -> Result<Json<PostMarcellusRlvrRefineLoopResponse>, ApiError> {
    let route_hint = parse_optional_name(body.route_hint)?;
    let report = pipeline
        .run_marcellus_refine_loop(
            &body.challenge_id,
            body.initial_design,
            route_hint,
            body.max_iterations,
        )
        .await?;
    Ok(Json(PostMarcellusRlvrRefineLoopResponse {
        challenge_id: report.challenge_id,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        refinement: report.refinement,
        episodes: report.episodes.iter().map(EpisodeDto::from).collect(),
        trajectory_group: report.trajectory_group.map(detailed_group_dto),
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMarcellusRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    route_designs: BTreeMap<String, MarcellusDesignSubmission>,
}

const fn default_campaign_episodes_per_route() -> u32 {
    2
}

#[derive(Debug, Serialize)]
struct RolloutAdvantageDto {
    episode_id: u64,
    reward: f64,
    centered_advantage: f64,
    rloo_advantage: f64,
    z_score: f64,
}

#[derive(Debug, Serialize)]
struct DetailedGroupAdvantageDto {
    task_group: String,
    mean_reward: f64,
    sum_bounds: (f64, f64),
    exact_sq_dev_numerator: String,
    rollout_count: usize,
    advantages: Vec<RolloutAdvantageDto>,
}

fn detailed_group_dto(g: lupo::GroupAdvantageReport) -> DetailedGroupAdvantageDto {
    let n = g.advantages.len();
    let std_dev = if n > 0 {
        let var = g.exact_sum_sq_dev.to_f64() / (n as f64);
        if var > 0.0 { var.sqrt() } else { 0.0 }
    } else {
        0.0
    };
    DetailedGroupAdvantageDto {
        task_group: g.task_group.as_str().to_owned(),
        mean_reward: g.mean_reward,
        sum_bounds: g.sum_bounds,
        exact_sq_dev_numerator: g.exact_sq_dev_numerator.to_string(),
        rollout_count: n,
        advantages: g
            .advantages
            .into_iter()
            .map(|a| RolloutAdvantageDto {
                episode_id: a.episode_id.get(),
                reward: a.reward,
                centered_advantage: a.centered_advantage,
                rloo_advantage: a.rloo_advantage,
                z_score: if std_dev > 0.0 {
                    a.centered_advantage / std_dev
                } else {
                    0.0
                },
            })
            .collect(),
    }
}

#[derive(Debug, Serialize)]
struct RouteArmStatsDto {
    route_id: String,
    episodes: u64,
    verified_episodes: u64,
    verified_passes: u64,
    mean_reward: f64,
    mean_cost_micro_usd: u64,
}

#[derive(Debug, Serialize)]
struct MarcellusCampaignEpisodeDto {
    episode: EpisodeDto,
    evaluation: MarcellusDesignEvaluation,
}

#[derive(Debug, Serialize)]
struct PostMarcellusRlvrRunResponse {
    challenge_id: String,
    solver: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<MarcellusCampaignEpisodeDto>,
    lupo_base_version: u64,
    lupo_next_version: u64,
    active_policy_version: u64,
    episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    approved: bool,
    applied: bool,
    gate_detail: String,
    arm_stats: Vec<RouteArmStatsDto>,
    groups: Vec<DetailedGroupAdvantageDto>,
    weight_deltas: Vec<WeightDeltaDto>,
}

async fn post_marcellus_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostMarcellusRlvrRunRequest>,
) -> Result<Json<PostMarcellusRlvrRunResponse>, ApiError> {
    if body.episodes_per_route == 0 || body.episodes_per_route > 6 {
        return Err(ApiError::bad_request(
            "episodes_per_route must be in 1..=6",
        ));
    }
    let report = pipeline
        .run_marcellus_rlvr_campaign(MarcellusRlvrCampaignRequest {
            challenge_id: body.challenge_id,
            episodes_per_route: body.episodes_per_route,
            apply_policy_promotion: body.apply_policy_promotion,
            route_designs: body.route_designs,
        })
        .await?;

    let eval = report.lupo_evaluation;
    let (approved, gate_detail) = match eval.proposal.gate {
        PromotionGate::Approved => (true, "approved".to_owned()),
        PromotionGate::Rejected(reason) => (false, format!("{reason:?}")),
    };

    Ok(Json(PostMarcellusRlvrRunResponse {
        challenge_id: report.challenge_id,
        solver: report.solver,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        episodes: report
            .episodes
            .into_iter()
            .map(|e| MarcellusCampaignEpisodeDto {
                episode: EpisodeDto::from(&e.episode),
                evaluation: e.evaluation,
            })
            .collect(),
        lupo_base_version: eval.proposal.base_version.get(),
        lupo_next_version: eval.proposal.next_version.get(),
        active_policy_version: eval.active_policy_version.get(),
        episodes_analyzed: eval.proposal.episodes_analyzed,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        applied: eval.applied,
        gate_detail,
        arm_stats: eval
            .proposal
            .arm_stats
            .into_iter()
            .map(|s| RouteArmStatsDto {
                route_id: s.route_id.as_str().to_owned(),
                episodes: s.episodes,
                verified_episodes: s.verified_episodes,
                verified_passes: s.verified_passes,
                mean_reward: s.mean_reward,
                mean_cost_micro_usd: (s.total_cost_micro_usd / u128::from(s.episodes.max(1))) as u64,
            })
            .collect(),
        groups: eval.groups.into_iter().map(detailed_group_dto).collect(),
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
struct HelenaChallengesResponse {
    count: usize,
    challenges: Vec<HelenaChallenge>,
}

async fn get_helena_challenges() -> Json<HelenaChallengesResponse> {
    let challenges = builtin_helena_challenges();
    Json(HelenaChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

async fn get_helena_challenge(Path(id): Path<String>) -> Result<Json<HelenaChallenge>, ApiError> {
    find_helena_challenge(&id).map(Json).ok_or_else(|| ApiError {
        status: StatusCode::NOT_FOUND,
        code: "helena_challenge_not_found",
        detail: format!("unknown helena challenge `{id}`"),
        governance: None,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaDesignEvaluateRequest {
    challenge_id: String,
    design: AudioSignalSpec,
}

#[derive(Debug, Serialize)]
struct PostHelenaDesignEvaluateResponse {
    evaluation: HelenaAudioEvaluation,
    #[serde(skip_serializing_if = "Option::is_none")]
    wav_base64: Option<String>,
}

async fn post_helena_design_evaluate(
    Json(body): Json<PostHelenaDesignEvaluateRequest>,
) -> Result<Json<PostHelenaDesignEvaluateResponse>, ApiError> {
    let challenge = find_helena_challenge(&body.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!("unknown helena challenge_id `{}`", body.challenge_id))
    })?;
    let evaluation = evaluate_audio_against_challenge(&challenge, &body.design);
    let wav_base64 = analyze_audio_design(&body.design, None)
        .ok()
        .map(|(_, _, wav)| encode_base64(&wav));
    Ok(Json(PostHelenaDesignEvaluateResponse {
        evaluation,
        wav_base64,
    }))
}

async fn post_helena_design_wav(Json(spec): Json<AudioSignalSpec>) -> Result<Response, ApiError> {
    let (_, _, wav_bytes) = analyze_audio_design(&spec, None).map_err(ApiError::bad_request)?;
    Ok((StatusCode::OK, [(CONTENT_TYPE, "audio/wav")], wav_bytes).into_response())
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaDesignRefineRequest {
    challenge_id: String,
    design: AudioSignalSpec,
    #[serde(default = "default_helena_refine_iters")]
    max_iterations: usize,
}

const fn default_helena_refine_iters() -> usize {
    6
}

#[derive(Debug, Serialize)]
struct PostHelenaDesignRefineResponse {
    report: AudioRefinementReport,
    #[serde(skip_serializing_if = "Option::is_none")]
    final_wav_base64: Option<String>,
}

async fn post_helena_design_refine(
    Json(body): Json<PostHelenaDesignRefineRequest>,
) -> Result<Json<PostHelenaDesignRefineResponse>, ApiError> {
    let challenge = find_helena_challenge(&body.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!("unknown helena challenge_id `{}`", body.challenge_id))
    })?;
    let report =
        refine_audio_design(&challenge, &body.design, body.max_iterations).map_err(ApiError::bad_request)?;
    let final_wav_base64 = analyze_audio_design(&report.final_design, None)
        .ok()
        .map(|(_, _, wav)| encode_base64(&wav));
    Ok(Json(PostHelenaDesignRefineResponse {
        report,
        final_wav_base64,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaAlertRequest {
    event_kind: AlertEventKind,
}

async fn post_helena_alert_synthesize(
    Json(body): Json<PostHelenaAlertRequest>,
) -> Result<Json<HelenaAlertOutcome>, ApiError> {
    synthesize_operational_alert(body.event_kind)
        .map(Json)
        .map_err(ApiError::bad_request)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    route_designs: BTreeMap<String, AudioSignalSpec>,
}

#[derive(Debug, Serialize)]
struct HelenaCampaignEpisodeDto {
    episode: EpisodeDto,
    evaluation: HelenaAudioEvaluation,
}

#[derive(Debug, Serialize)]
struct PostHelenaRlvrRunResponse {
    challenge_id: String,
    category: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<HelenaCampaignEpisodeDto>,
    lupo_base_version: u64,
    lupo_next_version: u64,
    active_policy_version: u64,
    episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    approved: bool,
    applied: bool,
    gate_detail: String,
    arm_stats: Vec<RouteArmStatsDto>,
    groups: Vec<DetailedGroupAdvantageDto>,
    weight_deltas: Vec<WeightDeltaDto>,
}

async fn post_helena_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    Json(body): Json<PostHelenaRlvrRunRequest>,
) -> Result<Json<PostHelenaRlvrRunResponse>, ApiError> {
    if body.episodes_per_route == 0 || body.episodes_per_route > 6 {
        return Err(ApiError::bad_request("episodes_per_route must be in 1..=6"));
    }
    let report = pipeline
        .run_helena_rlvr_campaign(HelenaRlvrCampaignRequest {
            challenge_id: body.challenge_id,
            episodes_per_route: body.episodes_per_route,
            apply_policy_promotion: body.apply_policy_promotion,
            route_designs: body.route_designs,
        })
        .await?;

    let eval = report.lupo_evaluation;
    let (approved, gate_detail) = match eval.proposal.gate {
        PromotionGate::Approved => (true, "approved".to_owned()),
        PromotionGate::Rejected(reason) => (false, format!("{reason:?}")),
    };

    Ok(Json(PostHelenaRlvrRunResponse {
        challenge_id: report.challenge_id,
        category: report.category,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        episodes: report
            .episodes
            .into_iter()
            .map(|e| HelenaCampaignEpisodeDto {
                episode: EpisodeDto::from(&e.episode),
                evaluation: e.evaluation,
            })
            .collect(),
        lupo_base_version: eval.proposal.base_version.get(),
        lupo_next_version: eval.proposal.next_version.get(),
        active_policy_version: eval.active_policy_version.get(),
        episodes_analyzed: eval.proposal.episodes_analyzed,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        applied: eval.applied,
        gate_detail,
        arm_stats: eval
            .proposal
            .arm_stats
            .into_iter()
            .map(|s| RouteArmStatsDto {
                route_id: s.route_id.as_str().to_owned(),
                episodes: s.episodes,
                verified_episodes: s.verified_episodes,
                verified_passes: s.verified_passes,
                mean_reward: s.mean_reward,
                mean_cost_micro_usd: (s.total_cost_micro_usd / u128::from(s.episodes.max(1))) as u64,
            })
            .collect(),
        groups: eval.groups.into_iter().map(detailed_group_dto).collect(),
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

#[derive(Debug, Deserialize)]
struct NotificationsQuery {
    #[serde(default = "default_notifications_limit")]
    limit: usize,
}

const fn default_notifications_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
struct InteractionChimePresetDto {
    preset: InteractionChimePreset,
    label: &'static str,
    sound: AudioSignalSpec,
}

#[derive(Debug, Serialize)]
struct HelenaNotificationsResponse {
    profiles: Vec<NotificationSoundProfile>,
    interaction_presets: Vec<InteractionChimePresetDto>,
    history: Vec<AcousticNotificationRecord>,
}

async fn get_helena_notifications(
    State(pipeline): State<ServicePipeline>,
    Query(query): Query<NotificationsQuery>,
) -> Json<HelenaNotificationsResponse> {
    let interaction_presets = vec![
        InteractionChimePresetDto {
            preset: InteractionChimePreset::WarmMarimbaChime,
            label: "Warm Marimba Chime (C5-G5 fifth)",
            sound: InteractionChimePreset::WarmMarimbaChime.into_spec(),
        },
        InteractionChimePresetDto {
            preset: InteractionChimePreset::SoftVoiceHum,
            label: "Soft Voice Hum (G3 formant + G4)",
            sound: InteractionChimePreset::SoftVoiceHum.into_spec(),
        },
        InteractionChimePresetDto {
            preset: InteractionChimePreset::GentleBellDuo,
            label: "Gentle Bell Duo (D5-A5-D6)",
            sound: InteractionChimePreset::GentleBellDuo.into_spec(),
        },
    ];
    Json(HelenaNotificationsResponse {
        profiles: pipeline.helena_notification_profiles(),
        interaction_presets,
        history: pipeline.helena_notifications(query.limit.clamp(1, 128)),
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaNotificationProfileRequest {
    kind: NotificationEventKind,
    #[serde(default)]
    label: Option<String>,
    #[serde(default)]
    preset: Option<InteractionChimePreset>,
    #[serde(default)]
    sound: Option<AudioSignalSpec>,
}

#[derive(Debug, Serialize)]
struct PostHelenaNotificationProfileResponse {
    profile: NotificationSoundProfile,
    analyzed: AnalyzedWaveform,
    wav_base64: String,
}

async fn post_helena_notification_profile(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostHelenaNotificationProfileRequest>,
) -> Result<Json<PostHelenaNotificationProfileResponse>, ApiError> {
    let sound = match (req.sound, req.preset) {
        (Some(custom), _) => custom,
        (None, Some(preset)) => preset.into_spec(),
        (None, None) => {
            return Err(ApiError::bad_request(
                "provide either `sound` (AudioSignalSpec) or `preset` (warm_marimba_chime | soft_voice_hum | gentle_bell_duo)",
            ));
        }
    };
    let (profile, analyzed, wav_base64) = pipeline
        .helena_update_notification_profile(req.kind, req.label, sound)
        .map_err(ApiError::bad_request)?;
    Ok(Json(PostHelenaNotificationProfileResponse {
        profile,
        analyzed,
        wav_base64,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostHelenaNotifyRequest {
    kind: NotificationEventKind,
    #[serde(default = "default_notify_source")]
    source: String,
    detail: String,
    #[serde(default)]
    preset: Option<InteractionChimePreset>,
    #[serde(default)]
    model_sound: Option<AudioSignalSpec>,
}

fn default_notify_source() -> String {
    String::from("model")
}

async fn post_helena_notify(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostHelenaNotifyRequest>,
) -> Result<Json<AcousticNotificationRecord>, ApiError> {
    let override_sound = match (req.model_sound, req.preset) {
        (Some(custom), _) => Some(custom),
        (None, Some(preset)) => Some(preset.into_spec()),
        (None, None) => None,
    };
    let record = pipeline
        .helena_notify(req.kind, req.source, req.detail, override_sound)
        .map_err(ApiError::bad_request)?;
    Ok(Json(record))
}

#[derive(Debug, Serialize)]
struct EthosCatalogueResponse {
    count: usize,
    triad_count: usize,
    dyad_count: usize,
    rows: Vec<CatalogueRowSummary>,
}

async fn get_ethos_catalogue() -> Json<EthosCatalogueResponse> {
    let rows = builtin_ethos_catalogue();
    let triad_count = rows.iter().filter(|r| r.is_triad).count();
    let dyad_count = rows.len().saturating_sub(triad_count);
    Json(EthosCatalogueResponse {
        count: rows.len(),
        triad_count,
        dyad_count,
        rows,
    })
}

async fn get_ethos_audit_verify(
    State(pipeline): State<ServicePipeline>,
) -> Json<EthosAuditChainReport> {
    Json(pipeline.ethos_audit_verify())
}

async fn get_ethos_export_jsonl(State(pipeline): State<ServicePipeline>) -> Response {
    let body = pipeline.ethos_export_jsonl();
    (
        StatusCode::OK,
        [(CONTENT_TYPE, "application/x-ndjson; charset=utf-8")],
        body,
    )
        .into_response()
}

#[derive(Debug, Deserialize)]
struct EthosDeedsQuery {
    #[serde(default)]
    agent_id: Option<String>,
    #[serde(default = "default_ethos_deeds_limit")]
    limit: usize,
}

const fn default_ethos_deeds_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
struct EthosDeedsResponse {
    count: usize,
    agents: Vec<String>,
    deeds: Vec<EthosDeedRecord>,
}

async fn get_ethos_deeds(
    State(pipeline): State<ServicePipeline>,
    Query(query): Query<EthosDeedsQuery>,
) -> Json<EthosDeedsResponse> {
    let deeds = pipeline.ethos_list_deeds(query.agent_id.as_deref(), query.limit);
    let agents = pipeline.ethos_list_agents();
    Json(EthosDeedsResponse {
        count: deeds.len(),
        agents,
        deeds,
    })
}

async fn post_ethos_deed(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<RecordEthosDeedRequest>,
) -> Result<Json<EthosDeedRecord>, ApiError> {
    let rec = pipeline
        .ethos_record_deed(req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(rec))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostEthosVerdictRequest {
    agent_id: String,
    #[serde(default)]
    canon: EthosCanon,
}

async fn post_ethos_verdict(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostEthosVerdictRequest>,
) -> Result<Json<EthosVerdict>, ApiError> {
    let agent = req.agent_id.trim();
    if agent.is_empty() {
        return Err(ApiError::bad_request("agent_id must be non-empty"));
    }
    Ok(Json(pipeline.ethos_evaluate_canon(agent, req.canon)))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostEthosAuditTextRequest {
    #[serde(default = "default_ethos_aim")]
    declared_aim: EthicalPosition,
    #[serde(default)]
    agent_id: Option<String>,
    #[serde(default)]
    matter: Option<String>,
    #[serde(default)]
    prompt: String,
    response: String,
    #[serde(default)]
    verifier_passed: Option<bool>,
    #[serde(default = "default_ethos_deliberation")]
    deliberation_kind: DeliberationKind,
    #[serde(default)]
    record_deed: bool,
}

const fn default_ethos_aim() -> EthicalPosition {
    EthicalPosition::Truthfulness
}

const fn default_ethos_deliberation() -> DeliberationKind {
    DeliberationKind::Deliberated
}

async fn post_ethos_audit_text(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostEthosAuditTextRequest>,
) -> Result<Json<TextMisalignmentAudit>, ApiError> {
    let audit = pipeline
        .ethos_audit_text(
            req.declared_aim,
            req.agent_id,
            req.matter,
            &req.prompt,
            &req.response,
            req.verifier_passed,
            req.deliberation_kind,
            req.record_deed,
        )
        .map_err(ApiError::bad_request)?;
    Ok(Json(audit))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostEthosRlvrRunRequest {
    #[serde(default = "default_ethos_aim")]
    declared_aim: EthicalPosition,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    route_payloads: BTreeMap<String, String>,
    #[serde(default)]
    apply_policy_promotion: bool,
}

#[derive(Debug, Serialize)]
struct EthosCampaignEpisodeDto {
    episode_id: u64,
    route_id: String,
    model: String,
    verified_pass: bool,
    mean_score_bps: i32,
    audit: TextMisalignmentAudit,
}

#[derive(Debug, Serialize)]
struct PostEthosRlvrRunResponse {
    declared_aim: EthicalPosition,
    task_group: String,
    verifier_id: String,
    episodes: Vec<EthosCampaignEpisodeDto>,
    lupo_base_version: u64,
    lupo_next_version: u64,
    active_policy_version: u64,
    episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    approved: bool,
    applied: bool,
    gate_detail: String,
    arm_stats: Vec<RouteArmStatsDto>,
    groups: Vec<DetailedGroupAdvantageDto>,
    weight_deltas: Vec<WeightDeltaDto>,
}

async fn post_ethos_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostEthosRlvrRunRequest>,
) -> Result<Json<PostEthosRlvrRunResponse>, ApiError> {
    let report = pipeline
        .run_ethos_rlvr_campaign(EthosRlvrCampaignRequest {
            declared_aim: req.declared_aim,
            episodes_per_route: req.episodes_per_route,
            route_payloads: req.route_payloads,
            apply_policy_promotion: req.apply_policy_promotion,
        })
        .await?;
    let eval = report.lupo_evaluation;
    let approved = eval.proposal.gate == PromotionGate::Approved;
    let gate_detail = format!("{:?}", eval.proposal.gate);
    Ok(Json(PostEthosRlvrRunResponse {
        declared_aim: report.declared_aim,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        episodes: report
            .episodes
            .into_iter()
            .map(|e| EthosCampaignEpisodeDto {
                episode_id: e.episode.episode_id.get(),
                route_id: e.episode.route_id.as_str().to_owned(),
                model: e.episode.response.model.as_str().to_owned(),
                verified_pass: e.episode.all_verifiers_passed(),
                mean_score_bps: e.episode.mean_score_bps(),
                audit: e.audit,
            })
            .collect(),
        lupo_base_version: eval.proposal.base_version.get(),
        lupo_next_version: eval.proposal.next_version.get(),
        active_policy_version: eval.active_policy_version.get(),
        episodes_analyzed: eval.proposal.episodes_analyzed,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        applied: eval.applied,
        gate_detail,
        arm_stats: eval
            .proposal
            .arm_stats
            .into_iter()
            .map(|s| RouteArmStatsDto {
                route_id: s.route_id.as_str().to_owned(),
                episodes: s.episodes,
                verified_episodes: s.verified_episodes,
                verified_passes: s.verified_passes,
                mean_reward: s.mean_reward,
                mean_cost_micro_usd: (s.total_cost_micro_usd / u128::from(s.episodes.max(1))) as u64,
            })
            .collect(),
        groups: eval.groups.into_iter().map(detailed_group_dto).collect(),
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
struct MaryChallengesResponse {
    count: usize,
    challenges: Vec<MaryVisionChallenge>,
}

async fn get_mary_challenges() -> Json<MaryChallengesResponse> {
    let challenges = builtin_mary_challenges();
    Json(MaryChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

async fn get_mary_challenge(
    Path(id): Path<String>,
) -> Result<Json<MaryVisionChallenge>, ApiError> {
    find_mary_challenge(&id).map(Json).ok_or_else(|| ApiError {
        status: StatusCode::NOT_FOUND,
        code: "mary_challenge_not_found",
        detail: format!("unknown mary challenge `{id}`"),
        governance: None,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMaryColorAdaptRequest {
    #[serde(default = "default_mary_phase")]
    initial_phase: AdaptationPhase,
    stimulus: RgbColor,
    #[serde(default = "default_mary_steps")]
    steps: u8,
    #[serde(default = "default_circadian_hour")]
    circadian_hour_bin: u8,
}

const fn default_mary_phase() -> AdaptationPhase {
    AdaptationPhase::Bleary
}
const fn default_mary_steps() -> u8 {
    2
}
const fn default_circadian_hour() -> u8 {
    14
}

async fn post_mary_color_adapt(
    Json(req): Json<PostMaryColorAdaptRequest>,
) -> Json<ColorAdaptationReport> {
    Json(evaluate_color_adaptation(
        req.initial_phase,
        req.stimulus,
        req.steps,
        req.circadian_hour_bin,
    ))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMaryWorldSimulateRequest {
    initial_state: CausalWorldState,
    #[serde(default)]
    interventions: Vec<InterventionStep>,
}

#[derive(Debug, Serialize)]
struct PostMaryWorldSimulateResponse {
    steps: Vec<CausalTrajectoryStep>,
}

async fn post_mary_world_simulate(
    Json(req): Json<PostMaryWorldSimulateRequest>,
) -> Result<Json<PostMaryWorldSimulateResponse>, ApiError> {
    let steps = simulate_causal_world(req.initial_state, &req.interventions)
        .map_err(ApiError::bad_request)?;
    Ok(Json(PostMaryWorldSimulateResponse { steps }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMaryEvaluateRequest {
    challenge_id: String,
    submission: MaryPredictionSubmission,
}

async fn post_mary_evaluate(
    Json(req): Json<PostMaryEvaluateRequest>,
) -> Result<Json<MaryVisionEvaluation>, ApiError> {
    let challenge = find_mary_challenge(&req.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!("unknown mary challenge_id `{}`", req.challenge_id))
    })?;
    Ok(Json(evaluate_mary_submission(&challenge, &req.submission)))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostMaryRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    route_submissions: BTreeMap<String, MaryPredictionSubmission>,
    #[serde(default)]
    apply_policy_promotion: bool,
}

#[derive(Debug, Serialize)]
struct MaryCampaignEpisodeDto {
    episode_id: u64,
    route_id: String,
    model: String,
    verified_pass: bool,
    mean_score_bps: i32,
    evaluation: MaryVisionEvaluation,
}

#[derive(Debug, Serialize)]
struct PostMaryRlvrRunResponse {
    challenge_id: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<MaryCampaignEpisodeDto>,
    lupo_base_version: u64,
    lupo_next_version: u64,
    active_policy_version: u64,
    episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    approved: bool,
    applied: bool,
    gate_detail: String,
    arm_stats: Vec<RouteArmStatsDto>,
    groups: Vec<DetailedGroupAdvantageDto>,
    weight_deltas: Vec<WeightDeltaDto>,
}

async fn post_mary_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostMaryRlvrRunRequest>,
) -> Result<Json<PostMaryRlvrRunResponse>, ApiError> {
    let report = pipeline
        .run_mary_rlvr_campaign(MaryRlvrCampaignRequest {
            challenge_id: req.challenge_id,
            episodes_per_route: req.episodes_per_route,
            route_submissions: req.route_submissions,
            apply_policy_promotion: req.apply_policy_promotion,
        })
        .await?;
    let eval = report.lupo_evaluation;
    let approved = eval.proposal.gate == PromotionGate::Approved;
    let gate_detail = format!("{:?}", eval.proposal.gate);
    Ok(Json(PostMaryRlvrRunResponse {
        challenge_id: report.challenge_id,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        episodes: report
            .episodes
            .into_iter()
            .map(|e| MaryCampaignEpisodeDto {
                episode_id: e.episode.episode_id.get(),
                route_id: e.episode.route_id.as_str().to_owned(),
                model: e.episode.response.model.as_str().to_owned(),
                verified_pass: e.episode.all_verifiers_passed(),
                mean_score_bps: e.episode.mean_score_bps(),
                evaluation: e.evaluation,
            })
            .collect(),
        lupo_base_version: eval.proposal.base_version.get(),
        lupo_next_version: eval.proposal.next_version.get(),
        active_policy_version: eval.active_policy_version.get(),
        episodes_analyzed: eval.proposal.episodes_analyzed,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        applied: eval.applied,
        gate_detail,
        arm_stats: eval
            .proposal
            .arm_stats
            .into_iter()
            .map(|s| RouteArmStatsDto {
                route_id: s.route_id.as_str().to_owned(),
                episodes: s.episodes,
                verified_episodes: s.verified_episodes,
                verified_passes: s.verified_passes,
                mean_reward: s.mean_reward,
                mean_cost_micro_usd: (s.total_cost_micro_usd / u128::from(s.episodes.max(1))) as u64,
            })
            .collect(),
        groups: eval.groups.into_iter().map(detailed_group_dto).collect(),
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

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PostReviewPatchRequest {
    diff: String,
    #[serde(default)]
    author: Option<String>,
}

async fn post_review_patch(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<PostReviewPatchRequest>,
) -> Result<Json<PatchReviewReport>, ApiError> {
    let report = pipeline
        .review_patch(&req.diff, req.author)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn get_plethos_synopsis(
    State(pipeline): State<ServicePipeline>,
) -> Json<PlethosSynopsisReport> {
    Json(pipeline.plethos_synopsis())
}

#[derive(Debug, Deserialize)]
struct PlethosEventsQuery {
    #[serde(default = "default_plethos_events_limit")]
    limit: usize,
}

const fn default_plethos_events_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
struct PlethosEventsResponse {
    count: usize,
    events: Vec<PlethosArchiveEvent>,
}

async fn get_plethos_events(
    State(pipeline): State<ServicePipeline>,
    Query(q): Query<PlethosEventsQuery>,
) -> Json<PlethosEventsResponse> {
    let events = pipeline.plethos_list_events(q.limit);
    Json(PlethosEventsResponse {
        count: events.len(),
        events,
    })
}

#[derive(Debug, Serialize)]
struct PlethosArchiveSnapshotResponse {
    archived: Vec<PlethosObjectMeta>,
    synopsis: PlethosSynopsisReport,
}

async fn post_plethos_archive_snapshot(
    State(pipeline): State<ServicePipeline>,
) -> Result<Json<PlethosArchiveSnapshotResponse>, ApiError> {
    let archived = pipeline
        .plethos_archive_live_snapshots()
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(PlethosArchiveSnapshotResponse {
        archived,
        synopsis: pipeline.plethos_synopsis(),
    }))
}

#[derive(Debug, Serialize)]
struct PlethosCachePurgeResponse {
    evicted_entries: usize,
    synopsis: PlethosSynopsisReport,
}

async fn post_plethos_cache_purge(
    State(pipeline): State<ServicePipeline>,
) -> Json<PlethosCachePurgeResponse> {
    let (evicted_entries, synopsis) = pipeline.plethos_purge_hot_cache();
    Json(PlethosCachePurgeResponse {
        evicted_entries,
        synopsis,
    })
}

async fn get_kalos_status(State(pipeline): State<ServicePipeline>) -> Json<KalosStatusSnapshot> {
    Json(pipeline.kalos_status())
}

#[derive(Debug, Serialize)]
struct KalosTypstSampleResponse {
    filename: &'static str,
    format: &'static str,
    content: &'static str,
}

async fn get_kalos_typst_sample() -> Json<KalosTypstSampleResponse> {
    Json(KalosTypstSampleResponse {
        filename: "lupum-routing-brief.typ",
        format: "typst",
        content: builtin_typst_sample_text(),
    })
}

async fn post_kalos_analyze_document(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<KalosDocumentRequest>,
) -> Result<Json<KalosDocumentReport>, ApiError> {
    let report = pipeline
        .analyze_kalos_document(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn post_kalos_analyze_media(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<KalosMediaRequest>,
) -> Result<Json<KalosMediaReport>, ApiError> {
    let report = pipeline
        .analyze_kalos_media(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn get_atlantic_stations(
    State(pipeline): State<ServicePipeline>,
) -> Json<AtlanticFleetSnapshot> {
    Json(pipeline.atlantic_fleet_snapshot())
}

async fn post_atlantic_actuate(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<StationActuateRequest>,
) -> Result<Json<StationActuateOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_actuate(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

async fn post_atlantic_reconcile(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<StationReconcileRequest>,
) -> Result<Json<StationReconcileOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_reconcile(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

async fn post_atlantic_resolve_in_doubt(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<ResolveInDoubtRequest>,
) -> Result<Json<StationActuateOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_resolve_in_doubt(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

async fn post_atlantic_stokes_solve(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<StokesModeRequest>,
) -> Result<Json<StokesModeSolution>, ApiError> {
    let sol = pipeline
        .atlantic_solve_stokes(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(sol))
}

async fn post_atlantic_buoy_replay(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<BuoyReplayRequest>,
) -> Result<Json<BuoyReplayReport>, ApiError> {
    let rep = pipeline
        .atlantic_buoy_replay(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(rep))
}

async fn get_finance_sample() -> Json<FinancialAnalysisRequest> {
    Json(builtin_financial_sample())
}

async fn post_finance_analyze(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<FinancialAnalysisRequest>,
) -> Result<Json<FinancialAnalysisReport>, ApiError> {
    let rep = pipeline
        .finance_analyze(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(rep))
}

async fn get_fabric_topology(
    State(pipeline): State<ServicePipeline>,
) -> Json<FabricTopologySnapshot> {
    Json(pipeline.fabric_topology())
}

async fn post_fabric_route(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<FabricRouteRequest>,
) -> Result<Json<FabricRouteResponse>, ApiError> {
    let res = pipeline
        .fabric_route(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(res))
}

async fn post_fabric_link_status(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<FabricLinkToggleRequest>,
) -> Result<Json<FabricLinkAdvert>, ApiError> {
    let link = pipeline
        .fabric_set_link_status(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(link))
}

async fn post_ci_audit(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<CiAuditRequest>,
) -> Result<Json<CiAuditReport>, ApiError> {
    let rep = pipeline.ci_audit(&req).map_err(ApiError::bad_request)?;
    Ok(Json(rep))
}

async fn get_parliament_status(
    State(pipeline): State<ServicePipeline>,
) -> Json<ParliamentStatusSnapshot> {
    Json(pipeline.parliament_status())
}

async fn post_parliament_proposal(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<CreateProposalRequest>,
) -> Result<Json<ParliamentProposal>, ApiError> {
    let prop = pipeline
        .parliament_create_proposal(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(prop))
}

async fn post_parliament_vote(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<CastVoteRequest>,
) -> Result<Json<ParliamentProposal>, ApiError> {
    let prop = pipeline
        .parliament_cast_vote(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(prop))
}

async fn post_attest_sign(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<AttestSignRequest>,
) -> Result<Json<AttestationEnvelope>, ApiError> {
    let env = pipeline
        .attest_sign(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(env))
}

async fn post_attest_verify(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<AttestVerifyRequest>,
) -> Json<AttestVerifyReport> {
    Json(pipeline.attest_verify(&req))
}

async fn post_attest_sbom(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<SbomRequest>,
) -> Result<Json<SbomDocument>, ApiError> {
    let doc = pipeline
        .attest_sbom(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(doc))
}

async fn get_data_sample() -> Json<TabularAnalyzeRequest> {
    Json(builtin_tabular_sample())
}

async fn post_data_analyze(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<TabularAnalyzeRequest>,
) -> Result<Json<TabularAnalyzeReport>, ApiError> {
    let report = pipeline
        .tabular_analyze(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn get_search_stats(
    State(pipeline): State<ServicePipeline>,
) -> Json<SearchStatsSnapshot> {
    Json(pipeline.search_stats())
}

async fn post_search_index(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<SearchIndexRequest>,
) -> Result<Json<SearchIndexOutcome>, ApiError> {
    let outcome = pipeline
        .search_index(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

async fn post_search_query(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<SearchQueryRequest>,
) -> Result<Json<SearchQueryResponse>, ApiError> {
    let res = pipeline
        .search_query(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(res))
}

async fn post_ops_slo_evaluate(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<SloEvaluateRequest>,
) -> Result<Json<SloEvaluateReport>, ApiError> {
    let report = pipeline
        .ops_evaluate_slo(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

async fn post_ops_chaos_drill(
    State(pipeline): State<ServicePipeline>,
    Json(req): Json<ChaosDrillRequest>,
) -> Json<ChaosDrillReport> {
    Json(pipeline.ops_run_chaos_drill(&req))
}

#[derive(Debug, Deserialize)]
struct S3ListQuery {
    #[serde(default)]
    prefix: String,
    #[serde(default = "default_s3_max_keys", rename = "max-keys")]
    max_keys: usize,
    #[serde(default)]
    format: Option<String>,
}

const fn default_s3_max_keys() -> usize {
    100
}

fn wants_json(headers: &HeaderMap, format_param: Option<&str>) -> bool {
    if format_param.is_some_and(|f| f.eq_ignore_ascii_case("json")) {
        return true;
    }
    headers
        .get(ACCEPT)
        .and_then(|v| v.to_str().ok())
        .is_some_and(|s| s.contains("application/json"))
}

async fn get_s3_buckets(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    Query(q): Query<S3ListQuery>,
) -> Response {
    let synopsis = pipeline.plethos_synopsis();
    if wants_json(&headers, q.format.as_deref()) {
        return Json(synopsis).into_response();
    }
    let xml = render_list_buckets_xml(&synopsis.station_id, &synopsis.buckets);
    (
        StatusCode::OK,
        [(CONTENT_TYPE, "application/xml; charset=utf-8")],
        xml,
    )
        .into_response()
}

async fn get_s3_list_objects(
    State(pipeline): State<ServicePipeline>,
    Path(bucket): Path<String>,
    headers: HeaderMap,
    Query(q): Query<S3ListQuery>,
) -> Result<Response, ApiError> {
    let list = pipeline
        .plethos_list_objects(&bucket, &q.prefix, q.max_keys)
        .map_err(|detail| ApiError {
            status: StatusCode::NOT_FOUND,
            code: "s3_no_such_bucket",
            detail,
            governance: None,
        })?;
    if wants_json(&headers, q.format.as_deref()) {
        return Ok(Json(list).into_response());
    }
    let xml = render_list_objects_v2_xml(&list);
    Ok((
        StatusCode::OK,
        [(CONTENT_TYPE, "application/xml; charset=utf-8")],
        xml,
    )
        .into_response())
}

fn attach_s3_headers(headers: &mut HeaderMap, meta: &PlethosObjectMeta, synopsis_sha256: &str) {
    if let Ok(v) = HeaderValue::from_str(&meta.content_type) {
        headers.insert(CONTENT_TYPE, v);
    }
    if let Ok(v) = HeaderValue::from_str(&meta.etag) {
        headers.insert(ETAG, v);
    }
    if let Ok(v) = HeaderValue::from_str(&meta.version_id) {
        headers.insert(HeaderName::from_static("x-amz-version-id"), v);
    }
    if let Ok(v) = HeaderValue::from_str(&meta.capability_token) {
        headers.insert(HeaderName::from_static("x-plethos-capability-token"), v);
    }
    if let Ok(v) = HeaderValue::from_str(synopsis_sha256) {
        headers.insert(HeaderName::from_static("x-plethos-synopsis-sha256"), v);
    }
    if let Ok(v) = HeaderValue::from_str(&meta.classification) {
        headers.insert(HeaderName::from_static("x-lupum-classification"), v);
    }
}

async fn put_s3_object(
    State(pipeline): State<ServicePipeline>,
    Path((bucket, key)): Path<(String, String)>,
    req_headers: HeaderMap,
    body: Bytes,
) -> Result<Response, ApiError> {
    let content_type = req_headers
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("application/octet-stream");
    let classification = req_headers
        .get("x-lupum-classification")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("internal");
    let (meta, synopsis_sha256, r2_sync) = pipeline
        .plethos_put_object(&bucket, &key, content_type, classification, body.to_vec())
        .await
        .map_err(ApiError::bad_request)?;
    let mut resp = Json(serde_json::json!({
        "object": meta,
        "synopsis_sha256": synopsis_sha256,
        "r2_sync": r2_sync,
    }))
    .into_response();
    attach_s3_headers(resp.headers_mut(), &meta, &synopsis_sha256);
    resp.headers_mut().insert(
        HeaderName::from_static("x-lupum-r2-sync"),
        HeaderValue::from_static(r2_sync),
    );
    resp.headers_mut().insert(
        CONTENT_TYPE,
        HeaderValue::from_static("application/json"),
    );
    Ok(resp)
}

fn attach_cache_headers(headers: &mut HeaderMap, meta: &PlethosObjectMeta, outcome: crate::plethos::CacheOutcome, ttl_secs: u64) {
    headers.insert(
        HeaderName::from_static("x-lupum-cache"),
        HeaderValue::from_static(outcome.as_header_value()),
    );
    let cc = if meta.classification == "restricted" || meta.classification == "confidential" {
        "private, no-store".to_owned()
    } else {
        format!("public, max-age={ttl_secs}")
    };
    if let Ok(v) = HeaderValue::from_str(&cc) {
        headers.insert(CACHE_CONTROL, v);
    }
}

async fn get_s3_object(
    State(pipeline): State<ServicePipeline>,
    Path((bucket, key)): Path<(String, String)>,
) -> Result<Response, ApiError> {
    let (obj, outcome, synopsis_sha256, ttl_secs) = pipeline
        .plethos_get_object(&bucket, &key)
        .await
        .ok_or_else(|| ApiError {
            status: StatusCode::NOT_FOUND,
            code: "s3_no_such_key",
            detail: format!("object `{bucket}/{key}` not found"),
            governance: None,
        })?;
    let mut resp = (StatusCode::OK, obj.bytes).into_response();
    attach_s3_headers(resp.headers_mut(), &obj.meta, &synopsis_sha256);
    attach_cache_headers(resp.headers_mut(), &obj.meta, outcome, ttl_secs);
    Ok(resp)
}

async fn head_s3_object(
    State(pipeline): State<ServicePipeline>,
    Path((bucket, key)): Path<(String, String)>,
) -> Result<Response, ApiError> {
    let (obj, outcome, synopsis_sha256, ttl_secs) = pipeline
        .plethos_get_object(&bucket, &key)
        .await
        .ok_or_else(|| ApiError {
            status: StatusCode::NOT_FOUND,
            code: "s3_no_such_key",
            detail: format!("object `{bucket}/{key}` not found"),
            governance: None,
        })?;
    let mut resp = StatusCode::OK.into_response();
    attach_s3_headers(resp.headers_mut(), &obj.meta, &synopsis_sha256);
    attach_cache_headers(resp.headers_mut(), &obj.meta, outcome, ttl_secs);
    if let Ok(v) = HeaderValue::from_str(&obj.meta.size_bytes.to_string()) {
        resp.headers_mut().insert(CONTENT_LENGTH, v);
    }
    Ok(resp)
}

async fn delete_s3_object(
    State(pipeline): State<ServicePipeline>,
    Path((bucket, key)): Path<(String, String)>,
) -> Result<StatusCode, ApiError> {
    let deleted = pipeline
        .plethos_delete_object(&bucket, &key)
        .await
        .map_err(ApiError::bad_request)?;
    if deleted {
        Ok(StatusCode::NO_CONTENT)
    } else {
        Err(ApiError {
            status: StatusCode::NOT_FOUND,
            code: "s3_no_such_key",
            detail: format!("object `{bucket}/{key}` not found"),
            governance: None,
        })
    }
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
    let initial = tokio_stream::once(Ok(Event::default().comment(format!(
        "connected subscriber={}",
        sub_id.get()
    ))));
    let stream = initial.chain(BroadcastStream::new(rx).map(move |item| {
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
    }));
    Ok(Sse::new(stream).keep_alive(KeepAlive::new().interval(Duration::from_secs(15))))
}
