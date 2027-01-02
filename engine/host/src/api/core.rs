//! Core gateway endpoints: routing, autopilot, episodes, log, optimizer, Wolfgang, diagnostics, metrics, and SSE stream.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::task::{Context, Poll};
use std::time::Duration;

use axum::Json;
use axum::extract::State;
use axum::http::header::{CACHE_CONTROL, CONTENT_TYPE, ETAG};
use axum::http::{HeaderMap, HeaderName, HeaderValue, StatusCode};
use axum::response::sse::{Event, KeepAlive, Sse};
use axum::response::{IntoResponse, Response};
use loopem::{AutopilotConfig, AutopilotState, CampaignLimits, CampaignRefusal, EscalationKind};
use loup::{
    ChatRequest, EpisodeRecord, ModelMessage, Offset, RequestId, Role, RouteTarget, SessionId,
    SubscriberId, ValidatedName,
};
use lupo::evaluate_episode_groups;
use serde::{Deserialize, Serialize};
use tokio_stream::wrappers::BroadcastStream;
use tokio_stream::wrappers::errors::BroadcastStreamRecvError;

use super::{
    ApiError, BilledAttemptDetail, DetailedGroupAdvantageDto, EpisodeDto, GateFindingCounts,
    GateOutcome, GateVerdict, LupumJson, LupumPath, LupumQuery, POLICY_ETAG_HEADER,
    PolicyEvaluationDto, PolicyMutationResponse, ReconcileHint, VerifierSignalDto,
    attach_policy_etag_headers, detailed_group_dto, parse_names, parse_optional_name, parse_role,
    policy_etag_header, policy_representation_etag_header, resolve_expected_policy_version,
    routes_representation_etag_header,
};
use crate::diagnostics::{
    CheckStatus, DiagnosticCheck, NetworkDiagnosticsSnapshot, RouteProbeReport, RouteProbeRequest,
    build_network_diagnostics_with_governance, run_route_probe_with_ledger,
};
use crate::eval::{EvalSuiteRequest, resolve_cost_ceiling};
use crate::mcp::{McpResponse, WireMcpRequest, handle_mcp_wire_request};
use crate::pipeline::{
    AllocatedRequestId, AnalyticsSnapshot, AutopilotRunRequest, CampaignAsk, CampaignError,
    CampaignStatus, EpisodeQuery, PendingBillingSessionView, PipelineError, PipelineEvent,
    PolicyHistoryRecord, PolicyRouteSnapshot, RolloutCohortRequest, RouteCircuitStatus, RoutePatch,
    RouteTelemetryView, ServicePipeline, halted_status,
};
use crate::polis::PolisGovernanceReport;
use crate::provider::{
    CompletionOptions, ResponseFormat, StreamDelta, ToolCall, ToolChoice, ToolDefinition,
};
use crate::tools::{
    AgentRunReport, AgentRunRequest, DEFAULT_AGENT_MAX_STEPS, DEFAULT_AGENT_MAX_TOOL_CALLS,
    ToolDescriptor,
};
use crate::verifier::{
    INLINE_VERIFIER_KINDS, InlineVerifierSpec, VerifierDescriptor, VerifyRule, split_verify_rules,
};
use crate::wolfgang::{
    FindingCategory, SecurityAction, SecurityReport, WolfgangConfig, WolfgangInspector,
};

#[derive(Debug, Serialize)]
pub(super) struct HealthResponse {
    status: &'static str,
    epoch: u64,
    committed_offset: u64,
    policy_version: u64,
}

pub(super) async fn healthz(State(pipeline): State<ServicePipeline>) -> Json<HealthResponse> {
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
pub(super) struct MessageDto {
    role: String,
    content: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMessagesRequest {
    #[serde(default)]
    session_id: Option<u64>,
    #[serde(default)]
    session: Option<String>,
    #[serde(default)]
    request_id: Option<u64>,
    #[serde(default)]
    idempotency_key: Option<String>,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default)]
    model: Option<String>,
    #[serde(default)]
    system: Option<String>,
    #[serde(default)]
    prompt: Option<String>,
    #[serde(default)]
    messages: Vec<MessageDto>,
    #[serde(default = "default_max_output_tokens")]
    max_output_tokens: u32,
    #[serde(default)]
    max_cost_micro_usd: Option<u64>,
    #[serde(default)]
    max_cost_usd: Option<f64>,
    #[serde(default)]
    routing_seed: Option<u64>,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verify: Vec<VerifyRule>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default)]
    inline_verifiers: Vec<InlineVerifierSpec>,
    #[serde(default)]
    temperature: Option<f64>,
    #[serde(default)]
    top_p: Option<f64>,
    #[serde(default)]
    stop: Vec<String>,
    #[serde(default)]
    tools: Vec<ToolDefinition>,
    #[serde(default)]
    tool_choice: Option<ToolChoice>,
    #[serde(default)]
    response_format: Option<ResponseFormat>,
    #[serde(default)]
    polis_thread_id: Option<u64>,
    #[serde(default)]
    spoor_floor: Option<SpoorFloorDto>,
}

pub(super) const fn default_max_output_tokens() -> u32 {
    1_024
}

#[derive(Debug, Serialize)]
pub(super) struct PostMessagesResponse {
    deduplicated: bool,
    finish_reason: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tool_calls: Vec<ToolCall>,
    episode: EpisodeDto,
    #[serde(skip_serializing_if = "Option::is_none")]
    polis_governance: Option<PolisGovernanceReport>,
    spoor_trail: crate::tools::AgentSpoorSnapshot,
    spoor_rises: u32,
}

fn assemble_messages(
    system: Option<String>,
    prompt: Option<String>,
    raw_messages: Vec<MessageDto>,
) -> Result<Vec<ModelMessage>, ApiError> {
    let mut messages = Vec::with_capacity(
        raw_messages.len() + usize::from(system.is_some()) + usize::from(prompt.is_some()),
    );
    if let Some(sys) = system
        && !sys.is_empty()
    {
        messages.push(ModelMessage::new(Role::System, sys));
    }
    for m in raw_messages {
        messages.push(ModelMessage::new(parse_role(&m.role)?, m.content));
    }
    if let Some(p) = prompt {
        if p.is_empty() {
            return Err(ApiError::bad_request("prompt must not be empty"));
        }
        messages.push(ModelMessage::new(Role::User, p));
    }
    if messages.is_empty() {
        return Err(ApiError::bad_request(
            "provide at least one message in `messages` or a non-empty `prompt`",
        ));
    }
    Ok(messages)
}

const MAX_GATEWAY_KEY_BYTES: usize = 256;
const ANONYMOUS_OPENAI_SESSION_ID: SessionId = SessionId(0x4F41_4900_0000_0001);

fn validate_optional_raw_key<'a>(
    field: &str,
    raw: Option<&'a str>,
) -> Result<Option<&'a str>, ApiError> {
    let Some(raw) = raw else {
        return Ok(None);
    };
    if raw.is_empty() {
        return Ok(None);
    }
    if raw.len() > MAX_GATEWAY_KEY_BYTES {
        return Err(ApiError::bad_request(format!(
            "{field} must be <= {MAX_GATEWAY_KEY_BYTES} bytes"
        )));
    }
    if raw.chars().any(char::is_control) {
        return Err(ApiError::bad_request(format!(
            "{field} must not contain control characters"
        )));
    }
    if raw != raw.trim() {
        return Err(ApiError::bad_request(format!(
            "{field} must not have leading or trailing whitespace"
        )));
    }
    Ok(Some(raw))
}

fn single_header_raw_key<'a>(
    headers: &'a HeaderMap,
    name: &str,
) -> Result<Option<&'a str>, ApiError> {
    let mut vals = headers.get_all(name).iter();
    let Some(first) = vals.next() else {
        return Ok(None);
    };
    if vals.next().is_some() {
        return Err(ApiError::bad_request(format!(
            "duplicate {name} header is not permitted"
        )));
    }
    let raw = first
        .to_str()
        .map_err(|_| ApiError::bad_request(format!("{name} header must be visible ASCII")))?;
    validate_optional_raw_key(name, Some(raw))
}

fn fnv1a_u64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

fn resolve_session_id(
    pipeline: &ServicePipeline,
    session_id: Option<u64>,
    session_label: Option<&str>,
) -> Result<SessionId, ApiError> {
    let validated_label = validate_optional_raw_key("session", session_label)?;
    if let Some(id) = session_id {
        Ok(SessionId(id))
    } else if let Some(label) = validated_label {
        Ok(SessionId(fnv1a_u64(label.as_bytes())))
    } else {
        Ok(pipeline.allocate_session_id())
    }
}

fn resolve_request_id(
    pipeline: &ServicePipeline,
    session: SessionId,
    request_id: Option<u64>,
    body_idempotency_key: Option<&str>,
    headers: &HeaderMap,
) -> Result<(RequestId, Option<AllocatedRequestId>), ApiError> {
    let body_key = validate_optional_raw_key("idempotency_key", body_idempotency_key)?;
    let header_key = single_header_raw_key(headers, "idempotency-key")?;
    if let (Some(b), Some(h)) = (body_key, header_key)
        && b != h
    {
        return Err(ApiError::bad_request(
            "conflicting idempotency_key in body and idempotency-key header",
        ));
    }
    if let Some(id) = request_id {
        return Ok((RequestId(id), None));
    }
    if let Some(key) = body_key.or(header_key) {
        return Ok((RequestId(fnv1a_u64(key.as_bytes())), None));
    }
    let lease = pipeline.allocate_single_lease(session)?;
    let id = lease.id();
    Ok((id, Some(lease)))
}

fn attach_episode_headers(resp: &mut Response, ep: &loup::EpisodeRecord) {
    let headers = resp.headers_mut();
    if let Ok(val) = HeaderValue::from_str(&ep.episode_id.get().to_string()) {
        headers.insert(HeaderName::from_static("x-lupum-episode-id"), val);
    }
    if let Ok(val) = HeaderValue::from_str(ep.route_id.as_str()) {
        headers.insert(HeaderName::from_static("x-lupum-route-id"), val);
    }
    if let Ok(val) = HeaderValue::from_str(&ep.policy_version.get().to_string()) {
        headers.insert(HeaderName::from_static("x-lupum-policy-version"), val);
    }
    headers.insert(
        HeaderName::from_static("x-lupum-verified"),
        HeaderValue::from_static(if ep.all_verifiers_passed() {
            "true"
        } else {
            "false"
        }),
    );
}

fn attach_spoor_headers(resp: &mut Response, trail: &crate::tools::AgentSpoorSnapshot) {
    let headers = resp.headers_mut();
    headers.insert(
        HeaderName::from_static("x-lupum-spoor-confidentiality"),
        HeaderValue::from_static(trail.confidentiality_str()),
    );
    headers.insert(
        HeaderName::from_static("x-lupum-spoor-integrity"),
        HeaderValue::from_static(trail.integrity.as_str()),
    );
    if !trail.sources.is_empty() {
        let joined = trail
            .sources
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        if let Ok(val) = HeaderValue::from_str(&joined) {
            headers.insert(HeaderName::from_static("x-lupum-spoor-sources"), val);
        }
    }
}

pub(super) fn single_ascii_header<'a>(
    headers: &'a HeaderMap,
    name: &'static str,
) -> Result<Option<&'a str>, ApiError> {
    let mut all = headers.get_all(name).iter();
    let Some(first) = all.next() else {
        return Ok(None);
    };
    if all.next().is_some() {
        return Err(ApiError::bad_request(format!(
            "multiple {name} headers are not supported"
        )));
    }
    let text = first
        .to_str()
        .map_err(|_| ApiError::bad_request(format!("{name} header must be valid ASCII")))?;
    Ok(Some(text))
}

fn parse_spoor_floor_headers(headers: &HeaderMap) -> Result<Option<wolves::Spoor>, ApiError> {
    let raw_conf = single_ascii_header(headers, "x-lupum-spoor-confidentiality")?;
    let raw_int = single_ascii_header(headers, "x-lupum-spoor-integrity")?;
    let raw_src = single_ascii_header(headers, "x-lupum-spoor-sources")?;
    if raw_conf.is_none() && raw_int.is_none() && raw_src.is_none() {
        return Ok(None);
    }
    let confidentiality = match raw_conf {
        Some(raw) => match raw.trim().to_ascii_lowercase().as_str() {
            "public" => wolves::DataClassification::Public,
            "internal" => wolves::DataClassification::Internal,
            "confidential" => wolves::DataClassification::Confidential,
            "restricted" => wolves::DataClassification::Restricted,
            _ => {
                return Err(ApiError::bad_request(
                    "x-lupum-spoor-confidentiality must be one of: public, internal, confidential, restricted",
                ));
            }
        },
        None => wolves::DataClassification::Public,
    };
    let integrity = match raw_int {
        Some(raw) => match raw.trim().to_ascii_lowercase().as_str() {
            "trusted" => wolves::Integrity::Trusted,
            "untrusted" => wolves::Integrity::Untrusted,
            _ => {
                return Err(ApiError::bad_request(
                    "x-lupum-spoor-integrity must be one of: trusted, untrusted",
                ));
            }
        },
        None => wolves::Integrity::Trusted,
    };
    let mut sources = wolves::SourceSet::EMPTY;
    if let Some(raw) = raw_src {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            for part in trimmed.split(',') {
                let token = part.trim();
                let idx: u8 = token.parse().map_err(|_| {
                    ApiError::bad_request(
                        "x-lupum-spoor-sources must be comma-separated integers in 0..128",
                    )
                })?;
                let source = wolves::SourceId::new(idx).ok_or_else(|| {
                    ApiError::bad_request("x-lupum-spoor-sources entries must be in 0..128")
                })?;
                sources = sources.with(source);
            }
        }
    }
    Ok(Some(wolves::Spoor::new(
        confidentiality,
        integrity,
        sources,
    )))
}

fn resolve_spoor_floor(
    headers: &HeaderMap,
    body_floor: Option<&SpoorFloorDto>,
) -> Result<Option<wolves::Spoor>, ApiError> {
    let header_floor = parse_spoor_floor_headers(headers)?;
    let body_spoor = body_floor.map(SpoorFloorDto::try_into_spoor).transpose()?;
    Ok(match (header_floor, body_spoor) {
        (Some(h), Some(b)) => Some(h.join(b)),
        (Some(h), None) => Some(h),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    })
}

pub(super) async fn post_messages(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<PostMessagesRequest>,
) -> Result<Response, ApiError> {
    if body.max_output_tokens == 0 {
        return Err(ApiError::bad_request("max_output_tokens must be >= 1"));
    }
    let spoor_floor = resolve_spoor_floor(&headers, body.spoor_floor.as_ref())?;
    let messages = assemble_messages(body.system, body.prompt, body.messages)?;
    let hint_raw = body.route_hint.as_deref().or(body.model.as_deref());
    let route_hint = match hint_raw {
        Some(hint) => ServicePipeline::normalize_route_hint(hint)?,
        None => None,
    };
    let max_cost_micro_usd = resolve_cost_ceiling(body.max_cost_micro_usd, body.max_cost_usd)
        .map_err(ApiError::bad_request)?;
    let task_group = parse_optional_name(body.task_group)?;
    let (mut verifiers, mut inline_verifiers) =
        split_verify_rules(body.verify).map_err(ApiError::bad_request)?;
    for id in parse_names(body.verifiers)? {
        if !verifiers.contains(&id) {
            verifiers.push(id);
        }
    }
    inline_verifiers.extend(body.inline_verifiers);
    let options = CompletionOptions {
        temperature: body.temperature,
        top_p: body.top_p,
        stop: body.stop,
        tools: body.tools,
        tool_choice: body.tool_choice,
        response_format: body.response_format,
    };
    options.validate().map_err(ApiError::bad_request)?;
    let session = resolve_session_id(&pipeline, body.session_id, body.session.as_deref())?;
    let (request_id, req_lease) = resolve_request_id(
        &pipeline,
        session,
        body.request_id,
        body.idempotency_key.as_deref(),
        &headers,
    )?;
    let prompt_tokens_upper_bound =
        loup::RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
    let request = ChatRequest {
        session,
        request_id,
        route_hint,
        messages,
        max_output_tokens: body.max_output_tokens,
        max_cost_micro_usd,
        routing_seed: body
            .routing_seed
            .unwrap_or_else(|| pipeline.default_routing_seed(session, request_id)),
        task_group,
        prompt_tokens_upper_bound,
    };
    let (outcome, polis_governance) = pipeline
        .execute_message_with_options_leased_with_spoor(
            request,
            req_lease.as_ref(),
            &verifiers,
            &inline_verifiers,
            &options,
            body.polis_thread_id,
            spoor_floor,
        )
        .await?;
    let spoor_trail = outcome.spoor_trail;
    let spoor_rises = outcome.spoor_rises;
    let mut resp = Json(PostMessagesResponse {
        deduplicated: outcome.deduplicated,
        finish_reason: outcome.finish_reason,
        tool_calls: outcome.tool_calls,
        episode: EpisodeDto::from_with_spoor(
            &pipeline,
            &outcome.episode,
            outcome.committed_spoor.as_ref(),
        ),
        polis_governance,
        spoor_trail: spoor_trail.clone(),
        spoor_rises,
    })
    .into_response();
    attach_episode_headers(&mut resp, &outcome.episode);
    attach_spoor_headers(&mut resp, &spoor_trail);
    Ok(resp)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostRolloutsRequest {
    #[serde(default)]
    session_id: Option<u64>,
    #[serde(default)]
    session: Option<String>,
    #[serde(default)]
    system: Option<String>,
    #[serde(default)]
    prompt: Option<String>,
    #[serde(default)]
    messages: Vec<MessageDto>,
    #[serde(default = "default_rollout_samples")]
    samples: u32,
    #[serde(default)]
    routes: Vec<String>,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verify: Vec<VerifyRule>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default)]
    inline_verifiers: Vec<InlineVerifierSpec>,
    #[serde(default = "default_max_output_tokens")]
    max_output_tokens: u32,
    #[serde(default)]
    max_cost_micro_usd: Option<u64>,
    #[serde(default)]
    max_cost_usd: Option<f64>,
    #[serde(default)]
    base_seed: u64,
    #[serde(default = "default_rollout_concurrency")]
    concurrency: usize,
    #[serde(default)]
    auto_promote: bool,
    #[serde(default)]
    expected_policy_version: Option<u64>,
    #[serde(default)]
    spoor_floor: Option<SpoorFloorDto>,
}

const fn default_rollout_samples() -> u32 {
    4
}

const fn default_rollout_concurrency() -> usize {
    4
}

#[derive(Debug, Serialize)]
pub(super) struct PostRolloutsResponse {
    task_group: String,
    session_id: u64,
    samples_executed: usize,
    best_episode: EpisodeDto,
    episodes: Vec<EpisodeDto>,
    #[serde(skip_serializing_if = "Option::is_none")]
    group_advantages: Option<DetailedGroupAdvantageDto>,
    #[serde(skip_serializing_if = "Option::is_none")]
    optimizer_evaluation: Option<PolicyEvaluationDto>,
    spoor_trail: crate::tools::AgentSpoorSnapshot,
    spoor_rises: u32,
}

pub(super) async fn post_rollouts(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<PostRolloutsRequest>,
) -> Result<Response, ApiError> {
    let expected_policy_version =
        resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    let spoor_floor = resolve_spoor_floor(&headers, body.spoor_floor.as_ref())?;
    let messages = assemble_messages(body.system, body.prompt, body.messages)?;
    let session = if body.session_id.is_some() || body.session.is_some() {
        Some(resolve_session_id(
            &pipeline,
            body.session_id,
            body.session.as_deref(),
        )?)
    } else {
        None
    };
    let task_group = parse_optional_name(body.task_group)?;
    let (mut selected_verifiers, mut inline_verifiers) =
        split_verify_rules(body.verify).map_err(ApiError::bad_request)?;
    for id in parse_names(body.verifiers)? {
        if !selected_verifiers.contains(&id) {
            selected_verifiers.push(id);
        }
    }
    inline_verifiers.extend(body.inline_verifiers);
    let max_cost_micro_usd = resolve_cost_ceiling(body.max_cost_micro_usd, body.max_cost_usd)
        .map_err(ApiError::bad_request)?;
    let report = pipeline
        .run_rollouts(RolloutCohortRequest {
            session,
            messages,
            samples: body.samples,
            routes: body.routes,
            task_group,
            selected_verifiers,
            inline_verifiers,
            max_output_tokens: body.max_output_tokens,
            max_cost_micro_usd,
            base_seed: body.base_seed,
            concurrency: body.concurrency,
            auto_promote: body.auto_promote,
            expected_policy_version,
            spoor_floor,
        })
        .await?;
    let best_raw = report.best_episode.clone();
    let spoor_trail = report.spoor_trail;
    let spoor_rises = report.spoor_rises;
    let episodes: Vec<EpisodeDto> = report
        .episodes
        .iter()
        .zip(report.episode_spoor.iter())
        .map(|(ep, spoor)| EpisodeDto::from_with_spoor(&pipeline, ep, spoor.as_ref()))
        .collect();
    let optimizer_evaluation = report.optimizer_evaluation.map(PolicyEvaluationDto::from);
    // Derive ETag solely from the policy snapshot actually represented by this rollout
    // response: optimizer active version if evaluated, or the cohort's single shared
    // policy version. Omit ETag when a concurrent mutation split the cohort across versions.
    let etag_version = optimizer_evaluation
        .as_ref()
        .map(|ev| ev.active_policy_version)
        .or_else(|| {
            let first = report.episodes.first()?.policy_version.get();
            report
                .episodes
                .iter()
                .all(|ep| ep.policy_version.get() == first)
                .then_some(first)
        });
    let mut resp = Json(PostRolloutsResponse {
        task_group: report.task_group,
        session_id: report.session.get(),
        samples_executed: episodes.len(),
        best_episode: EpisodeDto::from_with_spoor(
            &pipeline,
            &report.best_episode,
            report.best_episode_spoor.as_ref(),
        ),
        episodes,
        group_advantages: report.group_advantages.map(detailed_group_dto),
        optimizer_evaluation,
        spoor_trail: spoor_trail.clone(),
        spoor_rises,
    })
    .into_response();
    attach_episode_headers(&mut resp, &best_raw);
    attach_spoor_headers(&mut resp, &spoor_trail);
    if let Some(ver) = etag_version {
        attach_policy_etag_headers(&mut resp, ver);
    }
    Ok(resp)
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct OpenAiLupumOptions {
    #[serde(default)]
    session_id: Option<u64>,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verify: Vec<VerifyRule>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default)]
    inline_verifiers: Vec<InlineVerifierSpec>,
    #[serde(default)]
    max_cost_micro_usd: Option<u64>,
    #[serde(default)]
    max_cost_usd: Option<f64>,
    #[serde(default)]
    polis_thread_id: Option<u64>,
    #[serde(default)]
    spoor_floor: Option<SpoorFloorDto>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
pub(super) enum OpenAiToolInput {
    /// Standard OpenAI `{ "type": "function", "function": { "name", "description", "parameters" } }`.
    Wrapped {
        #[serde(rename = "type")]
        _kind: String,
        function: ToolDefinition,
    },
    /// Flat `{ "name", "description", "parameters" }` shorthand.
    Flat(ToolDefinition),
}

impl OpenAiToolInput {
    fn into_definition(self) -> ToolDefinition {
        match self {
            Self::Wrapped { function, .. } | Self::Flat(function) => function,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
pub(super) enum OpenAiStopInput {
    Single(String),
    Multiple(Vec<String>),
}

impl OpenAiStopInput {
    fn into_vec(self) -> Vec<String> {
        match self {
            Self::Single(s) => vec![s],
            Self::Multiple(v) => v,
        }
    }
}

#[derive(Debug, Deserialize)]
pub(super) struct OpenAiChatCompletionsRequest {
    model: String,
    messages: Vec<MessageDto>,
    #[serde(default)]
    max_tokens: Option<u32>,
    #[serde(default)]
    max_completion_tokens: Option<u32>,
    #[serde(default)]
    temperature: Option<f64>,
    #[serde(default)]
    top_p: Option<f64>,
    #[serde(default)]
    stop: Option<OpenAiStopInput>,
    #[serde(default)]
    tools: Vec<OpenAiToolInput>,
    #[serde(default)]
    tool_choice: Option<ToolChoice>,
    #[serde(default)]
    response_format: Option<ResponseFormat>,
    #[serde(default)]
    seed: Option<u64>,
    #[serde(default)]
    user: Option<String>,
    #[serde(default)]
    stream: bool,
    #[serde(default)]
    lupum: Option<OpenAiLupumOptions>,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct OpenAiToolCallFunctionDto {
    name: String,
    arguments: String,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct OpenAiToolCallDto {
    id: String,
    #[serde(rename = "type")]
    kind: &'static str,
    function: OpenAiToolCallFunctionDto,
}

#[derive(Debug, Serialize)]
pub(super) struct OpenAiChatChoiceMessage {
    role: &'static str,
    content: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_calls: Option<Vec<OpenAiToolCallDto>>,
}

#[derive(Debug, Serialize)]
pub(super) struct OpenAiChatChoice {
    index: usize,
    message: OpenAiChatChoiceMessage,
    finish_reason: String,
}

#[derive(Debug, Serialize)]
pub(super) struct OpenAiChatUsage {
    prompt_tokens: u64,
    completion_tokens: u64,
    total_tokens: u64,
}

#[derive(Debug, Serialize)]
pub(super) struct OpenAiLupumMetadata {
    episode_id: u64,
    route_id: String,
    provider: String,
    policy_version: u64,
    verified_pass: bool,
    mean_score_bps: i32,
    cost_micro_usd: u64,
    latency_us: u64,
    total_work: u64,
    verifiers: Vec<VerifierSignalDto>,
    deduplicated: bool,
    usage_measured: bool,
    spoor_trail: crate::tools::AgentSpoorSnapshot,
    spoor_rises: u32,
}

fn openai_lupum_metadata(
    pipeline: &ServicePipeline,
    ep: &EpisodeRecord,
    deduplicated: bool,
    usage_measured: bool,
    spoor_trail: crate::tools::AgentSpoorSnapshot,
    spoor_rises: u32,
) -> OpenAiLupumMetadata {
    OpenAiLupumMetadata {
        episode_id: ep.episode_id.get(),
        route_id: ep.route_id.as_str().to_owned(),
        provider: ep.response.provider.as_str().to_owned(),
        policy_version: ep.policy_version.get(),
        verified_pass: ep.all_verifiers_passed(),
        mean_score_bps: ep.mean_score_bps(),
        cost_micro_usd: ep.cost_micro_usd,
        latency_us: ep.response.latency_us,
        total_work: ep.total_work(),
        verifiers: ep
            .verifiers
            .iter()
            .map(|v| VerifierSignalDto {
                verifier_id: super::sanitize_verifier_id(Some(pipeline), v.verifier_id.as_str()),
                passed: v.passed,
                score_bps: v.score_bps(),
                cost_work: v.cost_work,
                detail: super::sanitize_verifier_detail(Some(pipeline), &v.detail),
            })
            .collect(),
        deduplicated,
        usage_measured,
        spoor_trail,
        spoor_rises,
    }
}

#[derive(Debug, Serialize)]
pub(super) struct OpenAiChatCompletionsResponse {
    id: String,
    object: &'static str,
    created: u64,
    model: String,
    choices: Vec<OpenAiChatChoice>,
    usage: OpenAiChatUsage,
    lupum: OpenAiLupumMetadata,
}

#[derive(Debug, Serialize)]
struct OpenAiChunkToolCallDelta {
    index: usize,
    id: String,
    #[serde(rename = "type")]
    kind: &'static str,
    function: OpenAiToolCallFunctionDto,
}

#[derive(Debug, Serialize)]
struct OpenAiChunkDelta {
    #[serde(skip_serializing_if = "Option::is_none")]
    role: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    content: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_calls: Option<Vec<OpenAiChunkToolCallDelta>>,
}

#[derive(Debug, Serialize)]
struct OpenAiChunkChoice {
    index: usize,
    delta: OpenAiChunkDelta,
    finish_reason: Option<String>,
}

#[derive(Debug, Serialize)]
struct OpenAiChatCompletionChunk {
    id: String,
    object: &'static str,
    created: u64,
    model: String,
    choices: Vec<OpenAiChunkChoice>,
    #[serde(skip_serializing_if = "Option::is_none")]
    usage: Option<OpenAiChatUsage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lupum: Option<OpenAiLupumMetadata>,
}

pub(super) async fn post_chat_completions(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<OpenAiChatCompletionsRequest>,
) -> Result<Response, ApiError> {
    if body.messages.is_empty() {
        return Err(ApiError::bad_request("messages must not be empty"));
    }
    let max_output_tokens = body
        .max_completion_tokens
        .or(body.max_tokens)
        .unwrap_or_else(default_max_output_tokens);
    if max_output_tokens == 0 {
        return Err(ApiError::bad_request("max_tokens must be >= 1"));
    }

    let messages: Vec<ModelMessage> = body
        .messages
        .into_iter()
        .map(|m| Ok(ModelMessage::new(parse_role(&m.role)?, m.content)))
        .collect::<Result<Vec<_>, ApiError>>()?;

    let opts = body.lupum.unwrap_or_default();
    let spoor_floor = resolve_spoor_floor(&headers, opts.spoor_floor.as_ref())?;

    let header_session = single_header_raw_key(&headers, "x-lupum-session")?;
    let header_session_id = match header_session {
        Some(raw) => Some(
            raw.parse::<u64>()
                .map_err(|_| ApiError::bad_request("x-lupum-session must be a u64"))?,
        ),
        None => None,
    };
    if let (Some(h), Some(b)) = (header_session_id, opts.session_id)
        && h != b
    {
        return Err(ApiError::bad_request(
            "conflicting x-lupum-session header and lupum.session_id",
        ));
    }
    let validated_user = validate_optional_raw_key("user", body.user.as_deref())?;
    let session_id = match header_session_id.or(opts.session_id) {
        Some(id) => SessionId(id),
        None => match validated_user {
            Some(user) => SessionId(fnv1a_u64(user.as_bytes())),
            None => ANONYMOUS_OPENAI_SESSION_ID,
        },
    };
    let task_group = parse_optional_name(
        headers
            .get("x-lupum-task-group")
            .and_then(|v| v.to_str().ok())
            .map(|s| s.trim().to_owned())
            .filter(|s| !s.is_empty())
            .or(opts.task_group),
    )?;
    let (verify_reg, mut verify_inline) =
        split_verify_rules(opts.verify).map_err(ApiError::bad_request)?;
    let mut selected_verifiers = match headers
        .get("x-lupum-verifiers")
        .and_then(|v| v.to_str().ok())
    {
        Some(raw) if !raw.trim().is_empty() => parse_names(
            raw.split(',')
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
                .collect(),
        )?,
        _ => parse_names(opts.verifiers)?,
    };
    for id in verify_reg {
        if !selected_verifiers.contains(&id) {
            selected_verifiers.push(id);
        }
    }
    verify_inline.extend(opts.inline_verifiers);
    let opts_inline_verifiers = verify_inline;
    let max_cost_micro_usd = match headers
        .get("x-lupum-max-cost-micro-usd")
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        Some(raw) => Some(
            raw.parse::<u64>()
                .map_err(|_| ApiError::bad_request("x-lupum-max-cost-micro-usd must be a u64"))?,
        ),
        None => resolve_cost_ceiling(opts.max_cost_micro_usd, opts.max_cost_usd)
            .map_err(ApiError::bad_request)?,
    };

    let route_hint = ServicePipeline::normalize_route_hint(&body.model)?;
    let options = CompletionOptions {
        temperature: body.temperature,
        top_p: body.top_p,
        stop: body.stop.map(OpenAiStopInput::into_vec).unwrap_or_default(),
        tools: body
            .tools
            .into_iter()
            .map(OpenAiToolInput::into_definition)
            .collect(),
        tool_choice: body.tool_choice,
        response_format: body.response_format,
    };
    options.validate().map_err(ApiError::bad_request)?;
    let (request_id, req_lease) = match single_header_raw_key(&headers, "idempotency-key")? {
        Some(idem) => (RequestId(fnv1a_u64(idem.as_bytes())), None),
        None => {
            let lease = pipeline.allocate_single_lease(session_id)?;
            let id = lease.id();
            (id, Some(lease))
        }
    };
    let prompt_tokens_upper_bound =
        loup::RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);

    let req = ChatRequest {
        session: session_id,
        request_id,
        route_hint,
        messages,
        max_output_tokens,
        max_cost_micro_usd,
        routing_seed: body
            .seed
            .unwrap_or_else(|| pipeline.default_routing_seed(session_id, request_id)),
        task_group,
        prompt_tokens_upper_bound,
    };

    if body.stream {
        // Fail closed with HTTP 403 JSON before opening an SSE stream whenever Polis or
        // `wolves::spoor` rules forbid every eligible route.
        let effective_policy =
            pipeline.preflight_message_spoor(spoor_floor, &req, &options, opts.polis_thread_id)?;

        let (delta_tx, mut delta_rx) = tokio::sync::mpsc::channel::<StreamDelta>(64);
        let (sse_tx, sse_rx) = tokio::sync::mpsc::channel::<Result<Event, Infallible>>(64);
        let pipe_clone = pipeline.clone();
        let model_fallback = body.model.clone();
        let created = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        static NEXT_OPENAI_STREAM_SEQ: AtomicU64 = AtomicU64::new(1);
        let stream_seq = NEXT_OPENAI_STREAM_SEQ.fetch_add(1, Ordering::Relaxed);
        let stream_id = format!(
            "chatcmpl-s{}-r{}-{stream_seq}",
            session_id.get(),
            request_id.get()
        );
        let sse_request_id = super::current_request_id();

        enum ForwarderOutcome {
            Complete { sent_role: bool },
            DeliveryFailed,
        }

        let sse_delivery_timeout = pipe_clone
            .streaming_delivery_timeout(effective_policy.as_ref(), req.route_hint.as_ref());
        tokio::spawn(async move {
            let sse_tx_deltas = sse_tx.clone();
            let id_deltas = stream_id.clone();
            let model_deltas = model_fallback.clone();
            let mut forwarder = tokio::spawn(async move {
                let mut sent_role = false;
                while let Some(delta) = delta_rx.recv().await {
                    if let StreamDelta::Text(text) = delta {
                        let chunk = OpenAiChatCompletionChunk {
                            id: id_deltas.clone(),
                            object: "chat.completion.chunk",
                            created,
                            model: model_deltas.clone(),
                            choices: vec![OpenAiChunkChoice {
                                index: 0,
                                delta: OpenAiChunkDelta {
                                    role: if sent_role { None } else { Some("assistant") },
                                    content: Some(text),
                                    tool_calls: None,
                                },
                                finish_reason: None,
                            }],
                            usage: None,
                            lupum: None,
                        };
                        sent_role = true;
                        if let Ok(json) = serde_json::to_string(&chunk)
                            && !matches!(
                                tokio::time::timeout(
                                    sse_delivery_timeout,
                                    sse_tx_deltas.send(Ok(Event::default().data(json))),
                                )
                                .await,
                                Ok(Ok(()))
                            )
                        {
                            return ForwarderOutcome::DeliveryFailed;
                        }
                    }
                }
                ForwarderOutcome::Complete { sent_role }
            });

            let result = pipe_clone
                .execute_message_streaming_leased_with_spoor(
                    req,
                    req_lease.as_ref(),
                    &selected_verifiers,
                    &opts_inline_verifiers,
                    &options,
                    opts.polis_thread_id,
                    spoor_floor,
                    Some(delta_tx),
                )
                .await;
            // Release any automatic request lease immediately once pipeline execution finishes
            // so a slow or unread SSE client can never pin allocator or request reservations.
            drop(req_lease);

            let sent_role = match tokio::time::timeout(sse_delivery_timeout, &mut forwarder).await {
                Ok(Ok(ForwarderOutcome::Complete { sent_role })) => sent_role,
                Ok(Ok(ForwarderOutcome::DeliveryFailed)) | Ok(Err(_)) => return,
                Err(_) => {
                    forwarder.abort();
                    let _ = forwarder.await;
                    return;
                }
            };

            let send_bounded = |data: String| {
                let tx = sse_tx.clone();
                async move {
                    matches!(
                        tokio::time::timeout(
                            sse_delivery_timeout,
                            tx.send(Ok(Event::default().data(data))),
                        )
                        .await,
                        Ok(Ok(()))
                    )
                }
            };

            match result {
                Ok((outcome, _)) => {
                    let ep = &outcome.episode;
                    let completion_id = stream_id;
                    let model = ep.response.model.as_str().to_owned();
                    let total_tokens = ep
                        .response
                        .usage
                        .prompt_tokens
                        .saturating_add(ep.response.usage.completion_tokens);
                    let usage = OpenAiChatUsage {
                        prompt_tokens: ep.response.usage.prompt_tokens,
                        completion_tokens: ep.response.usage.completion_tokens,
                        total_tokens,
                    };
                    let lupum_meta = openai_lupum_metadata(
                        &pipe_clone,
                        ep,
                        outcome.deduplicated,
                        outcome.usage_measured,
                        outcome.spoor_trail,
                        outcome.spoor_rises,
                    );
                    if !outcome.tool_calls.is_empty() {
                        let chunk_tool_calls: Vec<OpenAiChunkToolCallDelta> = outcome
                            .tool_calls
                            .iter()
                            .enumerate()
                            .map(|(index, tc)| OpenAiChunkToolCallDelta {
                                index,
                                id: tc.id.clone(),
                                kind: "function",
                                function: OpenAiToolCallFunctionDto {
                                    name: tc.name.clone(),
                                    arguments: tc.raw_arguments.clone(),
                                },
                            })
                            .collect();
                        let tc_chunk = OpenAiChatCompletionChunk {
                            id: completion_id.clone(),
                            object: "chat.completion.chunk",
                            created,
                            model: model.clone(),
                            choices: vec![OpenAiChunkChoice {
                                index: 0,
                                delta: OpenAiChunkDelta {
                                    role: if sent_role { None } else { Some("assistant") },
                                    content: None,
                                    tool_calls: Some(chunk_tool_calls),
                                },
                                finish_reason: None,
                            }],
                            usage: None,
                            lupum: None,
                        };
                        if let Ok(json) = serde_json::to_string(&tc_chunk)
                            && !send_bounded(json).await
                        {
                            return;
                        }
                    }
                    let final_chunk = OpenAiChatCompletionChunk {
                        id: completion_id,
                        object: "chat.completion.chunk",
                        created,
                        model,
                        choices: vec![OpenAiChunkChoice {
                            index: 0,
                            delta: OpenAiChunkDelta {
                                role: None,
                                content: None,
                                tool_calls: None,
                            },
                            finish_reason: Some(outcome.finish_reason),
                        }],
                        usage: Some(usage),
                        lupum: Some(lupum_meta),
                    };
                    if let Ok(json) = serde_json::to_string(&final_chunk)
                        && !send_bounded(json).await
                    {
                        return;
                    }
                    let _ = send_bounded("[DONE]".to_owned()).await;
                }
                Err(err) => {
                    let api_err = ApiError::from(err);
                    let err_payload = api_err.into_openai_sse_error_json(sse_request_id);
                    if let Ok(json) = serde_json::to_string(&err_payload)
                        && !send_bounded(json).await
                    {
                        return;
                    }
                    let _ = send_bounded("[DONE]".to_owned()).await;
                }
            }
        });

        let stream = tokio_stream::wrappers::ReceiverStream::new(sse_rx);
        let mut resp = Sse::new(stream)
            .keep_alive(KeepAlive::new().interval(Duration::from_secs(15)))
            .into_response();
        resp.headers_mut().insert(
            HeaderName::from_static("x-lupum-streaming"),
            HeaderValue::from_static("true"),
        );
        resp.headers_mut()
            .insert(CACHE_CONTROL, HeaderValue::from_static("no-cache"));
        return Ok(resp);
    }

    let (outcome, _) = pipeline
        .execute_message_with_options_leased_with_spoor(
            req,
            req_lease.as_ref(),
            &selected_verifiers,
            &opts_inline_verifiers,
            &options,
            opts.polis_thread_id,
            spoor_floor,
        )
        .await?;
    let ep = &outcome.episode;
    let total_tokens = ep
        .response
        .usage
        .prompt_tokens
        .saturating_add(ep.response.usage.completion_tokens);
    let created = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let completion_id = format!("chatcmpl-ep-{}", ep.episode_id.get());
    let model = ep.response.model.as_str().to_owned();
    let usage = OpenAiChatUsage {
        prompt_tokens: ep.response.usage.prompt_tokens,
        completion_tokens: ep.response.usage.completion_tokens,
        total_tokens,
    };
    let spoor_trail = outcome.spoor_trail;
    let lupum_meta = openai_lupum_metadata(
        &pipeline,
        ep,
        outcome.deduplicated,
        outcome.usage_measured,
        spoor_trail.clone(),
        outcome.spoor_rises,
    );
    let wire_tool_calls: Option<Vec<OpenAiToolCallDto>> = if outcome.tool_calls.is_empty() {
        None
    } else {
        Some(
            outcome
                .tool_calls
                .iter()
                .map(|tc| OpenAiToolCallDto {
                    id: tc.id.clone(),
                    kind: "function",
                    function: OpenAiToolCallFunctionDto {
                        name: tc.name.clone(),
                        arguments: tc.raw_arguments.clone(),
                    },
                })
                .collect(),
        )
    };
    let message_content = if wire_tool_calls.is_some()
        && ep
            .response
            .content
            .trim_start()
            .starts_with("{\"tool_calls\":")
    {
        None
    } else {
        Some(ep.response.content.clone())
    };
    let finish_reason = outcome.finish_reason;

    let mut resp = Json(OpenAiChatCompletionsResponse {
        id: completion_id,
        object: "chat.completion",
        created,
        model,
        choices: vec![OpenAiChatChoice {
            index: 0,
            message: OpenAiChatChoiceMessage {
                role: "assistant",
                content: message_content,
                tool_calls: wire_tool_calls,
            },
            finish_reason,
        }],
        usage,
        lupum: lupum_meta,
    })
    .into_response();
    attach_episode_headers(&mut resp, ep);
    attach_spoor_headers(&mut resp, &spoor_trail);
    Ok(resp)
}

#[derive(Debug, Serialize)]
pub(super) struct ListPendingBillingSessionsResponse {
    count: usize,
    sessions: Vec<PendingBillingSessionView>,
}

pub(super) async fn get_autopilot_pending(
    State(pipeline): State<ServicePipeline>,
) -> Json<ListPendingBillingSessionsResponse> {
    let sessions = pipeline.list_pending_billing_sessions();
    Json(ListPendingBillingSessionsResponse {
        count: sessions.len(),
        sessions,
    })
}

pub(super) async fn post_autopilot_resume(
    State(pipeline): State<ServicePipeline>,
    LupumPath(session): LupumPath<u64>,
) -> Result<Json<PostAutopilotResponse>, ApiError> {
    let (report, campaign) = pipeline.resume_auto_under(SessionId(session)).await?;
    Ok(Json(build_autopilot_response(report, campaign)))
}

fn deserialize_u64_or_decimal_string<'de, D>(deserializer: D) -> Result<u64, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct U64OrDecimalVisitor;

    impl<'de> serde::de::Visitor<'de> for U64OrDecimalVisitor {
        type Value = u64;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an unsigned 64-bit integer or exact base-10 decimal string")
        }

        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u64, E> {
            Ok(v)
        }

        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u64, E> {
            if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                return Err(E::custom("expected unsigned base-10 decimal digits"));
            }
            v.parse::<u64>()
                .map_err(|_| E::custom("decimal string exceeds u64 range"))
        }
    }

    deserializer.deserialize_any(U64OrDecimalVisitor)
}

fn deserialize_opt_u64_or_decimal_string<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct OptU64OrDecimalVisitor;

    impl<'de> serde::de::Visitor<'de> for OptU64OrDecimalVisitor {
        type Value = Option<u64>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("null, an unsigned 64-bit integer, or an exact base-10 decimal string")
        }

        fn visit_none<E: serde::de::Error>(self) -> Result<Option<u64>, E> {
            Ok(None)
        }

        fn visit_unit<E: serde::de::Error>(self) -> Result<Option<u64>, E> {
            Ok(None)
        }

        fn visit_some<D2: serde::Deserializer<'de>>(
            self,
            deserializer: D2,
        ) -> Result<Option<u64>, D2::Error> {
            deserialize_u64_or_decimal_string(deserializer).map(Some)
        }

        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Option<u64>, E> {
            Ok(Some(v))
        }

        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Option<u64>, E> {
            if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                return Err(E::custom("expected unsigned base-10 decimal digits"));
            }
            v.parse::<u64>()
                .map(Some)
                .map_err(|_| E::custom("decimal string exceeds u64 range"))
        }
    }

    deserializer.deserialize_option(OptU64OrDecimalVisitor)
}

#[derive(Debug, Serialize)]
pub(super) struct AutopilotCancelResponse {
    session_id: u64,
    session_id_str: String,
    cancelled: bool,
}

pub(super) async fn post_autopilot_cancel(
    State(pipeline): State<ServicePipeline>,
    LupumPath(session): LupumPath<u64>,
) -> Json<AutopilotCancelResponse> {
    let cancelled = pipeline.cancel_autopilot(SessionId(session));
    Json(AutopilotCancelResponse {
        session_id: session,
        session_id_str: session.to_string(),
        cancelled,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostAutopilotReconcileRequest {
    #[serde(deserialize_with = "deserialize_u64_or_decimal_string")]
    request_id: u64,
    attempt_id: String,
    #[serde(default)]
    measured_tokens: Option<u128>,
    #[serde(default)]
    measured_tokens_str: Option<String>,
    #[serde(default)]
    measured_prompt_tokens: Option<u64>,
    #[serde(default)]
    measured_completion_tokens: Option<u64>,
    #[serde(deserialize_with = "deserialize_u64_or_decimal_string")]
    measured_cost_micro_usd: u64,
    #[serde(default)]
    resume: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct PostAutopilotReconcileResponse {
    session_id: u64,
    session_id_str: String,
    request_id: u64,
    request_id_str: String,
    state: &'static str,
    status: String,
    billing_settled: bool,
    session_released: bool,
    resumable: bool,
    total_tokens: u64,
    total_tokens_str: String,
    total_cost_micro_usd: u64,
    total_cost_micro_usd_str: String,
    reconciled_billing_settled: bool,
    reconciled_total_tokens: u64,
    reconciled_total_tokens_str: String,
    reconciled_total_cost_micro_usd: u64,
    reconciled_total_cost_micro_usd_str: String,
    pending_billing_request_ids: Vec<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pending_billing_request_ids_str: Vec<String>,
    #[serde(skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pending_billing_attempt_ids: std::collections::BTreeMap<u64, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reconcile: Option<ReconcileHint>,
    #[serde(skip_serializing_if = "Option::is_none")]
    billed: Option<BilledAttemptDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resumed_run: Option<PostAutopilotResponse>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resume_error: Option<String>,
    /// Set only when a campaign halted the run.
    #[serde(skip_serializing_if = "Option::is_none")]
    halt_detail: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    campaign: Option<Box<CampaignStatusDto>>,
}

pub(super) async fn post_autopilot_reconcile(
    State(pipeline): State<ServicePipeline>,
    LupumPath(session): LupumPath<u64>,
    LupumJson(body): LupumJson<PostAutopilotReconcileRequest>,
) -> Result<Json<PostAutopilotReconcileResponse>, ApiError> {
    if body.attempt_id.trim().is_empty() {
        return Err(ApiError::bad_request("attempt_id must not be empty"));
    }
    let parsed_measured_tokens_str = match body.measured_tokens_str.as_deref() {
        Some(raw) => {
            if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ApiError::bad_request(
                    "measured_tokens_str must be an unsigned base-10 decimal string",
                ));
            }
            let parsed = raw
                .parse::<u128>()
                .map_err(|_| ApiError::bad_request("measured_tokens_str exceeds u128 range"))?;
            Some(parsed)
        }
        None => None,
    };
    let explicit_measured_tokens = match (body.measured_tokens, parsed_measured_tokens_str) {
        (Some(a), Some(b)) if a != b => {
            return Err(ApiError::bad_request(
                "measured_tokens conflicts with measured_tokens_str",
            ));
        }
        (Some(a), _) | (None, Some(a)) => Some(a),
        (None, None) => None,
    };
    let measured_tokens: u128 = match (
        explicit_measured_tokens,
        body.measured_prompt_tokens,
        body.measured_completion_tokens,
    ) {
        (Some(total), None, None) => total,
        (None, Some(prompt), Some(completion)) => u128::from(prompt) + u128::from(completion),
        (Some(total), Some(prompt), Some(completion)) => {
            let widened = u128::from(prompt) + u128::from(completion);
            if total != widened {
                return Err(ApiError::bad_request(
                    "measured_tokens conflicts with measured_prompt_tokens + measured_completion_tokens",
                ));
            }
            widened
        }
        _ => {
            return Err(ApiError::bad_request(
                "provide either measured_tokens or both measured_prompt_tokens and measured_completion_tokens",
            ));
        }
    };
    let (outcome, campaign) = pipeline
        .reconcile_auto_under(
            SessionId(session),
            RequestId(body.request_id),
            body.attempt_id.trim(),
            measured_tokens,
            body.measured_cost_micro_usd,
            body.resume,
        )
        .await?;
    let pending_ids: Vec<u64> = outcome
        .pending_billing_request_ids
        .into_iter()
        .map(|r| r.get())
        .collect();
    let pending_ids_str: Vec<String> = pending_ids.iter().map(u64::to_string).collect();
    Ok(Json(PostAutopilotReconcileResponse {
        session_id: outcome.settlement.session.get(),
        session_id_str: outcome.settlement.session.get().to_string(),
        request_id: outcome.settlement.request_id.get(),
        request_id_str: outcome.settlement.request_id.get().to_string(),
        state: outcome.state,
        status: outcome.status,
        billing_settled: outcome.billing_settled,
        session_released: outcome.session_released,
        resumable: outcome.resumable,
        total_tokens: outcome.total_tokens,
        total_tokens_str: outcome.total_tokens_exact.to_string(),
        total_cost_micro_usd: outcome.total_cost_micro_usd,
        total_cost_micro_usd_str: outcome.total_cost_micro_usd_exact.to_string(),
        reconciled_billing_settled: outcome.settlement.billing_settled,
        reconciled_total_tokens: outcome.settlement.total_tokens,
        reconciled_total_tokens_str: outcome.settlement.total_tokens_exact.to_string(),
        reconciled_total_cost_micro_usd: outcome.settlement.total_cost_micro_usd,
        reconciled_total_cost_micro_usd_str: outcome
            .settlement
            .total_cost_micro_usd_exact
            .to_string(),
        pending_billing_request_ids: pending_ids,
        pending_billing_request_ids_str: pending_ids_str,
        pending_billing_attempt_ids: outcome.pending_billing_attempt_ids,
        reconcile: outcome
            .unresolved_attempt
            .map(|(sess, req_id, attempt_id)| {
                ReconcileHint::new(sess.get(), req_id.get(), attempt_id)
            }),
        billed: outcome.billed_attempt.map(|b| {
            BilledAttemptDetail::new(
                b.session.get(),
                b.request_id.get(),
                b.billed_tokens,
                b.billed_cost_micro_usd,
            )
        }),
        resumed_run: outcome
            .resumed_run
            .map(|report| build_autopilot_response(report, campaign)),
        resume_error: outcome.resume_error,
        halt_detail: campaign.as_ref().and_then(CampaignStatus::halt_detail),
        campaign: campaign.map(|status| Box::new(status.into())),
    }))
}

#[derive(Debug, Serialize)]
pub(super) struct PolicyHistoryResponse {
    active_version: u64,
    entries: Vec<PolicyHistoryRecord>,
}

pub(super) async fn get_policy_history(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolicyHistoryResponse> {
    let active_version = pipeline.routing_policy_snapshot().version.get();
    let entries = pipeline.policy_history();
    Json(PolicyHistoryResponse {
        active_version,
        entries,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PolicyRollbackRequest {
    target_version: u64,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

#[derive(Debug, Serialize)]
pub(super) struct OptimizerConfigDto {
    min_total_samples: u64,
    min_samples_per_arm: u64,
    min_overall_pass_rate_bps: u32,
    min_weight: u32,
    max_weight: u32,
    max_step_delta: u32,
    cost_penalty_per_micro_usd: i64,
}

#[derive(Debug, Serialize)]
pub(super) struct ActivePolicyResponse {
    policy_version: u64,
    total_enabled_weight: u64,
    enabled_routes: usize,
    targets: Vec<PolicyRouteSnapshot>,
    optimizer: OptimizerConfigDto,
}

pub(super) async fn get_policy(
    State(pipeline): State<ServicePipeline>,
) -> Result<Response, ApiError> {
    let policy = pipeline.routing_policy_snapshot();
    let opt = pipeline.optimizer_config();
    let targets: Vec<PolicyRouteSnapshot> = policy
        .targets
        .iter()
        .map(PolicyRouteSnapshot::from)
        .collect();
    let total_enabled_weight: u64 = targets
        .iter()
        .filter(|t| t.enabled)
        .map(|t| u64::from(t.weight))
        .sum();
    let enabled_routes = targets.iter().filter(|t| t.enabled && t.weight > 0).count();
    let version = policy.version.get();
    let payload = ActivePolicyResponse {
        policy_version: version,
        total_enabled_weight,
        enabled_routes,
        targets,
        optimizer: OptimizerConfigDto {
            min_total_samples: opt.min_total_samples,
            min_samples_per_arm: opt.min_samples_per_arm,
            min_overall_pass_rate_bps: opt.min_overall_pass_rate_bps,
            min_weight: opt.min_weight,
            max_weight: opt.max_weight,
            max_step_delta: opt.max_step_delta,
            cost_penalty_per_micro_usd: opt.cost_penalty_per_micro_usd,
        },
    };
    let body_bytes = serde_json::to_vec(&payload).map_err(|err| {
        ApiError::new(
            StatusCode::INTERNAL_SERVER_ERROR,
            "internal_error",
            err.to_string(),
        )
    })?;
    let rep_etag = policy_representation_etag_header(version, &body_bytes);
    let mut resp = (
        [(CONTENT_TYPE, HeaderValue::from_static("application/json"))],
        body_bytes,
    )
        .into_response();
    resp.headers_mut().insert(ETAG, rep_etag);
    resp.headers_mut()
        .insert(POLICY_ETAG_HEADER, policy_etag_header(version));
    Ok(resp)
}

#[derive(Debug, Serialize)]
pub(super) struct RoutesListResponse {
    policy_version: u64,
    count: usize,
    routes: Vec<RouteTelemetryView>,
}

pub(super) async fn get_routes(
    State(pipeline): State<ServicePipeline>,
) -> Result<Response, ApiError> {
    let (policy_version, routes) = pipeline.list_routes_with_telemetry_snapshot();
    let payload = RoutesListResponse {
        policy_version,
        count: routes.len(),
        routes,
    };
    let body_bytes = serde_json::to_vec(&payload).map_err(|err| {
        ApiError::new(
            StatusCode::INTERNAL_SERVER_ERROR,
            "internal_error",
            err.to_string(),
        )
    })?;
    let rep_etag = routes_representation_etag_header(policy_version, &body_bytes);
    let mut resp = (
        [(CONTENT_TYPE, HeaderValue::from_static("application/json"))],
        body_bytes,
    )
        .into_response();
    resp.headers_mut().insert(ETAG, rep_etag);
    resp.headers_mut()
        .insert(POLICY_ETAG_HEADER, policy_etag_header(policy_version));
    Ok(resp)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CreateRouteRequest {
    route_id: String,
    provider: String,
    model: String,
    #[serde(default = "default_route_max_context")]
    max_context_tokens: u32,
    #[serde(default)]
    cost_in_micro_usd_per_1k: u64,
    #[serde(default)]
    cost_out_micro_usd_per_1k: u64,
    #[serde(default = "default_route_weight")]
    weight: u32,
    #[serde(default = "default_route_enabled")]
    enabled: bool,
    #[serde(default)]
    reason: Option<String>,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

const fn default_route_max_context() -> u32 {
    32_768
}
const fn default_route_weight() -> u32 {
    10
}
const fn default_route_enabled() -> bool {
    true
}

pub(super) async fn post_route(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<CreateRouteRequest>,
) -> Result<Response, ApiError> {
    let expected = resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    let target = RouteTarget {
        route_id: ValidatedName::new(body.route_id)
            .map_err(|e| ApiError::bad_request(e.to_string()))?,
        provider: ValidatedName::new(body.provider)
            .map_err(|e| ApiError::bad_request(e.to_string()))?,
        model: ValidatedName::new(body.model).map_err(|e| ApiError::bad_request(e.to_string()))?,
        max_context_tokens: body.max_context_tokens,
        cost_in_micro_usd_per_1k: body.cost_in_micro_usd_per_1k,
        cost_out_micro_usd_per_1k: body.cost_out_micro_usd_per_1k,
        weight: body.weight,
        enabled: body.enabled,
    };
    let rec = pipeline
        .add_route_checked_async(target, body.reason, expected)
        .await?;
    let ver = rec.version;
    let mut resp = (StatusCode::CREATED, Json(PolicyMutationResponse::from(rec))).into_response();
    attach_policy_etag_headers(&mut resp, ver);
    Ok(resp)
}

pub(super) async fn patch_route(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumPath(route_id): LupumPath<String>,
    LupumJson(mut patch): LupumJson<RoutePatch>,
) -> Result<Response, ApiError> {
    patch.expected_policy_version =
        resolve_expected_policy_version(&headers, patch.expected_policy_version)?;
    let rec = pipeline.update_route_async(route_id, patch).await?;
    let ver = rec.version;
    let mut resp = Json(PolicyMutationResponse::from(rec)).into_response();
    attach_policy_etag_headers(&mut resp, ver);
    Ok(resp)
}

#[derive(Debug, Serialize)]
pub(super) struct VerifiersListResponse {
    count: usize,
    verifiers: Vec<VerifierDescriptor>,
    inline_verifier_kinds: &'static [&'static str],
}

pub(super) async fn get_verifiers(
    State(pipeline): State<ServicePipeline>,
) -> Json<VerifiersListResponse> {
    let verifiers = pipeline.list_verifiers();
    Json(VerifiersListResponse {
        count: verifiers.len(),
        verifiers,
        inline_verifier_kinds: INLINE_VERIFIER_KINDS,
    })
}

pub(super) async fn post_optimizer_rollback(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<PolicyRollbackRequest>,
) -> Result<Response, ApiError> {
    let expected = resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    let rec = pipeline
        .rollback_policy_checked_async(body.target_version, expected)
        .await?;
    let ver = rec.version;
    let mut resp = Json(PolicyMutationResponse::from(rec)).into_response();
    attach_policy_etag_headers(&mut resp, ver);
    Ok(resp)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostAutopilotRequest {
    #[serde(default, deserialize_with = "deserialize_opt_u64_or_decimal_string")]
    session_id: Option<u64>,
    #[serde(default)]
    session: Option<String>,
    #[serde(default, deserialize_with = "deserialize_opt_u64_or_decimal_string")]
    first_request_id: Option<u64>,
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
    max_total_tokens: Option<u64>,
    #[serde(default)]
    max_total_cost_micro_usd: Option<u64>,
    #[serde(default)]
    max_consecutive_failures: Option<u32>,
    #[serde(default)]
    max_output_tokens_per_turn: Option<u32>,
    #[serde(default)]
    spoor_floor: Option<SpoorFloorDto>,
    #[serde(default)]
    campaign_limits: Option<CampaignLimitsDto>,
}

/// Campaign ceilings. In a request, those left out stay as the operator set them.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CampaignLimitsDto {
    max_pending_entries: Option<u32>,
    max_unreviewed_loc: Option<u64>,
    max_stalled_turns: Option<u32>,
    max_stalled_loc: Option<u64>,
    max_turn_entries: Option<u32>,
    max_turn_loc: Option<u64>,
    max_paper_revisions: Option<u8>,
    required_obstructions_mask: Option<u64>,
}

impl CampaignLimitsDto {
    fn over(self, operator: CampaignLimits) -> CampaignLimits {
        let mut limits = operator;
        limits.max_pending_entries = self
            .max_pending_entries
            .unwrap_or(limits.max_pending_entries);
        limits.max_unreviewed_loc = self.max_unreviewed_loc.unwrap_or(limits.max_unreviewed_loc);
        limits.max_stalled_turns = self.max_stalled_turns.unwrap_or(limits.max_stalled_turns);
        limits.max_stalled_loc = self.max_stalled_loc.unwrap_or(limits.max_stalled_loc);
        limits.max_turn_entries = self.max_turn_entries.unwrap_or(limits.max_turn_entries);
        limits.max_turn_loc = self.max_turn_loc.unwrap_or(limits.max_turn_loc);
        limits.max_paper_revisions = self
            .max_paper_revisions
            .unwrap_or(limits.max_paper_revisions);
        limits.required_obstructions_mask = self
            .required_obstructions_mask
            .unwrap_or(limits.required_obstructions_mask);
        limits
    }
}

impl From<CampaignLimits> for CampaignLimitsDto {
    fn from(limits: CampaignLimits) -> Self {
        Self {
            max_pending_entries: Some(limits.max_pending_entries),
            max_unreviewed_loc: Some(limits.max_unreviewed_loc),
            max_stalled_turns: Some(limits.max_stalled_turns),
            max_stalled_loc: Some(limits.max_stalled_loc),
            max_turn_entries: Some(limits.max_turn_entries),
            max_turn_loc: Some(limits.max_turn_loc),
            max_paper_revisions: Some(limits.max_paper_revisions),
            required_obstructions_mask: Some(limits.required_obstructions_mask),
        }
    }
}

#[derive(Debug, Serialize)]
struct CampaignStatusDto {
    phase: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    escalation: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    refusal: Option<&'static str>,
    headline_score: u64,
    pending_entries: u32,
    unreviewed_loc: u64,
    stalled_turns: u32,
    stalled_loc: u64,
    limits: CampaignLimitsDto,
}

impl From<CampaignStatus> for CampaignStatusDto {
    fn from(status: CampaignStatus) -> Self {
        let state = status.state;
        Self {
            phase: state.phase.tag(),
            escalation: state.escalation_latch.map(EscalationKind::tag),
            refusal: status.refusal.map(CampaignRefusal::tag),
            headline_score: state.headline_score,
            pending_entries: state.pending_entries,
            unreviewed_loc: state.unreviewed_loc,
            stalled_turns: state.stalled_turns,
            stalled_loc: state.stalled_loc,
            limits: status.limits.into(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(super) struct PostAutopilotResponse {
    session_id: u64,
    session_id_str: String,
    status: String,
    state: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    halt_reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    halt_detail: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    wolfgang: Option<Box<crate::wolfgang::BoundedSecurityReport>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    final_episode_id: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pending_attempts: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cancelled: Option<bool>,
    turns_executed: u32,
    total_tokens: u64,
    total_tokens_str: String,
    measured_tokens: u64,
    measured_tokens_str: String,
    total_cost_micro_usd: u64,
    total_cost_micro_usd_str: String,
    measured_cost_micro_usd: u64,
    measured_cost_micro_usd_str: String,
    billing_settled: bool,
    unresolved_spend_request_id: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unresolved_spend_request_id_str: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pending_billing_request_ids: Vec<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pending_billing_request_ids_str: Vec<String>,
    #[serde(skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pending_billing_attempt_ids: std::collections::BTreeMap<u64, String>,
    episode_ids: Vec<u64>,
    final_reply: Option<String>,
    spoor_trail: crate::tools::AgentSpoorSnapshot,
    spoor_rises: u32,
    spoor_flow_denied: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    campaign: Option<Box<CampaignStatusDto>>,
}

/// Hard upper bound on autopilot turns accepted over the public HTTP API.
const MAX_HTTP_AUTOPILOT_TURNS: u32 = 64;

pub(super) async fn post_autopilot_run(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PostAutopilotRequest>,
) -> Result<Json<PostAutopilotResponse>, ApiError> {
    if body.goal.trim().is_empty() {
        return Err(ApiError::bad_request("goal must not be empty"));
    }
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
    if let Some(max_tokens) = body.max_total_tokens {
        if max_tokens == 0 {
            return Err(ApiError::bad_request("max_total_tokens must be >= 1"));
        }
        cfg.max_total_tokens = max_tokens;
    }
    if let Some(max_cost) = body.max_total_cost_micro_usd {
        if max_cost == 0 {
            return Err(ApiError::bad_request(
                "max_total_cost_micro_usd must be >= 1",
            ));
        }
        cfg.max_total_cost_micro_usd = max_cost;
    }
    if let Some(max_out) = body.max_output_tokens_per_turn {
        if max_out == 0 {
            return Err(ApiError::bad_request(
                "max_output_tokens_per_turn must be >= 1",
            ));
        }
        cfg.max_output_tokens_per_turn = max_out;
    }
    let session = resolve_session_id(&pipeline, body.session_id, body.session.as_deref())?;
    let first_request_id = body.first_request_id.map(RequestId);
    let route_hint = match body.route_hint.as_deref() {
        Some(hint) => ServicePipeline::normalize_route_hint(hint)?,
        None => None,
    };
    let task_group = parse_optional_name(body.task_group)?;
    let verifiers = parse_names(body.verifiers)?;
    let spoor_floor = body
        .spoor_floor
        .as_ref()
        .map(SpoorFloorDto::try_into_spoor)
        .transpose()?;
    let ask = match body.campaign_limits {
        Some(limits) => {
            let operator = pipeline
                .campaign(session)
                .ok_or(PipelineError::from(CampaignError::NotOpen { session }))?;
            CampaignAsk::Required(Some(limits.over(operator.limits)))
        }
        None => CampaignAsk::IfOpen,
    };
    let (report, campaign) = pipeline
        .run_auto_under(
            AutopilotRunRequest {
                session,
                first_request_id,
                goal: body.goal,
                route_hint,
                task_group,
                selected_verifiers: verifiers,
                config: cfg,
                spoor_floor,
            },
            ask,
        )
        .await?;
    Ok(Json(build_autopilot_response(report, campaign)))
}

fn build_autopilot_response(
    report: crate::pipeline::AutopilotRunReport,
    campaign: Option<CampaignStatus>,
) -> PostAutopilotResponse {
    let refusal = campaign.and_then(|status| status.refusal);
    let (status, state, halt_reason, final_episode_id, pending_attempts, cancelled) =
        match report.state {
            AutopilotState::Halted(_) if let Some(refusal) = refusal => (
                halted_status(refusal),
                "halted",
                Some(refusal.tag().to_owned()),
                None,
                None,
                None,
            ),
            AutopilotState::Completed { final_episode } => (
                format!("completed:{final_episode}"),
                "completed",
                None,
                Some(final_episode.get()),
                None,
                None,
            ),
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode: Some(ep),
                pending_attempts,
                cancelled,
            } => (
                format!("pending_billing:{ep}:pending={pending_attempts}:cancelled={cancelled}"),
                "awaiting_billing_settlement",
                None,
                Some(ep.get()),
                Some(pending_attempts),
                Some(cancelled),
            ),
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts,
                cancelled,
            } => (
                format!("pending_billing:retry:pending={pending_attempts}:cancelled={cancelled}"),
                "awaiting_billing_settlement",
                None,
                None,
                Some(pending_attempts),
                Some(cancelled),
            ),
            AutopilotState::Halted(reason) => (
                format!("halted:{reason:?}"),
                "halted",
                Some(format!("{reason:?}")),
                None,
                None,
                None,
            ),
            other => (format!("{other:?}"), "other", None, None, None, None),
        };
    let pending_ids: Vec<u64> = report
        .pending_billing_request_ids
        .into_iter()
        .map(|r| r.get())
        .collect();
    let pending_ids_str: Vec<String> = pending_ids.iter().map(u64::to_string).collect();
    let unresolved = report.unresolved_spend_request.map(|r| r.get());
    PostAutopilotResponse {
        session_id: report.session.get(),
        session_id_str: report.session.get().to_string(),
        status,
        state,
        halt_reason,
        halt_detail: report.halt_detail,
        wolfgang: report
            .security_report
            .as_ref()
            .map(|r| Box::new(crate::wolfgang::BoundedSecurityReport::from_report(r))),
        final_episode_id,
        pending_attempts,
        cancelled,
        turns_executed: report.turns_executed,
        total_tokens: report.total_tokens,
        total_tokens_str: report.total_tokens_exact.to_string(),
        measured_tokens: report.measured_tokens,
        measured_tokens_str: report.measured_tokens_exact.to_string(),
        total_cost_micro_usd: report.total_cost_micro_usd,
        total_cost_micro_usd_str: report.total_cost_micro_usd_exact.to_string(),
        measured_cost_micro_usd: report.measured_cost_micro_usd,
        measured_cost_micro_usd_str: report.measured_cost_micro_usd_exact.to_string(),
        billing_settled: report.billing_settled,
        unresolved_spend_request_id: unresolved,
        unresolved_spend_request_id_str: unresolved.map(|id| id.to_string()),
        pending_billing_request_ids: pending_ids,
        pending_billing_request_ids_str: pending_ids_str,
        pending_billing_attempt_ids: report.pending_billing_attempt_ids,
        episode_ids: report.episode_ids.into_iter().map(|e| e.get()).collect(),
        final_reply: report.final_reply,
        spoor_trail: report.spoor_trail,
        spoor_rises: report.spoor_rises,
        spoor_flow_denied: report.spoor_flow_denied,
        campaign: campaign.map(|status| Box::new(status.into())),
    }
}

#[derive(Debug, Serialize)]
pub(super) struct ListEpisodesResponse {
    count: usize,
    total_matched: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_cursor: Option<u64>,
    episodes: Vec<EpisodeDto>,
}

pub(super) async fn get_episodes(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(mut query): LupumQuery<EpisodeQuery>,
) -> Json<ListEpisodesResponse> {
    query.limit = Some(query.limit.unwrap_or(100).min(1_000));
    let page = pipeline.query_episodes_with_spoor(&query);
    let episodes: Vec<EpisodeDto> = page
        .episodes
        .iter()
        .map(|(ep, spoor)| EpisodeDto::from_with_spoor(&pipeline, ep, spoor.as_ref()))
        .collect();
    Json(ListEpisodesResponse {
        count: episodes.len(),
        total_matched: page.total_matched,
        next_cursor: page.next_cursor,
        episodes,
    })
}

pub(super) async fn get_episode_by_id(
    State(pipeline): State<ServicePipeline>,
    LupumPath(episode_id): LupumPath<u64>,
) -> Result<Json<EpisodeDto>, ApiError> {
    let (ep, spoor) = pipeline
        .get_episode_with_spoor(episode_id)
        .ok_or_else(|| ApiError::not_found(format!("episode #{episode_id} not retained")))?;
    Ok(Json(EpisodeDto::from_with_spoor(
        &pipeline,
        &ep,
        spoor.as_ref(),
    )))
}

#[derive(Debug, Serialize)]
pub(super) struct RlvrExportLine {
    #[serde(flatten)]
    episode: EpisodeDto,
    centered_advantage: Option<f64>,
    rloo_advantage: Option<f64>,
}

pub(super) async fn get_episodes_jsonl(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(mut query): LupumQuery<EpisodeQuery>,
) -> Result<Response, ApiError> {
    query.limit = Some(query.limit.unwrap_or(100).min(4_096));
    let (raw_episodes, raw_spoor): (Vec<loup::EpisodeRecord>, Vec<_>) = pipeline
        .query_episodes_with_spoor(&query)
        .episodes
        .into_iter()
        .unzip();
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
    for (ep, spoor) in raw_episodes.iter().zip(raw_spoor.iter()) {
        let adv = advantages_by_episode.get(&ep.episode_id.get()).copied();
        let line = RlvrExportLine {
            episode: EpisodeDto::from_with_spoor(&pipeline, ep, spoor.as_ref()),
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

const fn default_episode_limit() -> usize {
    100
}

#[derive(Debug, Deserialize)]
pub(super) struct LogRangeQuery {
    #[serde(default)]
    from: u64,
    #[serde(default = "default_episode_limit")]
    limit: usize,
}

#[derive(Debug, Serialize)]
pub(super) struct LogRecordDto {
    offset: u64,
    epoch: u64,
    session_id: u64,
    request_id: u64,
    kind: String,
    payload_bytes: usize,
}

#[derive(Debug, Serialize)]
pub(super) struct LogRangeResponse {
    count: usize,
    records: Vec<LogRecordDto>,
}

pub(super) async fn get_log_range(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(query): LupumQuery<LogRangeQuery>,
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
pub(super) struct CompactStorageRequest {
    up_to_offset: u64,
}

#[derive(Debug, Serialize)]
pub(super) struct CompactStorageResponse {
    up_to_offset: u64,
    reclaimed_records: usize,
}

pub(super) async fn post_compact_storage(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<CompactStorageRequest>,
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
pub(super) struct OptimizerEvaluateRequest {
    #[serde(default)]
    apply: bool,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

pub(super) async fn post_optimizer_evaluate(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<OptimizerEvaluateRequest>,
) -> Result<Response, ApiError> {
    let expected = resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    let eval = pipeline
        .evaluate_optimizer_checked_async(body.apply, expected)
        .await?;
    let dto = PolicyEvaluationDto::from(eval);
    let ver = dto.active_policy_version;
    let mut resp = Json(dto).into_response();
    attach_policy_etag_headers(&mut resp, ver);
    Ok(resp)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WolfgangInspectRequest {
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
pub(super) struct WolfgangInspectResponse {
    gate: GateVerdict,
    sanitized_text: String,
    report: SecurityReport,
}

pub(super) async fn post_wolfgang_inspect(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<WolfgangInspectRequest>,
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
    let inspector = WolfgangInspector::new(cfg.clone())
        .map_err(|err| ApiError::bad_request(err.to_string()))?;
    let (sanitized_text, report) = inspector.inspect_text(&body.text);
    let truncation_warn = usize::from(report.scan_truncated);
    let mut blocker_findings = 0usize;
    let mut warn_findings = 0usize;
    for finding in &report.findings {
        let is_blocking = match finding.category {
            FindingCategory::PromptInjection => cfg.prompt_injection == SecurityAction::Block,
            FindingCategory::Exploit => cfg.exploit_scan == SecurityAction::Block,
            FindingCategory::SensitiveExposure => false,
        };
        if is_blocking {
            blocker_findings += 1;
        } else {
            warn_findings += 1;
        }
    }
    let base_summary = report.redacted_summary();
    let summary = if report.scan_truncated {
        format!("{base_summary} (scan truncated at configured byte ceiling)")
    } else {
        base_summary
    };
    let gate = GateVerdict {
        outcome: if report.blocked {
            GateOutcome::Block
        } else if report.scan_truncated
            || !report.findings.is_empty()
            || !report.redactions.is_empty()
        {
            GateOutcome::Warn
        } else {
            GateOutcome::Pass
        },
        score_bps: Some(if report.blocked {
            -10_000
        } else if !report.findings.is_empty() {
            0
        } else if report.scan_truncated {
            5_000
        } else {
            10_000
        }),
        findings: GateFindingCounts {
            blocker: if report.blocked {
                blocker_findings.max(1)
            } else {
                0
            },
            warn: warn_findings + truncation_warn,
            info: report.redactions.len(),
        },
        digest_sha256: None,
        summary,
    };
    Ok(Json(WolfgangInspectResponse {
        gate,
        sanitized_text,
        report,
    }))
}

pub(super) async fn get_diagnostics_network(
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
            search.total_docs, search.builtin_docs, search.custom_docs, search.unique_terms,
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

pub(super) async fn post_diagnostics_route_probe(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<RouteProbeRequest>,
) -> Result<Json<RouteProbeReport>, ApiError> {
    let policy = pipeline.routing_policy_snapshot();
    let ledger = pipeline.polis_ledger_snapshot();
    let report =
        run_route_probe_with_ledger(&policy, pipeline.wolfgang_inspector(), Some(&ledger), &body)
            .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

#[derive(Debug, Serialize)]
pub(super) struct RouteSummaryDto {
    route_id: String,
    provider: String,
    model: String,
    weight: u32,
    enabled: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct MetricsResponse {
    epoch: u64,
    committed_offset: u64,
    workspace_version: u64,
    policy_version: u64,
    current_tick: u64,
    total_episodes_recorded: u64,
    retained_episodes: usize,
    total_verified_passes: u64,
    total_spoor_flow_denials: u64,
    subscribers: usize,
    live_push_subscribers: usize,
    cold_replay_subscribers: usize,
    routes: Vec<RouteSummaryDto>,
}

#[derive(Debug, Serialize)]
pub(super) struct ListToolsResponse {
    count: usize,
    tools: Vec<ToolDescriptor>,
}

pub(super) async fn get_tools(State(pipeline): State<ServicePipeline>) -> Json<ListToolsResponse> {
    let tools = pipeline.list_tools();
    Json(ListToolsResponse {
        count: tools.len(),
        tools,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SpoorFloorDto {
    confidentiality: wolves::DataClassification,
    integrity: wolves::Integrity,
    #[serde(default)]
    sources: Vec<u8>,
}

impl SpoorFloorDto {
    fn try_into_spoor(&self) -> Result<wolves::Spoor, ApiError> {
        let mut set = wolves::SourceSet::EMPTY;
        for &idx in &self.sources {
            let source = wolves::SourceId::new(idx).ok_or_else(|| {
                ApiError::bad_request("spoor_floor.sources entries must be in 0..128")
            })?;
            set = set.with(source);
        }
        Ok(wolves::Spoor::new(
            self.confidentiality,
            self.integrity,
            set,
        ))
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostAgentRunRequest {
    #[serde(default)]
    session_id: Option<u64>,
    #[serde(default)]
    session: Option<String>,
    #[serde(default)]
    goal: Option<String>,
    #[serde(default)]
    system: Option<String>,
    #[serde(default)]
    messages: Vec<MessageDto>,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default)]
    model: Option<String>,
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    verify: Vec<VerifyRule>,
    #[serde(default)]
    verifiers: Vec<String>,
    #[serde(default)]
    inline_verifiers: Vec<InlineVerifierSpec>,
    #[serde(default)]
    allowed_tools: Option<Vec<String>>,
    #[serde(default)]
    max_steps: Option<u32>,
    #[serde(default)]
    max_tool_calls: Option<u32>,
    #[serde(default)]
    max_output_tokens: Option<u32>,
    #[serde(default)]
    max_cost_micro_usd: Option<u64>,
    #[serde(default)]
    max_cost_usd: Option<f64>,
    #[serde(default)]
    temperature: Option<f64>,
    #[serde(default)]
    top_p: Option<f64>,
    #[serde(default)]
    routing_seed: Option<u64>,
    #[serde(default)]
    spoor_floor: Option<SpoorFloorDto>,
    #[serde(default)]
    allow_external_egress: bool,
}

pub(super) async fn post_agents_run(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PostAgentRunRequest>,
) -> Result<Json<AgentRunReport>, ApiError> {
    let goal = body.goal.unwrap_or_default();
    let mut initial_messages = Vec::with_capacity(body.messages.len());
    for m in body.messages {
        initial_messages.push(ModelMessage::new(parse_role(&m.role)?, m.content));
    }
    if goal.trim().is_empty() && initial_messages.is_empty() {
        return Err(ApiError::bad_request(
            "agent run requires a non-empty `goal` or `messages`",
        ));
    }
    let session = Some(resolve_session_id(
        &pipeline,
        body.session_id,
        body.session.as_deref(),
    )?);
    let hint_raw = body.route_hint.as_deref().or(body.model.as_deref());
    let route_hint = match hint_raw {
        Some(hint) => ServicePipeline::normalize_route_hint(hint)?,
        None => None,
    };
    let task_group = parse_optional_name(body.task_group)?;
    let (mut selected_verifiers, mut inline_verifiers) =
        split_verify_rules(body.verify).map_err(ApiError::bad_request)?;
    for id in parse_names(body.verifiers)? {
        if !selected_verifiers.contains(&id) {
            selected_verifiers.push(id);
        }
    }
    inline_verifiers.extend(body.inline_verifiers);
    let max_cost_micro_usd = resolve_cost_ceiling(body.max_cost_micro_usd, body.max_cost_usd)
        .map_err(ApiError::bad_request)?;
    let spoor_floor = body
        .spoor_floor
        .as_ref()
        .map(SpoorFloorDto::try_into_spoor)
        .transpose()?;
    let report = pipeline
        .run_agent(AgentRunRequest {
            session,
            goal,
            system_prompt: body.system,
            initial_messages,
            route_hint,
            task_group,
            selected_verifiers,
            inline_verifiers,
            allowed_tools: body.allowed_tools,
            max_steps: body.max_steps.unwrap_or(DEFAULT_AGENT_MAX_STEPS),
            max_tool_calls: body.max_tool_calls.unwrap_or(DEFAULT_AGENT_MAX_TOOL_CALLS),
            max_output_tokens: body.max_output_tokens.unwrap_or(1_024),
            max_cost_micro_usd,
            temperature: body.temperature,
            top_p: body.top_p,
            routing_seed: body.routing_seed.unwrap_or(1),
            spoor_floor,
            tool_clearances: std::collections::BTreeMap::new(),
            allow_external_egress: body.allow_external_egress,
        })
        .await?;
    Ok(Json(report))
}

pub(super) async fn post_evals_run(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(mut body): LupumJson<EvalSuiteRequest>,
) -> Result<Response, ApiError> {
    body.expected_policy_version =
        resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    let report = pipeline.run_eval(body).await?;
    let etag_version = if report.optimizer_promoted {
        report.active_policy_version
    } else {
        report.evaluated_policy_version
    };
    let mut resp = Json(report).into_response();
    attach_policy_etag_headers(&mut resp, etag_version);
    Ok(resp)
}

pub(super) async fn post_mcp(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<WireMcpRequest>,
) -> Json<McpResponse> {
    Json(handle_mcp_wire_request(&pipeline, body).await)
}

#[derive(Debug, Default, Deserialize)]
pub(super) struct AnalyticsQuery {
    #[serde(default)]
    task_group: Option<String>,
    #[serde(default)]
    session_id: Option<u64>,
}

pub(super) async fn get_analytics(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(query): LupumQuery<AnalyticsQuery>,
) -> Json<AnalyticsSnapshot> {
    Json(pipeline.analytics_snapshot(query.task_group.as_deref(), query.session_id))
}

pub(super) async fn post_route_circuit_reset(
    State(pipeline): State<ServicePipeline>,
    LupumPath(route_id): LupumPath<String>,
) -> Result<Json<RouteCircuitStatus>, ApiError> {
    let status = pipeline.reset_route_circuit(&route_id)?;
    Ok(Json(status))
}

pub(super) async fn get_metrics(State(pipeline): State<ServicePipeline>) -> Json<MetricsResponse> {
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
        total_spoor_flow_denials: snap.total_spoor_flow_denials,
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

const MAX_STREAM_FILTER_KINDS: usize = 16;
const MAX_STREAM_FILTER_QUERY_BYTES: usize = 512;
const MAX_STREAM_KIND_LEN: usize = 64;
const MAX_CONSECUTIVE_SSE_LAGS: u32 = 3;
const MAX_TOTAL_SSE_LAGS: u32 = 16;

pub(super) struct SubscriberCleanupGuard {
    pipeline: ServicePipeline,
    id: SubscriberId,
}

impl Drop for SubscriberCleanupGuard {
    fn drop(&mut self) {
        self.pipeline.queue_unregister_stream_subscriber(self.id);
    }
}

#[derive(Debug, Default, Deserialize)]
pub(super) struct StreamFilterQuery {
    #[serde(default)]
    kinds: Option<String>,
    #[serde(default)]
    session_id: Option<u64>,
    #[serde(default)]
    typed_events: bool,
}

fn parse_stream_kinds(raw: Option<&str>) -> Result<BTreeSet<String>, ApiError> {
    let Some(raw) = raw else {
        return Ok(BTreeSet::new());
    };
    if raw.len() > MAX_STREAM_FILTER_QUERY_BYTES {
        return Err(ApiError::bad_request(format!(
            "kinds filter must be <= {MAX_STREAM_FILTER_QUERY_BYTES} bytes"
        )));
    }
    if raw.trim().is_empty() {
        return Ok(BTreeSet::new());
    }
    let mut allowed = BTreeSet::new();
    for (idx, part) in raw.split(',').enumerate() {
        if idx >= MAX_STREAM_FILTER_KINDS {
            return Err(ApiError::bad_request(format!(
                "kinds filter supports at most {MAX_STREAM_FILTER_KINDS} entries"
            )));
        }
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.len() > MAX_STREAM_KIND_LEN
            || !trimmed
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        {
            return Err(ApiError::bad_request("invalid kinds filter entry"));
        }
        allowed.insert(trimmed.to_ascii_lowercase());
    }
    Ok(allowed)
}

fn pipeline_event_kind(event: &PipelineEvent) -> &'static str {
    match event {
        PipelineEvent::EpisodeRecorded { .. } => "episode_recorded",
        PipelineEvent::SpoorFlowDenied { .. } => "spoor_flow_denied",
        PipelineEvent::PolicyPromoted { .. } => "policy_promoted",
        PipelineEvent::AutopilotFinished { .. } => "autopilot_finished",
        PipelineEvent::AcousticNotification { .. } => "acoustic_notification",
    }
}

fn pipeline_event_session(event: &PipelineEvent) -> Option<u64> {
    match event {
        PipelineEvent::EpisodeRecorded { session_id, .. }
        | PipelineEvent::AutopilotFinished { session_id, .. } => Some(*session_id),
        PipelineEvent::SpoorFlowDenied { session_id, .. } => *session_id,
        PipelineEvent::PolicyPromoted { .. } | PipelineEvent::AcousticNotification { .. } => None,
    }
}

static NEXT_SSE_EVENT_ID: AtomicU64 = AtomicU64::new(1);

struct BoundedPipelineSseStream {
    rx: BroadcastStream<PipelineEvent>,
    allowed_kinds: BTreeSet<String>,
    session_filter: Option<u64>,
    typed_events: bool,
    sent_connected: bool,
    consecutive_lags: u32,
    total_lags: u32,
    terminated: bool,
    guard: Option<SubscriberCleanupGuard>,
}

impl tokio_stream::Stream for BoundedPipelineSseStream {
    type Item = Result<Event, Infallible>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.as_mut().get_mut();
        if this.terminated {
            this.guard.take();
            return Poll::Ready(None);
        }
        if !this.sent_connected {
            this.sent_connected = true;
            let sub_id = this.guard.as_ref().map_or(0, |g| g.id.get());
            return Poll::Ready(Some(Ok(
                Event::default().comment(format!("connected subscriber={sub_id}"))
            )));
        }
        loop {
            match Pin::new(&mut this.rx).poll_next(cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(None) => {
                    this.terminated = true;
                    this.guard.take();
                    return Poll::Ready(None);
                }
                Poll::Ready(Some(Ok(event))) => {
                    this.consecutive_lags = 0;
                    let kind = pipeline_event_kind(&event);
                    if !this.allowed_kinds.is_empty() && !this.allowed_kinds.contains(kind) {
                        continue;
                    }
                    if let Some(target_session) = this.session_filter
                        && pipeline_event_session(&event) != Some(target_session)
                    {
                        continue;
                    }
                    let seq = NEXT_SSE_EVENT_ID.fetch_add(1, Ordering::Relaxed);
                    let payload = serde_json::to_string(&event).unwrap_or_else(|_| "{}".to_owned());
                    let event_name = if this.typed_events { kind } else { "pipeline" };
                    return Poll::Ready(Some(Ok(Event::default()
                        .id(seq.to_string())
                        .event(event_name)
                        .data(payload))));
                }
                Poll::Ready(Some(Err(BroadcastStreamRecvError::Lagged(skipped)))) => {
                    this.consecutive_lags = this.consecutive_lags.saturating_add(1);
                    this.total_lags = this.total_lags.saturating_add(1);
                    let disconnect = this.consecutive_lags >= MAX_CONSECUTIVE_SSE_LAGS
                        || this.total_lags >= MAX_TOTAL_SSE_LAGS;
                    let seq = NEXT_SSE_EVENT_ID.fetch_add(1, Ordering::Relaxed);
                    let payload = if disconnect {
                        this.terminated = true;
                        this.guard.take();
                        format!(
                            "{{\"kind\":\"lagged\",\"skipped\":{skipped},\"disconnecting\":true}}"
                        )
                    } else {
                        format!("{{\"kind\":\"lagged\",\"skipped\":{skipped}}}")
                    };
                    return Poll::Ready(Some(Ok(Event::default()
                        .id(seq.to_string())
                        .event("lagged")
                        .data(payload))));
                }
            }
        }
    }
}

pub(super) async fn get_stream(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(filter): LupumQuery<StreamFilterQuery>,
) -> Result<Sse<impl tokio_stream::Stream<Item = Result<Event, Infallible>>>, ApiError> {
    let allowed_kinds = parse_stream_kinds(filter.kinds.as_deref())?;
    let session_filter = filter.session_id;
    let typed_events = filter.typed_events;

    let (sub_id, rx) = pipeline.register_stream_subscriber().await?;
    let guard = SubscriberCleanupGuard {
        pipeline: pipeline.clone(),
        id: sub_id,
    };
    let stream = BoundedPipelineSseStream {
        rx: BroadcastStream::new(rx),
        allowed_kinds,
        session_filter,
        typed_events,
        sent_connected: false,
        consecutive_lags: 0,
        total_lags: 0,
        terminated: false,
        guard: Some(guard),
    };
    Ok(Sse::new(stream).keep_alive(KeepAlive::new().interval(Duration::from_secs(15))))
}
