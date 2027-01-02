//! Axum 0.8 HTTP/JSON and SSE gateway endpoints for `lupum`.
//!
//! Boundary discipline:
//! - every external DTO is parsed and validated into `lupum` newtypes before entering
//!   the pipeline;
//! - request body size is explicitly bounded via `DefaultBodyLimit`;
//! - optional constant-time bearer auth protects `/v1/*` routes when configured;
//! - typed domain errors map deterministically to HTTP status codes with redacted details.

mod core;
mod domains;
mod governance;
mod openapi;
mod plugins;
mod rlvr;
pub mod schema;

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

use axum::Json;
use axum::Router;
use axum::body::Bytes;
use axum::extract::{
    DefaultBodyLimit, FromRequest, FromRequestParts, Path, Query, Request as AxumRequest, State,
};
use axum::http::header::{
    ALLOW, AUTHORIZATION, CONTENT_TYPE, ETAG, IF_MATCH, RETRY_AFTER, WWW_AUTHENTICATE,
};
use axum::http::request::Parts;
use axum::http::{HeaderMap, HeaderName, HeaderValue, Method, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, patch, post};
use loup::{EpisodeRecord, Role, RoutingError, ValidatedName};
use serde::Serialize;
use serde::de::DeserializeOwned;
use tower_http::trace::TraceLayer;

use self::core::*;
use self::domains::*;
use self::governance::*;
use self::openapi::get_openapi_spec;
use self::plugins::{get_plugins, post_plugin_invoke};
use self::rlvr::*;
pub use self::schema::{
    BilledAttemptDetail, BudgetDetail, GateFindingCounts, GateOutcome, GateVerdict, GatedResponse,
    PartialAutopilotDetail, PartialBatchDetail, PolicyConflictDetail, PolicyEvaluationDto,
    PolicyMutationResponse, PromotionGateDto, PromotionRejectionKind, ReconcileHint,
    UnsettledAttemptDetail,
};
use crate::pipeline::{PipelineError, ServicePipeline};
use crate::polis::{PolisGovernanceReport, PolisLedgerError};
use crate::wolfgang::BoundedSecurityReport;

pub use self::openapi::OPENAPI_OPERATIONS;

static NEXT_HTTP_REQUEST_SEQ: AtomicU64 = AtomicU64::new(1);

tokio::task_local! {
    static CURRENT_REQUEST_ID: String;
}

/// Custom HTTP correlation header echoed or minted on every gateway response.
pub const REQUEST_ID_HEADER: &str = "x-lupum-request-id";

fn is_valid_caller_request_id(raw: &str) -> bool {
    (1..=64).contains(&raw.len())
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

pub(super) fn current_request_id() -> Option<String> {
    CURRENT_REQUEST_ID.try_with(Clone::clone).ok()
}

/// Canonical response header carrying the routing policy version concurrency token (`"policy-v<N>"`).
///
/// Always carries `"policy-v<N>"` even on composite telemetry endpoints like `GET /v1/routes`
/// whose strong HTTP `ETag` hashes the full JSON representation.
pub(super) const POLICY_ETAG_HEADER: HeaderName = HeaderName::from_static("x-lupum-policy-etag");

/// Builds a canonical policy concurrency tag (`"policy-v<N>"`) for optimistic concurrency with `If-Match`.
pub(super) fn policy_etag_header(version: u64) -> HeaderValue {
    HeaderValue::from_str(&format!("\"policy-v{version}\""))
        .expect("numeric policy version ETag is valid ASCII")
}

/// Attaches both `ETag: "policy-v<N>"` and `X-Lupum-Policy-Etag: "policy-v<N>"` to policy
/// representation and policy-mutation responses.
pub(super) fn attach_policy_etag_headers(resp: &mut Response, version: u64) {
    let tag = policy_etag_header(version);
    resp.headers_mut().insert(ETAG, tag.clone());
    resp.headers_mut().insert(POLICY_ETAG_HEADER, tag);
}

/// Builds a strong RFC 9110 representation `ETag` (`"routes-v<N>-<sha256_16>"`) for
/// `GET /v1/routes` covering both `policy_version` and every serialized byte of route telemetry.
/// Builds a strong RFC 9110 representation ETag for composite `GET /v1/routes` responses
/// (`"routes-v<policy_version>-<sha256_16>"`) so caching validators change whenever either
/// the policy version OR live route telemetry changes, while `X-Lupum-Policy-Etag` continues
/// carrying the pure routing concurrency token `"policy-v<N>"`.
pub(super) fn routes_representation_etag_header(
    policy_version: u64,
    body_bytes: &[u8],
) -> HeaderValue {
    representation_etag_header("routes", policy_version, body_bytes)
}

/// Builds a strong RFC 9110 representation ETag for composite `GET /v1/policy` responses
/// (`"policy-rep-v<policy_version>-<sha256_16>"`) covering both routing targets and live
/// optimizer configuration bytes, while `X-Lupum-Policy-Etag` continues carrying the pure
/// routing concurrency token `"policy-v<N>"`.
pub(super) fn policy_representation_etag_header(
    policy_version: u64,
    body_bytes: &[u8],
) -> HeaderValue {
    representation_etag_header("policy-rep", policy_version, body_bytes)
}

fn representation_etag_header(prefix: &str, policy_version: u64, body_bytes: &[u8]) -> HeaderValue {
    use sha2::{Digest, Sha256};

    let digest = Sha256::digest(body_bytes);
    let mut hex = String::with_capacity(16);
    for byte in &digest[..8] {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    HeaderValue::from_str(&format!("\"{prefix}-v{policy_version}-{hex}\""))
        .expect("representation ETag is valid ASCII")
}

/// Parses an optional single `If-Match` policy ETag header (`"policy-v5"`,
/// `W/"policy-v5"`, bare `policy-v5`, or wildcard `*`) into its canonical numeric
/// `policy_version`. Rejects unbalanced quotes, non-canonical numbers (e.g. `policy-v01`
/// or `policy-v+1`), and multiple `If-Match` header values.
pub(super) fn parse_if_match_policy_version(headers: &HeaderMap) -> Result<Option<u64>, ApiError> {
    let mut all = headers.get_all(IF_MATCH).iter();
    let Some(raw) = all.next() else {
        return Ok(None);
    };
    if all.next().is_some() {
        return Err(ApiError::bad_request(
            "multiple If-Match headers are not supported; supply a single `\"policy-v<N>\"` ETag",
        ));
    }
    let text = raw
        .to_str()
        .map_err(|_| ApiError::bad_request("If-Match header must be valid ASCII"))?
        .trim();
    if text == "*" {
        return Ok(None);
    }
    let tag_inner = if let Some(weak_rest) = text.strip_prefix("W/") {
        weak_rest
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or_else(|| {
                ApiError::bad_request("invalid weak If-Match ETag (expected `W/\"policy-v<N>\"`)")
            })?
    } else if text.starts_with('"') || text.ends_with('"') {
        text.strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or_else(|| {
                ApiError::bad_request(
                    "unbalanced quotes in If-Match ETag (expected `\"policy-v<N>\"`)",
                )
            })?
    } else {
        text
    };
    if tag_inner.contains('"') || tag_inner.contains(',') {
        return Err(ApiError::bad_request(
            "invalid If-Match ETag syntax (expected a single `\"policy-v<N>\"` value)",
        ));
    }
    let Some(num_str) = tag_inner.strip_prefix("policy-v") else {
        return Err(ApiError::bad_request(
            "unsupported If-Match ETag (expected `\"policy-v<N>\"`)",
        ));
    };
    if num_str.is_empty()
        || !num_str.bytes().all(|b| b.is_ascii_digit())
        || num_str.starts_with('0')
    {
        return Err(ApiError::bad_request(
            "invalid If-Match policy version (expected canonical positive integer >= 1)",
        ));
    }
    let parsed: u64 = num_str
        .parse()
        .map_err(|_| ApiError::bad_request("If-Match policy version exceeds u64::MAX"))?;
    Ok(Some(parsed))
}

/// Resolves an optional optimistic concurrency guard from both `If-Match` header and
/// JSON body `expected_policy_version`, rejecting conflicting values with HTTP 400.
pub(super) fn resolve_expected_policy_version(
    headers: &HeaderMap,
    body_expected: Option<u64>,
) -> Result<Option<u64>, ApiError> {
    let header_expected = parse_if_match_policy_version(headers)?;
    match (header_expected, body_expected) {
        (Some(h), Some(b)) if h != b => Err(ApiError::bad_request(format!(
            "conflicting optimistic concurrency guards: If-Match specifies v{h} while body expected_policy_version specifies v{b}"
        ))),
        (Some(h), _) => Ok(Some(h)),
        (None, Some(0)) => Err(ApiError::bad_request(
            "expected_policy_version must be >= 1",
        )),
        (None, b) => Ok(b),
    }
}

fn is_http_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

fn is_http_ows(b: u8) -> bool {
    matches!(b, b' ' | b'\t')
}

fn parse_valid_media_parameters(mut rest: &[u8]) -> bool {
    loop {
        while let Some(&b) = rest.first() {
            if is_http_ows(b) {
                rest = &rest[1..];
            } else {
                break;
            }
        }
        // RFC 9110: each `;` must introduce a valid `token "=" (token / quoted-string)` parameter.
        let name_len = rest.iter().take_while(|&&b| is_http_tchar(b)).count();
        if name_len == 0 {
            return false;
        }
        rest = &rest[name_len..];
        if rest.first() != Some(&b'=') {
            return false;
        }
        rest = &rest[1..];
        if rest.first() == Some(&b'"') {
            rest = &rest[1..];
            let mut closed = false;
            while let Some(&b) = rest.first() {
                rest = &rest[1..];
                if b == b'\\' {
                    let Some(&escaped) = rest.first() else {
                        return false;
                    };
                    if !(escaped == b'\t' || (0x20..=0x7E).contains(&escaped) || escaped >= 0x80) {
                        return false;
                    }
                    rest = &rest[1..];
                } else if b == b'"' {
                    closed = true;
                    break;
                } else if !(b == b'\t' || (0x20..=0x7E).contains(&b) || b >= 0x80) {
                    return false;
                }
            }
            if !closed {
                return false;
            }
        } else {
            let val_len = rest.iter().take_while(|&&b| is_http_tchar(b)).count();
            if val_len == 0 {
                return false;
            }
            rest = &rest[val_len..];
        }
        while let Some(&b) = rest.first() {
            if is_http_ows(b) {
                rest = &rest[1..];
            } else {
                break;
            }
        }
        if rest.is_empty() {
            return true;
        }
        if rest.first() != Some(&b';') {
            return false;
        }
        rest = &rest[1..];
    }
}

fn is_valid_json_media_type(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let (essence_bytes, params_opt) = match bytes.iter().position(|&b| b == b';') {
        Some(idx) => (&bytes[..idx], Some(&bytes[idx + 1..])),
        None => (bytes, None),
    };
    let start = essence_bytes
        .iter()
        .take_while(|&&b| is_http_ows(b))
        .count();
    let end = essence_bytes
        .iter()
        .rposition(|&b| !is_http_ows(b))
        .map_or(start, |i| i + 1);
    let essence = &essence_bytes[start..end];
    let Some(slash) = essence.iter().position(|&b| b == b'/') else {
        return false;
    };
    let ty = &essence[..slash];
    let sub = &essence[slash + 1..];
    if ty.is_empty()
        || sub.is_empty()
        || !ty.iter().all(|&b| is_http_tchar(b))
        || !sub.iter().all(|&b| is_http_tchar(b))
    {
        return false;
    }
    if !ty.eq_ignore_ascii_case(b"application") {
        return false;
    }
    let json_subtype = sub.eq_ignore_ascii_case(b"json")
        || (sub.len() > 5 && sub[sub.len() - 5..].eq_ignore_ascii_case(b"+json"));
    if !json_subtype {
        return false;
    }
    match params_opt {
        Some(params) => parse_valid_media_parameters(params),
        None => true,
    }
}

fn has_json_content_type(headers: &HeaderMap) -> bool {
    let mut values = headers.get_all(CONTENT_TYPE).iter();
    let Some(first) = values.next() else {
        return false;
    };
    if values.next().is_some() {
        return false;
    }
    first.to_str().ok().is_some_and(is_valid_json_media_type)
}

/// Strict Axum raw-bytes extractor mapping body-limit and read rejections into the
/// shared Lupum JSON [`ErrorBody`] instead of Axum's plain-text `BytesRejection`.
pub(super) struct LupumBytes(pub(super) Bytes);

impl<S> FromRequest<S> for LupumBytes
where
    S: Send + Sync,
{
    type Rejection = ApiError;

    async fn from_request(req: AxumRequest, state: &S) -> Result<Self, Self::Rejection> {
        Bytes::from_request(req, state)
            .await
            .map(Self)
            .map_err(|err| {
                let status = err.status();
                let (code, detail) = if status == StatusCode::PAYLOAD_TOO_LARGE {
                    (
                        "payload_too_large",
                        "request body exceeds maximum allowed size",
                    )
                } else {
                    ("invalid_request_body", "failed to read request body bytes")
                };
                ApiError::new(status, code, detail)
            })
    }
}

/// Strict Axum JSON extractor converting every deserialization, body-limit, or media-type
/// rejection into a bounded, value-redacted Lupum JSON [`ErrorBody`].
pub(super) struct LupumJson<T>(pub(super) T);

impl<S, T> FromRequest<S> for LupumJson<T>
where
    T: DeserializeOwned,
    S: Send + Sync,
{
    type Rejection = ApiError;

    async fn from_request(req: AxumRequest, state: &S) -> Result<Self, Self::Rejection> {
        if !has_json_content_type(req.headers()) {
            return Err(ApiError::new(
                StatusCode::UNSUPPORTED_MEDIA_TYPE,
                "unsupported_media_type",
                "request body requires header Content-Type: application/json",
            )
            .with_hint("Set header `Content-Type: application/json`"));
        }
        let LupumBytes(bytes) = LupumBytes::from_request(req, state).await?;
        match serde_json::from_slice::<T>(&bytes) {
            Ok(value) => Ok(Self(value)),
            Err(err) if err.is_syntax() || err.is_eof() => Err(ApiError::new(
                StatusCode::BAD_REQUEST,
                "malformed_json",
                format!(
                    "malformed JSON syntax at line {} column {}",
                    err.line(),
                    err.column()
                ),
            )
            .with_hint("Verify request body is syntactically valid UTF-8 JSON")),
            Err(err) => Err(ApiError::new(
                StatusCode::UNPROCESSABLE_ENTITY,
                "invalid_json_schema",
                format!(
                    "invalid JSON payload at line {} column {}: check field names, types, and enum variants",
                    err.line(),
                    err.column()
                ),
            )
            .with_hint(
                "Verify field names, enum variants, and types against GET /v1/openapi.json",
            )),
        }
    }
}

/// Strict Axum path extractor converting typed path rejections into bounded JSON [`ErrorBody`].
pub(super) struct LupumPath<T>(pub(super) T);

impl<S, T> FromRequestParts<S> for LupumPath<T>
where
    T: DeserializeOwned + Send,
    S: Send + Sync,
{
    type Rejection = ApiError;

    async fn from_request_parts(parts: &mut Parts, state: &S) -> Result<Self, Self::Rejection> {
        Path::<T>::from_request_parts(parts, state)
            .await
            .map(|Path(v)| Self(v))
            .map_err(|_| {
                ApiError::new(
                    StatusCode::BAD_REQUEST,
                    "invalid_path_parameter",
                    "invalid path parameter type or format",
                )
                .with_hint("Verify path parameter types against GET /v1/openapi.json")
            })
    }
}

/// Strict Axum query extractor converting query-string parsing rejections into bounded JSON [`ErrorBody`].
pub(super) struct LupumQuery<T>(pub(super) T);

impl<S, T> FromRequestParts<S> for LupumQuery<T>
where
    T: DeserializeOwned + Send,
    S: Send + Sync,
{
    type Rejection = ApiError;

    async fn from_request_parts(parts: &mut Parts, state: &S) -> Result<Self, Self::Rejection> {
        Query::<T>::from_request_parts(parts, state)
            .await
            .map(|Query(v)| Self(v))
            .map_err(|_| {
                ApiError::new(
                    StatusCode::BAD_REQUEST,
                    "invalid_query_parameter",
                    "invalid query parameter name, type, or format",
                )
                .with_hint("Verify query parameters against GET /v1/openapi.json")
            })
    }
}

/// Hard upper bound for media analysis payloads on `POST /v1/kalos/analyze/media`.
const MAX_MEDIA_ANALYSIS_BODY_BYTES: usize = 12 * 1024 * 1024;

/// Builds the complete `axum::Router` for the `lupum` gateway.
pub fn build_router(pipeline: ServicePipeline) -> Router {
    let body_limit = pipeline.max_http_body_bytes();
    let media_body_limit = body_limit.min(MAX_MEDIA_ANALYSIS_BODY_BYTES);
    Router::new()
        .route("/healthz", get(healthz))
        .route("/v1/openapi.json", get(get_openapi_spec))
        .route("/v1/messages", post(post_messages))
        .route("/v1/rollouts", post(post_rollouts))
        .route("/v1/chat/completions", post(post_chat_completions))
        .route("/v1/agents/run", post(post_agents_run))
        .route("/v1/evals/run", post(post_evals_run))
        .route("/v1/mcp", post(post_mcp))
        .route("/v1/tools", get(get_tools))
        .route("/v1/plugins", get(get_plugins))
        .route("/v1/plugins/{plugin_id}/invoke", post(post_plugin_invoke))
        .route("/v1/analytics", get(get_analytics))
        .route("/v1/autopilot/runs", post(post_autopilot_run))
        .route("/v1/autopilot/runs/pending", get(get_autopilot_pending))
        .route(
            "/v1/autopilot/runs/{session}/cancel",
            post(post_autopilot_cancel),
        )
        .route(
            "/v1/autopilot/runs/{session}/reconcile",
            post(post_autopilot_reconcile),
        )
        .route(
            "/v1/autopilot/runs/{session}/resume",
            post(post_autopilot_resume),
        )
        .route("/v1/episodes", get(get_episodes))
        .route("/v1/episodes/export.jsonl", get(get_episodes_jsonl))
        .route("/v1/episodes/{episode_id}", get(get_episode_by_id))
        .route("/v1/log", get(get_log_range))
        .route("/v1/storage/compact", post(post_compact_storage))
        .route("/v1/policy", get(get_policy))
        .route("/v1/policy/history", get(get_policy_history))
        .route("/v1/routes", get(get_routes).post(post_route))
        .route("/v1/routes/{route_id}", patch(patch_route))
        .route(
            "/v1/routes/{route_id}/circuit/reset",
            post(post_route_circuit_reset),
        )
        .route("/v1/verifiers", get(get_verifiers))
        .route("/v1/optimizer/evaluate", post(post_optimizer_evaluate))
        .route("/v1/optimizer/rollback", post(post_optimizer_rollback))
        .route("/v1/wolfgang/inspect", post(post_wolfgang_inspect))
        .route("/v1/diagnostics/network", get(get_diagnostics_network))
        .route(
            "/v1/diagnostics/route-probe",
            post(post_diagnostics_route_probe),
        )
        .route("/v1/polis/atlas", get(get_polis_atlas))
        .route("/v1/polis/charters", get(get_polis_charters))
        .route("/v1/polis/audit/verify", get(get_polis_audit_verify))
        .route("/v1/polis/export.jsonl", get(get_polis_export_jsonl))
        .route("/v1/polis/replica", get(get_polis_replica))
        .route("/v1/polis/sync", post(post_polis_sync))
        .route("/v1/polis/threads", get(get_polis_threads))
        .route("/v1/polis/threads/{id}", get(get_polis_thread))
        .route("/v1/polis/facts", post(post_polis_fact))
        .route(
            "/v1/polis/inquiries/dispatch",
            post(post_polis_inquiry_dispatch),
        )
        .route("/v1/marcellus/challenges", get(get_marcellus_challenges))
        .route(
            "/v1/marcellus/challenges/{id}",
            get(get_marcellus_challenge),
        )
        .route(
            "/v1/marcellus/design/evaluate",
            post(post_marcellus_design_evaluate),
        )
        .route(
            "/v1/marcellus/design/refine",
            post(post_marcellus_design_refine),
        )
        .route("/v1/marcellus/rlvr/run", post(post_marcellus_rlvr_run))
        .route(
            "/v1/marcellus/rlvr/refine-loop",
            post(post_marcellus_rlvr_refine_loop),
        )
        .route("/v1/helena/challenges", get(get_helena_challenges))
        .route("/v1/helena/challenges/{id}", get(get_helena_challenge))
        .route(
            "/v1/helena/design/evaluate",
            post(post_helena_design_evaluate),
        )
        .route("/v1/helena/design/wav", post(post_helena_design_wav))
        .route("/v1/helena/design/refine", post(post_helena_design_refine))
        .route(
            "/v1/helena/alert/synthesize",
            post(post_helena_alert_synthesize),
        )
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
        .route(
            "/v1/ethos/deeds",
            get(get_ethos_deeds).post(post_ethos_deed),
        )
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
        .route(
            "/v1/kalos/analyze/document",
            post(post_kalos_analyze_document),
        )
        .route(
            "/v1/kalos/analyze/media",
            post(post_kalos_analyze_media).layer(DefaultBodyLimit::max(media_body_limit)),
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
        .route(
            "/v1/atlantic/stokes/solve",
            post(post_atlantic_stokes_solve),
        )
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
        .fallback(not_found_fallback)
        .layer(middleware::from_fn_with_state(
            pipeline.clone(),
            require_bearer_auth,
        ))
        .layer(middleware::from_fn(attach_request_id))
        .layer(DefaultBodyLimit::max(body_limit))
        .layer(TraceLayer::new_for_http())
        .with_state(pipeline)
}

async fn attach_request_id(req: AxumRequest, next: Next) -> Response {
    let header_name = HeaderName::from_static(REQUEST_ID_HEADER);
    let req_id = req
        .headers()
        .get(&header_name)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| is_valid_caller_request_id(s))
        .map(ToOwned::to_owned)
        .unwrap_or_else(|| {
            let seq = NEXT_HTTP_REQUEST_SEQ.fetch_add(1, Ordering::Relaxed);
            format!("lupum-req-{seq}")
        });
    let method = req.method().clone();
    let path = req.uri().path().to_owned();
    let mut resp = CURRENT_REQUEST_ID
        .scope(req_id.clone(), async move {
            let mut inner = next.run(req).await;
            if inner.status() == StatusCode::METHOD_NOT_ALLOWED
                && !has_json_content_type(inner.headers())
            {
                let allow_hdr = inner.headers().get(ALLOW).cloned();
                inner = ApiError::new(
                    StatusCode::METHOD_NOT_ALLOWED,
                    "method_not_allowed",
                    format!("HTTP method {method} is not allowed for {path}"),
                )
                .with_hint("Check the Allow response header or GET /v1/openapi.json")
                .into_response();
                if let Some(allow) = allow_hdr {
                    inner.headers_mut().insert(ALLOW, allow);
                }
            }
            inner
        })
        .await;
    if let Ok(val) = HeaderValue::from_str(&req_id) {
        resp.headers_mut().insert(header_name, val);
    }
    resp
}

async fn not_found_fallback(method: Method, uri: axum::http::Uri) -> ApiError {
    ApiError::new(
        StatusCode::NOT_FOUND,
        "route_not_found",
        format!("no gateway route matches {} {}", method, uri.path()),
    )
    .with_hint("Inspect available operations via GET /v1/openapi.json")
}

async fn require_bearer_auth(
    State(pipeline): State<ServicePipeline>,
    req: AxumRequest,
    next: Next,
) -> Response {
    let Some(expected) = pipeline.api_bearer_token() else {
        return next.run(req).await;
    };
    let is_public_probe = matches!(req.method(), &Method::GET | &Method::HEAD)
        && matches!(req.uri().path(), "/healthz" | "/v1/openapi.json");
    if is_public_probe {
        return next.run(req).await;
    }

    let authorized = req
        .headers()
        .get(AUTHORIZATION)
        .and_then(|value| value.to_str().ok())
        .and_then(|raw| raw.strip_prefix("Bearer "))
        .is_some_and(|presented| {
            crate::attest::constant_time_eq(presented.as_bytes(), expected.as_bytes())
        });

    if authorized {
        return next.run(req).await;
    }

    let mut resp = (
        StatusCode::UNAUTHORIZED,
        Json(ErrorBody {
            error: "unauthorized",
            detail: "missing or invalid bearer token".to_owned(),
            retryable: false,
            request_id: current_request_id(),
            hint: Some("Supply Authorization: Bearer <token> matching LUPUM_API_TOKEN".to_owned()),
            retry_after_ms: None,
            wolfgang: None,
            governance: None,
            conflict: None,
            budget: None,
            reconcile: None,
            billed: None,
            unsettled: None,
            partial_batch: None,
            partial_run: None,
            spoor_trail: None,
        }),
    )
        .into_response();
    resp.headers_mut().insert(
        WWW_AUTHENTICATE,
        HeaderValue::from_static("Bearer realm=\"lupum\""),
    );
    resp
}

#[derive(Debug, Serialize)]
pub(super) struct ErrorBody {
    error: &'static str,
    pub(super) detail: String,
    retryable: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    request_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    retry_after_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    wolfgang: Option<Box<BoundedSecurityReport>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) governance: Option<Box<PolisGovernanceReport>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    conflict: Option<PolicyConflictDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    budget: Option<BudgetDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reconcile: Option<ReconcileHint>,
    #[serde(skip_serializing_if = "Option::is_none")]
    billed: Option<BilledAttemptDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unsettled: Option<UnsettledAttemptDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    partial_batch: Option<PartialBatchDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    partial_run: Option<PartialAutopilotDetail>,
    #[serde(skip_serializing_if = "Option::is_none")]
    spoor_trail: Option<crate::tools::AgentSpoorSnapshot>,
}

#[derive(Debug)]
struct ApiErrorInner {
    status: StatusCode,
    code: &'static str,
    detail: String,
    retryable: bool,
    hint: Option<String>,
    retry_after_ms: Option<u64>,
    wolfgang: Option<Box<BoundedSecurityReport>>,
    governance: Option<Box<PolisGovernanceReport>>,
    conflict: Option<PolicyConflictDetail>,
    budget: Option<BudgetDetail>,
    reconcile: Option<ReconcileHint>,
    billed: Option<BilledAttemptDetail>,
    unsettled: Option<UnsettledAttemptDetail>,
    partial_batch: Option<PartialBatchDetail>,
    partial_run: Option<PartialAutopilotDetail>,
    spoor_trail: Option<crate::tools::AgentSpoorSnapshot>,
}

/// Boxed HTTP error carrier keeping every handler's `Result<_, ApiError>` small on the stack.
#[derive(Debug)]
pub(super) struct ApiError(Box<ApiErrorInner>);

impl ApiError {
    pub(super) fn new(status: StatusCode, code: &'static str, detail: impl Into<String>) -> Self {
        let raw = detail.into();
        Self(Box::new(ApiErrorInner {
            status,
            code,
            detail: bound_diagnostic_detail(&raw, 512),
            retryable: false,
            hint: None,
            retry_after_ms: None,
            wolfgang: None,
            governance: None,
            conflict: None,
            budget: None,
            reconcile: None,
            billed: None,
            unsettled: None,
            partial_batch: None,
            partial_run: None,
            spoor_trail: None,
        }))
    }

    pub(super) fn with_retryable(mut self, retryable: bool) -> Self {
        self.0.retryable = retryable;
        self
    }

    pub(super) fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.0.hint = Some(hint.into());
        self
    }

    pub(super) fn with_retry_after_ms(mut self, ms: u64) -> Self {
        self.0.retry_after_ms = Some(ms);
        self
    }

    pub(super) fn with_wolfgang(mut self, report: BoundedSecurityReport) -> Self {
        self.0.wolfgang = Some(Box::new(report));
        self
    }

    pub(super) fn bad_request(detail: impl Into<String>) -> Self {
        Self::new(StatusCode::BAD_REQUEST, "invalid_request", detail)
    }

    pub(super) fn not_found(detail: impl Into<String>) -> Self {
        Self::new(StatusCode::NOT_FOUND, "not_found", detail)
    }
}

impl From<PipelineError> for ApiError {
    fn from(err: PipelineError) -> Self {
        Self::from_pipeline_error(&err)
    }
}

impl ApiError {
    fn from_pipeline_error(err: &PipelineError) -> Self {
        match err {
            PipelineError::InvalidInput(_) => Self::bad_request(err.to_string()),
            PipelineError::NotFound(_) => Self::not_found(err.to_string()),
            PipelineError::PolicyVersionConflict {
                expected,
                current,
                stage,
                episodes_committed,
            } => {
                let is_post_exec = matches!(
                    stage,
                    crate::pipeline::PolicyConflictStage::PostExecutionPromotion
                );
                let hint = if is_post_exec {
                    format!(
                        "Episodes were already committed and billed against superseded policy v{expected} and are ineligible for promotion against live policy v{current}; do not replay this request. Inspect committed episodes and evaluate v{current} separately once fresh evidence exists for it"
                    )
                } else {
                    "Refresh GET /v1/routes or GET /v1/policy and retry with the latest policy_version".to_owned()
                };
                let mut e = Self::new(
                    StatusCode::CONFLICT,
                    "policy_version_conflict",
                    err.to_string(),
                )
                .with_retryable(!is_post_exec)
                .with_hint(hint);
                e.0.conflict = Some(PolicyConflictDetail {
                    expected_policy_version: *expected,
                    current_policy_version: *current,
                    stage: *stage,
                    episodes_committed: is_post_exec.then_some(*episodes_committed),
                });
                e
            }
            PipelineError::Routing(RoutingError::NoEligibleRoute) => Self::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "no_eligible_route",
                err.to_string(),
            )
            .with_retryable(true)
            .with_retry_after_ms(1_000)
            .with_hint("Check active routes and circuit breaker states via GET /v1/routes"),
            PipelineError::Autopilot(loopem::AutopilotError::SessionRetired { .. }) => {
                Self::new(StatusCode::CONFLICT, "partition_conflict", err.to_string())
            }
            PipelineError::Routing(_)
            | PipelineError::TurnRouting(_)
            | PipelineError::Autopilot(_) => Self::new(
                StatusCode::BAD_REQUEST,
                "routing_or_autopilot_error",
                err.to_string(),
            )
            .with_hint("Check active routes via GET /v1/routes or budget ceilings"),
            PipelineError::SecurityBlocked(report) => {
                let mut e = Self::new(
                    StatusCode::BAD_REQUEST,
                    "security_policy_blocked",
                    report.redacted_summary(),
                )
                .with_hint("Inspect payload via POST /v1/wolfgang/inspect before dispatch");
                e.0.wolfgang = Some(Box::new(BoundedSecurityReport::from_report(report)));
                e
            }
            PipelineError::PostDispatchSecurityBlocked {
                session,
                request_id,
                billed_tokens,
                billed_cost_micro_usd,
                report,
            } => {
                let mut e = Self::new(
                    StatusCode::BAD_REQUEST,
                    "security_policy_blocked",
                    report.redacted_summary(),
                )
                .with_retryable(false)
                .with_hint(
                    "Upstream provider already executed before Wolfgang blocked unsafe tool-call arguments; inspect wolfgang findings and billed/unsettled receipts before retrying with a fresh request",
                );
                e.0.wolfgang = Some(Box::new(BoundedSecurityReport::from_report(report)));
                if let (Some(tokens), Some(cost)) = (billed_tokens, billed_cost_micro_usd) {
                    e.0.billed = Some(BilledAttemptDetail::new(
                        session.get(),
                        request_id.get(),
                        *tokens,
                        *cost,
                    ));
                } else {
                    e.0.unsettled = Some(UnsettledAttemptDetail::new(
                        session.get(),
                        request_id.get(),
                        None,
                    ));
                }
                e
            }
            PipelineError::Polis(PolisLedgerError::UnknownThread { .. })
            | PipelineError::Polis(PolisLedgerError::UnknownFact { .. }) => {
                Self::new(StatusCode::NOT_FOUND, "polis_not_found", err.to_string())
            }
            PipelineError::Polis(PolisLedgerError::CapacityReached { .. }) => Self::new(
                StatusCode::TOO_MANY_REQUESTS,
                "polis_capacity_reached",
                err.to_string(),
            )
            .with_retryable(true),
            PipelineError::Polis(PolisLedgerError::Validation(_)) => Self::new(
                StatusCode::BAD_REQUEST,
                "polis_invalid_fact",
                err.to_string(),
            ),
            PipelineError::Polis(PolisLedgerError::IntegrityMismatch(_)) => Self::new(
                StatusCode::UNPROCESSABLE_ENTITY,
                "polis_integrity_mismatch",
                err.to_string(),
            ),
            PipelineError::Polis(PolisLedgerError::JournalIo(_)) => Self::new(
                StatusCode::INTERNAL_SERVER_ERROR,
                "polis_journal_error",
                err.to_string(),
            )
            .with_retryable(true),
            PipelineError::GovernanceRefused(report) => {
                let mut e = Self::new(
                    StatusCode::FORBIDDEN,
                    "polis_governance_refused",
                    err.to_string(),
                )
                .with_hint("Review charter rules via GET /v1/polis/charters");
                e.0.governance = Some(Box::new(report.clone()));
                e
            }
            PipelineError::SpoorFlowDenied { trail, .. } => {
                let mut e =
                    Self::new(StatusCode::FORBIDDEN, "spoor_flow_denied", err.to_string())
                        .with_retryable(false)
                        .with_hint(
                            "Register or enable a local provider route, enable Wolfgang masking for confidential data, or remove restricted content before calling external providers",
                        );
                e.0.spoor_trail = Some(trail.clone());
                e
            }
            PipelineError::Partition(loup::PartitionError::TooManySubscribers { .. }) => Self::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "subscriber_capacity_reached",
                err.to_string(),
            )
            .with_retryable(true)
            .with_retry_after_ms(1_000),
            PipelineError::Partition(_)
            | PipelineError::DuplicateInFlight { .. }
            | PipelineError::DuplicateEpisodeEvicted { .. } => {
                Self::new(StatusCode::CONFLICT, "partition_conflict", err.to_string())
                    .with_retryable(matches!(err, PipelineError::DuplicateInFlight { .. }))
            }
            PipelineError::BudgetExceeded(b) => {
                let mut e = Self::new(
                    StatusCode::TOO_MANY_REQUESTS,
                    "budget_exceeded",
                    err.to_string(),
                )
                .with_hint("Reduce prompt/verifier count or raise per_request_work_budget");
                let resource = match b.resource {
                    hce::WorkResource::ReadWords => "read_words",
                    hce::WorkResource::Rounds => "rounds",
                    hce::WorkResource::Actions => "actions",
                };
                e.0.budget = Some(BudgetDetail {
                    resource: resource.to_owned(),
                    requested: b.requested,
                    remaining: b.remaining,
                });
                e
            }
            PipelineError::PeakWorkRefused {
                required_peak,
                remaining_total_work,
            } => {
                let mut e = Self::new(
                    StatusCode::TOO_MANY_REQUESTS,
                    "budget_exceeded",
                    err.to_string(),
                )
                .with_hint("Reduce prompt/verifier count or raise per_request_work_budget");
                e.0.budget = Some(BudgetDetail {
                    resource: "peak_work".to_owned(),
                    requested: *required_peak,
                    remaining: *remaining_total_work,
                });
                e
            }
            PipelineError::Provider(p) if p.is_retryable() => Self::new(
                StatusCode::BAD_GATEWAY,
                "upstream_transient",
                bound_provider_error_detail(p),
            )
            .with_retryable(true)
            .with_retry_after_ms(1_000)
            .with_hint("Retry with a stable session and Idempotency-Key; upstream providers may not deduplicate across retries"),
            PipelineError::Provider(p) => Self::new(
                StatusCode::BAD_GATEWAY,
                "upstream_rejected",
                bound_provider_error_detail(p),
            ),
            PipelineError::Optimizer(_) => Self::new(
                StatusCode::UNPROCESSABLE_ENTITY,
                "optimizer_error",
                err.to_string(),
            ),
            PipelineError::Storage(
                loup::StorageError::StaleEpoch { .. }
                | loup::StorageError::WorkspaceVersionConflict { .. }
                | loup::StorageError::LeaseRejected,
            ) => Self::new(StatusCode::CONFLICT, "storage_conflict", err.to_string())
                .with_retryable(true),
            PipelineError::Storage(loup::StorageError::Compacted { .. }) => {
                Self::new(StatusCode::GONE, "storage_compacted", err.to_string())
            }
            PipelineError::Storage(loup::StorageError::PayloadTooLarge { .. }) => Self::new(
                StatusCode::PAYLOAD_TOO_LARGE,
                "payload_too_large",
                err.to_string(),
            ),
            PipelineError::Cancelled { .. } => {
                Self::new(StatusCode::CONFLICT, "request_cancelled", err.to_string())
            }
            PipelineError::PendingBillingCapacityReached { .. } => Self::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "pending_billing_capacity_reached",
                err.to_string(),
            )
            .with_retryable(true)
            .with_hint(
                "Reconcile pending autopilot billing sessions via POST /v1/autopilot/runs/{session}/reconcile",
            ),
            PipelineError::UnsettledSessionCapacityReached { .. } => Self::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "unsettled_session_capacity_reached",
                err.to_string(),
            )
            .with_retryable(true)
            .with_hint(
                "Complete a durable turn on an existing session or retire older unsettled sessions via ServicePipeline::retire_unsettled_sessions_through(floor) to free allocator slots while preserving ID non-reuse",
            ),
            PipelineError::UnsettledDispatch {
                session,
                request_id,
                attempt_id,
                ..
            } => {
                let mut e = Self::new(
                    StatusCode::SERVICE_UNAVAILABLE,
                    "unsettled_dispatch",
                    err.to_string(),
                )
                .with_hint(format!(
                    "Reconcile session {} attempt {} (attempt_id={attempt_id}) via POST /v1/autopilot/runs/{}/reconcile",
                    session.get(),
                    request_id.get(),
                    session.get()
                ));
                e.0.reconcile = Some(ReconcileHint::new(
                    session.get(),
                    request_id.get(),
                    attempt_id.clone(),
                ));
                e
            }
            PipelineError::StaleReconcileAttempt { .. } => Self::new(
                StatusCode::CONFLICT,
                "stale_reconcile_attempt",
                err.to_string(),
            )
            .with_retryable(false)
            .with_hint(
                "Supplied attempt_id does not match the live unsettled attempt (it may belong to an earlier process epoch or lease); inspect GET /v1/autopilot/runs/pending for active attempt_ids",
            ),
            PipelineError::UnmeasuredDispatchFailed {
                session,
                request_id,
                ..
            } => {
                let mut e = Self::new(
                    StatusCode::BAD_GATEWAY,
                    "unmeasured_dispatch_failed",
                    err.to_string(),
                )
                .with_retryable(false)
                .with_hint(
                    "Upstream provider may have executed with unmeasured usage before completion or durable commit failed; inspect unsettled attempt coordinates and do not automatically replay with a fresh request_id",
                );
                e.0.unsettled = Some(UnsettledAttemptDetail::new(
                    session.get(),
                    request_id.get(),
                    None,
                ));
                e
            }
            PipelineError::BilledDispatchFailed {
                session,
                request_id,
                billed_tokens,
                billed_cost_micro_usd,
                ..
            } => {
                let mut e = Self::new(
                    StatusCode::CONFLICT,
                    "billed_dispatch_failed",
                    err.to_string(),
                )
                .with_retryable(false)
                .with_hint(
                    "Upstream provider already billed this attempt before storage commit failed; do not automatically replay with a fresh request_id",
                );
                e.0.billed = Some(BilledAttemptDetail::new(
                    session.get(),
                    request_id.get(),
                    *billed_tokens,
                    *billed_cost_micro_usd,
                ));
                e
            }
            PipelineError::FailureReceiptCompacted { .. } => Self::new(
                StatusCode::CONFLICT,
                "failure_receipt_compacted",
                err.to_string(),
            )
            .with_retryable(false)
            .with_hint(
                "Request coordinate is at or below a compacted post-dispatch failure floor and its detailed receipt is no longer retained; do not retry this coordinate and use a higher request_id or a fresh session",
            ),
            PipelineError::BatchPartialFailure {
                episodes_committed,
                sibling_dispatches_started,
                billed_attempts,
                unsettled_attempts,
                additional_billing_failures_omitted,
                cause,
            } => {
                let inner_err = Self::from_pipeline_error(cause.as_ref());
                let sanitized_detail = format!(
                    "batch partially failed after committing {episodes_committed} episode(s) (sibling_dispatches_started={sibling_dispatches_started}): {}",
                    inner_err.0.detail
                );
                let mut e = Self::new(
                    inner_err.0.status,
                    "batch_partial_failure",
                    sanitized_detail,
                )
                .with_retryable(false)
                .with_hint(format!(
                    "Batch aborted after committing {episodes_committed} episode(s); do NOT automatically replay this batch request without inspecting committed episodes and partial_batch billing receipts"
                ));
                let mapped_billed: Vec<BilledAttemptDetail> = billed_attempts
                    .iter()
                    .map(|b| {
                        BilledAttemptDetail::new(
                            b.session.get(),
                            b.request_id.get(),
                            b.billed_tokens,
                            b.billed_cost_micro_usd,
                        )
                    })
                    .collect();
                let mapped_unsettled: Vec<UnsettledAttemptDetail> = unsettled_attempts
                    .iter()
                    .map(|u| {
                        UnsettledAttemptDetail::new(
                            u.session.get(),
                            u.request_id.get(),
                            u.attempt_id.clone(),
                        )
                    })
                    .collect();
                e.0.wolfgang = inner_err.0.wolfgang;
                e.0.conflict = inner_err.0.conflict;
                e.0.budget = inner_err.0.budget;
                e.0.spoor_trail = inner_err.0.spoor_trail;
                e.0.reconcile = inner_err.0.reconcile.or_else(|| {
                    mapped_unsettled.iter().find_map(|u| {
                        u.attempt_id
                            .as_ref()
                            .map(|aid| ReconcileHint::new(u.session_id, u.request_id, aid.clone()))
                    })
                });
                e.0.billed = inner_err.0.billed.or_else(|| mapped_billed.first().cloned());
                e.0.unsettled = inner_err
                    .0
                    .unsettled
                    .or_else(|| mapped_unsettled.first().cloned());
                e.0.partial_batch = Some(PartialBatchDetail {
                    episodes_committed: *episodes_committed,
                    sibling_dispatches_started: *sibling_dispatches_started,
                    billed_attempts: mapped_billed,
                    unsettled_attempts: mapped_unsettled,
                    additional_billing_failures_omitted: *additional_billing_failures_omitted,
                });
                e
            }
            PipelineError::AutopilotPartialFailure {
                session,
                turns_executed,
                episode_ids,
                billing_settled,
                session_released,
                total_tokens_exact,
                total_cost_micro_usd_exact,
                pending_billing_attempt_ids,
                cause,
            } => {
                let inner_err = Self::from_pipeline_error(cause.as_ref());
                let sanitized_detail = format!(
                    "autopilot session {} partially failed after {turns_executed} turn(s) (total_tokens={total_tokens_exact}, total_cost_micro_usd={total_cost_micro_usd_exact}): {}",
                    session.get(),
                    inner_err.0.detail
                );
                let mut e = Self::new(
                    inner_err.0.status,
                    "autopilot_partial_failure",
                    sanitized_detail,
                )
                .with_retryable(false)
                .with_hint(format!(
                    "Autopilot session {} aborted after {turns_executed} turn(s); inspect partial_run accounting before retrying or reconciling",
                    session.get()
                ));
                e.0.wolfgang = inner_err.0.wolfgang;
                e.0.conflict = inner_err.0.conflict;
                e.0.budget = inner_err.0.budget;
                e.0.billed = inner_err.0.billed;
                e.0.unsettled = inner_err.0.unsettled;
                e.0.spoor_trail = inner_err.0.spoor_trail;
                e.0.reconcile = inner_err.0.reconcile.or_else(|| {
                    pending_billing_attempt_ids
                        .iter()
                        .next()
                        .map(|(&req_id, aid)| ReconcileHint::new(session.get(), req_id, aid.clone()))
                });
                e.0.partial_run = Some(PartialAutopilotDetail {
                    session_id: session.get(),
                    session_id_str: session.get().to_string(),
                    turns_executed: *turns_executed,
                    episode_ids: episode_ids.iter().map(|id| id.get()).collect(),
                    billing_settled: *billing_settled,
                    session_released: *session_released,
                    total_tokens: (*total_tokens_exact).min(u128::from(u64::MAX)) as u64,
                    total_tokens_str: total_tokens_exact.to_string(),
                    total_cost_micro_usd: (*total_cost_micro_usd_exact).min(u128::from(u64::MAX))
                        as u64,
                    total_cost_micro_usd_str: total_cost_micro_usd_exact.to_string(),
                    pending_billing_attempt_ids: pending_billing_attempt_ids.clone(),
                });
                e
            }
            PipelineError::Storage(_)
            | PipelineError::Executor(_)
            | PipelineError::WolfgangConfig(_)
            | PipelineError::Internal(_) => Self::new(
                StatusCode::INTERNAL_SERVER_ERROR,
                "internal_error",
                err.to_string(),
            ),
        }
    }
}

fn bound_diagnostic_detail(raw: &str, max_bytes: usize) -> String {
    crate::wolfgang::bound_redacted_diagnostic(raw, max_bytes)
}

impl ApiError {
    /// Serializes this error into an OpenAI-compatible SSE `{"error": ...}` JSON payload while
    /// preserving all structured Lupum billing, reconciliation, conflict, budget, security, and
    /// partial-execution metadata alongside `code`, `message`, `retryable`, `hint`, and
    /// `request_id`.
    pub(super) fn into_openai_sse_error_json(
        self,
        sse_request_id: Option<String>,
    ) -> serde_json::Value {
        let inner = *self.0;
        let mut obj = serde_json::Map::new();
        obj.insert(
            "code".to_owned(),
            serde_json::Value::String(inner.code.to_owned()),
        );
        obj.insert(
            "message".to_owned(),
            serde_json::Value::String(inner.detail),
        );
        obj.insert(
            "retryable".to_owned(),
            serde_json::Value::Bool(inner.retryable),
        );
        if let Some(req_id) = sse_request_id {
            obj.insert("request_id".to_owned(), serde_json::Value::String(req_id));
        }
        if let Some(hint) = inner.hint {
            obj.insert("hint".to_owned(), serde_json::Value::String(hint));
        }
        if let Some(ms) = inner.retry_after_ms {
            obj.insert("retry_after_ms".to_owned(), serde_json::json!(ms));
        }
        if let Some(v) = inner.wolfgang
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("wolfgang".to_owned(), j);
        }
        if let Some(v) = inner.governance
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("governance".to_owned(), j);
        }
        if let Some(v) = inner.conflict
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("conflict".to_owned(), j);
        }
        if let Some(v) = inner.budget
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("budget".to_owned(), j);
        }
        if let Some(v) = inner.reconcile
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("reconcile".to_owned(), j);
        }
        if let Some(v) = inner.billed
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("billed".to_owned(), j);
        }
        if let Some(v) = inner.unsettled
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("unsettled".to_owned(), j);
        }
        if let Some(v) = inner.partial_batch
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("partial_batch".to_owned(), j);
        }
        if let Some(v) = inner.partial_run
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("partial_run".to_owned(), j);
        }
        if let Some(v) = inner.spoor_trail
            && let Ok(j) = serde_json::to_value(v)
        {
            obj.insert("spoor_trail".to_owned(), j);
        }
        serde_json::json!({ "error": serde_json::Value::Object(obj) })
    }
}

fn bound_provider_error_detail(err: &crate::provider::ProviderError) -> String {
    const MAX_PROVIDER_DETAIL_BYTES: usize = 256;
    bound_diagnostic_detail(&err.to_string(), MAX_PROVIDER_DETAIL_BYTES)
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        let inner = *self.0;
        let retry_after_secs = inner.retry_after_ms.map(|ms| ms.div_ceil(1_000).max(1));
        let mut resp = (
            inner.status,
            Json(ErrorBody {
                error: inner.code,
                detail: inner.detail,
                retryable: inner.retryable,
                request_id: current_request_id(),
                hint: inner.hint,
                retry_after_ms: inner.retry_after_ms,
                wolfgang: inner.wolfgang,
                governance: inner.governance,
                conflict: inner.conflict,
                budget: inner.budget,
                reconcile: inner.reconcile,
                billed: inner.billed,
                unsettled: inner.unsettled,
                partial_batch: inner.partial_batch,
                partial_run: inner.partial_run,
                spoor_trail: inner.spoor_trail,
            }),
        )
            .into_response();
        if let Some(secs) = retry_after_secs
            && let Ok(val) = HeaderValue::from_str(&secs.to_string())
        {
            resp.headers_mut().insert(RETRY_AFTER, val);
        }
        resp
    }
}

/// Serialized per-verifier signal attached to episodes and OpenAI `lupum` metadata.
#[derive(Clone, Debug, Serialize)]
pub struct VerifierSignalDto {
    /// Registered or inline verifier identifier.
    pub verifier_id: String,
    /// Whether this verifier passed.
    pub passed: bool,
    /// Signed reward score in basis points (`-10_000..=10_000`).
    pub score_bps: i32,
    /// Exact deterministic work units charged by this verifier.
    pub cost_work: u64,
    /// Redacted human-readable diagnostic detail.
    pub detail: String,
}

#[derive(Debug, Serialize)]
pub(super) struct EpisodeDto {
    episode_id: u64,
    log_offset: u64,
    session_id: u64,
    request_id: u64,
    task_group: Option<String>,
    policy_version: u64,
    pub(super) route_id: String,
    provider: String,
    model: String,
    content: String,
    prompt_tokens: u64,
    completion_tokens: u64,
    total_tokens: u64,
    cost_micro_usd: u64,
    latency_us: u64,
    verified_pass: bool,
    pub(super) mean_score_bps: i32,
    total_work: u64,
    verifiers: Vec<VerifierSignalDto>,
    #[serde(skip_serializing_if = "Option::is_none")]
    spoor_trail: Option<crate::tools::AgentSpoorSnapshot>,
    #[serde(skip_serializing_if = "Option::is_none")]
    spoor_rises: Option<u32>,
}

pub(super) fn baseline_verifier_masker() -> &'static crate::wolfgang::WolfgangInspector {
    crate::wolfgang::baseline_secret_masker()
}

pub(super) fn sanitize_verifier_id(pipeline: Option<&ServicePipeline>, raw: &str) -> String {
    let mut candidate = raw.to_owned();
    if let Some(inspector) = pipeline.and_then(ServicePipeline::wolfgang_inspector) {
        inspector.mask_ingress_text(&mut candidate);
        let _ = inspector.sanitize_response_text(&mut candidate);
    }
    let _ = baseline_verifier_masker().sanitize_response_text(&mut candidate);
    if candidate != raw {
        "redacted-verifier".to_owned()
    } else {
        candidate
    }
}

const MAX_VERIFIER_DETAIL_CHARS: usize = 512;

/// Sanitizes verifier diagnostic details across every `VerifierSignalDto` surface
/// (`EpisodeDto`, `OpenAiLupumMetadata`, listings, exports), applying stricter configured
/// Wolfgang rules first and always enforcing baseline credential masking plus a 512-char bound.
pub(super) fn sanitize_verifier_detail(pipeline: Option<&ServicePipeline>, raw: &str) -> String {
    let mut detail = raw.to_owned();
    if let Some(inspector) = pipeline.and_then(ServicePipeline::wolfgang_inspector) {
        let _ = inspector.sanitize_response_text(&mut detail);
    }
    let _ = baseline_verifier_masker().sanitize_response_text(&mut detail);
    if detail.chars().count() > MAX_VERIFIER_DETAIL_CHARS {
        let truncated: String = detail.chars().take(MAX_VERIFIER_DETAIL_CHARS).collect();
        format!("{truncated}...")
    } else {
        detail
    }
}

impl EpisodeDto {
    pub(super) fn from_with_spoor(
        pipeline: &ServicePipeline,
        ep: &EpisodeRecord,
        spoor: Option<&crate::episode_frame::EpisodeSpoorProvenance>,
    ) -> Self {
        Self::build(Some(pipeline), ep, spoor)
    }

    fn build(
        pipeline: Option<&ServicePipeline>,
        ep: &EpisodeRecord,
        spoor: Option<&crate::episode_frame::EpisodeSpoorProvenance>,
    ) -> Self {
        let (spoor_trail, spoor_rises) =
            spoor.map_or((None, None), |s| (Some(s.trail.clone()), Some(s.rises)));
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
            total_tokens: ep.response.usage.total_tokens().unwrap_or_else(|| {
                ep.response
                    .usage
                    .prompt_tokens
                    .saturating_add(ep.response.usage.completion_tokens)
            }),
            cost_micro_usd: ep.cost_micro_usd,
            latency_us: ep.response.latency_us,
            verified_pass: ep.all_verifiers_passed(),
            mean_score_bps: ep.mean_score_bps(),
            total_work: ep.total_work(),
            verifiers: ep
                .verifiers
                .iter()
                .map(|v| VerifierSignalDto {
                    verifier_id: sanitize_verifier_id(pipeline, v.verifier_id.as_str()),
                    passed: v.passed,
                    score_bps: v.score_bps(),
                    cost_work: v.cost_work,
                    detail: sanitize_verifier_detail(pipeline, &v.detail),
                })
                .collect(),
            spoor_trail,
            spoor_rises,
        }
    }
}

impl From<&EpisodeRecord> for EpisodeDto {
    fn from(ep: &EpisodeRecord) -> Self {
        Self::build(None, ep, None)
    }
}

pub(super) fn parse_role(raw: &str) -> Result<Role, ApiError> {
    match raw {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        _ => Err(ApiError::bad_request(
            "unsupported message role; expected one of: system, user, assistant, tool",
        )),
    }
}

pub(super) fn parse_optional_name(raw: Option<String>) -> Result<Option<ValidatedName>, ApiError> {
    raw.map(ValidatedName::new)
        .transpose()
        .map_err(|err| ApiError::bad_request(err.to_string()))
}

/// Maximum explicit verifier IDs accepted per HTTP request (keeps `lupe` plan within step cap).
const MAX_HTTP_VERIFIERS: usize = 32;

pub(super) fn parse_names(raw: Vec<String>) -> Result<Vec<ValidatedName>, ApiError> {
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

pub(super) const fn default_campaign_episodes_per_route() -> u32 {
    2
}

/// Per-rollout GRPO/RLOO advantage entry inside [`DetailedGroupAdvantageDto`].
#[derive(Clone, Debug, Serialize)]
pub struct RolloutAdvantageDto {
    /// Committed episode identifier.
    pub episode_id: u64,
    /// Raw normalized verifier reward (`score_bps / 10_000.0`).
    pub reward: f64,
    /// Group-centered advantage `reward - group_mean`.
    pub centered_advantage: f64,
    /// Leave-one-out advantage (or `0.0` for singleton groups).
    pub rloo_advantage: f64,
    /// Unit-variance GRPO z-score (or `0.0` for zero-variance groups).
    pub z_score: f64,
}

/// Exact `ExactSum64` group-relative advantage summary for one task group.
#[derive(Clone, Debug, Serialize)]
pub struct DetailedGroupAdvantageDto {
    /// Task group identifier.
    pub task_group: String,
    /// Mean normalized reward.
    pub mean_reward: f64,
    /// Certified outward interval `(lo, hi)` enclosing the exact rational reward sum.
    pub sum_bounds: (f64, f64),
    /// Exact integer numerator of the rational squared-deviation sum (decimal string).
    pub exact_sq_dev_numerator: String,
    /// Number of rollouts in the group.
    pub rollout_count: usize,
    /// Ordered per-rollout advantages.
    pub advantages: Vec<RolloutAdvantageDto>,
}

pub(super) fn detailed_group_dto(g: lupo::GroupAdvantageReport) -> DetailedGroupAdvantageDto {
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

/// Single route arm weight delta proposed or applied by `lupo`.
#[derive(Clone, Debug, Serialize)]
pub struct WeightDeltaDto {
    /// Route identifier.
    pub route_id: String,
    /// Previous weight before promotion.
    pub old_weight: u32,
    /// Candidate or applied weight after promotion.
    pub new_weight: u32,
}

/// Per-route arm telemetry aggregated during `lupo` evaluation.
#[derive(Clone, Debug, Serialize)]
pub struct RouteArmStatsDto {
    /// Route identifier.
    pub route_id: String,
    /// Total observed episodes routed to this arm.
    pub episodes: u64,
    /// Observed episodes where at least one verifier ran.
    pub verified_episodes: u64,
    /// Observed episodes where every verifier passed.
    pub verified_passes: u64,
    /// Mean normalized reward on this arm.
    pub mean_reward: f64,
    /// Mean micro-USD cost per episode on this arm.
    pub mean_cost_micro_usd: u64,
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn openapi_operations_match_build_router_routes_and_methods() {
        let src = include_str!("mod.rs");
        let start = src
            .find("pub fn build_router(")
            .expect("build_router definition present");
        let end = src[start..]
            .find(".with_state(pipeline)")
            .map(|offset| start + offset)
            .expect("build_router terminates with .with_state(pipeline)");
        let router_block = &src[start..end];

        let mut mounted: BTreeSet<(String, String)> = BTreeSet::new();
        for segment in router_block.split(".route(").skip(1) {
            let trimmed = segment.trim_start();
            assert!(
                trimmed.starts_with('"'),
                "expected string literal path after .route("
            );
            let rest = &trimmed[1..];
            let quote_end = rest.find('"').expect("closing quote for route path");
            let raw_path = &rest[..quote_end];
            let normalized_path = raw_path.replace("{*key}", "{key}");
            let handler_expr = &rest[quote_end + 1..];

            let mut found_method = false;
            for method in ["get", "post", "put", "delete", "head", "patch"] {
                let needle_fn = format!("{method}(");
                let needle_chain = format!(".{method}(");
                if handler_expr.contains(&needle_fn) || handler_expr.contains(&needle_chain) {
                    // Guard against matching substrings like `target(` inside handler names.
                    let mut search_from = 0;
                    while let Some(pos) = handler_expr[search_from..].find(&needle_fn) {
                        let abs = search_from + pos;
                        let prev = handler_expr[..abs].chars().next_back();
                        let is_boundary =
                            prev.is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_');
                        if is_boundary {
                            mounted.insert((normalized_path.clone(), method.to_owned()));
                            found_method = true;
                            break;
                        }
                        search_from = abs + needle_fn.len();
                    }
                }
            }
            assert!(
                found_method,
                "failed to extract HTTP method(s) for route `{raw_path}`"
            );
        }

        let mut documented: BTreeSet<(String, String)> = BTreeSet::new();
        for &(path, method, summary) in OPENAPI_OPERATIONS {
            assert!(
                !summary.trim().is_empty(),
                "OpenAPI summary must be non-empty for {method} {path}"
            );
            assert!(
                documented.insert((path.to_owned(), method.to_owned())),
                "duplicate OpenAPI entry for {method} {path}"
            );
        }

        let missing: Vec<_> = mounted.difference(&documented).collect();
        let extra: Vec<_> = documented.difference(&mounted).collect();
        assert!(
            missing.is_empty() && extra.is_empty(),
            "OpenAPI spec drifted from build_router: missing={missing:?}, extra={extra:?}"
        );
    }

    proptest::proptest! {
        #[test]
        fn if_match_policy_version_round_trips_strong_weak_and_bare_etags(version in 1u64..=1_000_000) {
            let mut strong = HeaderMap::new();
            strong.insert(IF_MATCH, policy_etag_header(version));
            proptest::prop_assert_eq!(parse_if_match_policy_version(&strong).unwrap(), Some(version));

            let mut weak = HeaderMap::new();
            weak.insert(IF_MATCH, HeaderValue::from_str(&format!("W/\"policy-v{version}\"")).unwrap());
            proptest::prop_assert_eq!(parse_if_match_policy_version(&weak).unwrap(), Some(version));

            let mut bare = HeaderMap::new();
            bare.insert(IF_MATCH, HeaderValue::from_str(&format!("policy-v{version}")).unwrap());
            proptest::prop_assert_eq!(parse_if_match_policy_version(&bare).unwrap(), Some(version));
        }

        #[test]
        fn caller_request_id_validation_rejects_control_spaces_and_oversized(raw in ".*") {
            let valid = is_valid_caller_request_id(&raw);
            if valid {
                proptest::prop_assert!((1..=64).contains(&raw.len()));
                proptest::prop_assert!(raw.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')));
            }
        }
    }

    #[test]
    fn if_match_rejects_zero_and_malformed_values_and_allows_wildcard() {
        let mut wildcard = HeaderMap::new();
        wildcard.insert(IF_MATCH, HeaderValue::from_static("*"));
        assert_eq!(parse_if_match_policy_version(&wildcard).unwrap(), None);

        for bad in [
            "\"policy-v0\"",
            "\"policy-v01\"",
            "\"policy-v+1\"",
            "\"policy-v1",
            "\"\"policy-v1\"\"",
            "W/policy-v1",
            "\"policy-v1\", \"policy-v2\"",
            "policy-v",
            "\"other-v1\"",
            "",
        ] {
            let mut headers = HeaderMap::new();
            headers.insert(IF_MATCH, HeaderValue::from_str(bad).unwrap());
            assert!(
                parse_if_match_policy_version(&headers).is_err(),
                "expected `{bad}` to be rejected"
            );
        }

        let mut multi = HeaderMap::new();
        multi.append(IF_MATCH, HeaderValue::from_static("\"policy-v1\""));
        multi.append(IF_MATCH, HeaderValue::from_static("\"policy-v2\""));
        assert!(parse_if_match_policy_version(&multi).is_err());
    }

    #[test]
    fn json_media_type_parser_enforces_rfc9110_subtype_and_parameters() {
        for good in [
            "application/json",
            "APPLICATION/JSON",
            "application/json; charset=utf-8",
            "application/problem+json",
            "application/vnd.api+json; charset=\"utf-8\"; ext=\"a;b\"",
            "  application/merge-patch+json ; charset=utf-8 ",
        ] {
            let mut h = HeaderMap::new();
            h.insert(CONTENT_TYPE, HeaderValue::from_str(good).unwrap());
            assert!(
                has_json_content_type(&h),
                "expected `{good}` to be accepted"
            );
        }

        for bad in [
            "",
            "text/json",
            "application/foo/bar+json",
            "application/invalid type+json",
            "application/+json",
            "application/json;",
            "application/json; charset",
            "application/json; charset=\"unterminated",
            "application/json; bad param=1",
            "application/json; charset=utf 8",
            "application/json; =utf-8",
        ] {
            let mut h = HeaderMap::new();
            h.insert(CONTENT_TYPE, HeaderValue::from_str(bad).unwrap());
            assert!(
                !has_json_content_type(&h),
                "expected `{bad}` to be rejected"
            );
        }

        let mut multi = HeaderMap::new();
        multi.append(CONTENT_TYPE, HeaderValue::from_static("application/json"));
        multi.append(CONTENT_TYPE, HeaderValue::from_static("application/json"));
        assert!(!has_json_content_type(&multi));
    }

    #[test]
    fn bound_diagnostic_detail_bounds_repeated_incomplete_pem_headers_in_linear_time() {
        let huge = format!("invalid identifier: {}", "-----BEGIN ".repeat(10_000));
        let started = std::time::Instant::now();
        let bounded = bound_diagnostic_detail(&huge, 512);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(2),
            "bound_diagnostic_detail must stay fast on large incomplete PEM headers, took {:?}",
            started.elapsed()
        );
        assert!(bounded.ends_with("...(truncated)"));
        assert!(bounded.len() <= 512 + "...(truncated)".len());
    }
}
