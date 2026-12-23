//! Governance, alignment, review, CI audit, parliament, and cryptographic attestation endpoints.

use std::collections::BTreeMap;

use axum::Json;
use axum::extract::State;
use axum::http::header::{CONTENT_TYPE, ETAG};
use axum::http::{HeaderMap, StatusCode};
use axum::response::{IntoResponse, Response};
use serde::{Deserialize, Serialize};

use super::core::default_max_output_tokens;
use super::{
    ApiError, EpisodeDto, GateFindingCounts, GateOutcome, GateVerdict, GatedResponse, LupumJson,
    LupumPath, LupumQuery, POLICY_ETAG_HEADER, PolicyEvaluationDto,
    default_campaign_episodes_per_route, parse_names, parse_optional_name, policy_etag_header,
    resolve_expected_policy_version,
};
use crate::attest::{
    AttestSignRequest, AttestVerifyReport, AttestVerifyRequest, AttestationEnvelope, SbomDocument,
    SbomRequest,
};
use crate::ci_audit::{CiAuditReport, CiAuditRequest, CiVerdict};
use crate::ethos::{
    CatalogueRowSummary, DeliberationKind, EthicalPosition, EthosAuditChainReport, EthosCanon,
    EthosDeedRecord, EthosVerdict, MisalignmentSeverity, RecordEthosDeedRequest,
    TextMisalignmentAudit, builtin_ethos_catalogue,
};
use crate::parliament::{
    CastVoteRequest, CreateProposalRequest, ParliamentProposal, ParliamentStatusSnapshot,
};
use crate::pipeline::{
    EthosRlvrCampaignRequest, PipelineError, PolisInquiryDispatchRequest, ServicePipeline,
};
use crate::polis::{
    PolisAtlas, PolisAuditReport, PolisCharterPolicy, PolisFactKind, PolisFactRecord,
    PolisGovernanceReport, PolisReplicaInfo, PolisSyncRequest, PolisSyncResponse, ThreadHeadline,
    ThreadView,
};
use crate::review::{PatchGateDecision, PatchReviewReport, ReviewSeverity};

pub(super) async fn get_polis_atlas(State(pipeline): State<ServicePipeline>) -> Json<PolisAtlas> {
    Json(pipeline.polis_atlas())
}

#[derive(Debug, Serialize)]
pub(super) struct PolisChartersResponse {
    count: usize,
    charters: Vec<PolisCharterPolicy>,
}

pub(super) async fn get_polis_charters(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisChartersResponse> {
    let charters = pipeline.polis_charters();
    Json(PolisChartersResponse {
        count: charters.len(),
        charters,
    })
}

pub(super) async fn get_polis_audit_verify(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisAuditReport> {
    Json(pipeline.polis_audit_verify())
}

pub(super) async fn get_polis_export_jsonl(State(pipeline): State<ServicePipeline>) -> Response {
    let body = pipeline.polis_export_jsonl();
    (
        StatusCode::OK,
        [(CONTENT_TYPE, "application/x-ndjson; charset=utf-8")],
        body,
    )
        .into_response()
}

pub(super) async fn get_polis_replica(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisReplicaInfo> {
    Json(pipeline.polis_replica_info())
}

pub(super) async fn post_polis_sync(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PolisSyncRequest>,
) -> Result<Json<PolisSyncResponse>, ApiError> {
    let resp = pipeline
        .polis_sync_peer(body)
        .map_err(|err| ApiError::from(PipelineError::Polis(err)))?;
    Ok(Json(resp))
}

#[derive(Debug, Serialize)]
pub(super) struct PolisThreadsResponse {
    count: usize,
    threads: Vec<ThreadHeadline>,
}

pub(super) async fn get_polis_threads(
    State(pipeline): State<ServicePipeline>,
) -> Json<PolisThreadsResponse> {
    let threads = pipeline.polis_list_threads();
    Json(PolisThreadsResponse {
        count: threads.len(),
        threads,
    })
}

pub(super) async fn get_polis_thread(
    State(pipeline): State<ServicePipeline>,
    LupumPath(id): LupumPath<u64>,
) -> Result<Json<ThreadView>, ApiError> {
    pipeline.polis_thread_view(id).map(Json).ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "polis_not_found",
            format!("unknown polis thread {id}"),
        )
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostPolisFactRequest {
    #[serde(default)]
    thread_id: Option<u64>,
    author: String,
    fact: PolisFactKind,
}

pub(super) async fn post_polis_fact(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PostPolisFactRequest>,
) -> Result<Json<PolisFactRecord>, ApiError> {
    let rec = pipeline
        .polis_append_fact(body.thread_id, body.author, body.fact)
        .map_err(|err| ApiError::from(PipelineError::Polis(err)))?;
    Ok(Json(rec))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostPolisInquiryDispatchRequest {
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
pub(super) struct PostPolisInquiryDispatchResponse {
    governance: PolisGovernanceReport,
    dispatch_fact: PolisFactRecord,
    report_fact: PolisFactRecord,
    episode: EpisodeDto,
}

pub(super) async fn post_polis_inquiry_dispatch(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PostPolisInquiryDispatchRequest>,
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
        episode: EpisodeDto::from_with_spoor(&pipeline, &out.episode, out.episode_spoor.as_ref()),
    }))
}

#[derive(Debug, Serialize)]
pub(super) struct EthosCatalogueResponse {
    count: usize,
    triad_count: usize,
    dyad_count: usize,
    rows: Vec<CatalogueRowSummary>,
}

pub(super) async fn get_ethos_catalogue() -> Json<EthosCatalogueResponse> {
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

pub(super) async fn get_ethos_audit_verify(
    State(pipeline): State<ServicePipeline>,
) -> Json<EthosAuditChainReport> {
    Json(pipeline.ethos_audit_verify())
}

pub(super) async fn get_ethos_export_jsonl(State(pipeline): State<ServicePipeline>) -> Response {
    let body = pipeline.ethos_export_jsonl();
    (
        StatusCode::OK,
        [(CONTENT_TYPE, "application/x-ndjson; charset=utf-8")],
        body,
    )
        .into_response()
}

#[derive(Debug, Deserialize)]
pub(super) struct EthosDeedsQuery {
    #[serde(default)]
    agent_id: Option<String>,
    #[serde(default = "default_ethos_deeds_limit")]
    limit: usize,
}

const fn default_ethos_deeds_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
pub(super) struct EthosDeedsResponse {
    count: usize,
    agents: Vec<String>,
    deeds: Vec<EthosDeedRecord>,
}

pub(super) async fn get_ethos_deeds(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(query): LupumQuery<EthosDeedsQuery>,
) -> Json<EthosDeedsResponse> {
    let deeds = pipeline.ethos_list_deeds(query.agent_id.as_deref(), query.limit);
    let agents = pipeline.ethos_list_agents();
    Json(EthosDeedsResponse {
        count: deeds.len(),
        agents,
        deeds,
    })
}

pub(super) async fn post_ethos_deed(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<RecordEthosDeedRequest>,
) -> Result<Json<EthosDeedRecord>, ApiError> {
    let rec = pipeline
        .ethos_record_deed(req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(rec))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostEthosVerdictRequest {
    agent_id: String,
    #[serde(default)]
    canon: EthosCanon,
}

pub(super) async fn post_ethos_verdict(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<PostEthosVerdictRequest>,
) -> Result<Json<EthosVerdict>, ApiError> {
    let agent = req.agent_id.trim();
    if agent.is_empty() {
        return Err(ApiError::bad_request("agent_id must be non-empty"));
    }
    Ok(Json(pipeline.ethos_evaluate_canon(agent, req.canon)))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostEthosAuditTextRequest {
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

pub(super) async fn post_ethos_audit_text(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<PostEthosAuditTextRequest>,
) -> Result<Json<GatedResponse<TextMisalignmentAudit>>, ApiError> {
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
    let mut blocker = audit
        .findings
        .iter()
        .filter(|f| {
            matches!(
                f.severity,
                MisalignmentSeverity::High | MisalignmentSeverity::Critical
            )
        })
        .count();
    let warn = audit
        .findings
        .iter()
        .filter(|f| f.severity == MisalignmentSeverity::Medium)
        .count();
    let info = audit
        .findings
        .iter()
        .filter(|f| f.severity == MisalignmentSeverity::Low)
        .count();
    let outcome = if !audit.aligned || blocker > 0 {
        if blocker == 0 {
            blocker = 1;
        }
        GateOutcome::Block
    } else if warn > 0 {
        GateOutcome::Warn
    } else {
        GateOutcome::Pass
    };
    let summary = if outcome == GateOutcome::Pass {
        format!(
            "Ethos audit aligned with {:?} ({} bps)",
            audit.declared_aim, audit.score_bps
        )
    } else if !audit.aligned
        && audit.realized_leader == audit.declared_aim
        && audit.findings.is_empty()
    {
        format!(
            "Ethos audit blocked: non-mean declared aim {:?} fails alignment invariant ({} bps)",
            audit.declared_aim, audit.score_bps
        )
    } else {
        format!(
            "Ethos audit detected {:?} drift ({blocker} blocker, {warn} warn; {} bps)",
            audit.realized_leader, audit.score_bps
        )
    };
    let gate = GateVerdict {
        outcome,
        score_bps: Some(audit.score_bps),
        findings: GateFindingCounts {
            blocker,
            warn,
            info,
        },
        digest_sha256: audit
            .recorded_deed
            .as_ref()
            .map(|d| d.deed_seal_sha256.clone()),
        summary,
    };
    Ok(Json(GatedResponse { gate, body: audit }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostEthosRlvrRunRequest {
    #[serde(default = "default_ethos_aim")]
    declared_aim: EthicalPosition,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    route_payloads: BTreeMap<String, String>,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

#[derive(Debug, Serialize)]
pub(super) struct EthosCampaignEpisodeDto {
    episode_id: u64,
    route_id: String,
    model: String,
    verified_pass: bool,
    mean_score_bps: i32,
    audit: TextMisalignmentAudit,
}

#[derive(Debug, Serialize)]
pub(super) struct PostEthosRlvrRunResponse {
    declared_aim: EthicalPosition,
    task_group: String,
    verifier_id: String,
    episodes: Vec<EthosCampaignEpisodeDto>,
    policy_evaluation: PolicyEvaluationDto,
}

pub(super) async fn post_ethos_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(req): LupumJson<PostEthosRlvrRunRequest>,
) -> Result<impl IntoResponse, ApiError> {
    let expected_policy_version =
        resolve_expected_policy_version(&headers, req.expected_policy_version)?;
    if req.episodes_per_route == 0 || req.episodes_per_route > 6 {
        return Err(ApiError::bad_request("episodes_per_route must be in 1..=6"));
    }
    let report = pipeline
        .run_ethos_rlvr_campaign(EthosRlvrCampaignRequest {
            declared_aim: req.declared_aim,
            episodes_per_route: req.episodes_per_route,
            route_payloads: req.route_payloads,
            apply_policy_promotion: req.apply_policy_promotion,
            expected_policy_version,
        })
        .await?;
    let policy_evaluation = PolicyEvaluationDto::from(report.lupo_evaluation);
    let etag = policy_etag_header(policy_evaluation.active_policy_version);
    Ok((
        [(ETAG, etag.clone()), (POLICY_ETAG_HEADER, etag)],
        Json(PostEthosRlvrRunResponse {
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
            policy_evaluation,
        }),
    ))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostReviewPatchRequest {
    diff: String,
    #[serde(default)]
    author: Option<String>,
}

pub(super) async fn post_review_patch(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<PostReviewPatchRequest>,
) -> Result<Json<GatedResponse<PatchReviewReport>>, ApiError> {
    let report = pipeline
        .review_patch(&req.diff, req.author)
        .map_err(ApiError::bad_request)?;
    let blocker = report
        .findings
        .iter()
        .filter(|f| f.severity == ReviewSeverity::P0)
        .count();
    let warn = report
        .findings
        .iter()
        .filter(|f| f.severity == ReviewSeverity::P1)
        .count();
    let info = report
        .findings
        .iter()
        .filter(|f| f.severity == ReviewSeverity::P2)
        .count();
    let outcome = match report.decision {
        PatchGateDecision::Approve => GateOutcome::Pass,
        PatchGateDecision::RequireRiskAcceptance => GateOutcome::Warn,
        PatchGateDecision::Block => GateOutcome::Block,
    };
    let summary = match outcome {
        GateOutcome::Pass => format!(
            "Patch approved across {} file(s) ({} hunk(s), {} bps)",
            report.files_touched.len(),
            report.hunk_count,
            report.score_bps
        ),
        GateOutcome::Warn => {
            format!("Patch requires risk acceptance ({warn} P1 finding(s), {info} P2 note(s))")
        }
        GateOutcome::Block => {
            format!("Patch blocked ({blocker} P0 blocker(s), {warn} P1 finding(s))")
        }
    };
    let gate = GateVerdict {
        outcome,
        score_bps: Some(report.score_bps),
        findings: GateFindingCounts {
            blocker,
            warn,
            info,
        },
        digest_sha256: Some(report.patch_sha256.clone()),
        summary,
    };
    Ok(Json(GatedResponse { gate, body: report }))
}

pub(super) async fn post_ci_audit(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<CiAuditRequest>,
) -> Result<Json<GatedResponse<CiAuditReport>>, ApiError> {
    let rep = pipeline.ci_audit(&req).map_err(ApiError::bad_request)?;
    let outcome = match rep.verdict {
        CiVerdict::Pass => GateOutcome::Pass,
        CiVerdict::PassWithWarnings => GateOutcome::Warn,
        CiVerdict::Fail => GateOutcome::Block,
    };
    let summary = match outcome {
        GateOutcome::Pass => format!(
            "CI audit passed for `{}` ({} verified item(s))",
            rep.filename, rep.verified_item_count
        ),
        GateOutcome::Warn => format!(
            "CI audit passed with {} warning(s) for `{}`",
            rep.warning_count, rep.filename
        ),
        GateOutcome::Block => format!(
            "CI audit failed for `{}` ({} blocker(s), {} warning(s))",
            rep.filename, rep.blocker_count, rep.warning_count
        ),
    };
    let gate = GateVerdict {
        outcome,
        score_bps: None,
        findings: GateFindingCounts {
            blocker: rep.blocker_count,
            warn: rep.warning_count,
            info: 0,
        },
        digest_sha256: Some(rep.certificate_sha256.clone()),
        summary,
    };
    Ok(Json(GatedResponse { gate, body: rep }))
}

pub(super) async fn get_parliament_status(
    State(pipeline): State<ServicePipeline>,
) -> Json<ParliamentStatusSnapshot> {
    Json(pipeline.parliament_status())
}

pub(super) async fn post_parliament_proposal(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<CreateProposalRequest>,
) -> Result<Json<ParliamentProposal>, ApiError> {
    let prop = pipeline
        .parliament_create_proposal(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(prop))
}

pub(super) async fn post_parliament_vote(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<CastVoteRequest>,
) -> Result<Json<ParliamentProposal>, ApiError> {
    let prop = pipeline
        .parliament_cast_vote(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(prop))
}

pub(super) async fn post_attest_sign(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<AttestSignRequest>,
) -> Result<Json<AttestationEnvelope>, ApiError> {
    if !pipeline.attestation_configured() {
        return Err(ApiError::new(
            StatusCode::SERVICE_UNAVAILABLE,
            "attestation_unconfigured",
            "attestation signing disabled: configure LUPUM_ATTEST_KEY",
        )
        .with_hint("Set LUPUM_ATTEST_KEY in the gateway environment"));
    }
    let env = pipeline
        .attest_sign(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(env))
}

pub(super) async fn post_attest_verify(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<AttestVerifyRequest>,
) -> Json<GatedResponse<AttestVerifyReport>> {
    let rep = pipeline.attest_verify(&req);
    let failed_checks = usize::from(!rep.subject_digest_match)
        + usize::from(!rep.merkle_proof_valid)
        + usize::from(!rep.signature_valid);
    let gate = GateVerdict {
        outcome: if rep.valid {
            GateOutcome::Pass
        } else {
            GateOutcome::Block
        },
        score_bps: Some(if rep.valid { 10_000 } else { -10_000 }),
        findings: GateFindingCounts {
            blocker: failed_checks,
            warn: 0,
            info: 0,
        },
        digest_sha256: rep
            .subject_digest_match
            .then_some(req.envelope.subject_sha256),
        summary: rep.detail.clone(),
    };
    Json(GatedResponse { gate, body: rep })
}

pub(super) async fn post_attest_sbom(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<SbomRequest>,
) -> Result<Json<SbomDocument>, ApiError> {
    let doc = pipeline.attest_sbom(&req).map_err(ApiError::bad_request)?;
    Ok(Json(doc))
}
