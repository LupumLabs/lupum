//! Specialized domain endpoints: Plethos/S3, Kalos, Atlantic, Finance, Fabric, Tabular ETL, Search, and SRE Ops.

use axum::Json;
use axum::extract::State;
use axum::http::header::{
    ACCEPT, CACHE_CONTROL, CONTENT_DISPOSITION, CONTENT_LENGTH, CONTENT_TYPE, ETAG,
    X_CONTENT_TYPE_OPTIONS,
};
use axum::http::{HeaderMap, HeaderName, HeaderValue, StatusCode};
use axum::response::{IntoResponse, Response};
use serde::{Deserialize, Serialize};

use super::{
    ApiError, GateFindingCounts, GateOutcome, GateVerdict, GatedResponse, LupumBytes, LupumJson,
    LupumPath, LupumQuery, single_ascii_header,
};
use crate::atlantic::{
    AtlanticFleetSnapshot, BuoyReplayReport, BuoyReplayRequest, ResolveInDoubtRequest,
    StationActuateOutcome, StationActuateRequest, StationReconcileOutcome, StationReconcileRequest,
    StokesModeRequest, StokesModeSolution,
};
use crate::fabric::{
    FabricLinkAdvert, FabricLinkToggleRequest, FabricRouteRequest, FabricRouteResponse,
    FabricTopologySnapshot,
};
use crate::finance::{FinancialAnalysisReport, FinancialAnalysisRequest, builtin_financial_sample};
use crate::kalos::{
    KalosDocumentReport, KalosDocumentRequest, KalosMediaReport, KalosMediaRequest,
    KalosStatusSnapshot, builtin_typst_sample_text,
};
use crate::ops::{
    ChaosDrillReport, ChaosDrillRequest, SloEvaluateReport, SloEvaluateRequest, SloSeverity,
};
use crate::pipeline::ServicePipeline;
use crate::plethos::{
    CacheOutcome, Failed, NotDeleted, PlethosArchiveEvent, PlethosObject, PlethosObjectMeta,
    PlethosSynopsisReport, render_list_buckets_xml, render_list_objects_v2_xml,
};
use crate::search::{
    SearchIndexOutcome, SearchIndexRequest, SearchQueryRequest, SearchQueryResponse,
    SearchStatsSnapshot,
};
use crate::tabular::{TabularAnalyzeReport, TabularAnalyzeRequest, builtin_tabular_sample};

pub(super) async fn get_plethos_synopsis(
    State(pipeline): State<ServicePipeline>,
) -> Json<PlethosSynopsisReport> {
    Json(pipeline.plethos_synopsis())
}

#[derive(Debug, Deserialize)]
pub(super) struct PlethosEventsQuery {
    #[serde(default = "default_plethos_events_limit")]
    limit: usize,
}

const fn default_plethos_events_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
pub(super) struct PlethosEventsResponse {
    count: usize,
    events: Vec<PlethosArchiveEvent>,
}

pub(super) async fn get_plethos_events(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(q): LupumQuery<PlethosEventsQuery>,
) -> Json<PlethosEventsResponse> {
    let events = pipeline.plethos_list_events(q.limit);
    Json(PlethosEventsResponse {
        count: events.len(),
        events,
    })
}

#[derive(Debug, Serialize)]
pub(super) struct PlethosArchiveSnapshotResponse {
    archived: Vec<PlethosObjectMeta>,
    synopsis: PlethosSynopsisReport,
}

pub(super) async fn post_plethos_archive_snapshot(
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
pub(super) struct PlethosCachePurgeResponse {
    evicted_entries: usize,
    synopsis: PlethosSynopsisReport,
}

pub(super) async fn post_plethos_cache_purge(
    State(pipeline): State<ServicePipeline>,
) -> Json<PlethosCachePurgeResponse> {
    let (evicted_entries, synopsis) = pipeline.plethos_purge_hot_cache();
    Json(PlethosCachePurgeResponse {
        evicted_entries,
        synopsis,
    })
}

pub(super) async fn get_kalos_status(
    State(pipeline): State<ServicePipeline>,
) -> Json<KalosStatusSnapshot> {
    Json(pipeline.kalos_status())
}

#[derive(Debug, Serialize)]
pub(super) struct KalosTypstSampleResponse {
    filename: &'static str,
    format: &'static str,
    content: &'static str,
}

pub(super) async fn get_kalos_typst_sample() -> Json<KalosTypstSampleResponse> {
    Json(KalosTypstSampleResponse {
        filename: "lupum-routing-brief.typ",
        format: "typst",
        content: builtin_typst_sample_text(),
    })
}

pub(super) async fn post_kalos_analyze_document(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<KalosDocumentRequest>,
) -> Result<Json<KalosDocumentReport>, ApiError> {
    let report = pipeline
        .analyze_kalos_document(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

pub(super) async fn post_kalos_analyze_media(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<KalosMediaRequest>,
) -> Result<Json<KalosMediaReport>, ApiError> {
    let report = pipeline
        .analyze_kalos_media(&req)
        .await
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

pub(super) async fn get_atlantic_stations(
    State(pipeline): State<ServicePipeline>,
) -> Json<AtlanticFleetSnapshot> {
    Json(pipeline.atlantic_fleet_snapshot())
}

pub(super) async fn post_atlantic_actuate(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<StationActuateRequest>,
) -> Result<Json<StationActuateOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_actuate(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

pub(super) async fn post_atlantic_reconcile(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<StationReconcileRequest>,
) -> Result<Json<StationReconcileOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_reconcile(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

pub(super) async fn post_atlantic_resolve_in_doubt(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<ResolveInDoubtRequest>,
) -> Result<Json<StationActuateOutcome>, ApiError> {
    let outcome = pipeline
        .atlantic_resolve_in_doubt(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

pub(super) async fn post_atlantic_stokes_solve(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<StokesModeRequest>,
) -> Result<Json<StokesModeSolution>, ApiError> {
    let sol = pipeline
        .atlantic_solve_stokes(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(sol))
}

pub(super) async fn post_atlantic_buoy_replay(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<BuoyReplayRequest>,
) -> Result<Json<BuoyReplayReport>, ApiError> {
    let rep = pipeline
        .atlantic_buoy_replay(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(rep))
}

pub(super) async fn get_finance_sample() -> Json<FinancialAnalysisRequest> {
    Json(builtin_financial_sample())
}

pub(super) async fn post_finance_analyze(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<FinancialAnalysisRequest>,
) -> Result<Json<GatedResponse<FinancialAnalysisReport>>, ApiError> {
    let rep = pipeline
        .finance_analyze(&req)
        .map_err(ApiError::bad_request)?;
    let unbalanced = rep
        .accounting_checks
        .iter()
        .filter(|c| !c.balance_sheet_balanced)
        .count();
    let quality_warnings: usize = rep
        .accounting_checks
        .iter()
        .map(|c| {
            c.warnings
                .len()
                .saturating_sub(usize::from(!c.balance_sheet_balanced))
        })
        .sum();
    let outcome = if !rep.all_statements_balanced {
        GateOutcome::Block
    } else if quality_warnings > 0 {
        GateOutcome::Warn
    } else {
        GateOutcome::Pass
    };
    let score_bps = match outcome {
        GateOutcome::Pass => 10_000,
        GateOutcome::Warn => 5_000,
        GateOutcome::Block => -5_000,
    };
    let summary = match outcome {
        GateOutcome::Pass => format!(
            "All {} fiscal period balance sheets balanced for `{}` with no accounting quality warnings",
            rep.accounting_checks.len(),
            rep.entity_name
        ),
        GateOutcome::Warn => format!(
            "All {} fiscal period balance sheets balanced for `{}`, with {quality_warnings} accounting quality warning(s)",
            rep.accounting_checks.len(),
            rep.entity_name
        ),
        GateOutcome::Block => format!(
            "{unbalanced} of {} fiscal period balance sheet(s) out of balance for `{}` ({quality_warnings} quality warning(s))",
            rep.accounting_checks.len(),
            rep.entity_name
        ),
    };
    let gate = GateVerdict {
        outcome,
        score_bps: Some(score_bps),
        findings: GateFindingCounts {
            blocker: unbalanced,
            warn: quality_warnings,
            info: rep.accounting_checks.len().saturating_sub(unbalanced),
        },
        digest_sha256: None,
        summary,
    };
    Ok(Json(GatedResponse { gate, body: rep }))
}

pub(super) async fn get_fabric_topology(
    State(pipeline): State<ServicePipeline>,
) -> Json<FabricTopologySnapshot> {
    Json(pipeline.fabric_topology())
}

pub(super) async fn post_fabric_route(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<FabricRouteRequest>,
) -> Result<Json<FabricRouteResponse>, ApiError> {
    let res = pipeline.fabric_route(&req).map_err(ApiError::bad_request)?;
    Ok(Json(res))
}

pub(super) async fn post_fabric_link_status(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<FabricLinkToggleRequest>,
) -> Result<Json<FabricLinkAdvert>, ApiError> {
    let link = pipeline
        .fabric_set_link_status(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(link))
}

pub(super) async fn get_data_sample() -> Json<TabularAnalyzeRequest> {
    Json(builtin_tabular_sample())
}

pub(super) async fn post_data_analyze(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<TabularAnalyzeRequest>,
) -> Result<Json<TabularAnalyzeReport>, ApiError> {
    let report = pipeline
        .tabular_analyze(&req)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

pub(super) async fn get_search_stats(
    State(pipeline): State<ServicePipeline>,
) -> Json<SearchStatsSnapshot> {
    Json(pipeline.search_stats())
}

pub(super) async fn post_search_index(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<SearchIndexRequest>,
) -> Result<Json<SearchIndexOutcome>, ApiError> {
    let outcome = pipeline.search_index(&req).map_err(ApiError::bad_request)?;
    Ok(Json(outcome))
}

pub(super) async fn post_search_query(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<SearchQueryRequest>,
) -> Result<Json<SearchQueryResponse>, ApiError> {
    let res = pipeline.search_query(&req).map_err(ApiError::bad_request)?;
    Ok(Json(res))
}

pub(super) async fn post_ops_slo_evaluate(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<SloEvaluateRequest>,
) -> Result<Json<GatedResponse<SloEvaluateReport>>, ApiError> {
    let report = pipeline
        .ops_evaluate_slo(&req)
        .map_err(ApiError::bad_request)?;
    let (outcome, blocker, warn) = match report.severity {
        SloSeverity::Ok => (GateOutcome::Pass, 0, 0),
        SloSeverity::Ticket => (GateOutcome::Warn, 0, 1),
        SloSeverity::PageCritical => (GateOutcome::Block, 1, 0),
    };
    let gate = GateVerdict {
        outcome,
        score_bps: Some((report.error_budget_remaining_pct * 100.0).round() as i32),
        findings: GateFindingCounts {
            blocker,
            warn,
            info: 0,
        },
        digest_sha256: Some(report.report_sha256.clone()),
        summary: report.recommendation.clone(),
    };
    Ok(Json(GatedResponse { gate, body: report }))
}

pub(super) async fn post_ops_chaos_drill(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<ChaosDrillRequest>,
) -> Json<GatedResponse<ChaosDrillReport>> {
    let report = pipeline.ops_run_chaos_drill(&req);
    let gate = GateVerdict {
        outcome: if report.all_passed {
            GateOutcome::Pass
        } else {
            GateOutcome::Block
        },
        score_bps: Some((report.resilience_score_pct * 100.0).round() as i32),
        findings: GateFindingCounts {
            blocker: report.failed_count,
            warn: 0,
            info: report.passed_count,
        },
        digest_sha256: Some(report.certificate_sha256.clone()),
        summary: if report.all_passed {
            format!(
                "All {} chaos drill scenario(s) passed (MTTR {} ms)",
                report.passed_count, report.estimated_mttr_ms
            )
        } else {
            format!(
                "{} of {} chaos drill scenario(s) failed",
                report.failed_count,
                report.passed_count + report.failed_count
            )
        },
    };
    Json(GatedResponse { gate, body: report })
}

#[derive(Debug, Deserialize)]
pub(super) struct S3ListQuery {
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

pub(super) async fn get_s3_buckets(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumQuery(q): LupumQuery<S3ListQuery>,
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

pub(super) async fn get_s3_list_objects(
    State(pipeline): State<ServicePipeline>,
    LupumPath(bucket): LupumPath<String>,
    headers: HeaderMap,
    LupumQuery(q): LupumQuery<S3ListQuery>,
) -> Result<Response, ApiError> {
    let list = pipeline
        .plethos_list_objects(&bucket, &q.prefix, q.max_keys)
        .map_err(|detail| ApiError::new(StatusCode::NOT_FOUND, "s3_no_such_bucket", detail))?;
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

pub(super) async fn put_s3_object(
    State(pipeline): State<ServicePipeline>,
    LupumPath((bucket, key)): LupumPath<(String, String)>,
    req_headers: HeaderMap,
    LupumBytes(body): LupumBytes,
) -> Result<Response, ApiError> {
    let content_type = req_headers
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("application/octet-stream");
    // One that cannot be read may ask for more than the default gives, and so may a second one.
    let classification = single_ascii_header(&req_headers, "x-lupum-classification")?;
    let classification = classification.unwrap_or("internal");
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
    resp.headers_mut()
        .insert(CONTENT_TYPE, HeaderValue::from_static("application/json"));
    Ok(resp)
}

fn attach_cache_headers(
    headers: &mut HeaderMap,
    meta: &PlethosObjectMeta,
    outcome: CacheOutcome,
    ttl_secs: u64,
) {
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

async fn s3_object(
    pipeline: &ServicePipeline,
    bucket: &str,
    key: &str,
) -> Result<(PlethosObject, CacheOutcome, String, u64), ApiError> {
    let found = pipeline.plethos_get(bucket, key).await;
    // Not a 404, after which a client may take the object for gone.
    let found = found.map_err(|Failed { is_transient, .. }| {
        let detail = format!("object `{bucket}/{key}` could not be read from R2");
        ApiError::new(StatusCode::BAD_GATEWAY, "r2_read_failed", detail)
            .with_retryable(is_transient)
    })?;
    found.ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "s3_no_such_key",
            format!("object `{bucket}/{key}` not found"),
        )
    })
}

fn attach_s3_download_safety_headers(headers: &mut HeaderMap) {
    headers.insert(X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
    headers.insert(CONTENT_DISPOSITION, HeaderValue::from_static("attachment"));
}

pub(super) async fn get_s3_object(
    State(pipeline): State<ServicePipeline>,
    LupumPath((bucket, key)): LupumPath<(String, String)>,
) -> Result<Response, ApiError> {
    let (obj, outcome, synopsis_sha256, ttl_secs) = s3_object(&pipeline, &bucket, &key).await?;
    let mut resp = (StatusCode::OK, obj.bytes).into_response();
    attach_s3_headers(resp.headers_mut(), &obj.meta, &synopsis_sha256);
    attach_cache_headers(resp.headers_mut(), &obj.meta, outcome, ttl_secs);
    attach_s3_download_safety_headers(resp.headers_mut());
    Ok(resp)
}

pub(super) async fn head_s3_object(
    State(pipeline): State<ServicePipeline>,
    LupumPath((bucket, key)): LupumPath<(String, String)>,
) -> Result<Response, ApiError> {
    let (obj, outcome, synopsis_sha256, ttl_secs) = s3_object(&pipeline, &bucket, &key).await?;
    let mut resp = StatusCode::OK.into_response();
    attach_s3_headers(resp.headers_mut(), &obj.meta, &synopsis_sha256);
    attach_cache_headers(resp.headers_mut(), &obj.meta, outcome, ttl_secs);
    attach_s3_download_safety_headers(resp.headers_mut());
    if let Ok(v) = HeaderValue::from_str(&obj.meta.size_bytes.to_string()) {
        resp.headers_mut().insert(CONTENT_LENGTH, v);
    }
    Ok(resp)
}

pub(super) async fn delete_s3_object(
    State(pipeline): State<ServicePipeline>,
    LupumPath((bucket, key)): LupumPath<(String, String)>,
) -> Result<Response, ApiError> {
    let deleted = pipeline.plethos_delete(&bucket, &key).await;
    let deleted = deleted.map_err(|error| match error {
        NotDeleted::Refused(why) => ApiError::bad_request(why),
        NotDeleted::R2IsBehind { is_for_now } => {
            let status = StatusCode::SERVICE_UNAVAILABLE;
            ApiError::new(status, "r2_is_behind", error.to_string()).with_retryable(is_for_now)
        }
    });
    let r2_sync = deleted?.ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "s3_no_such_key",
            format!("object `{bucket}/{key}` not found"),
        )
    })?;
    Ok((StatusCode::NO_CONTENT, [("x-lupum-r2-sync", r2_sync)]).into_response())
}
