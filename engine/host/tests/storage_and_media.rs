//! Integration tests for `lupum` (`engine/host`).

mod common;

#[allow(unused_imports)]
use std::sync::Arc;

#[allow(unused_imports)]
use axum::body::{Body, to_bytes};
#[allow(unused_imports)]
use axum::http::{Request, StatusCode};
#[allow(unused_imports)]
use common::{FixedReplyProvider, json_body};
#[allow(unused_imports)]
use loup::{ChatRequest, Epoch, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
#[allow(unused_imports)]
use lupum::*;
#[allow(unused_imports)]
use serde_json::{Value, json};
#[allow(unused_imports)]
use tower::ServiceExt;

#[tokio::test]
async fn plethos_s3_object_storage_pinax_synopsis_and_snapshot_work_end_to_end() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    // 1. List buckets as S3 XML.
    let buckets_xml = app
        .clone()
        .oneshot(Request::get("/v1/s3").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(buckets_xml.status(), StatusCode::OK);
    let xml_body = String::from_utf8(
        to_bytes(buckets_xml.into_body(), 64 * 1024)
            .await
            .unwrap()
            .to_vec(),
    )
    .unwrap();
    assert!(xml_body.contains("<ListAllMyBucketsResult"));
    assert!(xml_body.contains("<Name>lupum-artifacts</Name>"));

    // 2. PUT restricted object with synthetic API key -> automatically wolfgang-masked!
    let put_resp = app
        .clone()
        .oneshot(
            Request::put("/v1/s3/lupum-artifacts/notes/secret.txt")
                .header("content-type", "text/plain")
                .header("x-lupum-classification", "restricted")
                .body(Body::from(
                    "Token sk-proj-synthetic0123456789abcdef0123 must be masked.",
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(put_resp.status(), StatusCode::OK);
    assert!(put_resp.headers().contains_key("etag"));
    assert!(
        put_resp
            .headers()
            .contains_key("x-plethos-capability-token")
    );
    assert!(put_resp.headers().contains_key("x-plethos-synopsis-sha256"));

    // 3. GET object back -> HIT from hot cache, and verify secret was masked before storage!
    let get_resp = app
        .clone()
        .oneshot(
            Request::get("/v1/s3/lupum-artifacts/notes/secret.txt")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(get_resp.status(), StatusCode::OK);
    assert_eq!(get_resp.headers().get("x-lupum-cache").unwrap(), "HIT");
    assert_eq!(
        get_resp.headers().get("cache-control").unwrap(),
        "private, no-store"
    );
    let stored_text = String::from_utf8(
        to_bytes(get_resp.into_body(), 64 * 1024)
            .await
            .unwrap()
            .to_vec(),
    )
    .unwrap();
    assert!(!stored_text.contains("sk-proj-synthetic"));
    assert!(stored_text.contains("[REDACTED"));

    // 3b. Purge hot cache -> next HEAD is MISS-LOCAL -> subsequent HEAD is HIT!
    let purge = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/plethos/cache/purge")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(purge["evicted_entries"], 1);

    // 4. HEAD object (MISS-LOCAL -> promotes back to hot cache) + ListObjectsV2 XML.
    let head_resp = app
        .clone()
        .oneshot(
            Request::head("/v1/s3/lupum-artifacts/notes/secret.txt")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(head_resp.status(), StatusCode::OK);
    assert_eq!(
        head_resp.headers().get("x-lupum-cache").unwrap(),
        "MISS-LOCAL"
    );
    assert!(head_resp.headers().contains_key("x-amz-version-id"));

    let list_xml = app
        .clone()
        .oneshot(
            Request::get("/v1/s3/lupum-artifacts?list-type=2&prefix=notes/")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(list_xml.status(), StatusCode::OK);
    let list_body = String::from_utf8(
        to_bytes(list_xml.into_body(), 64 * 1024)
            .await
            .unwrap()
            .to_vec(),
    )
    .unwrap();
    assert!(list_body.contains("<Key>notes/secret.txt</Key>"));

    // 5. Archive live gateway snapshots + DELETE object -> verify Pinax synopsis & tombstone.
    let snap = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/plethos/archive-snapshot")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(snap["archived"].as_array().unwrap().len(), 3);

    let del = app
        .clone()
        .oneshot(
            Request::delete("/v1/s3/lupum-artifacts/notes/secret.txt")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(del.status(), StatusCode::NO_CONTENT);

    let syn = json_body(
        app.oneshot(
            Request::get("/v1/plethos/synopsis")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    assert_eq!(syn["active_objects"], 3);
    assert_eq!(syn["total_events"], 5);
    assert_eq!(syn["synopsis_sha256"].as_str().unwrap().len(), 64);
}

#[tokio::test]
async fn plethos_r2_sigv4_write_through_and_read_through_cache_backfill_work_over_tcp() {
    use axum::Router;
    use axum::body::Bytes;
    use axum::extract::Path as AxumPath;
    use axum::http::HeaderMap;
    use axum::routing::put;
    use std::collections::BTreeMap;
    use std::sync::Mutex;

    let remote_store: Arc<Mutex<BTreeMap<String, Vec<u8>>>> = Arc::new(Mutex::new(BTreeMap::new()));
    let s_put = Arc::clone(&remote_store);
    let s_get = Arc::clone(&remote_store);
    let mock_r2 = Router::new().route(
        "/{*path}",
        put(
            move |AxumPath(path): AxumPath<String>, headers: HeaderMap, body: Bytes| {
                let st = Arc::clone(&s_put);
                async move {
                    let auth = headers
                        .get("authorization")
                        .and_then(|v| v.to_str().ok())
                        .unwrap_or("");
                    assert!(auth.starts_with("AWS4-HMAC-SHA256 Credential="));
                    st.lock().unwrap().insert(path, body.to_vec());
                    StatusCode::OK
                }
            },
        )
        .get(
            move |AxumPath(path): AxumPath<String>, headers: HeaderMap| {
                let st = Arc::clone(&s_get);
                async move {
                    let auth = headers
                        .get("authorization")
                        .and_then(|v| v.to_str().ok())
                        .unwrap_or("");
                    assert!(auth.starts_with("AWS4-HMAC-SHA256 Credential="));
                    match st.lock().unwrap().get(&path).cloned() {
                        Some(b) => (StatusCode::OK, b),
                        None => (StatusCode::NOT_FOUND, Vec::new()),
                    }
                }
            },
        ),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let server = tokio::spawn(async move {
        axum::serve(listener, mock_r2).await.unwrap();
    });

    let client = R2Client::new_explicit(
        format!("http://{addr}"),
        "r2-test-bucket".into(),
        "auto".into(),
        "lupum".into(),
        "TESTKEY".into(),
        "TESTSECRET".into(),
        true,
        true,
        5_000,
    )
    .unwrap();
    client
        .put_object(
            "lupum-artifacts",
            "cache/hello.txt",
            "text/plain",
            b"from-r2",
        )
        .await
        .unwrap();
    let fetched = client
        .get_object("lupum-artifacts", "cache/hello.txt", 4096)
        .await
        .unwrap()
        .unwrap();
    assert_eq!(fetched.1, b"from-r2");
    server.abort();
}

#[tokio::test]
async fn kalos_document_and_mp4_analysis_endpoints_and_plethos_archival_work() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    let status_resp = app
        .clone()
        .oneshot(
            Request::get("/v1/kalos/status")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(status_resp.status(), StatusCode::OK);
    let status_json = json_body(status_resp).await;
    assert_eq!(status_json["analyses_completed"], 0);
    assert!(
        status_json["supported_media_formats"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "mp4")
    );

    let sample_resp = app
        .clone()
        .oneshot(
            Request::get("/v1/kalos/samples/typst")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(sample_resp.status(), StatusCode::OK);
    let typst_sample = json_body(sample_resp).await;
    assert_eq!(typst_sample["format"], "typst");

    let doc_req = serde_json::json!({
        "filename": typst_sample["filename"],
        "content": typst_sample["content"],
        "archive_to_plethos": true
    });
    let doc_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/kalos/analyze/document")
                .header("content-type", "application/json")
                .body(Body::from(doc_req.to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(doc_resp.status(), StatusCode::OK);
    let doc_report = json_body(doc_resp).await;
    assert_eq!(doc_report["format"], "typst");
    assert!(
        doc_report["archived_object"]["key"]
            .as_str()
            .unwrap()
            .starts_with("kalos/doc-")
    );

    let mp4_req = serde_json::json!({
        "sample_id": "mp4-sample",
        "archive_to_plethos": true
    });
    let mp4_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/kalos/analyze/media")
                .header("content-type", "application/json")
                .body(Body::from(mp4_req.to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(mp4_resp.status(), StatusCode::OK);
    let mp4_report = json_body(mp4_resp).await;
    assert_eq!(mp4_report["format"], "mp4");
    assert_eq!(mp4_report["media_kind"], "video");
    assert_eq!(mp4_report["mp4"]["fast_start"], true);
    assert_eq!(mp4_report["mp4"]["tracks"][0]["codec"], "avc1");
    assert_eq!(mp4_report["mp4"]["tracks"][0]["width"], 1280);
    assert_eq!(mp4_report["mp4"]["tracks"][0]["height"], 720);
    assert!(
        mp4_report["archived_object"]["key"]
            .as_str()
            .unwrap()
            .starts_with("kalos/mp4-")
    );

    let after_resp = app
        .oneshot(
            Request::get("/v1/kalos/status")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(after_resp.status(), StatusCode::OK);
    let after = json_body(after_resp).await;
    assert_eq!(after["analyses_completed"], 2);
    assert_eq!(after["document_analyses"], 1);
    assert_eq!(after["mp4_analyses"], 1);
}

#[tokio::test]
async fn openapi_spec_and_extended_network_diagnostics_expose_plethos_and_kalos() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    let spec_resp = app
        .clone()
        .oneshot(
            Request::get("/v1/openapi.json")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(spec_resp.status(), StatusCode::OK);
    let spec = json_body(spec_resp).await;
    assert_eq!(spec["openapi"], "3.1.0");
    assert!(spec["paths"]["/v1/kalos/analyze/media"].is_object());
    assert!(spec["paths"]["/v1/stream"].is_object());

    let diag_resp = app
        .oneshot(
            Request::get("/v1/diagnostics/network")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(diag_resp.status(), StatusCode::OK);
    let diag = json_body(diag_resp).await;
    let ids: Vec<&str> = diag["checks"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["check_id"].as_str().unwrap())
        .collect();
    assert!(ids.contains(&"plethos.r2_tier"));
    assert!(ids.contains(&"kalos.media_analyzer"));
    assert!(ids.contains(&"atlantic.actuation_guard"));
    assert!(ids.contains(&"finance.valuation_engine"));
    assert!(ids.contains(&"fabric.interconnect_topology"));
    assert!(ids.contains(&"ci.proof_gate"));
    assert!(ids.contains(&"parliament.governance_quorum"));
}

#[tokio::test]
async fn atlantic_coastal_actuation_stokes_and_buoy_replay_endpoints_work() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    let fleet_resp = app
        .clone()
        .oneshot(
            Request::get("/v1/atlantic/stations")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(fleet_resp.status(), StatusCode::OK);
    let fleet = json_body(fleet_resp).await;
    assert_eq!(fleet["stations"].as_array().unwrap().len(), 2);

    let act_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/atlantic/stations/actuate")
                .header("content-type", "application/json")
                .body(Body::from(
                    serde_json::json!({
                        "station_id": 7,
                        "effect_id": "sample-7-100",
                        "note": "HTTP test draw"
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(act_resp.status(), StatusCode::OK);
    let act = json_body(act_resp).await;
    assert_eq!(act["station"]["cartridges_consumed"], 1);

    let rec_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/atlantic/stations/reconcile")
                .header("content-type", "application/json")
                .body(Body::from(
                    serde_json::json!({
                        "target_station_id": 9,
                        "effect_id": "sample-7-100"
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(rec_resp.status(), StatusCode::OK);
    let rec = json_body(rec_resp).await;
    assert_eq!(rec["newly_applied"], true);
    assert_eq!(rec["peer_cartridge_consumed"], false);
    assert_eq!(rec["target_station"]["cartridges_consumed"], 0);

    let stokes_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/atlantic/stokes/solve")
                .header("content-type", "application/json")
                .body(Body::from(
                    serde_json::json!({
                        "k": [1.0, 2.0, -1.0],
                        "force": [
                            {"re": 0.5, "im": 0.1},
                            {"re": -0.2, "im": 0.4},
                            {"re": 0.3, "im": -0.1}
                        ],
                        "viscosity": 0.001
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(stokes_resp.status(), StatusCode::OK);
    let stokes = json_body(stokes_resp).await;
    assert!(stokes["divergence_residual"].as_f64().unwrap() < 1e-11);

    let buoy_resp = app
        .oneshot(
            Request::post("/v1/atlantic/buoy/replay")
                .header("content-type", "application/json")
                .body(Body::from(
                    serde_json::json!({
                        "start_lat": 42.35,
                        "start_lon": -70.45,
                        "drogue_attached": true,
                        "current_speed_mps": 0.42
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(buoy_resp.status(), StatusCode::OK);
    let buoy = json_body(buoy_resp).await;
    assert_eq!(buoy["horizons"].as_array().unwrap().len(), 3);
    assert_eq!(buoy["all_horizons_improved"], true);
}
