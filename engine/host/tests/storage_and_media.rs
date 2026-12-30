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
use maximus::*;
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

/// A gateway that writes to and reads from this `r2`.
async fn in_front_of(r2: axum::Router) -> ServicePipeline {
    in_front_of_for(r2, 16).await
}

async fn in_front_of_for(r2: axum::Router, max_objects: usize) -> ServicePipeline {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = listener.local_addr().unwrap();
    tokio::spawn(async move { axum::serve(listener, r2).await.unwrap() });
    with_r2_at(address, max_objects)
}

fn with_r2_at(address: std::net::SocketAddr, max_objects: usize) -> ServicePipeline {
    let mut config = GatewayConfig::default();
    config.plethos.seed_demo_objects = false;
    config.plethos.max_objects = max_objects;
    config.plethos.r2 = Some(R2RemoteConfig {
        endpoint: format!("http://{address}"),
        bucket: "r2-test-bucket".into(),
        region: "auto".into(),
        key_prefix: String::new(),
        // Any name that says nothing of this computer, as nothing checks the signature. Cargo sets it.
        access_key_id_env: "CARGO_PKG_NAME".into(),
        secret_access_key_env: "CARGO_PKG_NAME".into(),
        write_through: true,
        read_through: true,
        timeout_ms: 30_000,
    });
    ServicePipeline::with_local_defaults(config).unwrap()
}

/// The answer to a `PUT` with these classifications, and what the gateway and R2 then hold.
async fn put_in_front_of_r2(
    classifications: &[&[u8]],
    body: &str,
) -> (StatusCode, Value, Option<String>, Vec<String>) {
    let held = Arc::new(std::sync::Mutex::new(Vec::new()));
    let in_r2 = Arc::clone(&held);
    let r2 =
        axum::Router::new().fallback(move |method: axum::http::Method, body: String| async move {
            if method == "GET" {
                return StatusCode::NOT_FOUND;
            }
            in_r2.lock().unwrap().push(body);
            StatusCode::OK
        });
    let gateway = in_front_of(r2).await;
    let mut request = Request::put("/v1/s3/bucket/a");
    for classification in classifications {
        request = request.header("x-lupum-classification", *classification);
    }
    let request = request.body(Body::from(body.to_owned())).unwrap();
    let router = build_router(gateway.clone());
    let answer = router.oneshot(request).await.unwrap();
    let status = answer.status();
    let answer = json_body(answer).await;
    let held = std::mem::take(&mut *held.lock().unwrap());
    let stored = gateway.plethos_get_object("bucket", "a").await;
    let stored = stored.map(|(object, ..)| String::from_utf8(object.bytes).unwrap());
    (status, answer, stored, held)
}

async fn ask(gateway: &ServicePipeline, method: &str, path: &str) -> axum::response::Response {
    let request = Request::builder()
        .method(method)
        .uri(format!("/v1/s3/{path}"))
        .body(Body::empty())
        .unwrap();
    build_router(gateway.clone())
        .oneshot(request)
        .await
        .unwrap()
}

#[tokio::test]
async fn what_r2_holds_is_confidential() {
    let r2 = axum::Router::new().fallback(|| async { ([("content-type", "text/plain")], "held") });
    let gateway = in_front_of(r2).await;
    for outcome in ["MISS-R2-BACKFILL", "HIT"] {
        let answer = ask(&gateway, "GET", "bucket/a").await;
        assert_eq!(answer.status(), StatusCode::OK);
        assert_eq!(answer.headers()["x-lupum-cache"], outcome);
        assert_eq!(answer.headers()["x-lupum-classification"], "confidential");
        assert_eq!(answer.headers()["cache-control"], "private, no-store");
        assert_eq!(to_bytes(answer.into_body(), 64).await.unwrap(), "held");
    }
}

#[tokio::test]
async fn only_an_object_that_r2_does_not_have_is_not_found() {
    // It answers with the status that an object is called, or with too much.
    let r2 = axum::Router::new().fallback(|uri: axum::http::Uri| async move {
        let name = uri.path().rsplit('/').next().unwrap();
        match name.parse() {
            Ok(status) => (StatusCode::from_u16(status).unwrap(), "part".to_owned()),
            Err(_) => (StatusCode::OK, "a".repeat(1024 * 1024 + 1)),
        }
    });
    let gateway = in_front_of(r2).await;
    for method in ["GET", "HEAD"] {
        for (path, status, is_retryable) in [
            ("bucket/404", 404, false),
            ("bucket/204", 502, false),
            ("bucket/206", 502, false),
            ("bucket/403", 502, false),
            ("bucket/429", 502, true),
            ("bucket/503", 502, true),
            ("bucket/large", 502, false),
            // No object can have this name.
            ("B/500", 404, false),
        ] {
            let answer = ask(&gateway, method, path).await;
            assert_eq!(answer.status(), status, "{method} {path}");
            if (method, status) == ("GET", 502) {
                let answer = json_body(answer).await;
                assert_eq!(answer["error"], "r2_read_failed", "{answer}");
                assert_eq!(answer["retryable"], is_retryable, "{path}: {answer}");
            }
        }
    }
    assert!(gateway.plethos_get_object("bucket", "206").await.is_none());
    // Nor is one that is there, but for which the archive has no room.
    for key in 0..16 {
        let key = format!("a{key}");
        let put = gateway.plethos_put_object("bucket", &key, "", "restricted", b"a".to_vec());
        put.await.unwrap();
    }
    let answer = ask(&gateway, "GET", "bucket/200").await;
    assert_eq!(answer.status(), 502);
    assert_eq!(json_body(answer).await["retryable"], false);
}

#[tokio::test]
async fn an_object_is_not_gone_while_r2_cannot_be_reached() {
    // Whoever connects is sent away.
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = listener.local_addr().unwrap();
    tokio::spawn(async move { while listener.accept().await.is_ok() {} });
    let answer = ask(&with_r2_at(address, 16), "GET", "bucket/a").await;
    assert_eq!(answer.status(), 502);
    assert_eq!(json_body(answer).await["retryable"], true);
}

#[tokio::test]
async fn an_object_is_handled_as_the_classification_that_it_is_stored_with() {
    let body = "key: sk-proj-synthetic0123456789abcdef0123";
    for (asked, classification, r2_sync) in [
        ("internal", "internal", "synced"),
        ("restricted", "restricted", "restricted-local-only"),
        (" Restricted! ", "restricted", "restricted-local-only"),
        ("\"restricted\"", "restricted", "restricted-local-only"),
        ("re\tstricted", "restricted", "restricted-local-only"),
        ("confidential", "confidential", "synced"),
        ("Confidential;", "confidential", "synced"),
    ] {
        let (status, answer, stored, held) = put_in_front_of_r2(&[asked.as_bytes()], body).await;
        assert_eq!(status, StatusCode::OK, "{asked}");
        assert_eq!(
            answer["object"]["classification"], classification,
            "{asked}"
        );
        assert_eq!(answer["r2_sync"], r2_sync, "{asked}");
        let stored = stored.unwrap();
        assert_eq!(stored == body, classification == "internal", "{asked}");
        assert_eq!(
            stored.contains("synthetic"),
            classification == "internal",
            "{asked}"
        );
        let sent = if r2_sync == "synced" {
            vec![stored]
        } else {
            vec![]
        };
        assert_eq!(held, sent, "{asked}");
    }
}

#[tokio::test]
async fn a_classification_that_is_not_clear_is_not_taken_for_the_default() {
    let unreadable: &[u8] = b"restricted\xe9";
    for asked in [
        &[unreadable][..],
        &[b"internal", unreadable],
        &[b"internal", b"restricted"],
    ] {
        let (status, _, stored, held) = put_in_front_of_r2(asked, "a").await;
        assert_eq!(status, StatusCode::BAD_REQUEST);
        assert!(stored.is_none() && held.is_empty());
    }
}

#[test]
fn kalos_reads_lossless_dimensions_only_from_the_declared_chunk() {
    let mut prefix = *b"RIFF\x12\0\0\0WEBPVP8L\x05\0\0\0\x2f\x0f\xc0\x01\0";
    let report = kalos::analyze_media_bytes("sample.webp", &prefix).unwrap();
    assert_eq!(report.format, "webp");
    let image = report.image.unwrap();
    assert_eq!((image.width, image.height), (16, 8));
    prefix[16] = 4;
    assert!(kalos::analyze_media_bytes("sample.webp", &prefix).is_err());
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

/// A `PUT` of an object, or a `DELETE`.
type Change = (String, Option<axum::body::Bytes>);

/// A fake R2 that keeps objects by the end of their names, and answers only as often as it may.
struct SlowR2 {
    objects: Arc<std::sync::Mutex<std::collections::BTreeMap<String, axum::body::Bytes>>>,
    asked: tokio::sync::mpsc::UnboundedReceiver<String>,
    may_answer: Arc<tokio::sync::Semaphore>,
    fails: Arc<std::sync::atomic::AtomicBool>,
    /// What it has not done yet, but answered with an error.
    late: Arc<std::sync::Mutex<Vec<Change>>>,
}

impl SlowR2 {
    async fn behind_a_gateway() -> (Self, ServicePipeline) {
        Self::behind_a_gateway_for(16).await
    }

    async fn behind_a_gateway_for(max_objects: usize) -> (Self, ServicePipeline) {
        use axum::body::Bytes;

        let (tells, asked) = tokio::sync::mpsc::unbounded_channel();
        let it = Self {
            objects: Arc::default(),
            asked,
            may_answer: Arc::new(tokio::sync::Semaphore::new(0)),
            fails: Arc::default(),
            late: Arc::default(),
        };
        let (objects, may_answer) = (it.objects.clone(), it.may_answer.clone());
        let (fails, late) = (it.fails.clone(), it.late.clone());
        let r2 = axum::Router::new().fallback(
            move |method: axum::http::Method, uri: axum::http::Uri, sent: Bytes| async move {
                let key = uri.path().rsplit('/').next().unwrap().to_owned();
                let held = objects.lock().unwrap().get(&key).cloned();
                let _ = tells.send(format!("{method} {key}"));
                may_answer.acquire().await.unwrap().forget();
                if fails.load(std::sync::atomic::Ordering::SeqCst) {
                    match method.as_str() {
                        "PUT" => late.lock().unwrap().push((key, Some(sent))),
                        "DELETE" => late.lock().unwrap().push((key, None)),
                        _ => {}
                    }
                    return (StatusCode::INTERNAL_SERVER_ERROR, Bytes::new());
                }
                match method.as_str() {
                    "PUT" => drop(objects.lock().unwrap().insert(key, sent)),
                    "DELETE" => drop(objects.lock().unwrap().remove(&key)),
                    _ => {
                        let found = held.map(|it| (StatusCode::OK, it));
                        return found.unwrap_or((StatusCode::NOT_FOUND, Bytes::new()));
                    }
                }
                (StatusCode::OK, Bytes::new())
            },
        );
        (it, in_front_of_for(r2, max_objects).await)
    }

    /// Another gateway stores this there.
    fn gets(&self, key: &str, text: &'static str) {
        let mut objects = self.objects.lock().unwrap();
        objects.insert(key.into(), text.into());
    }

    fn holds(&self, key: &str) -> Option<String> {
        let held = self.objects.lock().unwrap().get(key).cloned();
        held.map(|it| String::from_utf8(it.to_vec()).unwrap())
    }

    async fn is_asked(&mut self, what: &str) {
        let wait = std::time::Duration::from_secs(60);
        let asked = tokio::time::timeout(wait, self.asked.recv()).await;
        assert_eq!(asked.expect("R2 is not asked").unwrap(), what);
    }

    /// Nothing reaches it, even if there is time.
    async fn is_not_asked(&mut self) {
        let wait = std::time::Duration::from_millis(200);
        let asked = tokio::time::timeout(wait, self.asked.recv()).await;
        assert!(asked.is_err(), "{asked:?}");
    }

    fn answers(&self, times: usize) {
        self.may_answer.add_permits(times);
    }

    fn fails(&self, fails: bool) {
        self.fails.store(fails, std::sync::atomic::Ordering::SeqCst);
    }

    /// Does what it answered with an error.
    fn is_late(&self) {
        let mut objects = self.objects.lock().unwrap();
        for (key, object) in self.late.lock().unwrap().drain(..) {
            match object {
                Some(object) => drop(objects.insert(key, object)),
                None => drop(objects.remove(&key)),
            }
        }
    }
}

type Doing<T> = std::pin::Pin<Box<dyn Future<Output = T> + Send>>;

/// Does what happens here at once, and leaves it to the runtime to wait for R2.
async fn begin<T: Send + 'static>(
    doing: impl Future<Output = T> + Send + 'static,
) -> tokio::task::JoinHandle<T> {
    let mut doing: Doing<T> = Box::pin(doing);
    let first =
        std::future::poll_fn(|context| std::task::Poll::Ready(doing.as_mut().poll(context)));
    match first.await {
        std::task::Poll::Ready(done) => tokio::spawn(std::future::ready(done)),
        std::task::Poll::Pending => tokio::spawn(doing),
    }
}

async fn put(
    gateway: &ServicePipeline,
    key: &str,
    classification: &'static str,
    text: &str,
) -> tokio::task::JoinHandle<&'static str> {
    let (gateway, key, bytes) = (gateway.clone(), key.to_owned(), text.as_bytes().to_vec());
    let put = async move {
        let put = gateway.plethos_put_object("bucket", &key, "text/plain", classification, bytes);
        put.await.unwrap().2
    };
    begin(put).await
}

async fn delete(gateway: &ServicePipeline, key: &str) -> tokio::task::JoinHandle<bool> {
    let (gateway, key) = (gateway.clone(), key.to_owned());
    begin(async move { gateway.plethos_delete_object("bucket", &key).await.unwrap() }).await
}

/// The same by HTTP. It is on its way before anything else happens.
async fn begin_to_delete(
    gateway: &ServicePipeline,
    path: &'static str,
) -> tokio::task::JoinHandle<axum::response::Response> {
    let gateway = gateway.clone();
    let deleted = begin(async move { ask(&gateway, "DELETE", path).await }).await;
    tokio::time::sleep(std::time::Duration::from_millis(50)).await;
    deleted
}

async fn get(
    gateway: &ServicePipeline,
    key: &str,
) -> tokio::task::JoinHandle<Option<(String, CacheOutcome)>> {
    let (gateway, key) = (gateway.clone(), key.to_owned());
    let get = async move {
        let got = gateway.plethos_get_object("bucket", &key).await;
        got.map(|(object, cache, ..)| (String::from_utf8(object.bytes).unwrap(), cache))
    };
    begin(get).await
}

#[tokio::test]
async fn r2_is_asked_for_one_change_of_an_object_at_a_time_and_then_for_the_latest() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    let first = put(&gateway, "a", "internal", "1").await;
    r2.is_asked("PUT a").await;
    // Whoever stored it goes away, and it is replaced twice.
    first.abort();
    let second = put(&gateway, "a", "internal", "2").await;
    let third = put(&gateway, "a", "internal", "3").await;
    r2.is_not_asked().await;
    // Another object does not wait for that.
    let other = put(&gateway, "b", "internal", "other").await;
    r2.is_asked("PUT b").await;
    r2.answers(2);
    r2.is_asked("PUT a").await;
    assert_eq!(other.await.unwrap(), "synced");
    assert_eq!(r2.holds("a").as_deref(), Some("1"));
    r2.answers(1);
    assert_eq!(second.await.unwrap(), "synced");
    assert_eq!(third.await.unwrap(), "synced");
    assert_eq!(r2.holds("a").as_deref(), Some("3"));
    r2.is_not_asked().await;

    // It is deleted while a new version is on its way.
    let fourth = put(&gateway, "a", "internal", "4").await;
    r2.is_asked("PUT a").await;
    let deleted = delete(&gateway, "a").await;
    r2.is_not_asked().await;
    r2.answers(1);
    r2.is_asked("DELETE a").await;
    assert_eq!(fourth.await.unwrap(), "synced");
    // Until R2 has deleted it, it is not read from there.
    assert_eq!(get(&gateway, "a").await.await.unwrap(), None);
    r2.is_not_asked().await;
    r2.answers(1);
    assert!(deleted.await.unwrap());
    assert_eq!(r2.holds("a"), None);

    // A gateway that stops waits for what is on its way, and for what is next.
    put(&gateway, "a", "internal", "5").await.abort();
    r2.is_asked("PUT a").await;
    put(&gateway, "a", "internal", "6").await.abort();
    let stops = tokio::spawn(async move { gateway.finish_r2_changes().await });
    r2.answers(1);
    r2.is_asked("PUT a").await;
    assert!(!stops.is_finished());
    r2.answers(1);
    stops.await.unwrap();
    assert_eq!(r2.holds("a").as_deref(), Some("6"));
}

#[tokio::test]
async fn what_happens_here_while_r2_is_read_is_newer() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    for key in ["a", "b"] {
        r2.gets(key, "old");
        let read = get(&gateway, key).await;
        r2.is_asked(&format!("GET {key}")).await;
        let stored = put(&gateway, key, "internal", "new").await;
        let deleted = match key {
            "a" => None,
            _ => Some(delete(&gateway, key).await),
        };
        // R2 changes nothing as long as it is read.
        r2.is_not_asked().await;
        r2.answers(2);
        let expected = deleted
            .is_none()
            .then(|| ("new".to_owned(), CacheOutcome::Hit));
        assert_eq!(read.await.unwrap(), expected);
        let change = if deleted.is_none() { "PUT" } else { "DELETE" };
        r2.is_asked(&format!("{change} {key}")).await;
        assert_eq!(stored.await.unwrap(), "synced");
        if let Some(deleted) = deleted {
            assert!(deleted.await.unwrap());
            assert_eq!(r2.holds(key), None);
        }
    }
}

#[tokio::test]
async fn a_deleted_object_does_not_come_back_before_r2_has_deleted_it() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    r2.answers(64);
    let stored = put(&gateway, "a", "internal", "old").await;
    assert_eq!(stored.await.unwrap(), "synced");
    r2.fails(true);
    for _ in 0..2 {
        let deleted = ask(&gateway, "DELETE", "bucket/a").await;
        assert_eq!(deleted.status(), StatusCode::NO_CONTENT);
        assert_eq!(deleted.headers()["x-lupum-r2-sync"], "error");
    }
    r2.fails(false);
    assert_eq!(ask(&gateway, "GET", "bucket/a").await.status(), 404);
    assert_eq!(r2.holds("a").as_deref(), Some("old"));
    let deleted = ask(&gateway, "DELETE", "bucket/a").await;
    assert_eq!(deleted.headers()["x-lupum-r2-sync"], "synced");
    assert_eq!(r2.holds("a"), None);
    assert_eq!(ask(&gateway, "DELETE", "bucket/a").await.status(), 404);
    for what in ["PUT a", "DELETE a", "DELETE a", "DELETE a"] {
        r2.is_asked(what).await;
    }
    r2.is_not_asked().await;
    // What another gateway stores there later is not what was deleted.
    r2.gets("a", "theirs");
    let read = get(&gateway, "a").await.await.unwrap();
    assert_eq!(read, Some(("theirs".into(), CacheOutcome::MissR2Backfill)));
}

#[tokio::test]
async fn a_change_that_r2_makes_late_brings_nothing_back() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    r2.answers(64);
    let sync_of = |answer: axum::response::Response| {
        assert_eq!(answer.status(), StatusCode::NO_CONTENT);
        answer.headers()["x-lupum-r2-sync"]
            .to_str()
            .unwrap()
            .to_owned()
    };
    r2.fails(true);
    let stored = put(&gateway, "a", "internal", "old").await;
    assert_eq!(stored.await.unwrap(), "error");
    r2.fails(false);
    // R2 confirms the deletion, and then it does what it was asked for before.
    assert_eq!(sync_of(ask(&gateway, "DELETE", "bucket/a").await), "error");
    assert_eq!(r2.holds("a"), None);
    r2.is_late();
    assert_eq!(r2.holds("a").as_deref(), Some("old"));
    for what in ["PUT a", "DELETE a"] {
        r2.is_asked(what).await;
    }
    assert_eq!(ask(&gateway, "GET", "bucket/a").await.status(), 404);
    r2.is_not_asked().await;
    // Whoever wants it gone from there can ask for that again, though it may still come back.
    assert_eq!(sync_of(ask(&gateway, "DELETE", "bucket/a").await), "error");
    assert_eq!(r2.holds("a"), None);

    // The same goes for another version, but the same one can come as late as it will.
    r2.fails(true);
    let stored = put(&gateway, "b", "internal", "1").await;
    assert_eq!(stored.await.unwrap(), "error");
    r2.fails(false);
    for (text, expected) in [("1", "synced"), ("2", "error"), ("1", "synced")] {
        let stored = put(&gateway, "b", "internal", text).await;
        assert_eq!(stored.await.unwrap(), expected, "{text}");
        assert_eq!(r2.holds("b").as_deref(), Some(text));
    }
    r2.is_late();
    assert_eq!(r2.holds("b").as_deref(), Some("1"));
}

#[test]
fn what_a_runtime_did_not_wait_for_may_still_happen() {
    let runtime = || {
        let mut runtime = tokio::runtime::Builder::new_current_thread();
        runtime.enable_all().build().unwrap()
    };
    let (stays, ends) = (runtime(), runtime());
    let (mut r2, gateway) = stays.block_on(SlowR2::behind_a_gateway());
    // R2 answers in `stays`, so that has to go on meanwhile.
    std::thread::scope(|threads| {
        let (tells, is_over) = tokio::sync::oneshot::channel::<()>();
        threads.spawn(|| stays.block_on(is_over));
        ends.block_on(async {
            put(&gateway, "a", "internal", "old").await;
            r2.is_asked("PUT a").await;
        });
        drop(ends);
        tells.send(()).unwrap();
    });
    stays.block_on(async {
        let deleted = begin({
            let gateway = gateway.clone();
            async move { ask(&gateway, "DELETE", "bucket/a").await }
        });
        let deleted = deleted.await;
        r2.is_asked("DELETE a").await;
        r2.answers(64);
        assert_eq!(deleted.await.unwrap().headers()["x-lupum-r2-sync"], "error");
        r2.gets("a", "old");
        assert_eq!(get(&gateway, "a").await.await.unwrap(), None);
        r2.is_not_asked().await;
    });
}

#[tokio::test]
async fn whoever_deletes_an_object_again_is_told_that_r2_has_deleted_it() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    r2.answers(1);
    let stored = put(&gateway, "a", "internal", "old").await;
    assert_eq!(stored.await.unwrap(), "synced");
    r2.is_asked("PUT a").await;
    let delete = || {
        let gateway = gateway.clone();
        begin(async move { ask(&gateway, "DELETE", "bucket/a").await })
    };
    let first = delete().await;
    r2.is_asked("DELETE a").await;
    let second = delete().await;
    r2.is_not_asked().await;
    r2.answers(1);
    for deleted in [first, second] {
        let deleted = deleted.await.unwrap();
        assert_eq!(deleted.status(), StatusCode::NO_CONTENT);
        assert_eq!(deleted.headers()["x-lupum-r2-sync"], "synced");
    }
    r2.is_not_asked().await;
}

#[tokio::test]
async fn what_never_reached_r2_is_not_synced() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    let sync = |deleted: axum::response::Response| deleted.headers()["x-lupum-r2-sync"].clone();
    let first = put(&gateway, "a", "internal", "1").await;
    r2.is_asked("PUT a").await;
    // Something that R2 must not have replaces the last version before that is sent.
    let deleted = begin_to_delete(&gateway, "bucket/a").await;
    let stored = put(&gateway, "a", "internal", "2").await;
    let restricted = put(&gateway, "a", "restricted", "3").await;
    assert_eq!(restricted.await.unwrap(), "restricted-local-only");
    r2.answers(1);
    r2.is_asked("DELETE a").await;
    r2.answers(1);
    assert_eq!(first.await.unwrap(), "synced");
    assert_eq!(sync(deleted.await.unwrap()), "synced");
    assert_eq!(stored.await.unwrap(), "local-only");
    assert_eq!(r2.holds("a"), None);

    // The same, but an earlier deletion is on its way, so nothing is left to send.
    let first = put(&gateway, "a", "internal", "1").await;
    r2.is_asked("PUT a").await;
    r2.answers(1);
    assert_eq!(first.await.unwrap(), "synced");
    let earlier = begin_to_delete(&gateway, "bucket/a").await;
    r2.is_asked("DELETE a").await;
    let deleted = begin_to_delete(&gateway, "bucket/a").await;
    let stored = put(&gateway, "a", "internal", "2").await;
    let restricted = put(&gateway, "a", "restricted", "3").await;
    assert_eq!(restricted.await.unwrap(), "restricted-local-only");
    r2.answers(1);
    for deleted in [earlier, deleted] {
        assert_eq!(sync(deleted.await.unwrap()), "synced");
    }
    assert_eq!(stored.await.unwrap(), "local-only");
    r2.is_not_asked().await;
}

#[tokio::test]
async fn what_waits_is_only_sent_while_there_is_a_gateway() {
    for is_kept in [true, false] {
        let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
        let first = put(&gateway, "a", "internal", "1").await;
        r2.is_asked("PUT a").await;
        let next = put(&gateway, "a", "internal", "2").await;
        for client in [first, next] {
            client.abort();
            assert!(client.await.unwrap_err().is_cancelled());
        }
        let _kept = is_kept.then(|| gateway.clone());
        drop(gateway);
        r2.answers(1);
        if is_kept {
            r2.is_asked("PUT a").await;
        } else {
            r2.is_not_asked().await;
            assert_eq!(r2.holds("a").as_deref(), Some("1"));
        }
    }
}

#[tokio::test]
async fn an_older_deletion_does_not_confirm_a_newer_one() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    let first = put(&gateway, "a", "internal", "1").await;
    r2.is_asked("PUT a").await;
    r2.answers(1);
    assert_eq!(first.await.unwrap(), "synced");
    let earlier = begin_to_delete(&gateway, "bucket/a").await;
    r2.is_asked("DELETE a").await;
    let stored = put(&gateway, "a", "internal", "2").await;
    let later = begin_to_delete(&gateway, "bucket/a").await;
    r2.answers(1);
    r2.is_asked("DELETE a").await;
    // Between the two, another gateway has stored it.
    r2.gets("a", "theirs");
    assert!(get(&gateway, "a").await.await.unwrap().is_none());
    r2.answers(1);
    for deleted in [earlier, later] {
        let deleted = deleted.await.unwrap();
        assert_eq!(deleted.headers()["x-lupum-r2-sync"], "synced");
    }
    assert_eq!(stored.await.unwrap(), "synced");
    assert_eq!(r2.holds("a"), None);
}

#[tokio::test]
async fn whoever_reads_a_deleted_object_does_not_wait_for_r2() {
    let (r2, gateway) = SlowR2::behind_a_gateway_for(80).await;
    r2.answers(1);
    let stored = put(&gateway, "a", "internal", "a").await;
    assert_eq!(stored.await.unwrap(), "synced");
    // So many changes are on their way that its deletion is not even sent.
    for n in 0..70 {
        put(&gateway, &n.to_string(), "internal", "a").await;
    }
    let deleted = delete(&gateway, "a").await;
    for method in ["GET", "HEAD"] {
        let read = ask(&gateway, method, "bucket/a");
        let read = tokio::time::timeout(std::time::Duration::from_secs(20), read);
        assert_eq!(read.await.expect("it waits").status(), 404, "{method}");
    }
    assert!(!deleted.is_finished());
    drop(r2);
}

#[tokio::test]
async fn r2_has_an_object_only_if_its_answer_says_so() {
    for (status, is_stored, is_deleted) in [
        (200, true, true),
        (201, true, false),
        (202, false, false),
        (204, true, true),
        (206, false, false),
        (302, false, false),
        (403, false, false),
        (404, false, true),
        (500, false, false),
    ] {
        let status = StatusCode::from_u16(status).unwrap();
        let r2 = move |method: axum::http::Method| async move {
            match method.as_str() {
                "GET" => StatusCode::OK,
                _ => status,
            }
        };
        let gateway = in_front_of(axum::Router::new().fallback(r2)).await;
        let expected = |is_done| if is_done { "synced" } else { "error" };
        let stored = put(&gateway, "a", "internal", "a").await;
        assert_eq!(stored.await.unwrap(), expected(is_stored), "PUT {status}");
        // Only the answer to its deletion counts for this one, as it comes from there.
        assert!(get(&gateway, "b").await.await.unwrap().is_some());
        let deleted = ask(&gateway, "DELETE", "bucket/b").await;
        let sync = &deleted.headers()["x-lupum-r2-sync"];
        assert_eq!(sync, expected(is_deleted), "DELETE {status}");
    }
}

#[tokio::test]
async fn nobody_waits_for_r2_for_more_than_a_minute() {
    let (r2, gateway) = SlowR2::behind_a_gateway_for(80).await;
    // No time goes by but what everybody waits for, as R2 answers nothing.
    tokio::time::pause();
    let started = tokio::time::Instant::now();
    let mut stored = vec![];
    for n in 0..70 {
        stored.push(put(&gateway, &n.to_string(), "internal", "a").await);
    }
    // The last of them are not even sent by then.
    for stored in stored {
        assert_eq!(stored.await.unwrap(), "error");
    }
    let waited = started.elapsed().as_secs();
    assert!((59..=61).contains(&waited), "{waited}");
    gateway.finish_r2_changes().await;
    let waited = started.elapsed().as_secs();
    assert!((89..=91).contains(&waited), "{waited}");
    drop(r2);
}

#[tokio::test]
async fn a_failed_r2_read_still_counts_if_a_local_change_supersedes_it() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    r2.fails(true);
    let read = get(&gateway, "a").await;
    r2.is_asked("GET a").await;
    let stored = put(&gateway, "a", "restricted", "local").await;
    assert_eq!(stored.await.unwrap(), "restricted-local-only");
    r2.answers(1);
    let found = tokio::time::timeout(std::time::Duration::from_secs(10), read)
        .await
        .expect("read finishes")
        .unwrap();
    assert_eq!(found.map(|(text, _)| text).as_deref(), Some("local"));
    assert_eq!(gateway.plethos_synopsis().cache.r2_errors, 1);
}

#[test]
fn a_put_or_delete_without_a_runtime_does_not_poison_the_gateway() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let (r2, gateway) = runtime.block_on(SlowR2::behind_a_gateway());
    runtime.block_on(async {
        r2.answers(1);
        let stored = put(&gateway, "existing", "internal", "ok").await;
        assert_eq!(stored.await.unwrap(), "synced");
    });

    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    let mut put_no_rt = std::pin::pin!(gateway.plethos_put_object(
        "bucket",
        "no-rt",
        "text/plain",
        "internal",
        b"v1".to_vec(),
    ));
    assert!(matches!(
        put_no_rt.as_mut().poll(&mut cx),
        std::task::Poll::Ready(Err(_))
    ));
    let mut del_no_rt = std::pin::pin!(gateway.plethos_delete_object("bucket", "existing"));
    assert!(matches!(
        del_no_rt.as_mut().poll(&mut cx),
        std::task::Poll::Ready(Err(_))
    ));

    runtime.block_on(async {
        r2.answers(1);
        assert_eq!(get(&gateway, "no-rt").await.await.unwrap(), None);
        assert_eq!(
            get(&gateway, "existing")
                .await
                .await
                .unwrap()
                .map(|(text, _)| text)
                .as_deref(),
            Some("ok")
        );
        r2.answers(1);
        let stored = put(&gateway, "after", "internal", "ok2").await;
        assert_eq!(stored.await.unwrap(), "synced");
        r2.answers(1);
        let deleted = delete(&gateway, "existing").await;
        assert!(deleted.await.unwrap());
    });
}

#[tokio::test]
async fn r2_rejects_standalone_dot_segments_without_breaking_local_records() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway().await;
    r2.answers(1);
    let stored = put(&gateway, "a/b", "internal", "v1").await;
    assert_eq!(stored.await.unwrap(), "synced");
    r2.is_asked("PUT b").await;

    // An R2-bound PUT with a standalone `.` segment is rejected before mutating local state or R2.
    let err = gateway
        .plethos_put_object("bucket", "a/./b", "text/plain", "internal", b"dot".to_vec())
        .await
        .unwrap_err();
    assert!(err.contains("`.`"), "{err}");
    r2.is_not_asked().await;
    assert_eq!(
        get(&gateway, "a/b")
            .await
            .await
            .unwrap()
            .map(|(text, _)| text)
            .as_deref(),
        Some("v1")
    );

    // Local-only (`restricted` or legacy journal) records with `.` segments stay readable and
    // deletable locally without sending normalized requests that could touch `a/b` in R2.
    let local = put(&gateway, "a/./b", "restricted", "local-dot").await;
    assert_eq!(local.await.unwrap(), "restricted-local-only");
    assert_eq!(
        get(&gateway, "a/./b")
            .await
            .await
            .unwrap()
            .map(|(text, _)| text)
            .as_deref(),
        Some("local-dot")
    );
    let deleted = delete(&gateway, "a/./b").await;
    assert!(deleted.await.unwrap());
    r2.is_not_asked().await;
    // After local deletion, reading `a/./b` does not fall through to R2 (which holds `a/b`).
    assert_eq!(get(&gateway, "a/./b").await.await.unwrap(), None);
    r2.is_not_asked().await;
    assert_eq!(r2.holds("b").as_deref(), Some("v1"));

    // Direct `R2Client` keeps supporting non-dot keys (`report..json`, `a//b`, >256 bytes) while
    // rejecting standalone `.` and `..` segments that URL normalization alters.
    let direct_r2 = axum::Router::new().fallback(move |method: axum::http::Method| async move {
        match method.as_str() {
            "GET" => (StatusCode::OK, axum::body::Bytes::from_static(b"ok")),
            _ => (StatusCode::OK, axum::body::Bytes::new()),
        }
    });
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    tokio::spawn(async move { axum::serve(listener, direct_r2).await.unwrap() });
    let client = maximus::R2Client::from_config(&maximus::R2RemoteConfig {
        endpoint: format!("http://{addr}"),
        bucket: "r2-test-bucket".into(),
        region: "auto".into(),
        key_prefix: String::new(),
        access_key_id_env: "CARGO_PKG_NAME".into(),
        secret_access_key_env: "CARGO_PKG_NAME".into(),
        write_through: true,
        read_through: true,
        timeout_ms: 10_000,
    })
    .unwrap()
    .unwrap();
    let long_key = "k".repeat(260);
    for allowed in ["report..json", "a//b", long_key.as_str()] {
        client
            .put_object("bucket", allowed, "text/plain", b"ok")
            .await
            .unwrap_or_else(|e| panic!("direct R2Client PUT failed for {allowed}: {e}"));
        assert!(
            client
                .get_object("bucket", allowed, 1024)
                .await
                .unwrap()
                .is_some(),
            "direct R2Client GET failed for {allowed}"
        );
        client
            .delete_object("bucket", allowed)
            .await
            .unwrap_or_else(|e| panic!("direct R2Client DELETE failed for {allowed}: {e}"));
    }
    for rejected in ["a/./b", "a/../b", "."] {
        assert!(
            client
                .put_object("bucket", rejected, "text/plain", b"x")
                .await
                .is_err(),
            "{rejected}"
        );
        assert!(
            client.get_object("bucket", rejected, 1024).await.is_err(),
            "{rejected}"
        );
        assert!(
            client.delete_object("bucket", rejected).await.is_err(),
            "{rejected}"
        );
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn what_waits_stops_when_the_gateway_drops_even_with_overlapping_workers() {
    let (mut r2, gateway) = SlowR2::behind_a_gateway_for(64).await;
    // Saturate all 32 replication slots with distinct keys so a 33rd key queues behind them.
    let mut in_flight = Vec::new();
    for i in 0..32 {
        in_flight.push(put(&gateway, &format!("k{i}"), "internal", "v").await);
    }
    for _ in 0..32 {
        let asked = tokio::time::timeout(std::time::Duration::from_secs(10), r2.asked.recv())
            .await
            .expect("in-flight slot reached R2")
            .unwrap();
        assert!(asked.starts_with("PUT k"), "{asked}");
    }
    let queued = put(&gateway, "queued", "internal", "v").await;
    for handle in in_flight {
        handle.abort();
        let _ = handle.await;
    }
    queued.abort();
    let _ = queued.await;
    // Drop the last ServicePipeline clone, then let all 32 overlapping workers finish telemetry.
    drop(gateway);
    r2.answers(32);
    r2.is_not_asked().await;
    assert_eq!(r2.holds("queued"), None);
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig {
        cases: 48,
        // Each that fails takes as long as this waits for R2.
        max_shrink_iters: 4,
        ..Default::default()
    })]

    #[test]
    fn r2_ends_up_with_what_is_here(
        steps in proptest::collection::vec((0..2_usize, 0..4_u8, 0..3_usize), 1..32),
    ) {
        let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        runtime.block_on(async {
            let (r2, gateway) = SlowR2::behind_a_gateway().await;
            let mut here = [None, None];
            let mut doing = vec![];
            for (n, (key, what, answers)) in steps.into_iter().enumerate() {
                let name = ["a", "b"][key];
                match what {
                    0 => {
                        let deleted = delete(&gateway, name).await;
                        doing.push(tokio::spawn(async move { assert!(deleted.await.is_ok()) }));
                        here[key] = None;
                    }
                    1 => {
                        let read = get(&gateway, name).await;
                        doing.push(tokio::spawn(async move { assert!(read.await.is_ok()) }));
                    }
                    _ => {
                        let text = n.to_string();
                        // Some do not wait for the end.
                        let stored = put(&gateway, name, "internal", &text).await;
                        if what == 2 {
                            stored.abort();
                        } else {
                            doing.push(tokio::spawn(async move { assert!(stored.await.is_ok()) }));
                        }
                        here[key] = Some(text);
                    }
                }
                r2.answers(answers);
                tokio::time::sleep(std::time::Duration::from_millis(answers as u64)).await;
            }
            r2.answers(1_000);
            for done in doing {
                done.await.unwrap();
            }
            let is_done = || r2.holds("a") == here[0] && r2.holds("b") == here[1];
            // Nobody waits for some of them.
            let wait = async {
                while !is_done() {
                    tokio::time::sleep(std::time::Duration::from_millis(5)).await;
                }
            };
            let wait = tokio::time::timeout(std::time::Duration::from_secs(60), wait);
            wait.await.expect("R2 does not have what is here");
            tokio::time::sleep(std::time::Duration::from_millis(20)).await;
            assert!(is_done());
            for (name, here) in ["a", "b"].into_iter().zip(&here) {
                let read = get(&gateway, name).await.await.unwrap();
                assert_eq!(read.map(|(text, _)| text), *here);
            }
        });
    }
}
