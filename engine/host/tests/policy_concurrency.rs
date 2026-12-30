//! Optimistic concurrency tests for routing policy ETags, If-Match, 409 conflicts,
//! and multithreaded atomic route snapshot consistency.

mod common;

#[allow(unused_imports)]
use axum::body::Body;
#[allow(unused_imports)]
use axum::http::{Request, StatusCode};
use common::json_body;
#[allow(unused_imports)]
use hce::WorkBudget;
#[allow(unused_imports)]
use http_body_util::BodyExt;
#[allow(unused_imports)]
use maximus::api::{REQUEST_ID_HEADER, build_router};
#[allow(unused_imports)]
use maximus::pipeline::{GatewayConfig, ServicePipeline};
#[allow(unused_imports)]
use maximus::wolfgang::WolfgangConfig;
#[allow(unused_imports)]
use serde_json::{Value, json};
#[allow(unused_imports)]
use tower::ServiceExt;

#[tokio::test]
async fn optimistic_concurrency_etag_and_409_conflict_across_policy_mutations() {
    let app = build_router(ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap());

    // GET /v1/routes returns a strong representation ETag ("routes-v1-<sha256_16>")
    // plus X-Lupum-Policy-Etag: "policy-v1" for optimistic concurrency.
    let routes_resp = app
        .clone()
        .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(routes_resp.status(), StatusCode::OK);
    let routes_rep_etag = routes_resp
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .expect("GET /v1/routes emits representation ETag")
        .to_owned();
    assert!(
        routes_rep_etag.starts_with("\"routes-v1-") && routes_rep_etag.ends_with('"'),
        "unexpected GET /v1/routes representation ETag: {routes_rep_etag}"
    );
    assert_eq!(
        routes_resp
            .headers()
            .get("x-lupum-policy-etag")
            .and_then(|v| v.to_str().ok()),
        Some("\"policy-v1\"")
    );

    // Passing GET /v1/routes's representation ETag to If-Match is rejected with 400.
    let wrong_if_match = app
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/local-fast")
                .header("content-type", "application/json")
                .header("if-match", &routes_rep_etag)
                .body(Body::from(json!({"weight": 20}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(wrong_if_match.status(), StatusCode::BAD_REQUEST);

    let routes_body = json_body(routes_resp).await;
    let first_provider = routes_body["routes"][0]["provider"]
        .as_str()
        .expect("at least one default route")
        .to_owned();

    // POST /v1/routes with matching If-Match succeeds and advances to policy-v2.
    let create_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/routes")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(
                    json!({
                        "route_id": "canary-arm",
                        "provider": first_provider,
                        "model": "canary-model",
                        "weight": 15
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(create_resp.status(), StatusCode::CREATED);
    assert_eq!(
        create_resp
            .headers()
            .get("etag")
            .and_then(|v| v.to_str().ok()),
        Some("\"policy-v2\"")
    );
    let created = json_body(create_resp).await;
    assert_eq!(created["policy_version"], 2);

    // PATCH /v1/routes/{id} with stale If-Match: "policy-v1" fails with 409 Conflict + structured conflict detail.
    let stale_patch = app
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/canary-arm")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 30}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(stale_patch.status(), StatusCode::CONFLICT);
    let conflict = json_body(stale_patch).await;
    assert_eq!(conflict["error"], "policy_version_conflict");
    assert_eq!(conflict["retryable"], true);
    assert_eq!(conflict["conflict"]["expected_policy_version"], 1);
    assert_eq!(conflict["conflict"]["current_policy_version"], 2);

    // Conflicting If-Match vs body expected_policy_version -> 400 Bad Request.
    let mismatch_patch = app
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/canary-arm")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v2\"")
                .body(Body::from(
                    json!({"weight": 30, "expected_policy_version": 1}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(mismatch_patch.status(), StatusCode::BAD_REQUEST);

    // Stale expected_policy_version on POST /v1/optimizer/evaluate -> 409 Conflict.
    let stale_eval = app
        .clone()
        .oneshot(
            Request::post("/v1/optimizer/evaluate")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({"apply": true, "expected_policy_version": 1}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(stale_eval.status(), StatusCode::CONFLICT);
    let stale_eval_body = json_body(stale_eval).await;
    assert_eq!(stale_eval_body["conflict"]["current_policy_version"], 2);

    // Matching expected_policy_version on cold /v1/optimizer/evaluate returns typed PromotionGateDto (NoEpisodes).
    let cold_eval = app
        .clone()
        .oneshot(
            Request::post("/v1/optimizer/evaluate")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v2\"")
                .body(Body::from(json!({"apply": false}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(cold_eval.status(), StatusCode::OK);
    assert_eq!(
        cold_eval
            .headers()
            .get("etag")
            .and_then(|v| v.to_str().ok()),
        Some("\"policy-v2\"")
    );
    let cold_body = json_body(cold_eval).await;
    assert_eq!(cold_body["approved"], false);
    assert_eq!(cold_body["applied"], false);
    assert_eq!(cold_body["gate"]["status"], "rejected");
    assert_eq!(cold_body["gate"]["reason"], "no_episodes");
    assert_eq!(cold_body["gate"]["observed"], 0);
    assert_eq!(cold_body["gate"]["required"], 1);

    // Stale rollback -> 409 Conflict; matching rollback -> 200 OK with policy-v3 ETag.
    let stale_rb = app
        .clone()
        .oneshot(
            Request::post("/v1/optimizer/rollback")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({"target_version": 1, "expected_policy_version": 1}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(stale_rb.status(), StatusCode::CONFLICT);

    let ok_rb = app
        .oneshot(
            Request::post("/v1/optimizer/rollback")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v2\"")
                .body(Body::from(json!({"target_version": 1}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(ok_rb.status(), StatusCode::OK);
    assert_eq!(
        ok_rb.headers().get("etag").and_then(|v| v.to_str().ok()),
        Some("\"policy-v3\"")
    );
    let rb_body = json_body(ok_rb).await;
    assert_eq!(rb_body["policy_version"], 3);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn multithreaded_optimistic_concurrency_and_atomic_route_snapshots() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use tokio::sync::Barrier;

    let pipe = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipe);

    // 1. Two independent OS-thread tasks racing with the exact same If-Match: "policy-v1".
    let start_barrier = Arc::new(Barrier::new(2));
    let spawn_patch = |weight: u32, barrier: Arc<Barrier>, router: axum::Router| {
        tokio::spawn(async move {
            barrier.wait().await;
            router
                .oneshot(
                    Request::builder()
                        .method("PATCH")
                        .uri("/v1/routes/local-fast")
                        .header("content-type", "application/json")
                        .header("if-match", "\"policy-v1\"")
                        .body(Body::from(json!({"weight": weight}).to_string()))
                        .unwrap(),
                )
                .await
                .unwrap()
                .status()
        })
    };
    let t1 = spawn_patch(41, Arc::clone(&start_barrier), app.clone());
    let t2 = spawn_patch(42, Arc::clone(&start_barrier), app.clone());
    let statuses = [t1.await.unwrap(), t2.await.unwrap()];
    assert!(
        statuses.contains(&StatusCode::OK),
        "expected one 200 OK: {statuses:?}"
    );
    assert!(
        statuses.contains(&StatusCode::CONFLICT),
        "expected one 409 Conflict: {statuses:?}"
    );

    // 2. Synchronized multi-threaded reader + writer verifying atomic (ETag, policy_version, routes).
    let rw_barrier = Arc::new(Barrier::new(2));
    let done = Arc::new(AtomicBool::new(false));
    let writer_app = app.clone();
    let writer_barrier = Arc::clone(&rw_barrier);
    let writer_done = Arc::clone(&done);
    let writer = tokio::spawn(async move {
        writer_barrier.wait().await;
        for v in 2u64..=30 {
            let weight = 100 + v as u32;
            let resp = writer_app
                .clone()
                .oneshot(
                    Request::builder()
                        .method("PATCH")
                        .uri("/v1/routes/local-fast")
                        .header("content-type", "application/json")
                        .header("if-match", format!("\"policy-v{v}\""))
                        .body(Body::from(json!({"weight": weight}).to_string()))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            tokio::task::yield_now().await;
        }
        writer_done.store(true, Ordering::Release);
    });

    let reader_app = app.clone();
    let reader_barrier = Arc::clone(&rw_barrier);
    let reader_done = Arc::clone(&done);
    let reader = tokio::spawn(async move {
        reader_barrier.wait().await;
        let mut checked_updated = 0usize;
        loop {
            let resp = reader_app
                .clone()
                .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
                .await
                .unwrap();
            let rep_etag = resp
                .headers()
                .get("etag")
                .and_then(|v| v.to_str().ok())
                .unwrap()
                .to_owned();
            let policy_etag = resp
                .headers()
                .get("x-lupum-policy-etag")
                .and_then(|v| v.to_str().ok())
                .unwrap()
                .to_owned();
            let body = json_body(resp).await;
            let pv = body["policy_version"].as_u64().unwrap();
            assert_eq!(policy_etag, format!("\"policy-v{pv}\""));
            assert!(
                rep_etag.starts_with(&format!("\"routes-v{pv}-")) && rep_etag.ends_with('"'),
                "expected routes representation ETag for v{pv}, got {rep_etag}"
            );
            if pv >= 3 {
                let fast = body["routes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["route_id"] == "local-fast")
                    .unwrap();
                assert_eq!(fast["weight"].as_u64().unwrap(), 100 + (pv - 1));
                checked_updated += 1;
            }
            if reader_done.load(Ordering::Acquire) && checked_updated > 0 {
                break;
            }
            tokio::task::yield_now().await;
        }
        checked_updated
    });

    writer.await.unwrap();
    let checked = reader.await.unwrap();
    assert!(
        checked >= 1,
        "reader must observe at least one updated snapshot"
    );
}

#[tokio::test]
async fn get_routes_representation_etag_changes_on_episode_telemetry_without_policy_mutation() {
    let app = build_router(ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap());

    let before = app
        .clone()
        .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(before.status(), StatusCode::OK);
    let etag_before = before
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let policy_etag_before = before
        .headers()
        .get("x-lupum-policy-etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let body_before = json_body(before).await;
    assert_eq!(body_before["policy_version"], 1);
    assert_eq!(policy_etag_before, "\"policy-v1\"");

    // Commit an episode without mutating routing policy; retained route telemetry changes.
    let msg_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "messages": [{ "role": "user", "content": "ping route telemetry etag" }]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(msg_resp.status(), StatusCode::OK);

    let after = app
        .clone()
        .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(after.status(), StatusCode::OK);
    let etag_after = after
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let policy_etag_after = after
        .headers()
        .get("x-lupum-policy-etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let body_after = json_body(after).await;

    assert_eq!(body_after["policy_version"], 1);
    assert_eq!(policy_etag_after, "\"policy-v1\"");
    assert_ne!(
        etag_before, etag_after,
        "GET /v1/routes strong representation ETag must change when route telemetry changes"
    );

    // Repeating GET /v1/routes with no state change yields the identical deterministic ETag.
    let stable = app
        .clone()
        .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
        .await
        .unwrap();
    let etag_stable = stable
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    assert_eq!(etag_after, etag_stable);
}

#[tokio::test]
async fn stale_wal_leader_cannot_overwrite_newer_leaders_policy_history() {
    use loup::{PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-policy-fence-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let make_deps = || {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        (policy, providers)
    };

    let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();

    // Open two pipelines over clones of the exact same FilePartitionStorage WAL.
    // Pipeline B opens second and fences leadership to epoch 2.
    let (policy_a, providers_a) = make_deps();
    let pipeline_a = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal.clone(),
        policy_a,
        providers_a,
        VerifierRegistry::default(),
    )
    .unwrap();
    let (policy_b, providers_b) = make_deps();
    let pipeline_b = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal.clone(),
        policy_b,
        providers_b,
        VerifierRegistry::default(),
    )
    .unwrap();

    let app_a = build_router(pipeline_a.clone());
    let app_b = build_router(pipeline_b.clone());

    // Newer leader B mutates v1 -> v2 (weight = 77) with If-Match: "policy-v1".
    let b_patch = app_b
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 77}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(b_patch.status(), StatusCode::OK);
    let b_body = json_body(b_patch).await;
    assert_eq!(b_body["policy_version"], 2);

    // Stale leader A STILL holds local policy v1, but its guarded mutation with
    // If-Match: "policy-v1" MUST be rejected by WAL epoch fencing and MUST NOT clobber
    // policy.history.jsonl or mutate A's local policy.
    let a_stale = app_a
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 99}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(a_stale.status(), StatusCode::CONFLICT);
    let a_stale_body = json_body(a_stale).await;
    assert_eq!(a_stale_body["error"], "storage_conflict");
    assert_eq!(pipeline_a.routing_policy_snapshot().version.get(), 1);

    // Re-opening a fresh pipeline from the WAL directory must restore B's committed v2 (weight = 77).
    let wal_reopen = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_c, providers_c) = make_deps();
    let pipeline_c = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_reopen,
        policy_c,
        providers_c,
        VerifierRegistry::default(),
    )
    .unwrap();
    let restored = pipeline_c.routing_policy_snapshot();
    assert_eq!(restored.version.get(), 2);
    assert_eq!(restored.targets[0].weight, 77);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn independent_wal_opens_serialize_fencing_and_handle_corrupt_missing_or_divergent_policy_history()
 {
    use loup::{
        ChatRequest, ModelMessage, PolicyVersion, RequestId, Role, RouteTarget, RoutingPolicy,
        SessionId, StorageError, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;

    async fn fence_after_peer(pipeline: &ServicePipeline) -> Result<loup::Epoch, PipelineError> {
        match pipeline.fence_leadership().await {
            Err(PipelineError::Storage(StorageError::StaleEpoch { .. })) => {
                pipeline.fence_leadership().await
            }
            other => other,
        }
    }

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-policy-indep-open-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let make_deps = |prov_name: &str, route_id: &str| {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new(prov_name).unwrap(),
            "ok",
        )));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new(route_id).unwrap(),
                provider: ValidatedName::new(prov_name).unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        (policy, providers)
    };

    // 1. Two completely independent `FilePartitionStorage::open` handles on the SAME directory
    //    (not `.clone()`): B fences epoch 2 and commits v2; stale A is rejected by the
    //    directory-scoped lock + epoch.meta check and cannot overwrite B's v2.
    let wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_a, providers_a) = make_deps("local", "r-primary");
    let pipeline_a = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_a,
        policy_a,
        providers_a,
        VerifierRegistry::default(),
    )
    .unwrap();

    let wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_b, providers_b) = make_deps("local", "r-primary");
    let mut verifiers_b = VerifierRegistry::default();
    verifiers_b.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let pipeline_b = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_b,
        policy_b,
        providers_b,
        verifiers_b,
    )
    .unwrap();

    let app_a = build_router(pipeline_a.clone());
    let app_b = build_router(pipeline_b.clone());

    let b_patch = app_b
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 77}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(b_patch.status(), StatusCode::OK);

    let a_stale = app_a
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 99}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(a_stale.status(), StatusCode::CONFLICT);
    assert_eq!(json_body(a_stale).await["error"], "storage_conflict");

    // 2. Removing or truncating `policy.history.jsonl` before a conditional mutation on active
    //    leader B MUST fail closed instead of writing an orphan record without genesis.
    let history_path = tmp_dir.join("policy.history.jsonl");
    let saved_history = std::fs::read(&history_path).unwrap();
    for mode in ["truncated", "removed"] {
        if mode == "truncated" {
            std::fs::write(&history_path, b"").unwrap();
        } else {
            std::fs::remove_file(&history_path).unwrap();
        }
        let bad_mut = app_b
            .clone()
            .oneshot(
                Request::builder()
                    .method("PATCH")
                    .uri("/v1/routes/r-primary")
                    .header("content-type", "application/json")
                    .header("if-match", "\"policy-v2\"")
                    .body(Body::from(json!({"weight": 55}).to_string()))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(
            bad_mut.status(),
            StatusCode::INTERNAL_SERVER_ERROR,
            "{mode}: mutation against missing/empty history must fail closed"
        );
        assert_eq!(pipeline_b.routing_policy_snapshot().version.get(), 2);
    }
    std::fs::write(&history_path, &saved_history).unwrap();

    // 3. Corrupt `policy.history.jsonl` fails leadership recovery closed, refuses dispatch while
    //    `policy_synced == false`, and preserves `pending_pass_ranges` across an intervening
    //    sidecar failure so repairing the history and re-fencing restores v2 AND counts the
    //    reconciled passing episode.
    let shared_dir = tmp_dir.join("shared-pass-range");
    std::fs::create_dir_all(&shared_dir).unwrap();
    let shared_wal = FilePartitionStorage::open(&shared_dir, 64 * 1024).unwrap();
    let (sp_a, spr_a) = make_deps("local", "r-primary");
    let shared_a = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        shared_wal.clone(),
        sp_a,
        spr_a,
        VerifierRegistry::default(),
    )
    .unwrap();
    let (sp_b, spr_b) = make_deps("local", "r-primary");
    let mut sv_b = VerifierRegistry::default();
    sv_b.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let shared_b = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        shared_wal.clone(),
        sp_b,
        spr_b,
        sv_b,
    )
    .unwrap();
    shared_b
        .update_route(
            "r-primary",
            maximus::pipeline::RoutePatch {
                weight: Some(77),
                enabled: None,
                max_context_tokens: None,
                cost_in_micro_usd_per_1k: None,
                cost_out_micro_usd_per_1k: None,
                reason: Some("advance-before-corrupt".into()),
                expected_policy_version: Some(1),
            },
        )
        .unwrap();
    shared_b
        .execute_message(
            ChatRequest {
                session: SessionId(701),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "passing episode on B")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap();

    let shared_history_path = shared_dir.join("policy.history.jsonl");
    let shared_saved_history = std::fs::read(&shared_history_path).unwrap();
    std::fs::write(&shared_history_path, b"{corrupt-policy-history\n").unwrap();
    let corrupt_recover = fence_after_peer(&shared_a).await;
    assert!(
        corrupt_recover.is_err(),
        "corrupt policy.history.jsonl must fail leadership recovery closed"
    );
    let blocked_dispatch = shared_a
        .execute_message(
            ChatRequest {
                session: SessionId(702),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "must not run unsynced")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await;
    assert!(
        blocked_dispatch.is_err(),
        "pipeline must refuse dispatch while policy_synced is false"
    );

    // Repair history and re-fence shared_a: succeeds, restores B's v2 (weight=77), AND counts B's pass.
    std::fs::write(&shared_history_path, &shared_saved_history).unwrap();
    fence_after_peer(&shared_a).await.unwrap();
    let synced_a = shared_a.routing_policy_snapshot();
    assert_eq!(synced_a.version.get(), 2);
    assert_eq!(synced_a.targets[0].weight, 77);
    assert_eq!(
        shared_a.metrics_snapshot().await.total_verified_passes,
        1,
        "reconciled verified-pass range must survive an intervening sidecar failure"
    );

    // 4. Takeover across different provider registries: C opens with provider `local-alt`
    //    (causing a durable `config_rebaseline` to v3), then A (which only registers `local`)
    //    fences leadership back -> A explicitly rebaselines to v4 chained onto C's v3 and
    //    advertises `X-Lupum-Policy-Etag: "policy-v4"`.
    let wal_c = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_c, providers_c) = make_deps("local-alt", "r-alt");
    let pipeline_c = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_c,
        policy_c,
        providers_c,
        VerifierRegistry::default(),
    )
    .unwrap();
    assert_eq!(pipeline_c.routing_policy_snapshot().version.get(), 3);

    fence_after_peer(&pipeline_a).await.unwrap();
    let rebased_a = pipeline_a.routing_policy_snapshot();
    assert_eq!(rebased_a.version.get(), 4);
    assert_eq!(rebased_a.targets[0].provider.as_str(), "local");

    let routes_a = app_a
        .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(
        routes_a
            .headers()
            .get("x-lupum-policy-etag")
            .and_then(|v| v.to_str().ok()),
        Some("\"policy-v4\"")
    );

    // 5. Valid-prefix truncation of `policy.history.jsonl` (truncating a [v1..v4] history back to
    //    its valid v1 first line) MUST fail recovery closed and prevent policy version reuse or
    //    dispatch until repaired!
    let full_v4_history = std::fs::read_to_string(&history_path).unwrap();
    let v1_only_prefix = format!("{}\n", full_v4_history.lines().next().unwrap());
    std::fs::write(&history_path, &v1_only_prefix).unwrap();
    let trunc_recover = fence_after_peer(&pipeline_a).await;
    assert!(
        trunc_recover.is_err(),
        "valid-prefix truncation of policy.history.jsonl must fail recovery closed"
    );
    assert!(
        pipeline_a
            .execute_message(
                ChatRequest {
                    session: SessionId(709),
                    request_id: RequestId(1),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "blocked after truncation")],
                    max_output_tokens: 32,
                    max_cost_micro_usd: None,
                    routing_seed: 1,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
            .is_err(),
        "dispatch must remain blocked after truncated history recovery failure"
    );
    // Repairing back to v4 history restores leadership cleanly.
    std::fs::write(&history_path, &full_v4_history).unwrap();
    fence_after_peer(&pipeline_a).await.unwrap();
    assert_eq!(pipeline_a.routing_policy_snapshot().version.get(), 4);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn independent_wal_handles_block_stale_append_compaction_and_reload_full_state_on_takeover() {
    use loup::{
        DedupWindow, DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, RecordKind,
        RecoverySnapshot, RequestId, SessionId, StorageError, Tick, WorkspaceVersion,
    };
    use maximus::storage::FilePartitionStorage;
    use std::collections::BTreeMap;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-wal-cross-open-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    // Open two independent FilePartitionStorage handles on the SAME directory.
    let mut wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let mut wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();

    // Handle A fences epoch 1 and appends offset 0 (session 10, req 1).
    assert_eq!(wal_a.fence_epoch(Epoch(1)).unwrap(), Epoch(1));
    let rec0 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(10),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"ok":0}"#.to_vec(),
    };
    assert_eq!(
        wal_a.append(Epoch(1), None, Tick(1), rec0.clone()).unwrap(),
        Offset(0)
    );

    // Handle B fences epoch 2 (synchronizing offset 0 from disk via reload_inner_from_disk!).
    assert!(matches!(
        wal_b.fence_epoch(Epoch(1)),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(1),
        })
    ));
    assert_eq!(wal_b.fence_epoch(Epoch(2)).unwrap(), Epoch(2));
    assert_eq!(wal_b.tail_offset(), Offset(1));

    // BEFORE B changes the WAL length, stale handle A tries to append at offset 1 under epoch 1
    // AND tries to compact below offset 1 under epoch 1: BOTH MUST fail with StaleEpoch!
    let stale_rec = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(1),
        epoch: Epoch(1),
        session: SessionId(99),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"stale":true}"#.to_vec(),
    };
    assert!(matches!(
        wal_a.append(Epoch(1), None, Tick(2), stale_rec),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(2),
        })
    ));
    let stale_ckpt = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(1),
        retention_floor: Offset(0),
        committed_offset: Offset(1),
        workspace_version: WorkspaceVersion(0),
        dedup_sessions: BTreeMap::from([(
            SessionId(10),
            DedupWindow::from_parts(1_024, None, BTreeMap::from([(RequestId(1), Offset(0))]))
                .unwrap(),
        )]),
        retired_session_floor: None,
    };
    assert!(matches!(
        wal_a.compact_below(Epoch(1), Offset(1), stale_ckpt),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(2),
        })
    ));

    // Handle B appends offset 1 (session 20, req 1) and compacts below offset 1!
    let rec1 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(1),
        epoch: Epoch(2),
        session: SessionId(20),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"ok":1}"#.to_vec(),
    };
    assert_eq!(
        wal_b.append(Epoch(2), None, Tick(3), rec1).unwrap(),
        Offset(1)
    );
    let b_ckpt = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(2),
        retention_floor: Offset(0),
        committed_offset: Offset(2),
        workspace_version: WorkspaceVersion(0),
        dedup_sessions: BTreeMap::from([
            (
                SessionId(10),
                DedupWindow::from_parts(1_024, None, BTreeMap::from([(RequestId(1), Offset(0))]))
                    .unwrap(),
            ),
            (
                SessionId(20),
                DedupWindow::from_parts(1_024, None, BTreeMap::from([(RequestId(1), Offset(1))]))
                    .unwrap(),
            ),
        ]),
        retired_session_floor: None,
    };
    assert_eq!(wal_b.compact_below(Epoch(2), Offset(1), b_ckpt).unwrap(), 1);
    assert_eq!(wal_b.retention_floor(), Offset(1));
    assert_eq!(wal_b.tail_offset(), Offset(2));

    // Returning handle A (whose stale cache still holds retention_floor=0, tail=1) takes over at
    // epoch 3: fence_epoch MUST reload ALL durable WAL state from disk so A preserves B's
    // retention_floor=1, tail_offset=2, compacted_session_floor=10, checkpoint, and offset 1!
    assert_eq!(wal_a.fence_epoch(Epoch(3)).unwrap(), Epoch(3));
    assert_eq!(wal_a.retention_floor(), Offset(1));
    assert_eq!(wal_a.tail_offset(), Offset(2));
    assert_eq!(wal_a.compacted_session_floor(), Some(SessionId(10)));
    assert!(wal_a.durable_checkpoint().is_some());
    let surviving = wal_a.read_range(Offset(1), 10).unwrap();
    assert_eq!(surviving.len(), 1);
    assert_eq!(surviving[0].session, SessionId(20));

    // Reopening fresh from disk confirms epoch=3 and zero metadata regression.
    let wal_reopen = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_reopen.durable_epoch(), Epoch(3));
    assert_eq!(wal_reopen.retention_floor(), Offset(1));
    assert_eq!(wal_reopen.tail_offset(), Offset(2));
    assert_eq!(wal_reopen.compacted_session_floor(), Some(SessionId(10)));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 3)]
async fn queued_request_during_suspended_fence_fails_closed_when_sidecar_sync_fails() {
    use loup::{
        ChatRequest, ChatResponse, ModelMessage, PolicyVersion, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, TokenUsage, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    struct CountingProvider {
        calls: Arc<AtomicUsize>,
    }

    impl ModelProvider for CountingProvider {
        fn name(&self) -> &str {
            "counting-local"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _req: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            let model = target.model.clone();
            let provider = target.provider.clone();
            Box::pin(async move {
                Ok(ChatResponse {
                    provider,
                    model,
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 4,
                        completion_tokens: 2,
                        cached_tokens: 0,
                    },
                    latency_us: 1_000,
                })
            })
        }
    }

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-queued-fence-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let calls_a = Arc::new(AtomicUsize::new(0));
    let make_deps = |counter: Arc<AtomicUsize>| {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(CountingProvider { calls: counter }));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("counting-local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        (policy, providers)
    };

    let wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_a, providers_a) = make_deps(Arc::clone(&calls_a));
    let pipeline_a = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_a,
        policy_a,
        providers_a,
        VerifierRegistry::default(),
    )
    .unwrap();

    // Open a second independent handle B (fences epoch 2) and mutate policy v1 -> v2.
    let wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy_b, providers_b) = make_deps(Arc::new(AtomicUsize::new(0)));
    let pipeline_b = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_b,
        policy_b,
        providers_b,
        VerifierRegistry::default(),
    )
    .unwrap();
    let app_b = build_router(pipeline_b);
    let patch_resp = app_b
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 55}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(patch_resp.status(), StatusCode::OK);

    // Corrupt policy.history.jsonl so pipeline A's leadership recovery fails sidecar sync AFTER
    // `fence_and_reconcile_async` activates the WAL at epoch 3.
    std::fs::write(tmp_dir.join("policy.history.jsonl"), "{corrupt-sidecar\n").unwrap();

    // First fence_leadership discovers durable epoch 2 (advancing A's observed epoch from 1 to 2
    // while leaving `policy_synced == true`), so the next `fence_leadership()` proposes epoch 3,
    // activates core at epoch 3, and then fails sidecar sync.
    assert!(pipeline_a.fence_leadership().await.is_err());

    // Hold the OS advisory lock on `wal.lock` so `pipeline_a.fence_leadership()` acquires
    // `partition_lock` and suspends inside `fence_and_reconcile_async` BEFORE clearing
    // `policy_synced`.
    let lock_file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(tmp_dir.join("wal.lock"))
        .unwrap();
    lock_file.lock().unwrap();

    let pipe_for_fence = pipeline_a.clone();
    let fence_task = tokio::spawn(async move { pipe_for_fence.fence_leadership().await });

    // Wait deterministically until `fence_task` holds `partition_lock`.
    let mut fence_acquired_partition_lock = false;
    for _ in 0..200 {
        if tokio::time::timeout(Duration::from_millis(10), pipeline_a.metrics_snapshot())
            .await
            .is_err()
        {
            fence_acquired_partition_lock = true;
            break;
        }
        tokio::time::sleep(Duration::from_millis(5)).await;
    }
    assert!(
        fence_acquired_partition_lock,
        "fence_leadership must acquire partition_lock while suspended on wal.lock"
    );

    // Queue a fresh message while `policy_synced` is still true so it passes the early check,
    // claims `in_flight_requests`, and blocks on `partition_lock` inside `check_dedup_outcome`.
    let req = ChatRequest {
        session: SessionId(700),
        request_id: RequestId(1),
        messages: vec![ModelMessage::new(
            Role::User,
            "must not dispatch under unsynced policy",
        )],
        max_output_tokens: 64,
        max_cost_micro_usd: None,
        route_hint: None,
        task_group: None,
        routing_seed: 1,
        prompt_tokens_upper_bound: None,
    };
    let pipe_for_msg = pipeline_a.clone();
    let req_clone = req.clone();
    let (msg_started_tx, msg_started_rx) = tokio::sync::oneshot::channel::<()>();
    let msg_task = tokio::spawn(async move {
        let _ = msg_started_tx.send(());
        pipe_for_msg.execute_message(req_clone, &[]).await
    });
    msg_started_rx.await.unwrap();

    // Give `msg_task` time to pass the early `policy_synced` check, insert `(700, 1)` into
    // `in_flight_requests`, and park on `partition_lock` inside `check_dedup_outcome`.
    tokio::time::sleep(Duration::from_millis(25)).await;
    assert!(
        !msg_task.is_finished(),
        "msg_task must remain parked on partition_lock while fence_leadership is suspended"
    );

    // Confirm `msg_task` already holds the `in_flight_requests` slot (proving it passed the
    // early `policy_synced` check and is queued on `partition_lock` in `check_dedup_outcome`).
    match tokio::time::timeout(
        Duration::from_millis(100),
        pipeline_a.execute_message(req.clone(), &[]),
    )
    .await
    {
        Ok(Err(PipelineError::DuplicateInFlight { .. })) => {}
        other => {
            panic!(
                "expected DuplicateInFlight proving msg_task is queued on partition_lock, got: {other:?}"
            )
        }
    }
    assert_eq!(
        calls_a.load(Ordering::SeqCst),
        0,
        "provider must not be called while fence_leadership holds partition_lock"
    );

    // Release `wal.lock`: `fence_task` finishes epoch 3 WAL fencing, fails sidecar sync with
    // `policy_synced = false`, and drops `partition_lock`.
    drop(lock_file);

    let fence_res = fence_task.await.unwrap();
    assert!(
        fence_res.is_err(),
        "fence_leadership must fail closed when policy.history.jsonl is corrupt"
    );

    let msg_res = msg_task.await.unwrap();
    match msg_res {
        Err(PipelineError::Internal(detail)) => {
            assert!(
                detail.contains("out of sync"),
                "queued request must fail closed under partition_lock with policy-sync error, got: {detail}"
            );
        }
        other => panic!(
            "queued request behind failed sidecar sync must fail closed with Internal error, got: {other:?}"
        ),
    }
    assert_eq!(
        calls_a.load(Ordering::SeqCst),
        0,
        "queued request must never invoke upstream provider after failed policy sidecar sync"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn same_epoch_stale_handle_compaction_is_rejected_and_preserves_later_append() {
    use loup::{
        DedupWindow, DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, RecordKind,
        RecoverySnapshot, RequestId, SessionId, StorageError, Tick, WorkspaceVersion,
    };
    use maximus::storage::FilePartitionStorage;
    use std::collections::BTreeMap;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-same-epoch-compact-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    // Handle A fences epoch 1 and appends offset 0.
    let mut wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_a.fence_epoch(Epoch(1)).unwrap(), Epoch(1));
    let rec0 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(10),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"seq":0}"#.to_vec(),
    };
    assert_eq!(
        wal_a.append(Epoch(1), None, Tick(1), rec0).unwrap(),
        Offset(0)
    );

    // Handle B independently opens the same WAL directory after offset 0 (sharing epoch 1).
    let mut wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_b.durable_epoch(), Epoch(1));
    assert_eq!(wal_b.tail_offset(), Offset(1));

    // Handle A subsequently commits offset 1 under the same epoch 1.
    let rec1 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(1),
        epoch: Epoch(1),
        session: SessionId(20),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"seq":1}"#.to_vec(),
    };
    assert_eq!(
        wal_a.append(Epoch(1), None, Tick(2), rec1).unwrap(),
        Offset(1)
    );

    // Stale handle B attempts compaction through offset 0 using its previously valid checkpoint.
    // Must be rejected BEFORE rewriting partition.wal or publishing checkpoint/epoch metadata.
    let b_stale_ckpt = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(1),
        retention_floor: Offset(0),
        committed_offset: Offset(1),
        workspace_version: WorkspaceVersion(0),
        dedup_sessions: BTreeMap::from([(
            SessionId(10),
            DedupWindow::from_parts(1_024, None, BTreeMap::from([(RequestId(1), Offset(0))]))
                .unwrap(),
        )]),
        retired_session_floor: None,
    };
    assert!(matches!(
        wal_b.compact_below(Epoch(1), Offset(1), b_stale_ckpt),
        Err(StorageError::IoFailure)
    ));

    // Reopen fresh from disk: offset 0 AND handle A's later append (offset 1) MUST survive intact.
    let wal_reopen = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_reopen.durable_epoch(), Epoch(1));
    assert_eq!(wal_reopen.retention_floor(), Offset(0));
    assert_eq!(wal_reopen.tail_offset(), Offset(2));
    assert!(wal_reopen.durable_checkpoint().is_none());
    let records = wal_reopen.read_range(Offset(0), 10).unwrap();
    assert_eq!(records.len(), 2);
    assert_eq!(records[0].session, SessionId(10));
    assert_eq!(records[1].session, SessionId(20));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn rejected_fence_epoch_preserves_active_lease_revoked_generation_and_tick_high_water() {
    use loup::{
        DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
        PartitionStorage, RecordKind, RequestId, SessionId, StorageError, Tick,
    };
    use maximus::storage::FilePartitionStorage;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-fence-lease-authority-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal.fence_epoch(Epoch(1)).unwrap(), Epoch(1));

    let lease1 = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        holder: SessionId(1),
        expires_at: Tick(100),
    };
    wal.install_lease(Epoch(1), lease1, Tick(10)).unwrap();
    assert_eq!(wal.active_lease(), Some(lease1));
    assert_eq!(wal.lease_high_water_tick(), Tick(10));

    // Rejected fence_epoch(Epoch(1)) MUST NOT clear active lease or tick high-water mark.
    assert!(matches!(
        wal.fence_epoch(Epoch(1)),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(1),
        })
    ));
    assert_eq!(wal.active_lease(), Some(lease1));
    assert_eq!(wal.lease_high_water_tick(), Tick(10));

    // Protected append at monotonic tick 12 succeeds; regressed tick 9 fails with TickRegression.
    let rec0 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(1),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"lease":1}"#.to_vec(),
    };
    assert_eq!(
        wal.append(Epoch(1), Some(lease1), Tick(12), rec0).unwrap(),
        Offset(0)
    );
    let rec_regress = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(1),
        epoch: Epoch(1),
        session: SessionId(1),
        request_id: RequestId(2),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"regress":true}"#.to_vec(),
    };
    assert!(matches!(
        wal.append(Epoch(1), Some(lease1), Tick(9), rec_regress),
        Err(StorageError::TickRegression { .. })
    ));

    // Revoke lease1, then call rejected fence_epoch(Epoch(1)) again: revoked generation 1 MUST
    // remain blocked from re-installation and regressed tick MUST still be rejected.
    wal.revoke_lease(Epoch(1), lease1).unwrap();
    assert!(matches!(
        wal.fence_epoch(Epoch(1)),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(1),
        })
    ));
    assert!(wal.active_lease().is_none());
    assert!(
        wal.install_lease(Epoch(1), lease1, Tick(15)).is_err(),
        "previously revoked generation 1 must remain rejected after failed fence_epoch"
    );
    let lease2 = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(2),
        holder: SessionId(1),
        expires_at: Tick(200),
    };
    assert!(matches!(
        wal.install_lease(Epoch(1), lease2, Tick(11)),
        Err(StorageError::TickRegression { .. })
    ));
    wal.install_lease(Epoch(1), lease2, Tick(16)).unwrap();
    assert_eq!(wal.active_lease(), Some(lease2));

    // A valid epoch advance clears active_lease atomically while preserving monotonic tick.
    assert_eq!(wal.fence_epoch(Epoch(2)).unwrap(), Epoch(2));
    assert!(wal.active_lease().is_none());
    assert_eq!(wal.lease_high_water_tick(), Tick(16));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test(flavor = "current_thread")]
async fn current_thread_runtime_stays_responsive_when_policy_mutation_waits_on_wal_lock() {
    use loup::{PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::time::Duration;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-current-thread-wal-lock-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "ok",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal,
        policy.clone(),
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();
    let app = build_router(pipeline);

    // Advance v1 -> v2 so rollback to v1 is a valid mutation.
    let patch_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("PATCH")
                .uri("/v1/routes/r-primary")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v1\"")
                .body(Body::from(json!({"weight": 42}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(patch_resp.status(), StatusCode::OK);

    // Hold the OS advisory lock on `wal.lock` (simulating another process holding the WAL lock).
    let lock_file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(tmp_dir.join("wal.lock"))
        .unwrap();
    lock_file.lock().unwrap();

    // Launch an async rollback on this single-threaded runtime while `wal.lock` is held.
    let app_for_rollback = app.clone();
    let rollback_task = tokio::spawn(async move {
        app_for_rollback
            .oneshot(
                Request::post("/v1/optimizer/rollback")
                    .header("content-type", "application/json")
                    .header("if-match", "\"policy-v2\"")
                    .body(Body::from(json!({"target_version": 1}).to_string()))
                    .unwrap(),
            )
            .await
            .unwrap()
    });

    // Yield so the rollback handler starts and parks on the blocking executor waiting on wal.lock.
    tokio::time::sleep(Duration::from_millis(25)).await;
    assert!(
        !rollback_task.is_finished(),
        "rollback must remain waiting while another handle holds wal.lock"
    );

    // On a single-threaded Tokio runtime, timers, unrelated health checks, AND policy readers
    // (`GET /v1/routes`) MUST all continue progressing promptly without stalling!
    tokio::time::timeout(
        Duration::from_millis(250),
        tokio::time::sleep(Duration::from_millis(20)),
    )
    .await
    .expect("timer must progress on current_thread runtime while wal.lock is held");

    let health_resp = tokio::time::timeout(
        Duration::from_millis(250),
        app.clone()
            .oneshot(Request::get("/healthz").body(Body::empty()).unwrap()),
    )
    .await
    .expect("GET /healthz must not stall while rollback waits on wal.lock")
    .unwrap();
    assert_eq!(health_resp.status(), StatusCode::OK);

    let routes_resp = tokio::time::timeout(
        Duration::from_millis(250),
        app.clone()
            .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap()),
    )
    .await
    .expect("GET /v1/routes must not stall while rollback waits on wal.lock")
    .unwrap();
    assert_eq!(routes_resp.status(), StatusCode::OK);

    // Release `wal.lock`: the rollback transaction completes cleanly on v3.
    drop(lock_file);
    let rollback_resp = tokio::time::timeout(Duration::from_secs(2), rollback_task)
        .await
        .expect("rollback must finish once wal.lock is released")
        .unwrap();
    assert_eq!(rollback_resp.status(), StatusCode::OK);
    let rb_body = json_body(rollback_resp).await;
    assert_eq!(rb_body["policy_version"], 3);

    // Also verify `POST /v1/evals/run` with `auto_promote: true` does not stall the current-thread
    // runtime while another handle holds `wal.lock`.
    // Seed a second route and passing/failing episodes so `lupo` approves a real policy promotion.
    let add_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/routes")
                .header("content-type", "application/json")
                .header("if-match", "\"policy-v3\"")
                .body(Body::from(
                    json!({
                        "route_id": "r-secondary",
                        "provider": "local",
                        "model": "m-2",
                        "weight": 10
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(add_resp.status(), StatusCode::CREATED);

    // Run one initial eval without auto_promote to populate cohort episodes, then hold wal.lock
    // during an auto_promote eval so `evaluate_optimizer_checked_async` contends on wal.lock.
    let lock_file2 = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(tmp_dir.join("wal.lock"))
        .unwrap();
    lock_file2.lock().unwrap();

    let app_for_eval = app.clone();
    let eval_task = tokio::spawn(async move {
        app_for_eval
            .oneshot(
                Request::post("/v1/evals/run")
                    .header("content-type", "application/json")
                    .header("if-match", "\"policy-v4\"")
                    .body(Body::from(
                        json!({
                            "suite_name": "current-thread-eval",
                            "routes": ["r-primary", "r-secondary"],
                            "auto_promote": true,
                            "cases": [
                                {"id": "c1", "prompt": "ok"},
                                {"id": "c2", "prompt": "ok"}
                            ]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap()
    });

    tokio::time::sleep(Duration::from_millis(25)).await;
    assert!(
        !eval_task.is_finished(),
        "eval auto_promote must remain waiting while wal.lock is held"
    );
    tokio::time::timeout(
        Duration::from_millis(250),
        tokio::time::sleep(Duration::from_millis(20)),
    )
    .await
    .expect("timer must progress during eval auto_promote waiting on wal.lock");
    let routes2 = tokio::time::timeout(
        Duration::from_millis(250),
        app.clone()
            .oneshot(Request::get("/v1/routes").body(Body::empty()).unwrap()),
    )
    .await
    .expect("GET /v1/routes must not stall during eval auto_promote")
    .unwrap();
    assert_eq!(routes2.status(), StatusCode::OK);
    let verifiers2 = tokio::time::timeout(
        Duration::from_millis(250),
        app.clone()
            .oneshot(Request::get("/v1/verifiers").body(Body::empty()).unwrap()),
    )
    .await
    .expect("GET /v1/verifiers must not stall during eval auto_promote")
    .unwrap();
    assert_eq!(verifiers2.status(), StatusCode::OK);

    drop(lock_file2);
    let eval_resp = tokio::time::timeout(Duration::from_secs(2), eval_task)
        .await
        .expect("eval auto_promote must finish once wal.lock is released")
        .unwrap();
    assert_eq!(eval_resp.status(), StatusCode::OK);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn same_epoch_append_after_peer_compaction_is_rejected_and_epoch_meta_removal_fails_closed() {
    use loup::{
        DedupWindow, DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, PolicyVersion,
        RecordKind, RecoverySnapshot, RequestId, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::{PipelineError, RoutePatch};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // Part A: Same-epoch append after another handle compacts the WAL back to 0 bytes.
    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-append-after-compact-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_a.fence_epoch(Epoch(1)).unwrap(), Epoch(1));
    // Open handle B on the empty WAL at epoch 1 (tail = 0, wal_len = 0, retention_floor = 0).
    let mut wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal_b.durable_epoch(), Epoch(1));
    assert_eq!(wal_b.tail_offset(), Offset(0));

    // Handle A appends offset 0 and compacts through offset 1 (partition.wal is 0 bytes again,
    // while durable retention_floor is now 1).
    let rec0_a = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(10),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"from":"a"}"#.to_vec(),
    };
    assert_eq!(
        wal_a.append(Epoch(1), None, Tick(1), rec0_a).unwrap(),
        Offset(0)
    );
    let ckpt_a = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(1),
        retention_floor: Offset(0),
        committed_offset: Offset(1),
        workspace_version: WorkspaceVersion(0),
        dedup_sessions: BTreeMap::from([(
            SessionId(10),
            DedupWindow::from_parts(1_024, None, BTreeMap::from([(RequestId(1), Offset(0))]))
                .unwrap(),
        )]),
        retired_session_floor: None,
    };
    assert_eq!(wal_a.compact_below(Epoch(1), Offset(1), ckpt_a).unwrap(), 1);
    assert_eq!(wal_a.retention_floor(), Offset(1));

    // Stale handle B (tail = 0, wal_len = 0) tries to append offset 0 under epoch 1:
    // MUST be rejected with IoFailure (never acknowledge a record recovery would discard!).
    let rec0_b = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(99),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"from":"b-stale"}"#.to_vec(),
    };
    assert!(matches!(
        wal_b.append(Epoch(1), None, Tick(2), rec0_b),
        Err(StorageError::IoFailure)
    ));

    let reopened = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(reopened.retention_floor(), Offset(1));
    assert_eq!(reopened.tail_offset(), Offset(1));
    assert!(reopened.read_range(Offset(1), 10).unwrap().is_empty());
    let _ = std::fs::remove_dir_all(&tmp_dir);

    // Part B: Removing `epoch.meta` after independent opens MUST fail closed on append,
    // compact_below, fence_epoch, and fenced policy publication (never recreate from cache).
    let tmp_dir2 = std::env::temp_dir().join(format!(
        "lupum-missing-epoch-meta-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir2).unwrap();

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "ok",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let wal1 = FilePartitionStorage::open(&tmp_dir2, 64 * 1024).unwrap();
    let pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal1.clone(),
        policy,
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();
    let mut wal2 = FilePartitionStorage::open(&tmp_dir2, 64 * 1024).unwrap();

    let epoch_meta_path = tmp_dir2.join("epoch.meta");
    assert!(epoch_meta_path.exists());
    std::fs::remove_file(&epoch_meta_path).unwrap();

    let rec_after_delete = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(5),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"after":"delete"}"#.to_vec(),
    };
    assert!(matches!(
        wal2.append(Epoch(1), None, Tick(1), rec_after_delete),
        Err(StorageError::IoFailure)
    ));
    assert!(matches!(
        wal2.fence_epoch(Epoch(2)),
        Err(StorageError::IoFailure)
    ));
    let empty_ckpt = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(1),
        retention_floor: Offset(0),
        committed_offset: Offset(0),
        workspace_version: WorkspaceVersion(0),
        dedup_sessions: BTreeMap::new(),
        retired_session_floor: None,
    };
    assert!(matches!(
        wal2.compact_below(Epoch(1), Offset(0), empty_ckpt),
        Err(StorageError::IoFailure)
    ));
    let mut_err = pipeline
        .update_route(
            "r-primary",
            RoutePatch {
                weight: Some(33),
                enabled: None,
                max_context_tokens: None,
                cost_in_micro_usd_per_1k: None,
                cost_out_micro_usd_per_1k: None,
                reason: Some("must-fail-without-epoch-meta".into()),
                expected_policy_version: Some(1),
            },
        )
        .unwrap_err();
    assert!(
        matches!(mut_err, PipelineError::Storage(StorageError::IoFailure)),
        "policy mutation must fail closed when epoch.meta is removed: {mut_err:?}"
    );
    assert!(
        !epoch_meta_path.exists(),
        "failed operations must never recreate a missing epoch.meta from stale cache"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir2);
}

#[tokio::test]
async fn get_policy_representation_etag_changes_when_optimizer_config_changes_across_reopen() {
    use loup::{PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-policy-rep-etag-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let make_deps = || {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        (policy, providers)
    };

    let mut cfg1 = GatewayConfig::default();
    cfg1.optimizer.min_total_samples = 4;
    let wal1 = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy1, providers1) = make_deps();
    let app1 = build_router(
        ServicePipeline::open_file_wal(
            cfg1,
            wal1,
            policy1,
            providers1,
            VerifierRegistry::default(),
        )
        .unwrap(),
    );
    let resp1 = app1
        .oneshot(Request::get("/v1/policy").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(resp1.status(), StatusCode::OK);
    let etag1 = resp1
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let policy_etag1 = resp1
        .headers()
        .get("x-lupum-policy-etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let body1 = json_body(resp1).await;
    assert_eq!(body1["policy_version"], 1);
    assert_eq!(body1["optimizer"]["min_total_samples"], 4);
    assert_eq!(policy_etag1, "\"policy-v1\"");
    assert!(etag1.starts_with("\"policy-rep-v1-"));

    // Reopen on the SAME WAL directory with different optimizer thresholds (routing policy v1
    // is restored verbatim from policy.history.jsonl, while response bytes change).
    let mut cfg2 = GatewayConfig::default();
    cfg2.optimizer.min_total_samples = 16;
    let wal2 = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let (policy2, providers2) = make_deps();
    let app2 = build_router(
        ServicePipeline::open_file_wal(
            cfg2,
            wal2,
            policy2,
            providers2,
            VerifierRegistry::default(),
        )
        .unwrap(),
    );
    let resp2 = app2
        .oneshot(Request::get("/v1/policy").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(resp2.status(), StatusCode::OK);
    let etag2 = resp2
        .headers()
        .get("etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let policy_etag2 = resp2
        .headers()
        .get("x-lupum-policy-etag")
        .and_then(|v| v.to_str().ok())
        .unwrap()
        .to_owned();
    let body2 = json_body(resp2).await;
    assert_eq!(body2["policy_version"], 1);
    assert_eq!(body2["optimizer"]["min_total_samples"], 16);
    assert_eq!(policy_etag2, "\"policy-v1\"");
    assert_ne!(
        etag1, etag2,
        "GET /v1/policy strong representation ETag must change when represented optimizer config changes"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn regressed_epoch_meta_fails_fencing_and_open_without_truncating_wal_bytes() {
    use loup::{
        DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, RecordKind, RequestId,
        SessionId, StorageError, Tick,
    };
    use maximus::storage::{FilePartitionStorage, WalOpenError};

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-regressed-epoch-meta-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    assert_eq!(wal.fence_epoch(Epoch(1)).unwrap(), Epoch(1));
    let epoch1_meta = std::fs::read(tmp_dir.join("epoch.meta")).unwrap();

    assert_eq!(wal.fence_epoch(Epoch(2)).unwrap(), Epoch(2));
    let rec = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(2),
        session: SessionId(42),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: br#"{"committed_epoch":2}"#.to_vec(),
    };
    assert_eq!(wal.append(Epoch(2), None, Tick(1), rec).unwrap(), Offset(0));
    let wal_bytes_before = std::fs::read(tmp_dir.join("partition.wal")).unwrap();
    assert!(!wal_bytes_before.is_empty());

    // Restore older valid epoch 1 metadata over `epoch.meta`: BOTH `fence_epoch(Epoch(3))` on the
    // existing handle AND fresh `FilePartitionStorage::open` MUST fail closed WITHOUT truncating
    // or altering a single byte of `partition.wal`.
    std::fs::write(tmp_dir.join("epoch.meta"), &epoch1_meta).unwrap();

    assert!(matches!(
        wal.fence_epoch(Epoch(3)),
        Err(StorageError::IoFailure)
    ));
    assert_eq!(
        std::fs::read(tmp_dir.join("partition.wal")).unwrap(),
        wal_bytes_before,
        "regressed epoch.meta during fence_epoch must preserve WAL bytes intact"
    );

    let reopen_err = FilePartitionStorage::open(&tmp_dir, 64 * 1024)
        .expect_err("opening WAL with checksummed frame newer than epoch.meta must fail");
    assert!(
        matches!(reopen_err, WalOpenError::CorruptEpochFile(_)),
        "expected CorruptEpochFile for frame newer than durable epoch, got: {reopen_err:?}"
    );
    assert_eq!(
        std::fs::read(tmp_dir.join("partition.wal")).unwrap(),
        wal_bytes_before,
        "opening WAL with regressed epoch.meta must never truncate committed WAL bytes"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn stale_independent_gateway_makes_zero_provider_calls_after_peer_fences_wal() {
    use loup::{
        ChatRequest, ChatResponse, ModelMessage, PolicyVersion, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, StorageError, TokenUsage, ValidatedName,
    };
    use maximus::pipeline::{PipelineError, RoutePatch};
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct CountingProvider {
        calls: Arc<AtomicUsize>,
    }

    impl ModelProvider for CountingProvider {
        fn name(&self) -> &str {
            "counting-local"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _req: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            let provider = target.provider.clone();
            let model = target.model.clone();
            Box::pin(async move {
                Ok(ChatResponse {
                    provider,
                    model,
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 4,
                        completion_tokens: 2,
                        cached_tokens: 0,
                    },
                    latency_us: 1_000,
                })
            })
        }
    }

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-stale-gw-zero-dispatch-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let make_gw = |counter: Arc<AtomicUsize>| {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(CountingProvider { calls: counter }));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("counting-local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
        ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal,
            policy,
            providers,
            VerifierRegistry::default(),
        )
        .unwrap()
    };

    let calls_a = Arc::new(AtomicUsize::new(0));
    let calls_b = Arc::new(AtomicUsize::new(0));
    let gw_a = make_gw(Arc::clone(&calls_a));

    let mk_req = |sess: u64, req_id: u64| ChatRequest {
        session: SessionId(sess),
        request_id: RequestId(req_id),
        messages: vec![ModelMessage::new(Role::User, "hello")],
        max_output_tokens: 64,
        max_cost_micro_usd: None,
        route_hint: None,
        task_group: None,
        routing_seed: 1,
        prompt_tokens_upper_bound: None,
    };

    // Gateway A is active at epoch 1 and executes one turn.
    gw_a.execute_message(mk_req(100, 1), &[]).await.unwrap();
    assert_eq!(calls_a.load(Ordering::SeqCst), 1);

    // Independent gateway B opens the SAME WAL directory (fencing epoch 2) and commits (200, 1).
    let gw_b = make_gw(Arc::clone(&calls_b));
    gw_b.execute_message(mk_req(200, 1), &[]).await.unwrap();
    assert_eq!(calls_b.load(Ordering::SeqCst), 1);

    // Stale gateway A attempts to dispatch (200, 1) (already committed by B!) AND a new key:
    // MUST be rejected BEFORE calling A's provider (`calls_a` remains 1)!
    let err1 = gw_a.execute_message(mk_req(200, 1), &[]).await.unwrap_err();
    assert!(
        matches!(
            err1,
            PipelineError::Storage(StorageError::StaleEpoch { .. })
        ),
        "stale gateway must fail with StaleEpoch before provider dispatch, got: {err1:?}"
    );
    let err2 = gw_a.execute_message(mk_req(201, 1), &[]).await.unwrap_err();
    assert!(
        matches!(err2, PipelineError::Internal(ref m) if m.contains("out of sync"))
            || matches!(
                err2,
                PipelineError::Storage(StorageError::StaleEpoch { .. })
            ),
        "subsequent dispatch on invalidated stale gateway must stay blocked, got: {err2:?}"
    );
    assert_eq!(
        calls_a.load(Ordering::SeqCst),
        1,
        "stale gateway must make ZERO additional provider calls after peer fences the WAL"
    );

    // Also verify a third stale gateway whose `with_fenced_dir` policy mutation observes
    // StaleEpoch immediately invalidates local dispatch authority.
    let calls_c = Arc::new(AtomicUsize::new(0));
    let gw_c = make_gw(Arc::clone(&calls_c));
    let _gw_d = make_gw(Arc::new(AtomicUsize::new(0)));
    let mut_err = gw_c
        .update_route(
            "r-primary",
            RoutePatch {
                weight: Some(25),
                enabled: None,
                max_context_tokens: None,
                cost_in_micro_usd_per_1k: None,
                cost_out_micro_usd_per_1k: None,
                reason: Some("stale-mutation".into()),
                expected_policy_version: Some(1),
            },
        )
        .unwrap_err();
    assert!(matches!(
        mut_err,
        PipelineError::Storage(StorageError::StaleEpoch { .. })
    ));
    let c_dispatch_err = gw_c.execute_message(mk_req(300, 1), &[]).await.unwrap_err();
    assert!(
        matches!(c_dispatch_err, PipelineError::Internal(ref m) if m.contains("out of sync")),
        "fenced mutation observing StaleEpoch must invalidate local dispatch authority: {c_dispatch_err:?}"
    );
    assert_eq!(calls_c.load(Ordering::SeqCst), 0);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn async_open_new_and_recovery_snapshot_constructors_enforce_wal_fencing_and_zero_stale_dispatches()
 {
    use loup::{
        ChatRequest, ChatResponse, ModelMessage, PartitionStorage, PolicyVersion, RequestId, Role,
        RouteTarget, RoutingPolicy, SessionId, StorageError, TokenUsage, ValidatedName,
    };
    use maximus::pipeline::{PipelineError, RoutePatch};
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct CountingProvider(Arc<AtomicUsize>);
    impl ModelProvider for CountingProvider {
        fn name(&self) -> &str {
            "counting-local"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _req: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            self.0.fetch_add(1, Ordering::SeqCst);
            let provider = target.provider.clone();
            let model = target.model.clone();
            Box::pin(async move {
                Ok(ChatResponse {
                    provider,
                    model,
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 4,
                        completion_tokens: 2,
                        cached_tokens: 0,
                    },
                    latency_us: 100,
                })
            })
        }
    }

    let make_deps = |counter: Arc<AtomicUsize>| {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(CountingProvider(counter)));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("counting-local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        (policy, providers)
    };

    let mk_req = |sess: u64, req_id: u64| ChatRequest {
        session: SessionId(sess),
        request_id: RequestId(req_id),
        messages: vec![ModelMessage::new(Role::User, "hello")],
        max_output_tokens: 64,
        max_cost_micro_usd: None,
        route_hint: None,
        task_group: None,
        routing_seed: 1,
        prompt_tokens_upper_bound: None,
    };

    for ctor in ["open", "new", "from_recovery_snapshot"] {
        let tmp_dir = std::env::temp_dir().join(format!(
            "lupum-ctor-fencing-{ctor}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let calls_a = Arc::new(AtomicUsize::new(0));
        let (policy_a, providers_a) = make_deps(Arc::clone(&calls_a));
        let wal_a = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
        let storage_a: Arc<dyn AsyncPartitionStorage> = Arc::new(wal_a.clone());

        let gw_a = match ctor {
            "open" => ServicePipeline::open(
                GatewayConfig::default(),
                storage_a,
                policy_a,
                providers_a,
                VerifierRegistry::default(),
            )
            .await
            .unwrap(),
            "new" => ServicePipeline::new(
                GatewayConfig::default(),
                storage_a,
                policy_a,
                providers_a,
                VerifierRegistry::default(),
            )
            .await
            .unwrap(),
            "from_recovery_snapshot" => {
                let snap = loup::RecoverySnapshot {
                    partition: loup::PartitionId(0),
                    epoch: PartitionStorage::durable_epoch(&wal_a),
                    retention_floor: PartitionStorage::retention_floor(&wal_a),
                    committed_offset: PartitionStorage::tail_offset(&wal_a),
                    workspace_version: PartitionStorage::workspace_version(&wal_a),
                    dedup_sessions: std::collections::BTreeMap::new(),
                    retired_session_floor: None,
                };
                let p = ServicePipeline::from_recovery_snapshot(
                    GatewayConfig::default(),
                    storage_a,
                    snap,
                    policy_a,
                    providers_a,
                    VerifierRegistry::default(),
                )
                .unwrap();
                p.fence_leadership().await.unwrap();
                p
            }
            _ => unreachable!(),
        };

        // Active gateway A executes one turn and persists a durable policy mutation v1 -> v2.
        gw_a.execute_message(mk_req(10, 1), &[]).await.unwrap();
        assert_eq!(calls_a.load(Ordering::SeqCst), 1);
        let rec_v2 = gw_a
            .update_route_async(
                "r-primary".into(),
                RoutePatch {
                    weight: Some(25),
                    enabled: None,
                    max_context_tokens: None,
                    cost_in_micro_usd_per_1k: None,
                    cost_out_micro_usd_per_1k: None,
                    reason: Some(format!("{ctor}-v2")),
                    expected_policy_version: Some(1),
                },
            )
            .await
            .unwrap();
        assert_eq!(rec_v2.version, 2, "{ctor} must persist durable policy v2");

        // Independent gateway B opens the SAME WAL directory (fencing epoch 2) and sees v2!
        let (policy_b, providers_b) = make_deps(Arc::new(AtomicUsize::new(0)));
        let wal_b = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
        let gw_b = ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(wal_b),
            policy_b,
            providers_b,
            VerifierRegistry::default(),
        )
        .await
        .unwrap();
        assert_eq!(
            gw_b.routing_policy_snapshot().version,
            PolicyVersion(2),
            "{ctor}: peer open must see persisted policy v2"
        );

        // Stale gateway A MUST make ZERO additional provider calls and reject policy mutations.
        let stale_dispatch = gw_a.execute_message(mk_req(20, 1), &[]).await.unwrap_err();
        assert!(
            matches!(
                stale_dispatch,
                PipelineError::Storage(StorageError::StaleEpoch { .. })
            ),
            "{ctor}: stale gateway must fail with StaleEpoch before provider call, got: {stale_dispatch:?}"
        );
        assert_eq!(
            calls_a.load(Ordering::SeqCst),
            1,
            "{ctor}: stale gateway must make zero additional provider calls"
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cancelled_compaction_during_wal_lock_settles_indeterminate_and_allows_recovery() {
    use loup::{
        ChatRequest, ModelMessage, Offset, PolicyVersion, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, ValidatedName,
    };
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::time::Duration;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-cancel-compact-recover-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "ok",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal,
        policy.clone(),
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();

    for req_id in [1u64, 2u64] {
        pipeline
            .execute_message(
                ChatRequest {
                    session: SessionId(501),
                    request_id: RequestId(req_id),
                    messages: vec![ModelMessage::new(Role::User, "seed")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    route_hint: None,
                    task_group: None,
                    routing_seed: req_id,
                    prompt_tokens_upper_bound: None,
                },
                &[],
            )
            .await
            .unwrap();
    }

    // Hold `wal.lock` so `compact_storage_below` enters `Pending` compaction and parks inside
    // `spawn_blocking` waiting on `wal.lock`.
    let lock_file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(tmp_dir.join("wal.lock"))
        .unwrap();
    lock_file.lock().unwrap();

    let pipe_for_compact = pipeline.clone();
    let compact_task =
        tokio::spawn(async move { pipe_for_compact.compact_storage_below(Offset(1)).await });

    // Confirm `compact_task` acquired `partition_lock` and entered `Pending` compaction.
    let mut locked = false;
    for _ in 0..200 {
        if tokio::time::timeout(Duration::from_millis(10), pipeline.metrics_snapshot())
            .await
            .is_err()
        {
            locked = true;
            break;
        }
        tokio::time::sleep(Duration::from_millis(5)).await;
    }
    assert!(locked, "compact_storage_below must acquire partition_lock");

    // Cancel `compact_task` while it waits on `wal.lock`, then release `wal.lock`.
    compact_task.abort();
    let _ = compact_task.await;
    drop(lock_file);

    // Wait briefly for the detached compaction worker to finish, then verify `fence_leadership`
    // succeeds cleanly (proving `PartitionCore` was settled as `Indeterminate`, not stranded in
    // `Pending`) and normal traffic resumes.
    tokio::time::sleep(Duration::from_millis(25)).await;
    pipeline
        .fence_leadership()
        .await
        .expect("fence_leadership must recover cleanly after cancelled compaction");
    pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(501),
                request_id: RequestId(3),
                messages: vec![ModelMessage::new(Role::User, "after-recovery")],
                max_output_tokens: 64,
                max_cost_micro_usd: None,
                route_hint: None,
                task_group: None,
                routing_seed: 3,
                prompt_tokens_upper_bound: None,
            },
            &[],
        )
        .await
        .unwrap();

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test(flavor = "current_thread")]
async fn current_thread_read_log_does_not_stall_during_active_policy_sidecar_write() {
    use loup::{Offset, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::time::Duration;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-read-log-nonblocking-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "ok",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal,
        policy.clone(),
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();
    let app = build_router(pipeline.clone());

    // Hold `wal.lock` and start an async route update (parks in `with_fenced_dir` on blocking pool).
    let lock_file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(tmp_dir.join("wal.lock"))
        .unwrap();
    lock_file.lock().unwrap();

    let app_for_patch = app.clone();
    let patch_task = tokio::spawn(async move {
        app_for_patch
            .oneshot(
                Request::builder()
                    .method("PATCH")
                    .uri("/v1/routes/r-primary")
                    .header("content-type", "application/json")
                    .header("if-match", "\"policy-v1\"")
                    .body(Body::from(json!({"weight": 55}).to_string()))
                    .unwrap(),
            )
            .await
            .unwrap()
    });
    tokio::time::sleep(Duration::from_millis(20)).await;
    assert!(!patch_task.is_finished());

    // While the sidecar mutation is actively waiting/running under the WAL directory lock,
    // `read_log_range` (`GET /v1/log`) on this single-threaded runtime MUST NOT stall!
    let records = tokio::time::timeout(
        Duration::from_millis(250),
        pipeline.read_log_range(Offset(0), 10),
    )
    .await
    .expect("read_log_range must not stall on current_thread runtime during sidecar transaction")
    .unwrap();
    assert!(records.is_empty());

    let log_resp = tokio::time::timeout(
        Duration::from_millis(250),
        app.clone()
            .oneshot(Request::get("/v1/log").body(Body::empty()).unwrap()),
    )
    .await
    .expect("GET /v1/log must not stall during sidecar transaction")
    .unwrap();
    assert_eq!(log_resp.status(), StatusCode::OK);

    drop(lock_file);
    let patch_resp = tokio::time::timeout(Duration::from_secs(2), patch_task)
        .await
        .expect("PATCH must complete once wal.lock is released")
        .unwrap();
    assert_eq!(patch_resp.status(), StatusCode::OK);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn recovery_snapshot_first_fence_rebaselines_older_durable_policy_without_version_regression()
{
    use loup::{
        PartitionId, PartitionStorage, PolicyVersion, RecoverySnapshot, RouteTarget, RoutingPolicy,
        ValidatedName,
    };
    use maximus::pipeline::RoutePatch;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage};
    use maximus::verifier::VerifierRegistry;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-snapshot-no-version-regress-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let make_providers = || {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        providers
    };
    let make_policy = |ver: u64, weight: u32| RoutingPolicy {
        version: PolicyVersion(ver),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight,
            enabled: true,
        }],
    };

    // 1. Seed WAL directory with durable policy history at v1.
    let wal_seed = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let seed_pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_seed,
        make_policy(1, 10),
        make_providers(),
        VerifierRegistry::default(),
    )
    .unwrap();
    drop(seed_pipeline);

    // 2. Construct a new WAL-backed pipeline via `from_recovery_snapshot` with a newer configured
    //    policy at v10. On first leadership fence, it MUST NOT regress to durable v1; it must
    //    monotonically `config_rebaseline` to v11 chained onto v1.
    let wal_reopen = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let snapshot = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: PartitionStorage::durable_epoch(&wal_reopen),
        retention_floor: PartitionStorage::retention_floor(&wal_reopen),
        committed_offset: PartitionStorage::tail_offset(&wal_reopen),
        workspace_version: PartitionStorage::workspace_version(&wal_reopen),
        dedup_sessions: BTreeMap::new(),
        retired_session_floor: None,
    };
    let async_wal: Arc<dyn AsyncPartitionStorage> = Arc::new(wal_reopen);
    let snap_pipeline = ServicePipeline::from_recovery_snapshot(
        GatewayConfig::default(),
        async_wal,
        snapshot,
        make_policy(10, 80),
        make_providers(),
        VerifierRegistry::default(),
    )
    .unwrap();

    snap_pipeline
        .fence_leadership()
        .await
        .expect("first leadership fence on snapshot pipeline must succeed");

    let active = snap_pipeline.routing_policy_snapshot();
    assert_eq!(
        active.version,
        PolicyVersion(11),
        "first fence must monotonically rebaseline configured v10 above durable v1 instead of regressing to v1"
    );
    assert_eq!(active.targets[0].weight, 80);

    let history = snap_pipeline.policy_history();
    assert_eq!(history.len(), 2);
    assert_eq!(history[0].version, 1);
    assert_eq!(history[1].version, 11);
    assert_eq!(history[1].reason, "config_rebaseline");
    assert_eq!(history[1].prev_sha256, history[0].entry_sha256);

    // Subsequent mutations advance monotonically to v12 and never reuse v1..v10 tokens.
    let updated = snap_pipeline
        .update_route_async(
            "r-primary".to_owned(),
            RoutePatch {
                weight: Some(90),
                enabled: None,
                max_context_tokens: None,
                cost_in_micro_usd_per_1k: None,
                cost_out_micro_usd_per_1k: None,
                expected_policy_version: Some(11),
                reason: None,
            },
        )
        .await
        .expect("mutation after monotonic rebaseline must advance to v12");
    assert_eq!(updated.version, 12);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn offline_replay_leaves_clean_legacy_wal_directory_unchanged_without_wal_lock() {
    use loup::{
        ChatRequest, ModelMessage, PolicyVersion, RequestId, Role, RouteTarget, RoutingPolicy,
        SessionId, ValidatedName,
    };
    use lupo::OptimizerConfig;
    use maximus::pipeline::replay_wal_directory;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::FilePartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    let tmp_dir = std::env::temp_dir().join(format!(
        "lupum-readonly-replay-legacy-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();

    // 1. Create a clean WAL directory with a committed episode, then drop the pipeline and remove
    //    `wal.lock` to simulate a pre-upgrade legacy WAL snapshot.
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "replay-ok",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-primary").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-1").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
    let pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal,
        policy.clone(),
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();
    pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(801),
                request_id: RequestId(1),
                messages: vec![ModelMessage::new(Role::User, "offline replay")],
                max_output_tokens: 64,
                max_cost_micro_usd: None,
                route_hint: None,
                task_group: None,
                routing_seed: 1,
                prompt_tokens_upper_bound: None,
            },
            &[],
        )
        .await
        .unwrap();
    drop(pipeline);

    let lock_path = tmp_dir.join("wal.lock");
    if lock_path.exists() {
        std::fs::remove_file(&lock_path).unwrap();
    }
    assert!(!lock_path.exists());

    // Snapshot every file and byte in the legacy WAL directory.
    let snapshot_dir = |dir: &std::path::Path| -> BTreeMap<String, Vec<u8>> {
        let mut out = BTreeMap::new();
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().to_string_lossy().into_owned();
            let bytes = std::fs::read(entry.path()).unwrap();
            out.insert(name, bytes);
        }
        out
    };
    let before = snapshot_dir(&tmp_dir);

    // Make the directory read-only on Unix so any attempt to create `wal.lock` or mutate files
    // immediately fails with PermissionDenied.
    #[cfg(unix)]
    struct RestorePerms(std::path::PathBuf);
    #[cfg(unix)]
    impl Drop for RestorePerms {
        fn drop(&mut self) {
            use std::os::unix::fs::PermissionsExt;
            let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755));
        }
    }
    #[cfg(unix)]
    let _restore_guard = {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&tmp_dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        RestorePerms(tmp_dir.clone())
    };

    let report = replay_wal_directory(&tmp_dir, OptimizerConfig::default())
        .expect("offline replay must succeed on read-only legacy WAL directory without wal.lock");
    assert_eq!(report.frames_verified, 1);
    assert_eq!(report.episodes_rehydrated, 1);
    assert!(
        !lock_path.exists(),
        "offline replay must never create wal.lock"
    );

    let after = snapshot_dir(&tmp_dir);
    assert_eq!(
        before, after,
        "offline replay must leave legacy WAL directory completely unchanged on disk"
    );

    #[cfg(unix)]
    drop(_restore_guard);

    // 2. Torn tail appended to `partition.wal` MUST cause offline read-only replay to fail closed
    //    without truncating or mutating any file on disk.
    let wal_path = tmp_dir.join("partition.wal");
    let clean_wal = std::fs::read(&wal_path).unwrap();
    let mut torn_wal = clean_wal.clone();
    torn_wal.extend_from_slice(b"PARTIAL_TORN_TAIL");
    std::fs::write(&wal_path, &torn_wal).unwrap();
    let before_torn = snapshot_dir(&tmp_dir);
    let torn_err = replay_wal_directory(&tmp_dir, OptimizerConfig::default())
        .expect_err("offline replay must fail closed on a WAL with torn trailing bytes");
    assert!(
        torn_err.contains("unverified"),
        "expected unverified-bytes diagnostic on torn tail, got: {torn_err}"
    );
    assert_eq!(
        before_torn,
        snapshot_dir(&tmp_dir),
        "offline replay must NOT truncate or modify torn WAL files"
    );

    // 3. Corrupted frame byte (checksum mismatch) inside `partition.wal` MUST fail closed without
    //    modifying any file on disk.
    let mut corrupt_wal = clean_wal;
    let last_idx = corrupt_wal.len() - 1;
    corrupt_wal[last_idx] ^= 0xFF;
    std::fs::write(&wal_path, &corrupt_wal).unwrap();
    let before_corrupt = snapshot_dir(&tmp_dir);
    let corrupt_err = replay_wal_directory(&tmp_dir, OptimizerConfig::default())
        .expect_err("offline replay must fail closed on a corrupted WAL frame");
    assert!(
        corrupt_err.contains("unverified"),
        "expected unverified-bytes diagnostic on corrupted frame, got: {corrupt_err}"
    );
    assert_eq!(
        before_corrupt,
        snapshot_dir(&tmp_dir),
        "offline replay must NOT modify corrupted WAL files"
    );

    // 4. Partial compaction followed by removing an entire surviving trailing WAL frame cleanly at
    //    a frame boundary MUST fail read-only verification because `tail_offset < checkpoint.committed_offset`.
    let partial_dir = std::env::temp_dir().join(format!(
        "lupum-readonly-partial-compact-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&partial_dir);
    {
        let mut p_providers = ProviderRegistry::new();
        p_providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "reply",
        )));
        let p_storage = FilePartitionStorage::open(&partial_dir, 64 * 1024).unwrap();
        let p_pipeline = ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            p_storage,
            policy.clone(),
            p_providers,
            VerifierRegistry::default(),
        )
        .unwrap();
        for rid in 1u64..=3 {
            p_pipeline
                .execute_message(
                    ChatRequest {
                        session: SessionId(500 + rid),
                        request_id: RequestId(1),
                        route_hint: None,
                        messages: vec![ModelMessage::new(Role::User, format!("frame {rid}"))],
                        max_output_tokens: 32,
                        max_cost_micro_usd: None,
                        routing_seed: rid,
                        task_group: None,
                        prompt_tokens_upper_bound: Some(16),
                    },
                    &[],
                )
                .await
                .unwrap();
        }
        // Compact below Offset(1) so checkpoint records committed_offset=3 while WAL retains offsets 1 & 2.
        let reclaimed = p_pipeline
            .compact_storage_below(loup::Offset(1))
            .await
            .unwrap();
        assert_eq!(reclaimed, 1);
    }
    let partial_wal_path = partial_dir.join("partition.wal");
    let full_partial_wal = std::fs::read(&partial_wal_path).unwrap();
    // Locate the exact start of the second surviving frame (magic `LOUPWAL2` at a non-zero offset)
    // and truncate cleanly at that frame boundary so the remaining WAL is a valid byte prefix
    // ending at tail_offset=2 < checkpoint.committed_offset=3.
    let second_frame_offset = full_partial_wal[8..]
        .windows(8)
        .position(|w| w == b"LOUPWAL2")
        .map(|pos| pos + 8)
        .expect("partial compacted WAL must contain two surviving frames");
    std::fs::write(&partial_wal_path, &full_partial_wal[..second_frame_offset]).unwrap();
    let before_missing = snapshot_dir(&partial_dir);
    let missing_err = replay_wal_directory(&partial_dir, OptimizerConfig::default())
        .expect_err("offline replay must fail closed when a complete trailing frame covered by checkpoint is missing");
    assert!(
        missing_err.contains("committed_offset"),
        "expected checkpoint committed_offset diagnostic, got: {missing_err}"
    );
    assert_eq!(
        before_missing,
        snapshot_dir(&partial_dir),
        "offline replay must NOT mutate files when failing on missing trailing frames"
    );
    let _ = std::fs::remove_dir_all(&partial_dir);

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn public_pipeline_constructors_reject_policy_version_zero_before_fencing_or_persisting() {
    use loup::{
        Epoch, PartitionId, PartitionStorage, PolicyVersion, RecoverySnapshot, RouteTarget,
        RoutingPolicy, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage};
    use maximus::verifier::VerifierRegistry;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // 1. Public constructors MUST reject `PolicyVersion(0)` BEFORE fencing or writing history.
    let zero_policy = || RoutingPolicy {
        version: PolicyVersion(0),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-zero").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m-0").unwrap(),
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let make_local_providers = || {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        providers
    };

    assert!(matches!(
        ServicePipeline::open_memory(
            GatewayConfig::default(),
            MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
            zero_policy(),
            make_local_providers(),
            VerifierRegistry::default(),
        ),
        Err(PipelineError::InvalidInput(_))
    ));
    let mem_async: Arc<dyn AsyncPartitionStorage> =
        Arc::new(MemoryPartitionStorage::new(Epoch(0), 64 * 1024));
    assert!(matches!(
        ServicePipeline::open(
            GatewayConfig::default(),
            Arc::clone(&mem_async),
            zero_policy(),
            make_local_providers(),
            VerifierRegistry::default(),
        )
        .await,
        Err(PipelineError::InvalidInput(_))
    ));
    assert_eq!(
        mem_async.durable_epoch().await.unwrap(),
        Epoch(0),
        "rejected version-0 open must not fence storage"
    );

    let zero_dir = std::env::temp_dir().join(format!(
        "lupum-policy-ver-zero-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&zero_dir).unwrap();
    let wal_zero = FilePartitionStorage::open(&zero_dir, 64 * 1024).unwrap();
    let wal_zero_async: Arc<dyn AsyncPartitionStorage> = Arc::new(wal_zero.clone());
    assert!(matches!(
        ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal_zero.clone(),
            zero_policy(),
            make_local_providers(),
            VerifierRegistry::default(),
        ),
        Err(PipelineError::InvalidInput(_))
    ));
    assert!(matches!(
        ServicePipeline::open(
            GatewayConfig::default(),
            Arc::clone(&wal_zero_async),
            zero_policy(),
            make_local_providers(),
            VerifierRegistry::default(),
        )
        .await,
        Err(PipelineError::InvalidInput(_))
    ));
    let zero_snap = RecoverySnapshot {
        partition: PartitionId(0),
        epoch: Epoch(0),
        retention_floor: loup::Offset(0),
        committed_offset: loup::Offset(0),
        workspace_version: loup::WorkspaceVersion(0),
        dedup_sessions: BTreeMap::new(),
        retired_session_floor: None,
    };
    assert!(matches!(
        ServicePipeline::from_recovery_snapshot(
            GatewayConfig::default(),
            Arc::clone(&wal_zero_async),
            zero_snap,
            zero_policy(),
            make_local_providers(),
            VerifierRegistry::default(),
        ),
        Err(PipelineError::InvalidInput(_))
    ));
    assert_eq!(
        PartitionStorage::durable_epoch(&wal_zero),
        Epoch(0),
        "rejected version-0 file-backed constructors must not advance epoch"
    );
    assert!(
        !zero_dir.join("policy.history.jsonl").exists(),
        "rejected version-0 file-backed constructors must not persist policy.history.jsonl"
    );
    let _ = std::fs::remove_dir_all(&zero_dir);
}

#[tokio::test]
async fn file_wal_open_rejects_missing_epoch_meta_over_existing_partition_state() {
    use std::sync::Arc;

    use maximus::loup::{
        ChatRequest, Epoch, ModelMessage, PartitionStorage, PolicyVersion, RequestId, Role,
        RouteTarget, RoutingPolicy, SessionId, StorageError, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{FilePartitionStorage, WalOpenError};
    use maximus::verifier::VerifierRegistry;

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("local").unwrap(),
        "ok",
    )));

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-missing-epoch-open-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let empty_wal_dir = base_dir.join("empty-wal");
    std::fs::create_dir_all(&empty_wal_dir).unwrap();

    // 1. Gateway A opens a fresh partition and acquires Epoch(1) while partition.wal is still
    //    empty (0 bytes, 0 committed records).
    let wal_a = FilePartitionStorage::open(&empty_wal_dir, 64 * 1024).unwrap();
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("fast-v1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };
    let gw_a = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_a.clone(),
        policy,
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();
    assert_eq!(PartitionStorage::durable_epoch(&wal_a), Epoch(1));
    assert_eq!(
        std::fs::metadata(empty_wal_dir.join("partition.wal"))
            .unwrap()
            .len(),
        0,
        "precondition: partition.wal exists and is empty"
    );

    // 2. Remove epoch.meta while partition.wal still exists. A second FilePartitionStorage::open
    //    MUST fail closed with CorruptEpochFile and MUST NOT recreate epoch.meta at Epoch(0)
    //    (which would let a second gateway re-acquire Epoch(1) and fool gateway A's epoch check).
    let epoch_meta_path = empty_wal_dir.join("epoch.meta");
    std::fs::remove_file(&epoch_meta_path).unwrap();
    let reopen_err = FilePartitionStorage::open(&empty_wal_dir, 64 * 1024).expect_err(
        "reopening directory with existing empty partition.wal and missing epoch.meta must fail",
    );
    assert!(
        matches!(reopen_err, WalOpenError::CorruptEpochFile(_)),
        "expected CorruptEpochFile, got: {reopen_err:?}"
    );
    assert!(
        !epoch_meta_path.exists(),
        "failed open must never recreate missing epoch.meta"
    );

    // 3. Gateway A must continue failing closed when attempting to admit a billable request.
    let admit_err = gw_a
        .execute_message(
            ChatRequest {
                session: SessionId(1),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(
                    Role::User,
                    "must not admit without epoch.meta",
                )],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(admit_err, PipelineError::Storage(StorageError::IoFailure)),
        "original gateway must fail closed with StorageError::IoFailure: {admit_err:?}"
    );

    // 4. Directories containing only checkpoint.meta or policy.history.jsonl without epoch.meta
    //    must also fail closed without initializing Epoch(0).
    for artifact in ["checkpoint.meta", "policy.history.jsonl"] {
        let dir = base_dir.join(format!("only-{artifact}"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(artifact), b"existing-durable-state").unwrap();
        let err = FilePartitionStorage::open(&dir, 64 * 1024).expect_err(
            "directory with existing durable artifact and missing epoch.meta must fail",
        );
        assert!(
            matches!(err, WalOpenError::CorruptEpochFile(_)),
            "{artifact}: expected CorruptEpochFile, got: {err:?}"
        );
        assert!(
            !dir.join("epoch.meta").exists(),
            "{artifact}: failed open must not create epoch.meta"
        );
    }

    let _ = std::fs::remove_dir_all(&base_dir);
}

#[tokio::test]
async fn live_fence_rejects_committed_prefix_corruption_and_synchronizes_cross_open_leases() {
    use maximus::loup::{
        DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
        PartitionStorage, RecordKind, RequestId, SessionId, StorageError, Tick,
    };
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage};

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-fence-and-cross-lease-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));

    // Part A: Live fencing must stage a non-mutating scan and refuse corruption inside the
    // committed prefix WITHOUT truncating `partition.wal` or publishing `Epoch(2)`, while still
    // trimming an incomplete uncommitted trailing suffix past acknowledged commits.
    let fence_dir = base_dir.join("fence-prefix");
    std::fs::create_dir_all(&fence_dir).unwrap();
    let mut wal = FilePartitionStorage::open(&fence_dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal, Epoch(1)),
        Ok(Epoch(1))
    );
    for off in 0u64..3 {
        let rec = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(off),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(off + 1),
            kind: RecordKind::EpisodeRecord,
            workspace_cas: None,
            payload: format!("committed-record-{off}").into_bytes(),
        };
        assert_eq!(
            PartitionStorage::append(&mut wal, Epoch(1), None, Tick(off + 1), rec),
            Ok(Offset(off))
        );
    }
    let wal_path = fence_dir.join("partition.wal");
    let intact_bytes = std::fs::read(&wal_path).unwrap();
    assert_eq!(PartitionStorage::tail_offset(&wal), Offset(3));

    // Corrupt a byte inside offset 1 (middle of the committed prefix).
    let mut corrupted = intact_bytes.clone();
    let mid = intact_bytes.len() / 2;
    corrupted[mid] ^= 0xFF;
    std::fs::write(&wal_path, &corrupted).unwrap();

    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal, Epoch(2)),
        Err(StorageError::IoFailure),
        "live fence_epoch must fail closed on corruption inside the committed prefix"
    );
    assert_eq!(
        std::fs::read(&wal_path).unwrap().len(),
        corrupted.len(),
        "failed fence_epoch must NOT truncate partition.wal when corruption is inside committed prefix"
    );
    assert_eq!(
        PartitionStorage::durable_epoch(&wal),
        Epoch(1),
        "failed fence_epoch must NOT advance durable epoch"
    );

    // Restore intact committed prefix and append a torn uncommitted suffix past offset 2.
    let mut with_torn_suffix = intact_bytes.clone();
    with_torn_suffix.extend_from_slice(b"LOUPWAL2partial-uncommitted-frame");
    std::fs::write(&wal_path, &with_torn_suffix).unwrap();

    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal, Epoch(2)),
        Ok(Epoch(2)),
        "live fence_epoch must still trim an incomplete uncommitted suffix past acknowledged commits"
    );
    assert_eq!(
        std::fs::read(&wal_path).unwrap().len(),
        intact_bytes.len(),
        "torn uncommitted suffix must be trimmed while preserving all 3 committed frames"
    );
    assert_eq!(PartitionStorage::tail_offset(&wal), Offset(3));
    assert_eq!(
        PartitionStorage::read_range(&wal, Offset(0), 10)
            .unwrap()
            .len(),
        3
    );

    // Part B: Independent `FilePartitionStorage::open` handles on the same directory share
    // durable lease authority under `_dir_lock`: Handle A installs lease L1, Handle B revokes L1
    // under the same epoch, and Handle A's subsequent protected append MUST fail with LeaseRejected.
    let lease_dir = base_dir.join("cross-open-lease");
    std::fs::create_dir_all(&lease_dir).unwrap();
    let mut wal_a = FilePartitionStorage::open(&lease_dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal_a, Epoch(1)),
        Ok(Epoch(1))
    );
    let mut wal_b = FilePartitionStorage::open(&lease_dir, 64 * 1024).unwrap();

    let lease = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        holder: SessionId(7),
        expires_at: Tick(100),
    };
    AsyncPartitionStorage::install_lease(&wal_a, Epoch(1), lease, Tick(1))
        .await
        .expect("handle A installs lease under epoch 1");
    assert_eq!(
        AsyncPartitionStorage::active_lease(&wal_b).await.unwrap(),
        Some(lease),
        "independent handle B must observe lease installed by handle A"
    );

    AsyncPartitionStorage::revoke_lease(&wal_b, Epoch(1), lease)
        .await
        .expect("handle B revokes handle A's lease under epoch 1");
    assert_eq!(
        AsyncPartitionStorage::active_lease(&wal_a).await.unwrap(),
        None,
        "handle A must observe revocation persisted by handle B"
    );

    let protected_rec = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(7),
        request_id: RequestId(1),
        kind: RecordKind::AutopilotEvent,
        workspace_cas: None,
        payload: b"must-be-rejected-after-cross-open-revoke".to_vec(),
    };
    assert_eq!(
        AsyncPartitionStorage::append(&wal_a, Epoch(1), Some(lease), Tick(2), protected_rec).await,
        Err(StorageError::LeaseRejected),
        "handle A must NOT append with a lease revoked through independent handle B"
    );
    assert_eq!(PartitionStorage::tail_offset(&wal_a), Offset(0));

    // Stale epoch lease install/revoke must be rejected against durable epoch.
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal_b, Epoch(2)),
        Ok(Epoch(2))
    );
    let stale_lease = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(2),
        holder: SessionId(8),
        expires_at: Tick(200),
    };
    assert_eq!(
        PartitionStorage::install_lease(&mut wal_a, Epoch(1), stale_lease, Tick(3)),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(2),
        })
    );
    assert_eq!(
        PartitionStorage::revoke_lease(&mut wal_a, Epoch(1), lease),
        Err(StorageError::StaleEpoch {
            presented: Epoch(1),
            durable: Epoch(2),
        })
    );

    let _ = std::fs::remove_dir_all(&base_dir);
}

#[tokio::test]
async fn rejected_lease_tick_advances_durably_restart_syncs_clock_and_missing_lease_meta_fails_closed()
 {
    use std::sync::Arc;

    use maximus::loopem::AutopilotConfig;
    use maximus::loup::{
        DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
        PartitionStorage, PolicyVersion, RecordKind, RecoverySnapshot, RequestId, RouteTarget,
        RoutingPolicy, SessionId, StorageError, Tick, ValidatedName,
    };
    use maximus::pipeline::AutopilotRunRequest;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-lease-hw-restart-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));

    // Part A: Rejected lease append (expired at tick 20) and rejected install (expired at tick 25)
    // MUST durably persist the high-water tick so delayed retries at lower ticks fail with
    // TickRegression on both the original handle and reopened handles.
    let hw_dir = base_dir.join("rejected-hw");
    std::fs::create_dir_all(&hw_dir).unwrap();
    let mut wal = FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal, Epoch(1)),
        Ok(Epoch(1))
    );
    let lease = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        holder: SessionId(7),
        expires_at: Tick(20),
    };
    PartitionStorage::install_lease(&mut wal, Epoch(1), lease, Tick(5)).unwrap();

    let rec = |req_id: u64| DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(7),
        request_id: RequestId(req_id),
        kind: RecordKind::AutopilotEvent,
        workspace_cas: None,
        payload: b"tick-test".to_vec(),
    };
    // Append at tick 20 is rejected as expired (LeaseRejected), advancing high-water to 20.
    assert_eq!(
        PartitionStorage::append(&mut wal, Epoch(1), Some(lease), Tick(20), rec(1)),
        Err(StorageError::LeaseRejected)
    );
    // Delayed retry at tick 19 on the SAME handle must fail with TickRegression (not succeed!).
    assert_eq!(
        PartitionStorage::append(&mut wal, Epoch(1), Some(lease), Tick(19), rec(2)),
        Err(StorageError::TickRegression {
            observed: Tick(19),
            high_water: Tick(20),
        })
    );
    // Reopened handle must also reject delayed tick 19 with TickRegression.
    let mut wal_reopened = FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::append(&mut wal_reopened, Epoch(1), Some(lease), Tick(19), rec(3)),
        Err(StorageError::TickRegression {
            observed: Tick(19),
            high_water: Tick(20),
        })
    );
    // Rejected install_lease (expired at tick 25) must also advance durable high-water to 25.
    let expired_install = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(2),
        holder: SessionId(8),
        expires_at: Tick(25),
    };
    assert_eq!(
        PartitionStorage::install_lease(&mut wal_reopened, Epoch(1), expired_install, Tick(25)),
        Err(StorageError::LeaseRejected)
    );
    let mut wal_reopened2 = FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap();
    let delayed_install = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(2),
        holder: SessionId(8),
        expires_at: Tick(50),
    };
    assert_eq!(
        PartitionStorage::install_lease(&mut wal_reopened2, Epoch(1), delayed_install, Tick(24)),
        Err(StorageError::TickRegression {
            observed: Tick(24),
            high_water: Tick(25),
        })
    );

    // Part B: Restarted ServicePipeline (via open_file_wal AND via from_recovery_snapshot +
    // fence_leadership) MUST initialize and advance its tick clock from storage's durable
    // high-water tick (25) and immediately run an autopilot protected write without TickRegression.
    let make_providers = || {
        let mut p = ProviderRegistry::new();
        p.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        p
    };
    let make_verifiers = || {
        let mut v = VerifierRegistry::new();
        v.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        v
    };
    let make_policy = || RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("fast-v1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };
    let gw_restarted = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap(),
        make_policy(),
        make_providers(),
        make_verifiers(),
    )
    .unwrap();
    let auto1 = gw_restarted
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(100),
            first_request_id: None,
            goal: "restart after high tick".into(),
            route_hint: None,
            config: AutopilotConfig {
                max_turns: 1,
                max_consecutive_failures: 1,
                max_total_tokens: 512,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..AutopilotConfig::default()
            },
            selected_verifiers: Vec::new(),
            task_group: None,
            spoor_floor: None,
        })
        .await
        .expect("restarted pipeline must synchronize clock above durable high-water tick");
    assert_eq!(auto1.episode_ids.len(), 1);

    // Leadership handoff via from_recovery_snapshot + fence_leadership also syncs clock,
    // even when a peer advances the durable high-water tick after the snapshot was loaded.
    let wal_c = FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap();
    let tail_c = PartitionStorage::tail_offset(&wal_c);
    let records_c = PartitionStorage::read_range(&wal_c, Offset(0), tail_c.0 as usize).unwrap();
    let default_cfg = GatewayConfig::default();
    let snap_c = RecoverySnapshot::from_uncompacted_log(
        PartitionId(0),
        PartitionStorage::durable_epoch(&wal_c),
        &records_c,
        default_cfg.partition.dedup_window_capacity,
        default_cfg.partition.max_dedup_sessions,
    )
    .unwrap();
    let storage_c: Arc<dyn AsyncPartitionStorage> = Arc::new(wal_c);
    let gw_c = ServicePipeline::from_recovery_snapshot(
        GatewayConfig::default(),
        storage_c,
        snap_c,
        make_policy(),
        make_providers(),
        make_verifiers(),
    )
    .unwrap();
    // Advance durable tick via an independent handle before gw_c fences leadership.
    let mut wal_peer = FilePartitionStorage::open(&hw_dir, 64 * 1024).unwrap();
    let peer_epoch = PartitionStorage::durable_epoch(&wal_peer);
    let _ = PartitionStorage::install_lease(
        &mut wal_peer,
        peer_epoch,
        LeaseToken {
            epoch: peer_epoch,
            generation: LeaseGeneration(99),
            holder: SessionId(99),
            expires_at: Tick(1),
        },
        Tick(90_000),
    );
    gw_c.fence_leadership().await.unwrap();
    let auto2 = gw_c
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(101),
            first_request_id: None,
            goal: "handoff after fencing".into(),
            route_hint: None,
            config: AutopilotConfig {
                max_turns: 1,
                max_consecutive_failures: 1,
                max_total_tokens: 512,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..AutopilotConfig::default()
            },
            selected_verifiers: Vec::new(),
            task_group: None,
            spoor_floor: None,
        })
        .await
        .expect("fenced leadership handoff must synchronize clock above durable high-water tick");
    assert_eq!(auto2.episode_ids.len(), 1);

    // Part C: Removing lease.meta after revocation MUST fail closed on delayed reinstallation of
    // the revoked generation within the same epoch.
    let missing_dir = base_dir.join("missing-lease-meta");
    std::fs::create_dir_all(&missing_dir).unwrap();
    let mut wal_m = FilePartitionStorage::open(&missing_dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal_m, Epoch(1)),
        Ok(Epoch(1))
    );
    let revoked_lease = LeaseToken {
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        holder: SessionId(55),
        expires_at: Tick(100),
    };
    PartitionStorage::install_lease(&mut wal_m, Epoch(1), revoked_lease, Tick(1)).unwrap();
    PartitionStorage::revoke_lease(&mut wal_m, Epoch(1), revoked_lease).unwrap();
    std::fs::remove_file(missing_dir.join("lease.meta")).unwrap();
    assert_eq!(
        PartitionStorage::install_lease(&mut wal_m, Epoch(1), revoked_lease, Tick(2)),
        Err(StorageError::IoFailure),
        "missing lease.meta after revocation must fail closed instead of allowing generation reuse"
    );
    // Reopening storage after deleting established `lease.meta` MUST also fail closed so a fresh
    // handle can never reconstruct generation 0 and reinstall the revoked generation.
    assert!(
        matches!(
            FilePartitionStorage::open(&missing_dir, 64 * 1024),
            Err(maximus::storage::WalOpenError::CorruptEpochFile(_))
        ),
        "reopening partition with missing established lease.meta must fail closed"
    );

    // Part D: Genuinely legacy v1 `epoch.meta` (33-byte body + 32-byte SHA-256) with existing
    // `partition.wal` and without `lease.meta` opens cleanly, upgrades durably on first fenced
    // migration, and then fails closed on reopen if `lease.meta` is later removed.
    let legacy_dir = base_dir.join("legacy-v1-migration");
    std::fs::create_dir_all(&legacy_dir).unwrap();
    {
        use sha2::{Digest, Sha256};
        let mut body = [0u8; 33];
        body[0..8].copy_from_slice(&1u64.to_le_bytes()); // epoch = 1
        let digest = Sha256::digest(body);
        let mut raw = Vec::with_capacity(65);
        raw.extend_from_slice(&body);
        raw.extend_from_slice(&digest);
        std::fs::write(legacy_dir.join("epoch.meta"), raw).unwrap();
        std::fs::write(legacy_dir.join("partition.wal"), []).unwrap();
    }
    let mut wal_legacy = FilePartitionStorage::open(&legacy_dir, 64 * 1024)
        .expect("genuinely legacy v1 epoch.meta without lease.meta must open cleanly");
    assert!(!legacy_dir.join("lease.meta").exists());
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal_legacy, Epoch(2)),
        Ok(Epoch(2))
    );
    assert!(legacy_dir.join("lease.meta").exists());
    std::fs::remove_file(legacy_dir.join("lease.meta")).unwrap();
    assert!(
        matches!(
            FilePartitionStorage::open(&legacy_dir, 64 * 1024),
            Err(maximus::storage::WalOpenError::CorruptEpochFile(_))
        ),
        "migrated legacy partition must fail closed on reopen if lease.meta is removed"
    );

    let _ = std::fs::remove_dir_all(&base_dir);
}

#[tokio::test]
async fn recovery_cancelled_or_failed_during_high_water_read_preserves_pass_range_and_blocks_dispatch()
 {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    use maximus::loup::{
        ChatRequest, DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, ModelMessage, Offset,
        PartitionStorage, PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, StorageError, Tick, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
    use tokio::sync::Notify;

    #[derive(Clone)]
    struct GatedHighWaterStorage {
        inner: MemoryPartitionStorage,
        pause_hw: Arc<AtomicBool>,
        fail_hw: Arc<AtomicBool>,
        entered_hw: Arc<Notify>,
        release_hw: Arc<Notify>,
    }

    impl AsyncPartitionStorage for GatedHighWaterStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            AsyncPartitionStorage::durable_epoch(&self.inner)
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            AsyncPartitionStorage::retention_floor(&self.inner)
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            AsyncPartitionStorage::tail_offset(&self.inner)
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            AsyncPartitionStorage::workspace_version(&self.inner)
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            AsyncPartitionStorage::durable_checkpoint(&self.inner)
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            AsyncPartitionStorage::compacted_session_floor(&self.inner)
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            AsyncPartitionStorage::active_lease(&self.inner)
        }
        fn lease_high_water_tick(&self) -> StorageFuture<'_, Tick> {
            Box::pin(async move {
                if self.pause_hw.load(Ordering::SeqCst) {
                    self.entered_hw.notify_one();
                    self.release_hw.notified().await;
                }
                if self.fail_hw.load(Ordering::SeqCst) {
                    return Err(StorageError::IoFailure);
                }
                AsyncPartitionStorage::lease_high_water_tick(&self.inner).await
            })
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            AsyncPartitionStorage::install_lease(&self.inner, expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            AsyncPartitionStorage::revoke_lease(&self.inner, expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            AsyncPartitionStorage::fence_epoch(&self.inner, new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            AsyncPartitionStorage::append(
                &self.inner,
                expected_epoch,
                required_lease,
                commit_tick,
                record,
            )
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            AsyncPartitionStorage::read_range(&self.inner, from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            AsyncPartitionStorage::compact_below(
                &self.inner,
                expected_epoch,
                up_to_offset,
                checkpoint,
            )
        }
    }

    let make_providers = || {
        let mut p = ProviderRegistry::new();
        p.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        p
    };
    let make_verifiers = || {
        let mut v = VerifierRegistry::new();
        v.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        v
    };
    let make_policy = || RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("fast-v1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };
    let make_req = |session: u64, req_id: u64| ChatRequest {
        session: SessionId(session),
        request_id: RequestId(req_id),
        route_hint: None,
        messages: vec![ModelMessage::new(Role::User, "hello")],
        max_output_tokens: 32,
        max_cost_micro_usd: None,
        routing_seed: 1,
        task_group: None,
        prompt_tokens_upper_bound: Some(16),
    };

    let shared_mem = MemoryPartitionStorage::new(Epoch(0), 64 * 1024);
    let pause_hw = Arc::new(AtomicBool::new(false));
    let fail_hw = Arc::new(AtomicBool::new(false));
    let entered_hw = Arc::new(Notify::new());
    let release_hw = Arc::new(Notify::new());

    let gated = GatedHighWaterStorage {
        inner: shared_mem.clone(),
        pause_hw: Arc::clone(&pause_hw),
        fail_hw: Arc::clone(&fail_hw),
        entered_hw: Arc::clone(&entered_hw),
        release_hw: Arc::clone(&release_hw),
    };
    // Configure max_retained_episodes = 1 so pass-range accounting (not only rehydration window)
    // is required to count both peer-committed verified passes.
    let cfg = GatewayConfig {
        max_retained_episodes: 1,
        ..Default::default()
    };
    let gw_a = Arc::new(
        ServicePipeline::open(
            cfg.clone(),
            Arc::new(gated),
            make_policy(),
            make_providers(),
            make_verifiers(),
        )
        .await
        .unwrap(),
    );

    // Peer takes over (Epoch 2), commits 2 verified-passing episodes, and advances tick high-water.
    let gw_peer = ServicePipeline::open(
        cfg,
        Arc::new(shared_mem.clone()),
        make_policy(),
        make_providers(),
        make_verifiers(),
    )
    .await
    .unwrap();
    gw_peer.execute_message(make_req(10, 1), &[]).await.unwrap();
    gw_peer.execute_message(make_req(11, 1), &[]).await.unwrap();
    let mut peer_mem = shared_mem.clone();
    let _ = PartitionStorage::install_lease(
        &mut peer_mem,
        Epoch(2),
        LeaseToken {
            epoch: Epoch(2),
            generation: LeaseGeneration(1),
            holder: SessionId(99),
            expires_at: Tick(1),
        },
        Tick(77_000),
    );

    // First recovery observes peer's Epoch(2) (`StaleEpoch`) and advances gw_a's observed epoch.
    assert!(matches!(
        gw_a.recover_indeterminate_partition().await,
        Err(PipelineError::Storage(StorageError::StaleEpoch { .. }))
    ));

    // Arm pause inside `lease_high_water_tick()` and cancel recovery A while suspended after
    // fencing Epoch(3) and reconciling peer-committed offsets [0, 2).
    pause_hw.store(true, Ordering::SeqCst);
    let gw_a_rec = Arc::clone(&gw_a);
    let rec_task = tokio::spawn(async move { gw_a_rec.recover_indeterminate_partition().await });
    tokio::time::timeout(std::time::Duration::from_secs(2), entered_hw.notified())
        .await
        .expect("recovery A must enter lease_high_water_tick after fencing Epoch(3)");
    rec_task.abort();
    let _ = rec_task.await;

    // Dispatch MUST stay disabled after cancellation during `lease_high_water_tick`.
    let blocked_err = gw_a
        .execute_message(make_req(12, 1), &[])
        .await
        .unwrap_err();
    assert!(
        matches!(blocked_err, PipelineError::Internal(_)),
        "dispatch must remain disabled after cancelled high-water read: {blocked_err:?}"
    );

    // High-water read failure MUST propagate (never silently ignored) and keep dispatch disabled.
    pause_hw.store(false, Ordering::SeqCst);
    fail_hw.store(true, Ordering::SeqCst);
    let hw_err = gw_a.recover_indeterminate_partition().await.unwrap_err();
    assert!(
        matches!(hw_err, PipelineError::Storage(StorageError::IoFailure)),
        "high-water read failure must propagate fail-closed: {hw_err:?}"
    );
    assert!(
        matches!(
            gw_a.execute_message(make_req(13, 1), &[]).await,
            Err(PipelineError::Internal(_))
        ),
        "dispatch must remain disabled after failed high-water read"
    );

    // Subsequent clean recovery re-enables dispatch AND accounts for BOTH reconciled passes from
    // the cancelled first recovery (offset range [0, 2) was recorded before awaiting high-water).
    fail_hw.store(false, Ordering::SeqCst);
    gw_a.recover_indeterminate_partition().await.unwrap();
    let snap = gw_a.metrics_snapshot().await;
    assert_eq!(
        snap.total_verified_passes, 2,
        "reconciled verified-pass range [0, 2) must not be lost when first recovery was cancelled during high-water read"
    );
    let ok = gw_a.execute_message(make_req(14, 1), &[]).await.unwrap();
    assert!(!ok.deduplicated);
}

#[tokio::test]
async fn peer_observed_lease_expiry_blocks_billable_dispatch_and_wal_bootstrap_and_missing_wal_invariants_hold()
 {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    use maximus::loopem::AutopilotConfig;
    use maximus::loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, Offset, PartitionId,
        PartitionStorage, PolicyVersion, RecordKind, RecoverySnapshot, RequestId, RouteTarget,
        RoutingPolicy, SessionId, StorageError, Tick, TokenUsage, ValidatedName, VerifierSignal,
        WorkspaceVersion,
    };
    use maximus::pipeline::{AutopilotRunRequest, PipelineError};
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{
        AsyncPartitionStorage, FilePartitionStorage, StorageFuture, WalOpenError,
    };
    use maximus::verifier::{RlvrVerifier, VerifierFuture, VerifierRegistry};

    struct CountingProvider(Arc<AtomicUsize>);
    impl ModelProvider for CountingProvider {
        fn name(&self) -> &str {
            "counting"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            Box::pin(async move {
                Ok(self
                    .complete_with_options(target, request, &CompletionOptions::default())
                    .await?
                    .response)
            })
        }
        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            let hits = Arc::clone(&self.0);
            Box::pin(async move {
                hits.fetch_add(1, Ordering::SeqCst);
                Ok(ProviderCompletion {
                    response: ChatResponse {
                        provider: target.provider.clone(),
                        model: target.model.clone(),
                        content: "retry-turn-1".into(),
                        usage: TokenUsage {
                            prompt_tokens: 4,
                            completion_tokens: 2,
                            cached_tokens: 0,
                        },
                        latency_us: 100,
                    },
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    struct AlwaysFailVerifier;
    impl RlvrVerifier for AlwaysFailVerifier {
        fn id(&self) -> &ValidatedName {
            static ID: std::sync::OnceLock<ValidatedName> = std::sync::OnceLock::new();
            ID.get_or_init(|| ValidatedName::new("always-fail-peer-expiry").unwrap())
        }
        fn verify<'a>(
            &'a self,
            _request: &'a ChatRequest,
            _response: &'a ChatResponse,
        ) -> VerifierFuture<'a> {
            let id = self.id().clone();
            Box::pin(
                async move { VerifierSignal::new(id, false, 0, 1, "force autopilot into turn 2") },
            )
        }
    }

    // Wraps a real FilePartitionStorage so that immediately AFTER turn 1's episode commits cleanly,
    // an independent `FilePartitionStorage::open` handle executes a rejected append advancing
    // durable `lease_high_water_tick` past `lease.expires_at` while leaving `active_lease` unchanged.
    #[derive(Clone)]
    struct PostTurn1PeerExpiryStorage {
        inner: FilePartitionStorage,
        dir: std::path::PathBuf,
        fired: Arc<AtomicBool>,
    }

    impl AsyncPartitionStorage for PostTurn1PeerExpiryStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            AsyncPartitionStorage::durable_epoch(&self.inner)
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            AsyncPartitionStorage::retention_floor(&self.inner)
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            AsyncPartitionStorage::tail_offset(&self.inner)
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            AsyncPartitionStorage::workspace_version(&self.inner)
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            AsyncPartitionStorage::durable_checkpoint(&self.inner)
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            AsyncPartitionStorage::compacted_session_floor(&self.inner)
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            AsyncPartitionStorage::active_lease(&self.inner)
        }
        fn lease_high_water_tick(&self) -> StorageFuture<'_, Tick> {
            AsyncPartitionStorage::lease_high_water_tick(&self.inner)
        }
        fn active_lease_and_high_water(&self) -> StorageFuture<'_, (Option<LeaseToken>, Tick)> {
            AsyncPartitionStorage::active_lease_and_high_water(&self.inner)
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            AsyncPartitionStorage::install_lease(&self.inner, expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            AsyncPartitionStorage::revoke_lease(&self.inner, expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            AsyncPartitionStorage::fence_epoch(&self.inner, new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            Box::pin(async move {
                let off = AsyncPartitionStorage::append(
                    &self.inner,
                    expected_epoch,
                    required_lease,
                    commit_tick,
                    record,
                )
                .await?;
                if let Some(lease) = required_lease
                    && !self.fired.swap(true, Ordering::SeqCst)
                {
                    let mut wal_peer = FilePartitionStorage::open(&self.dir, 64 * 1024).unwrap();
                    let expired_tick = Tick(lease.expires_at.get().saturating_add(50));
                    let rejected = PartitionStorage::append(
                        &mut wal_peer,
                        lease.epoch,
                        Some(lease),
                        expired_tick,
                        DurableLogRecord {
                            partition: PartitionId(0),
                            offset: Offset(99),
                            epoch: lease.epoch,
                            session: lease.holder,
                            request_id: RequestId(99),
                            kind: RecordKind::EpisodeRecord,
                            workspace_cas: None,
                            payload: b"expired-probe".to_vec(),
                        },
                    );
                    assert_eq!(rejected, Err(StorageError::LeaseRejected));
                    assert_eq!(PartitionStorage::active_lease(&wal_peer), Some(lease));
                    assert_eq!(
                        PartitionStorage::lease_high_water_tick(&wal_peer),
                        expired_tick
                    );
                }
                Ok(off)
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            AsyncPartitionStorage::read_range(&self.inner, from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            AsyncPartitionStorage::compact_below(
                &self.inner,
                expected_epoch,
                up_to_offset,
                checkpoint,
            )
        }
    }

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-peer-expiry-wal-bootstrap-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&base_dir).unwrap();

    // 1. Two-handle peer-observed lease expiry prevents turn 2 from dispatching a billable
    //    provider call after turn 1 commits and a separate WAL handle advances durable
    //    `lease_high_water_tick` past `lease.expires_at`.
    let lease_dir = base_dir.join("peer-expiry");
    let wal_a = FilePartitionStorage::open(&lease_dir, 64 * 1024).unwrap();
    let provider_hits = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(CountingProvider(Arc::clone(&provider_hits))));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(AlwaysFailVerifier));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("counting").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };
    let wrapped: Arc<dyn AsyncPartitionStorage> = Arc::new(PostTurn1PeerExpiryStorage {
        inner: wal_a,
        dir: lease_dir.clone(),
        fired: Arc::new(AtomicBool::new(false)),
    });
    let gw_a = ServicePipeline::open(
        GatewayConfig::default(),
        wrapped,
        policy,
        providers,
        verifiers,
    )
    .await
    .unwrap();
    let err = gw_a
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(201),
            first_request_id: None,
            goal: "peer-observed expiry must block turn 2 admission".into(),
            route_hint: None,
            config: AutopilotConfig {
                max_turns: 3,
                max_consecutive_failures: 3,
                max_total_tokens: 1024,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..AutopilotConfig::default()
            },
            selected_verifiers: vec![ValidatedName::new("always-fail-peer-expiry").unwrap()],
            task_group: None,
            spoor_floor: None,
        })
        .await
        .unwrap_err();
    assert!(
        matches!(
            &err,
            PipelineError::AutopilotPartialFailure {
                billing_settled: true,
                episode_ids,
                cause,
                ..
            } if episode_ids.len() == 1
                && matches!(cause.as_ref(), PipelineError::Storage(StorageError::LeaseRejected))
        ),
        "peer-observed expiry must reject turn 2 admission fail-closed with settled turn 1 billing: {err:?}"
    );
    assert_eq!(
        provider_hits.load(Ordering::SeqCst),
        1,
        "turn 1 committed cleanly; turn 2 admission must reject BEFORE any second billable provider call"
    );

    // 2. Missing `partition.wal` on established partition MUST fail closed both BEFORE
    //    checkpointing and AFTER full compaction + append.
    let pre_ckpt_dir = base_dir.join("missing-wal-pre-ckpt");
    let mut wal_pre = FilePartitionStorage::open(&pre_ckpt_dir, 64 * 1024).unwrap();
    PartitionStorage::fence_epoch(&mut wal_pre, Epoch(1)).unwrap();
    PartitionStorage::append(
        &mut wal_pre,
        Epoch(1),
        None,
        Tick(1),
        DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(1),
            kind: RecordKind::EpisodeRecord,
            workspace_cas: None,
            payload: b"committed-before-checkpoint".to_vec(),
        },
    )
    .unwrap();
    drop(wal_pre);
    assert!(!pre_ckpt_dir.join("checkpoint.meta").exists());
    std::fs::remove_file(pre_ckpt_dir.join("partition.wal")).unwrap();
    assert!(
        matches!(
            FilePartitionStorage::open(&pre_ckpt_dir, 64 * 1024),
            Err(WalOpenError::CorruptEpochFile(_))
        ),
        "missing partition.wal before checkpointing must fail closed instead of resetting tail to 0"
    );

    let post_compact_dir = base_dir.join("missing-wal-post-compact");
    let mut wal_cmp = FilePartitionStorage::open(&post_compact_dir, 64 * 1024).unwrap();
    PartitionStorage::fence_epoch(&mut wal_cmp, Epoch(1)).unwrap();
    let rec0 = DurableLogRecord {
        partition: PartitionId(0),
        offset: Offset(0),
        epoch: Epoch(1),
        session: SessionId(1),
        request_id: RequestId(1),
        kind: RecordKind::EpisodeRecord,
        workspace_cas: None,
        payload: b"first".to_vec(),
    };
    PartitionStorage::append(&mut wal_cmp, Epoch(1), None, Tick(1), rec0.clone()).unwrap();
    let default_part = GatewayConfig::default().partition;
    let ckpt = RecoverySnapshot::from_uncompacted_log(
        PartitionId(0),
        Epoch(1),
        &[rec0],
        default_part.dedup_window_capacity,
        default_part.max_dedup_sessions,
    )
    .unwrap();
    PartitionStorage::compact_below(&mut wal_cmp, Epoch(1), Offset(1), ckpt).unwrap();
    PartitionStorage::append(
        &mut wal_cmp,
        Epoch(1),
        None,
        Tick(2),
        DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(1),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(2),
            kind: RecordKind::EpisodeRecord,
            workspace_cas: None,
            payload: b"after-compaction".to_vec(),
        },
    )
    .unwrap();
    drop(wal_cmp);
    std::fs::remove_file(post_compact_dir.join("partition.wal")).unwrap();
    assert!(
        matches!(
            FilePartitionStorage::open(&post_compact_dir, 64 * 1024),
            Err(WalOpenError::CorruptEpochFile(_))
        ),
        "missing partition.wal after compaction + append must fail closed"
    );

    // 3. Interrupted fresh bootstrap recovers cleanly between every initialization write while
    //    rejecting missing epoch.meta over non-pristine or established partitions.
    let template_dir = base_dir.join("fresh-template");
    let _template_wal = FilePartitionStorage::open(&template_dir, 64 * 1024).unwrap();
    let pristine_lease_bytes = std::fs::read(template_dir.join("lease.meta")).unwrap();

    // Crash between Step 1 (`lease.meta`) and Step 2 (`epoch.meta`): recovers cleanly.
    let step1_crash_dir = base_dir.join("bootstrap-crash-after-lease");
    std::fs::create_dir_all(&step1_crash_dir).unwrap();
    std::fs::write(step1_crash_dir.join("lease.meta"), &pristine_lease_bytes).unwrap();
    let wal_step1 = FilePartitionStorage::open(&step1_crash_dir, 64 * 1024).expect(
        "interrupted fresh bootstrap containing only pristine epoch-0 lease.meta must recover",
    );
    assert_eq!(PartitionStorage::durable_epoch(&wal_step1), Epoch(0));
    assert!(step1_crash_dir.join("epoch.meta").exists());
    assert!(step1_crash_dir.join("partition.wal").exists());

    // Crash between Step 2 (`epoch.meta` with wal_initialized=false) and Step 3 (`partition.wal`).
    let step2_crash_dir = base_dir.join("bootstrap-crash-after-epoch");
    std::fs::create_dir_all(&step2_crash_dir).unwrap();
    std::fs::write(step2_crash_dir.join("lease.meta"), &pristine_lease_bytes).unwrap();
    {
        use sha2::{Digest, Sha256};
        let mut body = [0u8; 42];
        body[0..8].copy_from_slice(b"LOUPEPC2");
        body[41] = 0x01; // META_FLAG_LEASE_REQUIRED only, WAL_INITIALIZED = false
        let digest = Sha256::digest(body);
        let mut raw = Vec::with_capacity(74);
        raw.extend_from_slice(&body);
        raw.extend_from_slice(&digest);
        std::fs::write(step2_crash_dir.join("epoch.meta"), raw).unwrap();
    }
    let wal_step2 = FilePartitionStorage::open(&step2_crash_dir, 64 * 1024)
        .expect("interrupted fresh bootstrap before partition.wal creation must recover");
    assert_eq!(PartitionStorage::durable_epoch(&wal_step2), Epoch(0));
    assert!(step2_crash_dir.join("partition.wal").exists());
    drop(wal_step2);
    // Once bootstrap finalized (`wal_initialized=true`), removing `partition.wal` MUST fail closed.
    std::fs::remove_file(step2_crash_dir.join("partition.wal")).unwrap();
    assert!(
        matches!(
            FilePartitionStorage::open(&step2_crash_dir, 64 * 1024),
            Err(WalOpenError::CorruptEpochFile(_))
        ),
        "removing partition.wal after bootstrap finalized must fail closed even at Epoch(0)"
    );

    // Non-pristine `lease.meta` (epoch > 0) without `epoch.meta` MUST still fail closed.
    let non_pristine_dir = base_dir.join("non-pristine-lease-only");
    std::fs::create_dir_all(&non_pristine_dir).unwrap();
    {
        let mut wal_np = FilePartitionStorage::open(&non_pristine_dir, 64 * 1024).unwrap();
        PartitionStorage::fence_epoch(&mut wal_np, Epoch(1)).unwrap();
    }
    std::fs::remove_file(non_pristine_dir.join("epoch.meta")).unwrap();
    std::fs::remove_file(non_pristine_dir.join("partition.wal")).unwrap();
    assert!(
        matches!(
            FilePartitionStorage::open(&non_pristine_dir, 64 * 1024),
            Err(WalOpenError::CorruptEpochFile(_))
        ),
        "missing epoch.meta with non-pristine epoch-1 lease.meta must fail closed"
    );

    let _ = std::fs::remove_dir_all(&base_dir);
}

#[tokio::test]
async fn interior_wal_corruption_before_intact_suffix_and_restarted_policy_sidecar_tampering_fail_closed()
 {
    use std::sync::Arc;

    use maximus::loup::{
        DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, PolicyVersion, RecordKind,
        RecoverySnapshot, RequestId, RouteTarget, RoutingPolicy, SessionId, StorageError, Tick,
        ValidatedName,
    };
    use maximus::pipeline::RoutePatch;
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, FilePartitionStorage, WalOpenError};
    use maximus::verifier::VerifierRegistry;

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-interior-corrupt-policy-head-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&base_dir).unwrap();

    // Part 1: Interior WAL corruption before an intact committed suffix with NO checkpoint MUST
    // fail closed on BOTH stale-handle takeover fencing (cached tail == 0) AND cold reopen,
    // without truncating `partition.wal` or publishing a new epoch.
    let wal_dir = base_dir.join("interior-corrupt-wal");
    let mut wal_a = FilePartitionStorage::open(&wal_dir, 64 * 1024).unwrap();
    let mut wal_b = FilePartitionStorage::open(&wal_dir, 64 * 1024).unwrap();
    assert_eq!(PartitionStorage::tail_offset(&wal_b), Offset(0));
    PartitionStorage::fence_epoch(&mut wal_a, Epoch(1)).unwrap();

    let mut frame_boundaries = Vec::new();
    for i in 0u64..3 {
        let before_len = std::fs::metadata(wal_dir.join("partition.wal"))
            .unwrap()
            .len() as usize;
        PartitionStorage::append(
            &mut wal_a,
            Epoch(1),
            None,
            Tick(i + 1),
            DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(i),
                epoch: Epoch(1),
                session: SessionId(1),
                request_id: RequestId(i + 1),
                kind: RecordKind::EpisodeRecord,
                workspace_cas: None,
                payload: format!("committed-record-{i}").into_bytes(),
            },
        )
        .unwrap();
        let after_len = std::fs::metadata(wal_dir.join("partition.wal"))
            .unwrap()
            .len() as usize;
        frame_boundaries.push((before_len, after_len));
    }
    assert!(!wal_dir.join("checkpoint.meta").exists());

    // Flip a byte inside the payload of frame 1 (middle record), leaving frame 0 and frame 2 intact.
    let mut wal_bytes = std::fs::read(wal_dir.join("partition.wal")).unwrap();
    let corrupt_pos = frame_boundaries[1].0 + 70;
    wal_bytes[corrupt_pos] ^= 0xFF;
    std::fs::write(wal_dir.join("partition.wal"), &wal_bytes).unwrap();

    // Stale handle `wal_b` (cached tail == 0) attempting takeover fence_epoch(Epoch(2)) MUST fail
    // closed without truncating WAL bytes or publishing Epoch(2).
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal_b, Epoch(2)),
        Err(StorageError::IoFailure),
        "takeover fence must fail closed on interior frame corruption preceding intact suffix"
    );
    assert_eq!(
        std::fs::read(wal_dir.join("partition.wal")).unwrap(),
        wal_bytes,
        "failed takeover fence must not truncate damaged interior frame or intact suffix"
    );
    assert_eq!(PartitionStorage::durable_epoch(&wal_a), Epoch(1));

    // Cold reopen MUST also fail closed without truncating `partition.wal`.
    assert!(
        matches!(
            FilePartitionStorage::open(&wal_dir, 64 * 1024),
            Err(WalOpenError::CorruptEpochFile(_))
        ),
        "cold reopen must fail closed on interior frame corruption preceding intact suffix"
    );
    assert_eq!(
        std::fs::read(wal_dir.join("partition.wal")).unwrap(),
        wal_bytes,
        "failed cold reopen must leave partition.wal bytes untouched"
    );

    // Part 2: Independent durable `policy.head` prevents policy version reuse after restart on
    // deletion, emptying, or valid-prefix truncation of `policy.history.jsonl`, both on direct
    // `open_file_wal` and on `from_recovery_snapshot` + `fence_leadership`.
    let make_providers = || {
        let mut p = ProviderRegistry::new();
        p.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        p
    };
    let make_v1_policy = || RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r1").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };

    let pol_dir = base_dir.join("policy-head-restart");
    {
        let wal = FilePartitionStorage::open(&pol_dir, 64 * 1024).unwrap();
        let gw = ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal,
            make_v1_policy(),
            make_providers(),
            VerifierRegistry::default(),
        )
        .unwrap();
        let rec = gw
            .update_route(
                "r1",
                RoutePatch {
                    weight: Some(42),
                    expected_policy_version: Some(1),
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(rec.version, 2);
    }
    let history_path = pol_dir.join("policy.history.jsonl");
    assert!(pol_dir.join("policy.head").exists());
    let full_v2_history = std::fs::read_to_string(&history_path).unwrap();
    let v1_prefix_only = format!("{}\n", full_v2_history.lines().next().unwrap());

    for mode in ["deleted", "emptied", "truncated_to_v1"] {
        match mode {
            "deleted" => std::fs::remove_file(&history_path).unwrap(),
            "emptied" => std::fs::write(&history_path, b"").unwrap(),
            "truncated_to_v1" => std::fs::write(&history_path, &v1_prefix_only).unwrap(),
            _ => unreachable!(),
        }

        // Direct restart via `open_file_wal` MUST fail closed.
        let wal_direct = FilePartitionStorage::open(&pol_dir, 64 * 1024).unwrap();
        let direct_res = ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal_direct,
            make_v1_policy(),
            make_providers(),
            VerifierRegistry::default(),
        );
        assert!(
            direct_res.is_err(),
            "{mode}: fresh open_file_wal must fail closed against policy.head instead of re-issuing v2"
        );

        // Restart via `from_recovery_snapshot` + `fence_leadership` MUST also fail closed.
        let wal_snap = FilePartitionStorage::open(&pol_dir, 64 * 1024).unwrap();
        let snap = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: PartitionStorage::durable_epoch(&wal_snap),
            retention_floor: PartitionStorage::retention_floor(&wal_snap),
            committed_offset: PartitionStorage::tail_offset(&wal_snap),
            workspace_version: PartitionStorage::workspace_version(&wal_snap),
            dedup_sessions: std::collections::BTreeMap::new(),
            retired_session_floor: None,
        };
        let storage_snap: Arc<dyn AsyncPartitionStorage> = Arc::new(wal_snap);
        let gw_snap = ServicePipeline::from_recovery_snapshot(
            GatewayConfig::default(),
            storage_snap,
            snap,
            make_v1_policy(),
            make_providers(),
            VerifierRegistry::default(),
        )
        .unwrap();
        assert!(
            gw_snap.fence_leadership().await.is_err(),
            "{mode}: first fencing via from_recovery_snapshot must fail closed against policy.head"
        );
    }

    // Restoring the intact v2 sidecar allows clean restart at policy version 2.
    std::fs::write(&history_path, &full_v2_history).unwrap();
    let wal_ok = FilePartitionStorage::open(&pol_dir, 64 * 1024).unwrap();
    let gw_ok = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_ok,
        make_v1_policy(),
        make_providers(),
        VerifierRegistry::default(),
    )
    .unwrap();
    assert_eq!(gw_ok.routing_policy_snapshot().version, PolicyVersion(2));

    let _ = std::fs::remove_dir_all(&base_dir);
}
