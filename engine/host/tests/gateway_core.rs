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
async fn gateway_routes_deduplicates_verifies_optimizes_and_runs_autopilot() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline.clone());

    // 1. Health check reports epoch 1 and empty log.
    let health = app
        .clone()
        .oneshot(Request::get("/healthz").body(Body::empty()).unwrap())
        .await
        .unwrap();
    assert_eq!(health.status(), StatusCode::OK);
    let body = json_body(health).await;
    assert_eq!(body["epoch"], 1);
    assert_eq!(body["committed_offset"], 0);

    // 2. Route 4 verified turns across two routes inside a shared task_group.
    for i in 0..4u64 {
        let hint = if i < 2 { "local-fast" } else { "local-deep" };
        let req = Request::post("/v1/messages")
            .header("content-type", "application/json")
            .body(Body::from(
                json!({
                    "session_id": 10,
                    "request_id": i,
                    "route_hint": hint,
                    "task_group": "prove-lemma",
                    "messages": [{"role": "user", "content": format!("attempt {i}")}],
                })
                .to_string(),
            ))
            .unwrap();
        let resp = app.clone().oneshot(req).await.unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let data = json_body(resp).await;
        assert_eq!(data["deduplicated"], false);
        assert_eq!(data["episode"]["verified_pass"], true);
        assert_eq!(data["episode"]["route_id"], hint);
    }

    // 3. Replaying (session 10, request 0) returns the cached episode idempotently without re-appending.
    let replay = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 10,
                        "request_id": 0,
                        "messages": [{"role": "user", "content": "attempt 0"}],
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(replay.status(), StatusCode::OK);
    let replay_data = json_body(replay).await;
    assert_eq!(replay_data["deduplicated"], true);
    assert_eq!(replay_data["episode"]["log_offset"], 0);

    // 4. Evaluate and apply lupo RLVR policy update: policy version advances 1 -> 2.
    let opt_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/optimizer/evaluate")
                .header("content-type", "application/json")
                .body(Body::from(json!({"apply": true}).to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(opt_resp.status(), StatusCode::OK);
    let opt_data = json_body(opt_resp).await;
    assert_eq!(opt_data["approved"], true);
    assert_eq!(opt_data["applied"], true);
    assert_eq!(opt_data["active_policy_version"], 2);
    assert_eq!(opt_data["groups"][0]["task_group"], "prove-lemma");
    assert_eq!(opt_data["groups"][0]["rollout_count"], 4);

    // 5. Run a loopem autopilot session through /v1/autopilot/runs and confirm completion.
    let auto_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 99,
                        "first_request_id": 100,
                        "goal": "summarize proof state for marcellus",
                        "max_turns": 3
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(auto_resp.status(), StatusCode::OK);
    let auto_data = json_body(auto_resp).await;
    assert_eq!(auto_data["turns_executed"], 1);
    assert!(
        auto_data["status"]
            .as_str()
            .unwrap()
            .starts_with("completed:")
    );

    // 6. Inspect /v1/metrics and /v1/episodes.
    let metrics = json_body(
        app.clone()
            .oneshot(Request::get("/v1/metrics").body(Body::empty()).unwrap())
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(metrics["committed_offset"], 5);
    assert_eq!(metrics["policy_version"], 2);
    assert_eq!(metrics["total_verified_passes"], 5);
}

#[tokio::test]
async fn autopilot_halts_on_oscillation_when_model_repeats_identical_failure() {
    let cfg = GatewayConfig::default();
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
        Epoch(0),
        cfg.partition.max_record_bytes,
    ));
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(FixedReplyProvider {
        reply: "unchanged invalid proof".to_owned(),
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(ContainsTokenVerifier::new(
        ValidatedName::new("must-say-qed").unwrap(),
        "QED",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fixed-fast").unwrap(),
            provider: ValidatedName::new("fixed").unwrap(),
            model: ValidatedName::new("stub-1").unwrap(),
            max_context_tokens: 16_384,
            cost_in_micro_usd_per_1k: 10,
            cost_out_micro_usd_per_1k: 10,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::new(cfg, storage, policy, providers, verifiers)
        .await
        .unwrap();
    let app = build_router(pipeline);

    let resp = app
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 42,
                        "first_request_id": 0,
                        "goal": "prove theorem",
                        "max_turns": 6,
                        "max_consecutive_failures": 5
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(resp.status(), StatusCode::OK);
    let data = json_body(resp).await;
    assert_eq!(data["turns_executed"], 2);
    assert!(
        data["status"]
            .as_str()
            .unwrap()
            .starts_with("halted:OscillationDetected"),
        "unexpected status: {data}"
    );
}

#[tokio::test]
async fn sse_stream_emits_live_episode_events_and_body_limit_rejects_oversized_requests() {
    let cfg = GatewayConfig {
        max_http_body_bytes: 256,
        ..GatewayConfig::default()
    };
    let pipeline = ServicePipeline::with_local_defaults(cfg).unwrap();
    let mut rx = pipeline.subscribe_events();
    let app = build_router(pipeline);

    // Oversized payload hits axum DefaultBodyLimit -> 413 Payload Too Large.
    let huge = "x".repeat(512);
    let too_big = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 1,
                        "request_id": 0,
                        "messages": [{"role": "user", "content": huge}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(too_big.status(), StatusCode::PAYLOAD_TOO_LARGE);

    // Valid message emits a live telemetry event on the SSE broadcast channel.
    let ok = app
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 5,
                        "request_id": 1,
                        "messages": [{"role": "user", "content": "ping"}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(ok.status(), StatusCode::OK);
    let evt = rx.try_recv().expect("live episode event published");
    assert!(matches!(
        evt,
        PipelineEvent::EpisodeRecorded {
            session_id: 5,
            verified_pass: true,
            ..
        }
    ));
}

#[tokio::test]
async fn openai_compatible_http_provider_routes_and_falls_back_on_transient_503() {
    use axum::routing::post;
    use std::time::Duration;

    // Spin up two real local HTTP/1.1 upstreams: primary returns 503, fallback returns OpenAI JSON.
    let primary_app = axum::Router::new().route(
        "/v1/chat/completions",
        post(|| async { (StatusCode::SERVICE_UNAVAILABLE, "overloaded") }),
    );
    let fallback_app = axum::Router::new().route(
        "/v1/chat/completions",
        post(|| async {
            axum::Json(json!({
                "choices": [{"message": {"content": "verified fallback completion"}}],
                "usage": {"prompt_tokens": 12, "completion_tokens": 7}
            }))
        }),
    );

    let primary_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let primary_addr = primary_listener.local_addr().unwrap();
    let fallback_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let fallback_addr = fallback_listener.local_addr().unwrap();

    let primary_srv = tokio::spawn(async move {
        let _ = axum::serve(primary_listener, primary_app).await;
    });
    let fallback_srv = tokio::spawn(async move {
        let _ = axum::serve(fallback_listener, fallback_app).await;
    });

    let cfg = GatewayConfig::default();
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
        Epoch(0),
        cfg.partition.max_record_bytes,
    ));
    let mut providers = ProviderRegistry::new();
    let primary_cfg = OpenAiCompatibleConfig {
        name: ValidatedName::new("upstream-primary").unwrap(),
        endpoint_uri: format!("http://{primary_addr}/v1/chat/completions")
            .parse()
            .unwrap(),
        bearer_token: Some("secret-token-never-logged".to_owned()),
        timeout: Duration::from_secs(5),
        max_response_bytes: 64 * 1024,
    };
    assert!(!format!("{primary_cfg:?}").contains("secret-token-never-logged"));
    providers.register(Arc::new(
        OpenAiCompatibleProvider::try_new(primary_cfg).unwrap(),
    ));
    providers.register(Arc::new(
        OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
            name: ValidatedName::new("upstream-fallback").unwrap(),
            endpoint_uri: format!("http://{fallback_addr}/v1/chat/completions")
                .parse()
                .unwrap(),
            bearer_token: None,
            timeout: Duration::from_secs(5),
            max_response_bytes: 64 * 1024,
        })
        .unwrap(),
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(NonEmptyResponseVerifier::new(5)));

    // Weight 1 on primary with routing_seed 0 selects primary first, then falls back cleanly on 503.
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![
            RouteTarget {
                route_id: ValidatedName::new("primary-http").unwrap(),
                provider: ValidatedName::new("upstream-primary").unwrap(),
                model: ValidatedName::new("model-a").unwrap(),
                max_context_tokens: 16_384,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 200,
                weight: 1,
                enabled: true,
            },
            RouteTarget {
                route_id: ValidatedName::new("fallback-http").unwrap(),
                provider: ValidatedName::new("upstream-fallback").unwrap(),
                model: ValidatedName::new("model-b").unwrap(),
                max_context_tokens: 16_384,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 200,
                weight: 1,
                enabled: true,
            },
        ],
    };
    let pipeline = ServicePipeline::new(cfg, storage, policy, providers, verifiers)
        .await
        .unwrap();
    let app = build_router(pipeline);

    let resp = app
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 77,
                        "request_id": 0,
                        "routing_seed": 0,
                        "messages": [{"role": "user", "content": "route via real http"}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(resp.status(), StatusCode::OK);
    let data = json_body(resp).await;
    assert_eq!(data["episode"]["route_id"], "fallback-http");
    assert_eq!(data["episode"]["content"], "verified fallback completion");
    assert_eq!(data["episode"]["prompt_tokens"], 12);
    assert_eq!(data["episode"]["completion_tokens"], 7);
    assert_eq!(data["episode"]["verified_pass"], true);

    primary_srv.abort();
    fallback_srv.abort();
}

#[tokio::test]
async fn failed_route_leaves_idempotency_key_cleanly_retryable_and_validates_provider_schemes() {
    use std::time::Duration;

    // Both http:// and https:// endpoints construct cleanly; non-HTTP(S) schemes fail fast.
    let https_cfg = OpenAiCompatibleConfig {
        name: ValidatedName::new("openai-https").unwrap(),
        endpoint_uri: "https://api.openai.com/v1/chat/completions"
            .parse()
            .unwrap(),
        bearer_token: Some("sk-test-redacted".to_owned()),
        timeout: Duration::from_secs(5),
        max_response_bytes: 64 * 1024,
    };
    assert!(format!("{https_cfg:?}").contains("<redacted>"));
    assert!(!format!("{https_cfg:?}").contains("sk-test-redacted"));
    assert!(OpenAiCompatibleProvider::try_new(https_cfg).is_ok());

    let bad_cfg = OpenAiCompatibleConfig {
        name: ValidatedName::new("bad").unwrap(),
        endpoint_uri: "ftp://example.invalid/v1/chat/completions".parse().unwrap(),
        bearer_token: None,
        timeout: Duration::from_secs(1),
        max_response_bytes: 1024,
    };
    assert!(OpenAiCompatibleProvider::try_new(bad_cfg).is_err());

    // First attempt with impossible route_hint fails 400 WITHOUT burning (session 8, request 0).
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);
    let failed = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 8,
                        "request_id": 0,
                        "route_hint": "nonexistent-route",
                        "messages": [{"role": "user", "content": "retry me"}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(failed.status(), StatusCode::BAD_REQUEST);

    // Retrying the exact same (session 8, request 0) with a valid route succeeds cleanly!
    let retried = app
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 8,
                        "request_id": 0,
                        "route_hint": "local-fast",
                        "messages": [{"role": "user", "content": "retry me"}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(retried.status(), StatusCode::OK);
    let data = json_body(retried).await;
    assert_eq!(data["deduplicated"], false);
    assert_eq!(data["episode"]["log_offset"], 0);
}

#[tokio::test]
async fn config_loader_json_verifier_and_rlvr_jsonl_export_work_end_to_end() {
    let cfg_json = json!({
        "policy_version": 1,
        "providers": [
            {"kind": "local", "name": "local", "prefix": "stub"}
        ],
        "routes": [
            {"route_id": "json-route", "provider": "local", "model": "json-model", "weight": 10}
        ],
        "verifiers": [
            {"kind": "json_object_keys", "id": "schema-check", "required_keys": ["answer", "proof"]}
        ]
    });
    let parsed =
        GatewayFileConfig::from_json_slice(&serde_json::to_vec(&cfg_json).unwrap()).unwrap();
    let pipeline = parsed.build_pipeline().unwrap();
    let app = build_router(pipeline);

    for i in 0..2u64 {
        let resp = app
            .clone()
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 21,
                            "request_id": i,
                            "task_group": "structured-json",
                            "messages": [{"role": "user", "content": format!("item {i}")}]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let data = json_body(resp).await;
        assert_eq!(data["episode"]["verified_pass"], false);
        assert_eq!(
            data["episode"]["verifiers"][0]["verifier_id"],
            "schema-check"
        );
    }

    let export = app
        .oneshot(
            Request::get("/v1/episodes/export.jsonl")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(export.status(), StatusCode::OK);
    let raw = String::from_utf8(
        to_bytes(export.into_body(), 1024 * 1024)
            .await
            .unwrap()
            .to_vec(),
    )
    .unwrap();
    let lines: Vec<Value> = raw
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[0]["task_group"], "structured-json");
    assert!(lines[0]["centered_advantage"].is_f64());
    assert!(lines[0]["rloo_advantage"].is_f64());
}

#[tokio::test]
async fn live_tcp_sse_stream_tracks_subscriber_lifecycle_and_delivers_events() {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    use tokio::time::{Duration, timeout};

    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline.clone());
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let server = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let mut tcp = tokio::net::TcpStream::connect(addr).await.unwrap();
    tcp.write_all(
        format!("GET /v1/stream HTTP/1.1\r\nHost: {addr}\r\nAccept: text/event-stream\r\n\r\n")
            .as_bytes(),
    )
    .await
    .unwrap();

    // Wait until SSE headers arrive and subscriber is registered in PartitionCore.
    let mut buf = [0u8; 2048];
    let n = timeout(Duration::from_secs(3), tcp.read(&mut buf))
        .await
        .unwrap()
        .unwrap();
    let header_text = String::from_utf8_lossy(&buf[..n]);
    assert!(
        header_text.contains("text/event-stream"),
        "expected SSE headers, got: {header_text}"
    );
    let snap = pipeline.metrics_snapshot().await;
    assert_eq!(snap.partition.subscriber_count, 1);
    assert_eq!(snap.partition.live_push_subscribers, 1);

    // Route one message through the pipeline and verify SSE delivers the live event.
    let req = ChatRequest {
        session: loup::SessionId(33),
        request_id: loup::RequestId(0),
        route_hint: None,
        messages: vec![loup::ModelMessage::new(
            loup::Role::User,
            "live stream probe",
        )],
        max_output_tokens: 64,
        max_cost_micro_usd: None,
        routing_seed: 0,
        task_group: None,
        prompt_tokens_upper_bound: None,
    };
    let _ = pipeline.execute_message(req, &[]).await.unwrap();

    let mut collected = header_text.into_owned();
    while !collected.contains("episode_recorded") {
        let m = timeout(Duration::from_secs(3), tcp.read(&mut buf))
            .await
            .unwrap()
            .unwrap();
        assert!(m > 0, "SSE stream closed before delivering episode event");
        collected.push_str(&String::from_utf8_lossy(&buf[..m]));
    }
    assert!(collected.contains("event: pipeline"));

    // Dropping the TCP connection triggers SubscriberCleanupGuard to unregister cleanly.
    drop(tcp);
    let mut cleaned = false;
    for _ in 0..40 {
        if pipeline.metrics_snapshot().await.partition.subscriber_count == 0 {
            cleaned = true;
            break;
        }
        tokio::time::sleep(Duration::from_millis(25)).await;
    }
    // Send one final event if axum hasn't noticed EOF until the next poll.
    if !cleaned {
        let _ = pipeline
            .execute_message(
                ChatRequest {
                    session: loup::SessionId(33),
                    request_id: loup::RequestId(1),
                    route_hint: None,
                    messages: vec![loup::ModelMessage::new(
                        loup::Role::User,
                        "flush disconnect",
                    )],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    routing_seed: 0,
                    task_group: None,
                    prompt_tokens_upper_bound: None,
                },
                &[],
            )
            .await;
        for _ in 0..40 {
            if pipeline.metrics_snapshot().await.partition.subscriber_count == 0 {
                cleaned = true;
                break;
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
    }
    assert!(cleaned, "subscriber was not cleaned up after disconnect");
    server.abort();
}

#[test]
fn bundled_example_gateway_config_validates_and_builds() {
    let local_path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/local-gateway.json");
    let cfg = GatewayFileConfig::from_file(&local_path).unwrap();
    let _pipeline = cfg.build_pipeline().unwrap();

    let wal_path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/wal-gateway.json");
    let mut wal_cfg = GatewayFileConfig::from_file(&wal_path).unwrap();
    assert!(matches!(wal_cfg.storage, StorageSpec::FileWal { .. }));
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp_dir =
        std::env::temp_dir().join(format!("lupum-example-wal-{}-{unique}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    wal_cfg.storage = StorageSpec::FileWal {
        dir: tmp_dir.to_string_lossy().into_owned(),
    };
    let _wal_pipeline = wal_cfg.build_pipeline().unwrap();
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

struct CountingSlowProvider {
    name: &'static str,
    calls: Arc<std::sync::atomic::AtomicUsize>,
    delay: std::time::Duration,
}

impl ModelProvider for CountingSlowProvider {
    fn name(&self) -> &str {
        self.name
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        _request: &'a ChatRequest,
    ) -> maximus::provider::ProviderFuture<'a, loup::ChatResponse> {
        let calls = Arc::clone(&self.calls);
        let delay = self.delay;
        Box::pin(async move {
            calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if !delay.is_zero() {
                tokio::time::sleep(delay).await;
            }
            Ok(loup::ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content: "counted reply".to_owned(),
                usage: loup::TokenUsage {
                    prompt_tokens: 10,
                    completion_tokens: 5,
                    cached_tokens: 0,
                },
                latency_us: 10,
            })
        })
    }
}

#[tokio::test]
async fn preflight_budget_refuses_over_round_verifier_plan_before_calling_provider() {
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    // Allow only 2 rounds total: 1 ModelTurn + 1 VerifyCheck fits, 1 + 2 must refuse pre-dispatch.
    let cfg = GatewayConfig {
        per_request_work_budget: hce::WorkBudget::new(65_536, 2, 16),
        ..GatewayConfig::default()
    };
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
        Epoch(0),
        cfg.partition.max_record_bytes,
    ));
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(CountingSlowProvider {
        name: "counted",
        calls: Arc::clone(&calls),
        delay: std::time::Duration::ZERO,
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
    verifiers.register(Arc::new(ContainsTokenVerifier::new(
        ValidatedName::new("v-two").unwrap(),
        "counted",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("counted-route").unwrap(),
            provider: ValidatedName::new("counted").unwrap(),
            model: ValidatedName::new("counted-v1").unwrap(),
            max_context_tokens: 16_384,
            cost_in_micro_usd_per_1k: 10,
            cost_out_micro_usd_per_1k: 10,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::new(cfg, storage, policy, providers, verifiers)
        .await
        .unwrap();
    let app = build_router(pipeline);

    // Request invokes both registered verifiers (3 total rounds > 2 budget) -> 429 with 0 calls.
    let resp = app
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 50,
                        "request_id": 1,
                        "messages": [{"role": "user", "content": "preflight test"}]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(resp.status(), StatusCode::TOO_MANY_REQUESTS);
    assert_eq!(
        calls.load(std::sync::atomic::Ordering::SeqCst),
        0,
        "provider must not be called when full plan exceeds WorkBudget"
    );
}

#[tokio::test]
async fn concurrent_duplicate_requests_never_double_dispatch_to_provider() {
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let cfg = GatewayConfig::default();
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
        Epoch(0),
        cfg.partition.max_record_bytes,
    ));
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(CountingSlowProvider {
        name: "slow",
        calls: Arc::clone(&calls),
        delay: std::time::Duration::from_millis(40),
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("slow-route").unwrap(),
            provider: ValidatedName::new("slow").unwrap(),
            model: ValidatedName::new("slow-v1").unwrap(),
            max_context_tokens: 16_384,
            cost_in_micro_usd_per_1k: 10,
            cost_out_micro_usd_per_1k: 10,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::new(cfg, storage, policy, providers, verifiers)
        .await
        .unwrap();
    let app = build_router(pipeline);

    let mk_req = || {
        Request::post("/v1/messages")
            .header("content-type", "application/json")
            .body(Body::from(
                json!({
                    "session_id": 60,
                    "request_id": 7,
                    "messages": [{"role": "user", "content": "dedup race"}]
                })
                .to_string(),
            ))
            .unwrap()
    };
    let (r1, r2) = tokio::join!(app.clone().oneshot(mk_req()), app.clone().oneshot(mk_req()));
    let s1 = r1.unwrap().status();
    let s2 = r2.unwrap().status();
    assert_eq!(
        calls.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "concurrent duplicate requests must dispatch at most once"
    );
    assert!(
        (s1 == StatusCode::OK && (s2 == StatusCode::CONFLICT || s2 == StatusCode::OK))
            || (s2 == StatusCode::OK && s1 == StatusCode::CONFLICT),
        "unexpected statuses: s1={s1}, s2={s2}"
    );
}

#[tokio::test]
async fn http_boundary_rejects_empty_messages_zero_max_tokens_and_duplicate_verifiers() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    for body in [
        json!({"session_id": 1, "request_id": 1, "messages": []}),
        json!({
            "session_id": 1,
            "request_id": 2,
            "max_output_tokens": 0,
            "messages": [{"role": "user", "content": "hi"}]
        }),
        json!({
            "session_id": 1,
            "request_id": 3,
            "verifiers": ["non-empty-response", "non-empty-response"],
            "messages": [{"role": "user", "content": "hi"}]
        }),
    ] {
        let resp = app
            .clone()
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(body.to_string()))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST);
    }
}

#[tokio::test]
async fn openai_provider_rejects_zero_bounds_and_classifies_400_with_oversized_body() {
    use axum::routing::post;
    use std::time::Duration;

    // Zero timeout and zero max_response_bytes rejected at construction.
    let base_uri: http::Uri = "http://127.0.0.1:9/v1/chat/completions".parse().unwrap();
    assert!(
        OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
            name: ValidatedName::new("z").unwrap(),
            endpoint_uri: base_uri.clone(),
            bearer_token: None,
            timeout: Duration::ZERO,
            max_response_bytes: 1024,
        })
        .is_err()
    );
    assert!(
        OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
            name: ValidatedName::new("z").unwrap(),
            endpoint_uri: base_uri,
            bearer_token: None,
            timeout: Duration::from_secs(1),
            max_response_bytes: 0,
        })
        .is_err()
    );

    // Upstream returns 400 with a 4 KiB body while provider caps responses at 64 bytes:
    // status must still classify as non-retryable Rejected, never Transient.
    let bad_req_app = axum::Router::new().route(
        "/v1/chat/completions",
        post(|| async { (StatusCode::BAD_REQUEST, "e".repeat(4096)) }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, bad_req_app).await;
    });

    let provider = OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
        name: ValidatedName::new("bad400").unwrap(),
        endpoint_uri: format!("http://{addr}/v1/chat/completions")
            .parse()
            .unwrap(),
        bearer_token: None,
        timeout: Duration::from_secs(5),
        max_response_bytes: 64,
    })
    .unwrap();
    let target = RouteTarget {
        route_id: ValidatedName::new("r").unwrap(),
        provider: ValidatedName::new("bad400").unwrap(),
        model: ValidatedName::new("m").unwrap(),
        max_context_tokens: 4096,
        cost_in_micro_usd_per_1k: 1,
        cost_out_micro_usd_per_1k: 1,
        weight: 1,
        enabled: true,
    };
    let req = ChatRequest {
        session: loup::SessionId(1),
        request_id: loup::RequestId(1),
        route_hint: None,
        messages: vec![loup::ModelMessage::new(loup::Role::User, "hello")],
        max_output_tokens: 16,
        max_cost_micro_usd: None,
        routing_seed: 0,
        task_group: None,
        prompt_tokens_upper_bound: Some(32),
    };
    let err = provider.complete(&target, &req).await.unwrap_err();
    assert!(
        matches!(err, ProviderError::Rejected { .. }),
        "expected Rejected on HTTP 400, got {err:?}"
    );
    srv.abort();
}

#[test]
fn config_rejects_oversized_file_and_invalid_bounds() {
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let big_path = std::env::temp_dir().join(format!(
        "lupum-oversized-cfg-{}-{unique}.json",
        std::process::id()
    ));
    std::fs::write(&big_path, vec![b' '; config::MAX_CONFIG_FILE_BYTES + 16]).unwrap();
    assert!(matches!(
        GatewayFileConfig::from_file(&big_path),
        Err(ConfigError::FileTooLarge { .. })
    ));
    let _ = std::fs::remove_file(&big_path);

    let bad_policy_ver = json!({
        "policy_version": 0,
        "providers": [{"kind": "local", "name": "local"}],
        "routes": [{"route_id": "r1", "provider": "local", "model": "m1"}]
    });
    let parsed =
        GatewayFileConfig::from_json_slice(&serde_json::to_vec(&bad_policy_ver).unwrap()).unwrap();
    assert!(matches!(
        parsed.build_pipeline(),
        Err(ConfigError::Validation(_))
    ));

    let empty_wal_dir = json!({
        "storage": {"kind": "file_wal", "dir": "   "},
        "providers": [{"kind": "local", "name": "local"}],
        "routes": [{"route_id": "r1", "provider": "local", "model": "m1"}]
    });
    let parsed =
        GatewayFileConfig::from_json_slice(&serde_json::to_vec(&empty_wal_dir).unwrap()).unwrap();
    assert!(matches!(
        parsed.build_pipeline(),
        Err(ConfigError::Validation(_))
    ));
}

/// Without stage traces measured after the durable append, which a WAL frame cannot carry.

#[tokio::test]
async fn autopilot_refuses_reusing_request_id_for_different_goal_in_same_session() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    let first = app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 88,
                        "first_request_id": 0,
                        "goal": "first goal",
                        "max_turns": 2
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(first.status(), StatusCode::OK);

    // Second run in the same session reusing request_id=0 for a different goal is refused.
    let reused = app
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 88,
                        "first_request_id": 0,
                        "goal": "different second goal",
                        "max_turns": 2
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(reused.status(), StatusCode::BAD_REQUEST);
}
