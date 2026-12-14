//! `lupum`: flagship Axum agentic model-routing gateway and observable RLVR service pipeline.
//!
//! Architecture boundaries:
//! - [`loup`]: `#![no_std]` storage-agnostic deterministic core (partitioned log,
//!   dual-lane credits, hysteresis replay, monotonic-tick leases, model routing, RLVR records,
//!   plus zero-`alloc` `loup::extract` Charon/Aeneas entrypoints);
//! - [`lupe`]: `#![no_std]` pre-commit metered executor kernel;
//! - [`lupo`]: `#![no_std]` exact `ExactSum64` GRPO/RLOO, cost-circuit cut planner, and safety-gated policy optimizer;
//! - [`loopem`]: `#![no_std]` deterministic closed-loop autopilot kernel;
//! - [`lupum`](self): thin `axum 0.8` HTTP/SSE gateway, crash-safe SHA-256 WAL + memory storage,
//!   pluggable provider/verifier adapters, and live monitoring pipeline.

pub use {hce, loopem, loup, lupe, lupo};

pub mod api;
pub mod config;
mod episode_frame;
pub mod pipeline;
pub mod provider;
pub mod storage;
pub mod verifier;

pub use api::build_router;
pub use config::{
    ConfigError, GatewayFileConfig, ProviderSpec, RouteSpec, StorageSpec, VerifierSpec,
};
pub use pipeline::{
    AutopilotRunReport, AutopilotRunRequest, GatewayConfig, GatewayMetricsSnapshot,
    OptimizerEvaluation, PipelineError, PipelineEvent, RoutedOutcome, ServicePipeline,
};
pub use provider::{
    DeterministicLocalProvider, ModelProvider, OpenAiCompatibleConfig, OpenAiCompatibleProvider,
    ProviderError, ProviderRegistry,
};
pub use storage::{
    AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage, WalOpenError,
};
pub use verifier::{
    ContainsTokenVerifier, JsonObjectKeysVerifier, NonEmptyResponseVerifier, RlvrVerifier,
    VerifierRegistry,
};

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use axum::body::{Body, to_bytes};
    use axum::http::{Request, StatusCode};
    use loup::{ChatRequest, Epoch, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
    use serde_json::{Value, json};
    use tower::ServiceExt;

    use super::*;

    async fn json_body(resp: axum::response::Response) -> Value {
        let bytes = to_bytes(resp.into_body(), 1024 * 1024).await.unwrap();
        serde_json::from_slice(&bytes).unwrap()
    }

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

    struct FixedReplyProvider {
        reply: String,
    }

    impl ModelProvider for FixedReplyProvider {
        fn name(&self) -> &str {
            "fixed"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> crate::provider::ProviderFuture<'a, loup::ChatResponse> {
            let reply = self.reply.clone();
            Box::pin(async move {
                Ok(loup::ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: reply,
                    usage: loup::TokenUsage {
                        prompt_tokens: 16,
                        completion_tokens: 8,
                        cached_tokens: 0,
                    },
                    latency_us: 100,
                })
            })
        }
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
    async fn failed_route_leaves_idempotency_key_cleanly_retryable_and_rejects_https_scheme() {
        use std::time::Duration;

        // Non-http scheme fails fast at construction.
        let bad_cfg = OpenAiCompatibleConfig {
            name: ValidatedName::new("bad").unwrap(),
            endpoint_uri: "https://example.invalid/v1/chat/completions"
                .parse()
                .unwrap(),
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

    #[tokio::test]
    async fn file_wal_survives_torn_tail_crash_fences_stale_epoch_and_serves_cold_log() {
        use loup::{Offset, PartitionStorage, StorageError};
        use std::io::Write;

        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "lupum-wal-crash-test-{}-{unique}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let build_policy_and_deps = || {
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(DeterministicLocalProvider::new(
                ValidatedName::new("local").unwrap(),
                "wal-local",
            )));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
            let policy = RoutingPolicy {
                version: PolicyVersion(1),
                targets: vec![RouteTarget {
                    route_id: ValidatedName::new("local-fast").unwrap(),
                    provider: ValidatedName::new("local").unwrap(),
                    model: ValidatedName::new("local-v1").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 100,
                    cost_out_micro_usd_per_1k: 200,
                    weight: 10,
                    enabled: true,
                }],
            };
            (policy, providers, verifiers)
        };

        // Phase 1: open fresh WAL, commit 2 messages via HTTP, bump durable epoch to 2.
        {
            let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
            let (policy, providers, verifiers) = build_policy_and_deps();
            let pipeline = ServicePipeline::open(
                GatewayConfig::default(),
                Arc::new(wal.clone()),
                policy,
                providers,
                verifiers,
            )
            .await
            .unwrap();
            let app = build_router(pipeline);

            for req_id in [1_u64, 2_u64] {
                let resp = app
                    .clone()
                    .oneshot(
                        Request::post("/v1/messages")
                            .header("content-type", "application/json")
                            .body(Body::from(
                                json!({
                                    "session_id": 77,
                                    "request_id": req_id,
                                    "messages": [{"role": "user", "content": format!("durable turn {req_id}")}]
                                })
                                .to_string(),
                            ))
                            .unwrap(),
                    )
                    .await
                    .unwrap();
                assert_eq!(resp.status(), StatusCode::OK);
            }
            assert_eq!(PartitionStorage::tail_offset(&wal), Offset(2));
            assert_eq!(
                PartitionStorage::fence_epoch(&mut wal, Epoch(2)).unwrap(),
                Epoch(2)
            );
        }

        // Phase 2: simulate mid-frame power loss by appending 19 torn trailing bytes to partition.wal.
        {
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .open(dir.join("partition.wal"))
                .unwrap();
            f.write_all(b"LOUPWAL2\xde\xad\xbe\xef\x00\x01\x02\x03\x04\x05\x06")
                .unwrap();
            f.sync_all().unwrap();
        }

        // Phase 3: reopen WAL; verify torn tail truncated, 2 records intact, epoch 1 fenced out,
        // and ServicePipeline::open fences leadership durably from Epoch(2) -> Epoch(3) before
        // committing new writes at Offset(2).
        {
            let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
            assert_eq!(wal.recovered_truncated_bytes(), 19);
            assert_eq!(PartitionStorage::durable_epoch(&wal), Epoch(2));
            assert_eq!(PartitionStorage::tail_offset(&wal), Offset(2));
            // (S3') durable fencing across restart: Epoch(1) must be rejected.
            let stale = PartitionStorage::fence_epoch(&mut wal, Epoch(1));
            assert!(matches!(
                stale,
                Err(StorageError::StaleEpoch {
                    presented: Epoch(1),
                    durable: Epoch(2),
                })
            ));

            let (policy, providers, verifiers) = build_policy_and_deps();
            let pipeline = ServicePipeline::open(
                GatewayConfig::default(),
                Arc::new(wal),
                policy,
                providers,
                verifiers,
            )
            .await
            .unwrap();
            let app = build_router(pipeline);

            // /healthz reflects automatically fenced epoch 3 and committed offset 2.
            let health = json_body(
                app.clone()
                    .oneshot(Request::get("/healthz").body(Body::empty()).unwrap())
                    .await
                    .unwrap(),
            )
            .await;
            assert_eq!(health["epoch"], 3);
            assert_eq!(health["committed_offset"], 2);

            // Commit a third message post-recovery -> must land at Offset(2) -> tail Offset(3).
            let post = app
                .clone()
                .oneshot(
                    Request::post("/v1/messages")
                        .header("content-type", "application/json")
                        .body(Body::from(
                            json!({
                                "session_id": 77,
                                "request_id": 3,
                                "messages": [{"role": "user", "content": "post-recovery turn"}]
                            })
                            .to_string(),
                        ))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(post.status(), StatusCode::OK);
            let post_json = json_body(post).await;
            assert_eq!(post_json["episode"]["log_offset"], 2);

            // GET /v1/log serves cold records [0, 1, 2] with preserved epochs [1, 1, 3].
            let log_resp = app
                .clone()
                .oneshot(
                    Request::get("/v1/log?from=0&limit=10")
                        .body(Body::empty())
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(log_resp.status(), StatusCode::OK);
            let log_json = json_body(log_resp).await;
            assert_eq!(log_json["count"], 3);
            assert_eq!(log_json["records"][0]["offset"], 0);
            assert_eq!(log_json["records"][0]["epoch"], 1);
            assert_eq!(log_json["records"][2]["offset"], 2);
            assert_eq!(log_json["records"][2]["epoch"], 3);

            // POST /v1/storage/compact reclaims offsets < 2 safely.
            let compact = app
                .clone()
                .oneshot(
                    Request::post("/v1/storage/compact")
                        .header("content-type", "application/json")
                        .body(Body::from(json!({ "up_to_offset": 2 }).to_string()))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(compact.status(), StatusCode::OK);
            let compact_json = json_body(compact).await;
            assert_eq!(compact_json["reclaimed_records"], 2);
        }

        // Phase 4: reopen after partial compaction and verify only Offset(2) remains on disk.
        let mut reopened = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(PartitionStorage::retention_floor(&reopened), Offset(2));
        assert_eq!(PartitionStorage::tail_offset(&reopened), Offset(3));
        assert_eq!(PartitionStorage::durable_epoch(&reopened), Epoch(3));
        let remaining = PartitionStorage::read_range(&reopened, Offset(2), 10).unwrap();
        assert_eq!(remaining.len(), 1);
        assert_eq!(remaining[0].offset, Offset(2));

        // Stale-epoch compaction is rejected atomically.
        let ckpt_full =
            PartitionStorage::durable_checkpoint(&reopened).expect("partial checkpoint");
        let stale_ckpt = loup::RecoverySnapshot {
            epoch: Epoch(2),
            retention_floor: Offset(3),
            ..ckpt_full.clone()
        };
        assert!(matches!(
            PartitionStorage::compact_below(&mut reopened, Epoch(2), Offset(3), stale_ckpt),
            Err(StorageError::StaleEpoch {
                presented: Epoch(2),
                durable: Epoch(3),
            })
        ));

        // Phase 5: compact all the way to tail_offset (Offset(3)), reopen, and verify
        // monotonic (S2) offset preservation AND durable dedup checkpoint preservation.
        let full_ckpt = loup::RecoverySnapshot {
            epoch: Epoch(3),
            retention_floor: Offset(2),
            committed_offset: Offset(3),
            ..ckpt_full
        };
        assert_eq!(
            PartitionStorage::compact_below(&mut reopened, Epoch(3), Offset(3), full_ckpt).unwrap(),
            1
        );
        drop(reopened);
        let after_full_compact = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(
            PartitionStorage::retention_floor(&after_full_compact),
            Offset(3)
        );
        assert_eq!(
            PartitionStorage::tail_offset(&after_full_compact),
            Offset(3)
        );
        assert_eq!(
            PartitionStorage::durable_epoch(&after_full_compact),
            Epoch(3)
        );

        let (policy, providers, verifiers) = build_policy_and_deps();
        let pipeline = ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(after_full_compact),
            policy,
            providers,
            verifiers,
        )
        .await
        .unwrap();
        assert_eq!(pipeline.metrics_snapshot().await.partition.epoch, Epoch(4));
        let app = build_router(pipeline);
        // Re-submitting already-committed (session 77, request 1) after full compaction + restart
        // is caught via durable checkpoint dedup (returns 409 DuplicateEpisodeEvicted, never duplicates).
        let duplicate = app
            .clone()
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 77,
                            "request_id": 1,
                            "messages": [{"role": "user", "content": "replay committed request"}]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(duplicate.status(), StatusCode::CONFLICT);

        // Fresh request (session 77, request 4) commits cleanly at monotonic Offset(3) because
        // checkpoint preserved session 77's exact dedup window rather than retiring it prematurely.
        let post4 = app
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 77,
                            "request_id": 4,
                            "messages": [{"role": "user", "content": "post-full-compact turn"}]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(post4.status(), StatusCode::OK);
        let post4_json = json_body(post4).await;
        assert_eq!(post4_json["episode"]["log_offset"], 3);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn file_wal_enforces_and_persists_workspace_cas_across_reopen_and_compaction() {
        use loup::{
            DedupWindow, DurableLogRecord, LeaseGeneration, LeaseToken, Offset, PartitionId,
            PartitionStorage, RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError,
            Tick, WorkspaceCasTransition, WorkspaceVersion,
        };
        use std::collections::BTreeMap;

        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "lupum-wal-cas-test-{}-{unique}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        {
            let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
            assert_eq!(
                PartitionStorage::fence_epoch(&mut wal, Epoch(1)).unwrap(),
                Epoch(1)
            );
            assert_eq!(
                PartitionStorage::workspace_version(&wal),
                WorkspaceVersion(0)
            );
            let lease = LeaseToken {
                epoch: Epoch(1),
                generation: LeaseGeneration(1),
                holder: SessionId(1),
                expires_at: Tick(50),
            };
            PartitionStorage::install_lease(&mut wal, Epoch(1), lease, Tick(1)).unwrap();

            // Protected CAS append without lease MUST fail with LeaseRejected.
            let bad = DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(0),
                epoch: Epoch(1),
                session: SessionId(1),
                request_id: RequestId(1),
                kind: RecordKind::PolicyUpdate,
                workspace_cas: Some(WorkspaceCasTransition {
                    expected: WorkspaceVersion(1),
                    next: WorkspaceVersion(2),
                }),
                payload: b"stale".to_vec(),
            };
            assert_eq!(
                PartitionStorage::append(&mut wal, Epoch(1), None, Tick(2), bad.clone()),
                Err(StorageError::LeaseRejected)
            );
            // Wrong expected CAS fails without advancing tail or version.
            assert!(matches!(
                PartitionStorage::append(&mut wal, Epoch(1), Some(lease), Tick(2), bad),
                Err(StorageError::WorkspaceVersionConflict {
                    expected: WorkspaceVersion(1),
                    actual: WorkspaceVersion(0),
                })
            ));
            assert_eq!(PartitionStorage::tail_offset(&wal), Offset(0));

            // Valid CAS 0 -> 1 and 1 -> 2 commit atomically under the installed lease.
            for idx in 0..2u64 {
                let rec = DurableLogRecord {
                    partition: PartitionId(0),
                    offset: Offset(idx),
                    epoch: Epoch(1),
                    session: SessionId(1),
                    request_id: RequestId(idx + 1),
                    kind: RecordKind::PolicyUpdate,
                    workspace_cas: Some(WorkspaceCasTransition {
                        expected: WorkspaceVersion(idx),
                        next: WorkspaceVersion(idx + 1),
                    }),
                    payload: format!("cas-{idx}").into_bytes(),
                };
                assert_eq!(
                    PartitionStorage::append(&mut wal, Epoch(1), Some(lease), Tick(3 + idx), rec)
                        .unwrap(),
                    Offset(idx)
                );
            }
            assert_eq!(
                PartitionStorage::workspace_version(&wal),
                WorkspaceVersion(2)
            );
        }

        let mk_ckpt = |floor: Offset| {
            let mut win = DedupWindow::new(1_024).unwrap();
            win.record(RequestId(1), Offset(0));
            win.record(RequestId(2), Offset(1));
            let mut dedup_sessions = BTreeMap::new();
            dedup_sessions.insert(SessionId(1), win);
            RecoverySnapshot {
                partition: PartitionId(0),
                epoch: Epoch(1),
                retention_floor: floor,
                committed_offset: Offset(2),
                workspace_version: WorkspaceVersion(2),
                dedup_sessions,
                retired_session_floor: None,
            }
        };

        // Reopen without compaction: workspace_version replays to 2 from WAL frames.
        let mut reopened = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(
            PartitionStorage::workspace_version(&reopened),
            WorkspaceVersion(2)
        );
        // Compact below Offset(1) (dropping CAS 0 -> 1, retaining CAS 1 -> 2), then reopen.
        assert_eq!(
            PartitionStorage::compact_below(&mut reopened, Epoch(1), Offset(1), mk_ckpt(Offset(0)))
                .unwrap(),
            1
        );
        drop(reopened);

        let mut after_partial = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(
            PartitionStorage::workspace_version(&after_partial),
            WorkspaceVersion(2)
        );
        // Full compaction to tail persists WorkspaceVersion(2) and checkpoint across reopen.
        assert_eq!(
            PartitionStorage::compact_below(
                &mut after_partial,
                Epoch(1),
                Offset(2),
                mk_ckpt(Offset(1))
            )
            .unwrap(),
            1
        );
        drop(after_partial);

        let after_full = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(
            PartitionStorage::workspace_version(&after_full),
            WorkspaceVersion(2)
        );
        assert_eq!(PartitionStorage::retention_floor(&after_full), Offset(2));
        assert_eq!(PartitionStorage::tail_offset(&after_full), Offset(2));
        assert_eq!(
            PartitionStorage::durable_checkpoint(&after_full)
                .expect("durable checkpoint")
                .workspace_version,
            WorkspaceVersion(2)
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn file_wal_enforces_partition_identity_and_suffix_cas_checkpoint_validation() {
        use loup::{
            DedupWindow, DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
            PartitionStorage, RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError,
            Tick, WorkspaceCasTransition, WorkspaceVersion,
        };
        use std::collections::BTreeMap;

        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "lupum-wal-partition-test-{}-{unique}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let mut leader1 = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        assert_eq!(
            PartitionStorage::fence_epoch(&mut leader1, Epoch(1)).unwrap(),
            Epoch(1)
        );
        let mut leader2 = leader1.clone();
        let lease1 = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(1),
            expires_at: Tick(50),
        };
        PartitionStorage::install_lease(&mut leader1, Epoch(1), lease1, Tick(1)).unwrap();

        // Cross-partition append MUST fail with PartitionMismatch without advancing tail or CAS.
        let wrong_partition = DurableLogRecord {
            partition: PartitionId(7),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(1),
            kind: RecordKind::PolicyUpdate,
            workspace_cas: Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(0),
                next: WorkspaceVersion(1),
            }),
            payload: b"wrong-partition".to_vec(),
        };
        assert_eq!(
            PartitionStorage::append(
                &mut leader1,
                Epoch(1),
                Some(lease1),
                Tick(2),
                wrong_partition
            ),
            Err(StorageError::PartitionMismatch {
                expected: PartitionId(0),
                observed: PartitionId(7),
            })
        );
        assert_eq!(PartitionStorage::tail_offset(&leader1), Offset(0));
        assert_eq!(
            PartitionStorage::workspace_version(&leader1),
            WorkspaceVersion(0)
        );

        for idx in 0..2u64 {
            let rec = DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(idx),
                epoch: Epoch(1),
                session: SessionId(1),
                request_id: RequestId(idx + 1),
                kind: RecordKind::PolicyUpdate,
                workspace_cas: Some(WorkspaceCasTransition {
                    expected: WorkspaceVersion(idx),
                    next: WorkspaceVersion(idx + 1),
                }),
                payload: format!("rec-{idx}").into_bytes(),
            };
            assert_eq!(
                PartitionStorage::append(&mut leader1, Epoch(1), Some(lease1), Tick(3 + idx), rec)
                    .unwrap(),
                Offset(idx)
            );
        }

        // Owned read_range snapshot taken before compaction remains intact after compaction.
        let owned_before = PartitionStorage::read_range(&leader1, Offset(0), 2).unwrap();
        assert_eq!(owned_before.len(), 2);

        // Leader 2 fences to Epoch(2).
        assert_eq!(
            PartitionStorage::fence_epoch(&mut leader2, Epoch(2)).unwrap(),
            Epoch(2)
        );

        let mut win1 = DedupWindow::new(1_024).unwrap();
        win1.record(RequestId(1), Offset(0));
        let mut dedup_one = BTreeMap::new();
        dedup_one.insert(SessionId(1), win1);

        // Forged checkpoint with wrong workspace_version (0 instead of 1) must be rejected.
        let forged_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(2),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: dedup_one.clone(),
            retired_session_floor: None,
        };
        assert!(matches!(
            PartitionStorage::compact_below(&mut leader2, Epoch(2), Offset(1), forged_ckpt),
            Err(StorageError::InvalidCheckpoint)
        ));

        // Exact-replay valid checkpoint compacts cleanly; subsequent reads below floor return Compacted.
        let valid_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(2),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(1),
            dedup_sessions: dedup_one,
            retired_session_floor: None,
        };
        assert_eq!(
            PartitionStorage::compact_below(&mut leader2, Epoch(2), Offset(1), valid_ckpt).unwrap(),
            1
        );
        assert_eq!(PartitionStorage::retention_floor(&leader2), Offset(1));
        assert_eq!(
            PartitionStorage::read_range(&leader1, Offset(0), 1),
            Err(StorageError::Compacted {
                requested: Offset(0),
                floor: Offset(1),
            })
        );
        assert_eq!(owned_before[0].payload, b"rec-0");

        let _ = std::fs::remove_dir_all(&dir);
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
        ) -> crate::provider::ProviderFuture<'a, loup::ChatResponse> {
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
            GatewayFileConfig::from_json_slice(&serde_json::to_vec(&bad_policy_ver).unwrap())
                .unwrap();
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
            GatewayFileConfig::from_json_slice(&serde_json::to_vec(&empty_wal_dir).unwrap())
                .unwrap();
        assert!(matches!(
            parsed.build_pipeline(),
            Err(ConfigError::Validation(_))
        ));
    }

    /// Without stage traces measured after the durable append, which a WAL frame cannot carry.
    fn without_post_commit_stages(mut ep: loup::EpisodeRecord) -> loup::EpisodeRecord {
        ep.stages.retain(|s| {
            !matches!(
                s.stage,
                loup::PipelineStage::LogAppend | loup::PipelineStage::Record
            )
        });
        ep
    }

    #[tokio::test]
    async fn file_wal_restart_rehydrates_episodes_cohort_evidence_and_dedup_replays() {
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "lupum-wal-rehydrate-{}-{unique}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let config = GatewayConfig {
            max_retained_episodes: 3,
            ..GatewayConfig::default()
        };
        let open = |config: GatewayConfig| {
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(DeterministicLocalProvider::new(
                ValidatedName::new("local").unwrap(),
                "rehydrate",
            )));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
            let route = |id: &str, weight: u32| RouteTarget {
                route_id: ValidatedName::new(id).unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new(id).unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 10,
                cost_out_micro_usd_per_1k: 20,
                weight,
                enabled: true,
            };
            let policy = RoutingPolicy {
                version: PolicyVersion(1),
                targets: vec![route("route-a", 1), route("route-b", 1)],
            };
            let wal = FilePartitionStorage::open(&dir, config.partition.max_record_bytes).unwrap();
            ServicePipeline::open_file_wal(config, wal, policy, providers, verifiers).unwrap()
        };
        let request = |request_id: u64| ChatRequest {
            session: loup::SessionId(41),
            request_id: loup::RequestId(request_id),
            route_hint: None,
            messages: vec![loup::ModelMessage::new(
                loup::Role::User,
                format!("rehydrate turn {request_id}"),
            )],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: request_id,
            task_group: Some(ValidatedName::new("g1").unwrap()),
            prompt_tokens_upper_bound: None,
        };

        // Phase 1: commit four episodes; the cache retains the newest three.
        let (before, proposal_before) = {
            let pipeline = open(config.clone());
            for request_id in 1..=4 {
                let outcome = pipeline
                    .execute_message(request(request_id), &[])
                    .await
                    .unwrap();
                assert_eq!(outcome.episode.episode_id.get(), request_id);
                assert_eq!(outcome.episode.log_offset.get(), request_id - 1);
            }
            let before = pipeline.list_episodes(10);
            assert_eq!(before.len(), 3);
            let proposal = pipeline.evaluate_optimizer(false).unwrap().proposal;
            (before, proposal)
        };

        // Phase 2: restart. Cache, cohort evidence, and idempotent replay survive.
        let pipeline = open(config.clone());
        let after = pipeline.list_episodes(10);
        assert_eq!(
            after,
            before
                .iter()
                .cloned()
                .map(without_post_commit_stages)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            pipeline.evaluate_optimizer(false).unwrap().proposal,
            proposal_before
        );
        let replay = pipeline.execute_message(request(4), &[]).await.unwrap();
        assert!(replay.deduplicated);
        assert_eq!(replay.episode, after[2]);
        // Request 1 fell outside the retained window before and after restart.
        assert!(matches!(
            pipeline.execute_message(request(1), &[]).await,
            Err(PipelineError::DuplicateEpisodeEvicted { offset }) if offset.get() == 0
        ));
        let fresh = pipeline.execute_message(request(5), &[]).await.unwrap();
        assert!(!fresh.deduplicated);
        assert_eq!(fresh.episode.episode_id.get(), 5);
        assert_eq!(fresh.episode.log_offset.get(), 4);
        drop(pipeline);

        // Phase 3: shrinking the record bound below committed frames refuses to open instead of
        // truncating them as a torn tail; the original bound still recovers every record.
        let tight_partition = loup::PartitionConfig {
            max_record_bytes: 320,
            ..config.partition
        };
        assert!(matches!(
            FilePartitionStorage::open(&dir, tight_partition.max_record_bytes),
            Err(WalOpenError::RecordExceedsLimit { offset, max_record_bytes: 320, .. })
                if offset.get() == 0
        ));
        let reopened = open(config.clone());
        assert_eq!(reopened.list_episodes(10).len(), 3);
        drop(reopened);
        let _ = std::fs::remove_dir_all(&dir);

        // Phase 4: under a bound too small for the episode body the request still commits (body
        // elided) and simply is not rehydrated after restart.
        let tight = GatewayConfig {
            partition: tight_partition,
            ..config.clone()
        };
        {
            let pipeline = open(tight.clone());
            let outcome = pipeline.execute_message(request(1), &[]).await.unwrap();
            assert_eq!(outcome.episode.log_offset.get(), 0);
            assert_eq!(pipeline.list_episodes(10).len(), 1);
        }
        let pipeline = open(tight);
        assert!(pipeline.list_episodes(10).is_empty());
        assert!(matches!(
            pipeline.execute_message(request(1), &[]).await,
            Err(PipelineError::DuplicateEpisodeEvicted { offset }) if offset.get() == 0
        ));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn file_wal_detects_external_length_drift_and_refuses_torn_append() {
        use loup::{
            DurableLogRecord, Offset, PartitionId, PartitionStorage, RecordKind, StorageError,
        };
        use std::io::Write;

        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "lupum-wal-drift-test-{}-{unique}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        PartitionStorage::fence_epoch(&mut wal, Epoch(1)).unwrap();

        // Simulate external torn bytes appearing on disk before an append.
        {
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .open(dir.join("partition.wal"))
                .unwrap();
            f.write_all(b"torn-junk").unwrap();
            f.sync_all().unwrap();
        }
        let rec = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(0),
            epoch: Epoch(1),
            session: loup::SessionId(1),
            request_id: loup::RequestId(1),
            kind: RecordKind::ModelRequest,
            workspace_cas: None,
            payload: b"ok".to_vec(),
        };
        assert_eq!(
            PartitionStorage::append(&mut wal, Epoch(1), None, loup::Tick(1), rec),
            Err(StorageError::IoFailure)
        );
        assert_eq!(PartitionStorage::tail_offset(&wal), Offset(0));

        let _ = std::fs::remove_dir_all(&dir);
    }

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
}
