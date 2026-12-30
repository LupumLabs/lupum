//! Storage recovery, epoch fencing, compaction pass-gap accounting, historical WAL
//! compatibility, and monotonic session request-ID allocator invariants.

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

/// Storage recovery, routing, fencing, cancellation, and OpenAPI schema regression suite:
/// 1. Weighted routing distribution across multiple fresh auto-ID sessions.
/// 2. Online recovery merging without duplicate episodes, optimizer breakage, or provenance loss.
/// 3. Cancellation during `fence_epoch` + transient post-fence metadata error followed by recovery.
/// 4. External writer serialization vs autopilot reservation on the same session.
/// 5. Cancellation arriving during the ONLY/FINAL verifier -> reconciled to Cancelled (not Ready).
/// 6. Aborting after a measured provider response during paused verification settles without retention.
/// 7. Many rejected fresh-session requests leave zero allocator growth.
/// 8. Wolfgang `mask_sensitive=true, mask_responses=false` on failed turn 1 containing a secret -> turn 2 retry succeeds.
/// 9. OpenAPI schema validation for `PostAutopilotReconcileRequest` and nullable `PostAutopilotResponse`.
#[tokio::test]
async fn recovery_routing_fencing_cancellation_and_schema_contracts() {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
    use tokio::sync::Notify;

    use maximus::loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, Offset, PolicyVersion,
        RecoverySnapshot, RouteTarget, RoutingPolicy, SessionId, StorageError, Tick, TokenUsage,
        ValidatedName, VerifierSignal, WorkspaceVersion,
    };
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderError, ProviderFuture,
        ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{RlvrVerifier, VerifierFuture, VerifierRegistry};
    use maximus::{GatewayConfig, ServicePipeline, WolfgangConfig};

    // 1. Weighted routing across 30 fresh auto-ID sessions hits BOTH local-fast (20) and local-deep (10).
    let w_pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let w_app = build_router(w_pipeline);
    let mut route_counts: BTreeMap<String, usize> = BTreeMap::new();
    for i in 0..30 {
        let resp = w_app
            .clone()
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({ "prompt": format!("weighted session {i}") }).to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let body = json_body(resp).await;
        let rid = body["episode"]["route_id"].as_str().unwrap().to_owned();
        *route_counts.entry(rid).or_default() += 1;
    }
    assert!(
        route_counts.get("local-fast").copied().unwrap_or(0) > 0
            && route_counts.get("local-deep").copied().unwrap_or(0) > 0,
        "fresh auto-ID sessions must distribute across weighted routes, got: {route_counts:?}"
    );

    // 2 & 3. Storage double supporting suspended append, suspended fence_epoch, and transient retention_floor failure.
    struct FenceTestStorage {
        inner: MemoryPartitionStorage,
        block_append: Arc<AtomicBool>,
        entered_append: Arc<Notify>,
        release_append: Arc<Notify>,
        block_fence: Arc<AtomicBool>,
        entered_fence: Arc<Notify>,
        release_fence: Arc<Notify>,
        fail_retention_floor_once: Arc<AtomicBool>,
    }
    impl AsyncPartitionStorage for FenceTestStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            if self.fail_retention_floor_once.swap(false, Ordering::SeqCst) {
                return Box::pin(async { Err(StorageError::IoFailure) });
            }
            self.inner.retention_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            if self.block_fence.load(Ordering::SeqCst) {
                let entered = Arc::clone(&self.entered_fence);
                let release = Arc::clone(&self.release_fence);
                Box::pin(async move {
                    entered.notify_one();
                    release.notified().await;
                    self.inner.fence_epoch(new_epoch).await
                })
            } else {
                self.inner.fence_epoch(new_epoch)
            }
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            if self.block_append.load(Ordering::SeqCst) {
                let entered = Arc::clone(&self.entered_append);
                let release = Arc::clone(&self.release_append);
                Box::pin(async move {
                    entered.notify_one();
                    release.notified().await;
                    self.inner
                        .append(expected_epoch, required_lease, commit_tick, record)
                        .await
                })
            } else {
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
            }
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let f_block_append = Arc::new(AtomicBool::new(false));
    let f_entered_append = Arc::new(Notify::new());
    let f_release_append = Arc::new(Notify::new());
    let f_block_fence = Arc::new(AtomicBool::new(false));
    let f_entered_fence = Arc::new(Notify::new());
    let f_release_fence = Arc::new(Notify::new());
    let f_fail_ret_once = Arc::new(AtomicBool::new(false));

    let f_cfg = GatewayConfig::default();
    let f_storage: Arc<dyn AsyncPartitionStorage> = Arc::new(FenceTestStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), f_cfg.partition.max_record_bytes),
        block_append: Arc::clone(&f_block_append),
        entered_append: Arc::clone(&f_entered_append),
        release_append: Arc::clone(&f_release_append),
        block_fence: Arc::clone(&f_block_fence),
        entered_fence: Arc::clone(&f_entered_fence),
        release_fence: Arc::clone(&f_release_fence),
        fail_retention_floor_once: Arc::clone(&f_fail_ret_once),
    });
    let mut f_providers = ProviderRegistry::new();
    f_providers.register(Arc::new(
        maximus::provider::DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "f-local",
        ),
    ));
    let mut f_verifiers = VerifierRegistry::new();
    f_verifiers.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let f_policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("f-route").unwrap(),
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("f-model").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 100,
            weight: 10,
            enabled: true,
        }],
    };
    let f_pipeline = ServicePipeline::open(f_cfg, f_storage, f_policy, f_providers, f_verifiers)
        .await
        .unwrap();
    let f_app = build_router(f_pipeline.clone());

    // Commit episode 1 cleanly before triggering an indeterminate append.
    let ep1 = f_app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 970,
                        "request_id": 1,
                        "task_group": "rec-opt",
                        "prompt": "first committed episode"
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(ep1.status(), StatusCode::OK);

    // Abort a second write while append is suspended.
    f_block_append.store(true, Ordering::SeqCst);
    let f_app_ab = f_app.clone();
    let ab_task = tokio::spawn(async move {
        f_app_ab
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 970,
                            "request_id": 2,
                            "task_group": "rec-opt",
                            "prompt": "aborted during append"
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
    });
    f_entered_append.notified().await;
    ab_task.abort();
    let _ = ab_task.await;
    f_block_append.store(false, Ordering::SeqCst);
    f_release_append.notify_waiters();

    // 3a. Cancel recovery while fence_epoch is suspended -> core must NOT stay stuck in FencingPending!
    f_block_fence.store(true, Ordering::SeqCst);
    let p_fence_ab = f_pipeline.clone();
    let fence_ab_task =
        tokio::spawn(async move { p_fence_ab.recover_indeterminate_partition().await });
    f_entered_fence.notified().await;
    fence_ab_task.abort();
    let _ = fence_ab_task.await;
    f_block_fence.store(false, Ordering::SeqCst);
    f_release_fence.notify_waiters();

    // 3b. Next recovery hits a transient post-fence read error on retention_floor -> settles cleanly!
    f_fail_ret_once.store(true, Ordering::SeqCst);
    assert!(f_pipeline.recover_indeterminate_partition().await.is_err());

    // 3c. Subsequent recovery succeeds cleanly, advances epoch, and writes resume!
    let recovered_ep = f_pipeline.recover_indeterminate_partition().await.unwrap();
    assert!(recovered_ep.get() >= 3);

    // 2. Verify NO duplicate episodes, optimizer evaluation succeeds, and dedup replay works!
    let retained = f_pipeline.list_episodes(100);
    let unique_ids: BTreeSet<u64> = retained.iter().map(|e| e.episode_id.get()).collect();
    assert_eq!(
        retained.len(),
        unique_ids.len(),
        "recovery must never duplicate already-cached episodes"
    );
    assert_eq!(retained.len(), 1);
    assert!(f_pipeline.evaluate_optimizer(false).is_ok());

    let replay_ep1 = f_app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 970,
                        "request_id": 1,
                        "prompt": "first committed episode"
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(replay_ep1.status(), StatusCode::OK);
    assert_eq!(json_body(replay_ep1).await["deduplicated"], true);

    // 4, 5, 6. External writer serialization + cancel during final verifier + abort during verifier after measured provider.
    struct ControllableProvider {
        measured: Arc<AtomicBool>,
        pause: Arc<AtomicBool>,
        entered: Arc<Notify>,
        release: Arc<Notify>,
        fail_err: Arc<AtomicBool>,
        calls: Arc<AtomicU32>,
        reply_with_secret_on_call_1: bool,
        seen_prompts: Arc<std::sync::Mutex<Vec<String>>>,
    }
    impl ModelProvider for ControllableProvider {
        fn name(&self) -> &str {
            "ctrl-prov"
        }
        fn reach(&self) -> maximus::Reach {
            maximus::Reach::Local
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            req: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let model = target.model.clone();
            let provider = target.provider.clone();
            let _ = req;
            Box::pin(async move {
                Ok(ChatResponse {
                    provider,
                    model,
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 5,
                        cached_tokens: 0,
                    },
                    latency_us: 50,
                })
            })
        }
        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            req: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            let measured = self.measured.load(Ordering::SeqCst);
            let pause = self.pause.load(Ordering::SeqCst);
            let fail_err = self.fail_err.load(Ordering::SeqCst);
            let entered = Arc::clone(&self.entered);
            let release = Arc::clone(&self.release);
            let call_num = self.calls.fetch_add(1, Ordering::SeqCst) + 1;
            let secret_mode = self.reply_with_secret_on_call_1;
            let joined = req
                .messages
                .iter()
                .map(|m| m.content.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            self.seen_prompts.lock().unwrap().push(joined);
            let model = target.model.clone();
            let provider = target.provider.clone();
            Box::pin(async move {
                if pause {
                    entered.notify_one();
                    release.notified().await;
                }
                if fail_err {
                    return Err(ProviderError::Rejected {
                        provider: "ctrl-prov".into(),
                        detail: "injected rejection".into(),
                    });
                }
                let content = if secret_mode && call_num == 1 {
                    "draft leak sk-proj-1234567890abcdefghijklmnop".to_owned()
                } else {
                    format!("ctrl-reply-{call_num}")
                };
                Ok(ProviderCompletion {
                    response: ChatResponse {
                        provider,
                        model,
                        content,
                        usage: TokenUsage {
                            prompt_tokens: 10,
                            completion_tokens: 5,
                            cached_tokens: 0,
                        },
                        latency_us: 50,
                    },
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: measured,
                })
            })
        }
    }

    struct PausingVerifier {
        id: ValidatedName,
        pass: Arc<AtomicBool>,
        pause: Arc<AtomicBool>,
        entered: Arc<Notify>,
        release: Arc<Notify>,
    }
    impl RlvrVerifier for PausingVerifier {
        fn id(&self) -> &ValidatedName {
            &self.id
        }
        fn verify<'a>(
            &'a self,
            _req: &'a ChatRequest,
            _resp: &'a ChatResponse,
        ) -> VerifierFuture<'a> {
            let id = self.id.clone();
            let pass = self.pass.load(Ordering::SeqCst);
            let pause = self.pause.load(Ordering::SeqCst);
            let entered = Arc::clone(&self.entered);
            let release = Arc::clone(&self.release);
            Box::pin(async move {
                if pause {
                    entered.notify_one();
                    release.notified().await;
                }
                VerifierSignal::new(
                    id,
                    pass,
                    if pass { 10_000 } else { 0 },
                    1,
                    if pass { "ok" } else { "fail" },
                )
            })
        }
    }

    let c_measured = Arc::new(AtomicBool::new(true));
    let c_pause_prov = Arc::new(AtomicBool::new(false));
    let c_entered_prov = Arc::new(Notify::new());
    let c_release_prov = Arc::new(Notify::new());
    let c_fail_err = Arc::new(AtomicBool::new(false));
    let c_calls = Arc::new(AtomicU32::new(0));
    let c_seen = Arc::new(std::sync::Mutex::new(Vec::new()));
    let v_pass = Arc::new(AtomicBool::new(false));
    let v_pause = Arc::new(AtomicBool::new(false));
    let v_entered = Arc::new(Notify::new());
    let v_release = Arc::new(Notify::new());

    let c_cfg = GatewayConfig::default();
    let c_storage = MemoryPartitionStorage::new(Epoch(0), c_cfg.partition.max_record_bytes);
    let mut c_providers = ProviderRegistry::new();
    c_providers.register(Arc::new(ControllableProvider {
        measured: Arc::clone(&c_measured),
        pause: Arc::clone(&c_pause_prov),
        entered: Arc::clone(&c_entered_prov),
        release: Arc::clone(&c_release_prov),
        fail_err: Arc::clone(&c_fail_err),
        calls: Arc::clone(&c_calls),
        reply_with_secret_on_call_1: false,
        seen_prompts: Arc::clone(&c_seen),
    }));
    let mut c_verifiers = VerifierRegistry::new();
    c_verifiers.register(Arc::new(PausingVerifier {
        id: ValidatedName::new("pause-v").unwrap(),
        pass: Arc::clone(&v_pass),
        pause: Arc::clone(&v_pause),
        entered: Arc::clone(&v_entered),
        release: Arc::clone(&v_release),
    }));
    let c_policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("c-route").unwrap(),
            provider: ValidatedName::new("ctrl-prov").unwrap(),
            model: ValidatedName::new("c-model").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 100,
            weight: 10,
            enabled: true,
        }],
    };
    let c_pipeline =
        ServicePipeline::open_memory(c_cfg, c_storage, c_policy, c_providers, c_verifiers).unwrap();
    let c_app = build_router(c_pipeline.clone());

    // 4. Paused external writer for session 971 req 1 blocks concurrent autopilot reservation on session 971!
    c_pause_prov.store(true, Ordering::SeqCst);
    v_pass.store(true, Ordering::SeqCst);
    let ext_app = c_app.clone();
    let ext_task = tokio::spawn(async move {
        ext_app
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 971,
                            "request_id": 1,
                            "prompt": "paused external write",
                            "verifiers": ["pause-v"]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap()
    });
    c_entered_prov.notified().await;

    let auto_conflict = c_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 971,
                        "first_request_id": 0,
                        "goal": "must not reserve while external writer is in flight",
                        "verifiers": ["pause-v"]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(auto_conflict.status(), StatusCode::BAD_REQUEST);
    let auto_conflict_body = json_body(auto_conflict).await;
    assert_eq!(auto_conflict_body["error"], "routing_or_autopilot_error");

    c_pause_prov.store(false, Ordering::SeqCst);
    c_release_prov.notify_waiters();
    assert_eq!(ext_task.await.unwrap().status(), StatusCode::OK);

    // 5. Cancel arriving during the ONLY/FINAL verifier on an unmeasured failing turn ->
    // MUST enter AwaitingBillingSettlement(cancelled=true), and reconcile MUST NOT return Ready!
    c_measured.store(false, Ordering::SeqCst);
    v_pass.store(false, Ordering::SeqCst);
    v_pause.store(true, Ordering::SeqCst);
    let cancel_app = c_app.clone();
    let cancel_run_task = tokio::spawn(async move {
        cancel_app
            .oneshot(
                Request::post("/v1/autopilot/runs")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 972,
                            "first_request_id": 1,
                            "max_turns": 3,
                            "goal": "cancel during final verifier",
                            "verifiers": ["pause-v"]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap()
    });
    v_entered.notified().await;

    let cancel_resp = c_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs/972/cancel")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(cancel_resp.status(), StatusCode::OK);
    assert_eq!(json_body(cancel_resp).await["cancelled"], true);

    v_pause.store(false, Ordering::SeqCst);
    v_release.notify_waiters();
    let cancel_run_resp = cancel_run_task.await.unwrap();
    assert_eq!(cancel_run_resp.status(), StatusCode::OK);
    let cancel_run_body = json_body(cancel_run_resp).await;
    assert_eq!(cancel_run_body["state"], "awaiting_billing_settlement");
    assert_eq!(
        cancel_run_body["cancelled"], true,
        "cancellation during final verifier must record cancelled=true: {cancel_run_body}"
    );
    let cancel_attempt = cancel_run_body["pending_billing_attempt_ids"]["1"]
        .as_str()
        .unwrap()
        .to_owned();

    let rec_cancelled = c_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs/972/reconcile")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "request_id": 1,
                        "attempt_id": cancel_attempt,
                        "measured_tokens": 15,
                        "measured_cost_micro_usd": 15,
                        "resume": true
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(rec_cancelled.status(), StatusCode::OK);
    let rec_c_body = json_body(rec_cancelled).await;
    assert_eq!(rec_c_body["state"], "halted");
    assert_eq!(rec_c_body["resumable"], false);
    assert_eq!(rec_c_body["session_released"], true);
    assert!(rec_c_body.get("resumed_run").is_none());

    // 6. Abort during paused verifier AFTER measured provider response -> settles directly & releases session!
    c_measured.store(true, Ordering::SeqCst);
    v_pass.store(true, Ordering::SeqCst);
    v_pause.store(true, Ordering::SeqCst);
    let ab_meas_app = c_app.clone();
    let ab_meas_task = tokio::spawn(async move {
        ab_meas_app
            .oneshot(
                Request::post("/v1/autopilot/runs")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "session_id": 973,
                            "first_request_id": 1,
                            "goal": "abort after measured provider during verifier",
                            "verifiers": ["pause-v"]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
    });
    v_entered.notified().await;
    ab_meas_task.abort();
    let _ = ab_meas_task.await;
    v_pause.store(false, Ordering::SeqCst);
    v_release.notify_waiters();

    assert!(
        c_pipeline.list_pending_billing_sessions().is_empty(),
        "abort after measured provider completion must settle AccountedSpend and NOT retain pending session"
    );
    let reuse_973 = c_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 973,
                        "goal": "immediately reusable after measured abort",
                        "verifiers": ["pause-v"]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(reuse_973.status(), StatusCode::OK);
    let reuse_973_body = json_body(reuse_973).await;
    assert_eq!(reuse_973_body["state"], "completed");

    // 7. Many rejected requests with distinct fresh sessions leave ZERO allocator growth!
    let base_tracked = c_pipeline.allocator_tracked_sessions();
    c_fail_err.store(true, Ordering::SeqCst);
    for sid in 50_000u64..50_100u64 {
        // Half fail input validation (unknown route), half fail provider dispatch after allocation.
        let payload = if sid % 2 == 0 {
            json!({ "session_id": sid, "route_hint": "nonexistent-route", "prompt": "reject" })
        } else {
            json!({ "session_id": sid, "prompt": "provider rejects after allocation" })
        };
        let r = c_app
            .clone()
            .oneshot(
                Request::post("/v1/messages")
                    .header("content-type", "application/json")
                    .body(Body::from(payload.to_string()))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert!(!r.status().is_success());
    }
    c_fail_err.store(false, Ordering::SeqCst);
    assert_eq!(
        c_pipeline.allocator_tracked_sessions(),
        base_tracked,
        "rejected fresh-session requests must never grow SessionRequestAllocator"
    );

    // 8. Wolfgang mask_sensitive=true, mask_responses=false with secret in failed turn 1 ->
    // retry turn 2 must NOT fail bind_turn_reservation!
    let wg_calls = Arc::new(AtomicU32::new(0));
    let wg_seen = Arc::new(std::sync::Mutex::new(Vec::new()));
    let wg_cfg = GatewayConfig {
        wolfgang: Some(WolfgangConfig {
            mask_sensitive: true,
            mask_responses: false,
            ..WolfgangConfig::audit_preset()
        }),
        ..Default::default()
    };
    let wg_storage = MemoryPartitionStorage::new(Epoch(0), wg_cfg.partition.max_record_bytes);
    let mut wg_providers = ProviderRegistry::new();
    wg_providers.register(Arc::new(ControllableProvider {
        measured: Arc::new(AtomicBool::new(true)),
        pause: Arc::new(AtomicBool::new(false)),
        entered: Arc::new(Notify::new()),
        release: Arc::new(Notify::new()),
        fail_err: Arc::new(AtomicBool::new(false)),
        calls: Arc::clone(&wg_calls),
        reply_with_secret_on_call_1: true,
        seen_prompts: Arc::clone(&wg_seen),
    }));
    let mut wg_verifiers = VerifierRegistry::new();
    wg_verifiers.register(Arc::new(maximus::verifier::ContainsTokenVerifier::new(
        ValidatedName::new("need-turn-2").unwrap(),
        "ctrl-reply-2",
    )));
    let wg_policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("w-route").unwrap(),
            provider: ValidatedName::new("ctrl-prov").unwrap(),
            model: ValidatedName::new("w-model").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 100,
            weight: 10,
            enabled: true,
        }],
    };
    let wg_pipeline =
        ServicePipeline::open_memory(wg_cfg, wg_storage, wg_policy, wg_providers, wg_verifiers)
            .unwrap();
    let wg_app = build_router(wg_pipeline);

    let retry_resp = wg_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 974,
                        "max_turns": 3,
                        "goal": "produce ctrl-reply-2",
                        "verifiers": ["need-turn-2"]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(retry_resp.status(), StatusCode::OK);
    let retry_body = json_body(retry_resp).await;
    assert_eq!(retry_body["state"], "completed");
    assert_eq!(retry_body["turns_executed"], 2);
    let prompts = wg_seen.lock().unwrap().clone();
    assert_eq!(prompts.len(), 2);
    assert!(
        !prompts[1].contains("sk-proj-1234567890abcdefghijklmnop"),
        "turn 2 retry history must have masked the secret from turn 1: {}",
        prompts[1]
    );

    // 9. Validate OpenAPI schemas against actual responses & rejected reconcile request.
    let oa_resp = wg_app
        .clone()
        .oneshot(
            Request::get("/v1/openapi.json")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    let oa = json_body(oa_resp).await;
    let rec_req_schema = &oa["components"]["schemas"]["PostAutopilotReconcileRequest"];
    assert!(
        rec_req_schema["anyOf"].is_array(),
        "PostAutopilotReconcileRequest must constrain required token fields via anyOf: {rec_req_schema}"
    );
    // Handler rejects body with only request_id + attempt_id + measured_cost_micro_usd (matching schema!).
    let missing_toks = wg_app
        .clone()
        .oneshot(
            Request::post("/v1/autopilot/runs/974/reconcile")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "request_id": 1,
                        "attempt_id": "p0-e1-g1-s974-r1",
                        "measured_cost_micro_usd": 10
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(missing_toks.status(), StatusCode::BAD_REQUEST);

    // Actual completed PostAutopilotResponse (`unresolved_spend_request_id: null`) conforms to nullable OpenAPI types.
    let ap_resp_schema = &oa["components"]["schemas"]["PostAutopilotResponse"];
    assert_eq!(
        ap_resp_schema["properties"]["unresolved_spend_request_id"]["type"],
        json!(["integer", "null"])
    );
    assert_eq!(
        ap_resp_schema["properties"]["final_reply"]["type"],
        json!(["string", "null"])
    );
    assert!(retry_body["unresolved_spend_request_id"].is_null());
    assert!(retry_body["final_reply"].is_string());
    // Verify OpenAPI mutation routes advertise operation-specific request schemas with
    // required: true, additionalProperties: false, and optional expected_policy_version.
    for (route, method, schema_name) in [
        ("/v1/routes", "post", "CreateRouteRequest"),
        ("/v1/routes/{route_id}", "patch", "RoutePatchRequest"),
        ("/v1/optimizer/evaluate", "post", "OptimizerEvaluateRequest"),
        ("/v1/optimizer/rollback", "post", "PolicyRollbackRequest"),
        ("/v1/rollouts", "post", "PostRolloutsRequest"),
        ("/v1/evals/run", "post", "EvalSuiteRequest"),
        (
            "/v1/marcellus/rlvr/run",
            "post",
            "PostMarcellusRlvrRunRequest",
        ),
        ("/v1/helena/rlvr/run", "post", "PostHelenaRlvrRunRequest"),
        ("/v1/ethos/rlvr/run", "post", "PostEthosRlvrRunRequest"),
        ("/v1/mary/rlvr/run", "post", "PostMaryRlvrRunRequest"),
    ] {
        let req_body = &oa["paths"][route][method]["requestBody"];
        assert_eq!(
            req_body["required"], true,
            "mutation route {method} {route} must mark requestBody required"
        );
        assert_eq!(
            req_body["content"]["application/json"]["schema"]["$ref"],
            format!("#/components/schemas/{schema_name}"),
            "mutation route {method} {route} must reference operation-specific schema {schema_name}"
        );
        let schema = &oa["components"]["schemas"][schema_name];
        assert_eq!(schema["additionalProperties"], false);
        assert!(
            schema["properties"]
                .get("expected_policy_version")
                .is_some()
        );
    }
    // Verify POST /v1/routes rejects missing required fields and unknown fields matching CreateRouteRequest.
    let bad_route_missing = wg_app
        .clone()
        .oneshot(
            Request::post("/v1/routes")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({ "expected_policy_version": 1 }).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(bad_route_missing.status(), StatusCode::UNPROCESSABLE_ENTITY);
    let bad_rollback_unknown = wg_app
        .oneshot(
            Request::post("/v1/optimizer/rollback")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({ "target_version": 1, "unknown_field": true }).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(
        bad_rollback_unknown.status(),
        StatusCode::UNPROCESSABLE_ENTITY
    );
}

#[tokio::test]
async fn recovery_compaction_rehydration_indeterminate_unknown_provider_and_cancel() {
    use loopem::AutopilotConfig;
    use loup::{
        ChatRequest, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset, PolicyVersion,
        RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId, StorageError,
        Tick, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::{AutopilotRunRequest, GatewayConfig, ServicePipeline};
    use maximus::provider::{
        CompletionOptions, DeterministicLocalProvider, ModelProvider, ProviderCompletion,
        ProviderError, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
    use tokio::sync::Notify;

    fn make_local_policy(provider_name: &str) -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-main").unwrap(),
                provider: ValidatedName::new(provider_name).unwrap(),
                model: ValidatedName::new("m-main").unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 200,
                weight: 10,
                enabled: true,
            }],
        }
    }

    fn make_chat_req(session: SessionId, req_id: RequestId, prompt: &str) -> ChatRequest {
        ChatRequest {
            session,
            request_id: req_id,
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, prompt)],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: req_id.get(),
            task_group: None,
            prompt_tokens_upper_bound: Some(32),
        }
    }

    // 1. Interleaved session compaction must prune using PartitionCore::retired_session_floor(),
    //    NOT storage.compacted_session_floor(), so compacting high session 999 never discards
    //    allocator high-water marks for still-writable session 10.
    {
        let mut cfg = GatewayConfig::default();
        cfg.partition.max_dedup_sessions = 8;
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
            .with_dedup_limits(cfg.partition.dedup_window_capacity, 8);
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_local_policy("local"),
            providers,
            verifiers,
        )
        .unwrap();

        // Write session 999 at offset 0, then session 10 at offsets 1 and 2.
        pipeline
            .execute_message(
                make_chat_req(SessionId(999), RequestId(1), "high-session"),
                &[],
            )
            .await
            .unwrap();
        pipeline
            .execute_message(make_chat_req(SessionId(10), RequestId(1), "low-s10-1"), &[])
            .await
            .unwrap();
        pipeline
            .execute_message(make_chat_req(SessionId(10), RequestId(2), "low-s10-2"), &[])
            .await
            .unwrap();

        // Compact offset 0 (which discards session 999's record -> compacted_session_floor = 999,
        // while PartitionCore::retired_session_floor() remains None!).
        let reclaimed = pipeline.compact_storage_below(Offset(1)).await.unwrap();
        assert_eq!(reclaimed, 1);

        // Automatic autopilot reservation on session 10 MUST start at RequestId(3), NOT 1!
        let ap = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(10),
                first_request_id: None,
                goal: "post-compaction autopilot on live session 10".to_owned(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    max_total_tokens: 4096,
                    max_total_cost_micro_usd: 50_000,
                    max_consecutive_failures: 2,
                    max_output_tokens_per_turn: 64,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .expect("autopilot on still-live session 10 must not overlap committed request IDs");
        assert_eq!(ap.turns_executed, 1);
    }

    // 2. Restart with max_retained_episodes smaller than durable dedup history:
    //    allocator must seed from PartitionCore dedup windows (not just bounded episode cache)
    //    so sessions absent from cache never stall on DuplicateEpisodeEvicted.
    {
        let mut cfg = GatewayConfig::default();
        cfg.partition.max_dedup_sessions = 8;
        cfg.max_retained_episodes = 1;
        let shared_storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
            .with_dedup_limits(cfg.partition.dedup_window_capacity, 8);
        let shared_arc: Arc<dyn AsyncPartitionStorage> = Arc::new(shared_storage.clone());

        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));

        let p1 = ServicePipeline::new(
            cfg.clone(),
            Arc::clone(&shared_arc),
            make_local_policy("local"),
            providers.clone(),
            verifiers.clone(),
        )
        .await
        .unwrap();
        p1.execute_message(make_chat_req(SessionId(42), RequestId(1), "s42-1"), &[])
            .await
            .unwrap();
        p1.execute_message(make_chat_req(SessionId(42), RequestId(2), "s42-2"), &[])
            .await
            .unwrap();
        // Push session 43 so max_retained_episodes=1 evicts all session 42 episodes from cache.
        p1.execute_message(make_chat_req(SessionId(43), RequestId(1), "s43-1"), &[])
            .await
            .unwrap();
        drop(p1);

        // Restart fresh pipeline over the same durable storage with max_retained_episodes=1.
        let p2 = ServicePipeline::new(
            cfg,
            shared_arc,
            make_local_policy("local"),
            providers,
            verifiers,
        )
        .await
        .unwrap();
        // Only session 43 is in the 1-entry cache; session 42 exists ONLY in PartitionCore dedup.
        assert_eq!(p2.list_episodes(10).len(), 1);
        let lease = p2.allocate_single_lease(SessionId(42)).unwrap();
        assert_eq!(
            lease.id(),
            RequestId(3),
            "restarted allocator must seed from PartitionCore dedup window above evicted cache"
        );
        let outcome = p2
            .execute_message_leased(
                make_chat_req(SessionId(42), lease.id(), "s42-3"),
                &lease,
                &[],
            )
            .await
            .expect("session 42 must commit cleanly without DuplicateEpisodeEvicted");
        assert!(!outcome.deduplicated);
        assert_eq!(outcome.episode.request_id, RequestId(3));
    }

    // 3 & 4. Persisted-then-IoFailure append must quarantine its auto-allocated RequestId so a
    //        subsequent automatic request on the same session NEVER replays the first prompt,
    //        and online recovery never duplicates episodes or double-counts metrics.
    {
        struct PersistThenFailOnceStorage {
            inner: MemoryPartitionStorage,
            fail_append_after_persist: Arc<AtomicBool>,
        }
        impl AsyncPartitionStorage for PersistThenFailOnceStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(new_epoch)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                let fail_after = Arc::clone(&self.fail_append_after_persist);
                Box::pin(async move {
                    let off = self
                        .inner
                        .append(expected_epoch, required_lease, now_tick, record)
                        .await?;
                    if fail_after.swap(false, Ordering::SeqCst) {
                        return Err(StorageError::IoFailure);
                    }
                    Ok(off)
                })
            }
            fn read_range(
                &self,
                from_offset: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                self.inner.read_range(from_offset, max_records)
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        let cfg = GatewayConfig::default();
        let fail_flag = Arc::new(AtomicBool::new(true));
        let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(PersistThenFailOnceStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
                .with_dedup_limits(
                    cfg.partition.dedup_window_capacity,
                    cfg.partition.max_dedup_sessions,
                ),
            fail_append_after_persist: Arc::clone(&fail_flag),
        });
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::new(
            cfg,
            storage,
            make_local_policy("local"),
            providers,
            verifiers,
        )
        .await
        .unwrap();

        // Prompt A persists to durable log then returns IoFailure (simulating cancelled spawn_blocking).
        let lease_a = pipeline.allocate_single_lease(SessionId(77)).unwrap();
        assert_eq!(lease_a.id(), RequestId(1));
        let err_a = pipeline
            .execute_message_leased(
                make_chat_req(SessionId(77), lease_a.id(), "PROMPT_ALPHA"),
                &lease_a,
                &[],
            )
            .await
            .unwrap_err();
        assert!(format!("{err_a}").contains("I/O") || format!("{err_a}").contains("storage"));
        drop(lease_a);

        // Recover indeterminate partition (merges PROMPT_ALPHA at offset 0).
        pipeline.recover_indeterminate_partition().await.unwrap();
        // Calling recovery a second time MUST NOT duplicate offset 0 or double-count metrics!
        pipeline.recover_indeterminate_partition().await.unwrap();
        let snap_after_rec = pipeline.metrics_snapshot().await;
        assert_eq!(snap_after_rec.total_episodes_recorded, 1);
        assert_eq!(pipeline.list_episodes(10).len(), 1);

        // Prompt B allocates automatically -> MUST get RequestId(2), NEVER RequestId(1)!
        let lease_b = pipeline.allocate_single_lease(SessionId(77)).unwrap();
        assert_eq!(lease_b.id(), RequestId(2));
        let out_b = pipeline
            .execute_message_leased(
                make_chat_req(SessionId(77), lease_b.id(), "PROMPT_BETA"),
                &lease_b,
                &[],
            )
            .await
            .unwrap();
        assert!(!out_b.deduplicated);
        assert!(
            out_b.episode.response.content.contains("PROMPT_BETA"),
            "second request must never replay PROMPT_ALPHA: {}",
            out_b.episode.response.content
        );
        // Recovery after normal append MUST NOT duplicate the episode or double-count!
        pipeline.recover_indeterminate_partition().await.unwrap();
        let snap_final = pipeline.metrics_snapshot().await;
        assert_eq!(snap_final.total_episodes_recorded, 2);
        assert_eq!(pipeline.list_episodes(10).len(), 2);
    }

    // 5. UnknownProvider stays in PreDispatch (NoSpend): zero pending billing sessions retained
    //    and session can be reused immediately.
    {
        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
            .with_dedup_limits(
                cfg.partition.dedup_window_capacity,
                cfg.partition.max_dedup_sessions,
            );
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![
                RouteTarget {
                    route_id: ValidatedName::new("r-broken").unwrap(),
                    provider: ValidatedName::new("missing-provider").unwrap(),
                    model: ValidatedName::new("m-broken").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 100,
                    cost_out_micro_usd_per_1k: 200,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("r-good").unwrap(),
                    provider: ValidatedName::new("local").unwrap(),
                    model: ValidatedName::new("m-good").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 100,
                    cost_out_micro_usd_per_1k: 200,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let pipeline =
            ServicePipeline::open_memory(cfg, storage, policy, providers, verifiers).unwrap();

        let broken_report = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(701),
                first_request_id: None,
                goal: "route to missing provider".to_owned(),
                route_hint: Some(ValidatedName::new("r-broken").unwrap()),
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    max_total_tokens: 4096,
                    max_total_cost_micro_usd: 50_000,
                    max_consecutive_failures: 1,
                    max_output_tokens_per_turn: 64,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();
        assert!(broken_report.pending_billing_request_ids.is_empty());
        assert!(
            pipeline.list_pending_billing_sessions().is_empty(),
            "UnknownProvider must not retain a pending billing session or permit"
        );
        // Immediate session reuse on healthy route MUST succeed!
        let good_report = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(701),
                first_request_id: None,
                goal: "reuse session 701 immediately".to_owned(),
                route_hint: Some(ValidatedName::new("r-good").unwrap()),
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    max_total_tokens: 4096,
                    max_total_cost_micro_usd: 50_000,
                    max_consecutive_failures: 2,
                    max_output_tokens_per_turn: 64,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .expect("session 701 must be immediately reusable after UnknownProvider");
        assert_eq!(good_report.turns_executed, 1);
    }

    // 6. Reconciliation + cancel_autopilot while revoke_lease is suspended MUST cancel the
    //    reconciled Ready session directly (not set an obsolete flag), and finishing the old
    //    revoke_lease MUST NOT erase a replacement run's cancellation registration!
    {
        struct SuspendRevokeStorage {
            inner: MemoryPartitionStorage,
            block_revoke: Arc<AtomicBool>,
            revoke_entered: Arc<Notify>,
            revoke_release: Arc<Notify>,
        }
        impl AsyncPartitionStorage for SuspendRevokeStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                let block = self.block_revoke.swap(false, Ordering::SeqCst);
                let entered = Arc::clone(&self.revoke_entered);
                let release = Arc::clone(&self.revoke_release);
                Box::pin(async move {
                    if block {
                        entered.notify_one();
                        release.notified().await;
                    }
                    self.inner.revoke_lease(expected_epoch, lease).await
                })
            }
            fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(new_epoch)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                self.inner
                    .append(expected_epoch, required_lease, now_tick, record)
            }
            fn read_range(
                &self,
                from_offset: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                self.inner.read_range(from_offset, max_records)
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        struct FailOnceThenPauseProvider {
            calls: Arc<AtomicU32>,
            pause_second: Arc<AtomicBool>,
            second_entered: Arc<Notify>,
            second_release: Arc<Notify>,
        }
        impl ModelProvider for FailOnceThenPauseProvider {
            fn name(&self) -> &str {
                "flaky"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, loup::ChatResponse> {
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "flaky".into(),
                        detail: "unused".into(),
                    })
                })
            }
            fn complete_with_options<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
                _options: &'a CompletionOptions,
            ) -> ProviderFuture<'a, ProviderCompletion> {
                let n = self.calls.fetch_add(1, Ordering::SeqCst);
                let pause = self.pause_second.load(Ordering::SeqCst);
                let entered = Arc::clone(&self.second_entered);
                let release = Arc::clone(&self.second_release);
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    if n == 0 {
                        // Return an unmeasured response that fails NonEmptyResponseVerifier so
                        // the kernel transitions to AwaitingBillingSettlement (reconcilable to Ready).
                        return Ok(ProviderCompletion {
                            response: loup::ChatResponse {
                                provider,
                                model,
                                content: String::new(),
                                usage: loup::TokenUsage {
                                    prompt_tokens: 10,
                                    completion_tokens: 5,
                                    cached_tokens: 0,
                                },
                                latency_us: 100,
                            },
                            tool_calls: Vec::new(),
                            finish_reason: "stop".into(),
                            usage_measured: false,
                        });
                    }
                    if pause {
                        entered.notify_one();
                        release.notified().await;
                    }
                    Ok(ProviderCompletion {
                        response: loup::ChatResponse {
                            provider,
                            model,
                            content: "replacement-run-reply".into(),
                            usage: loup::TokenUsage {
                                prompt_tokens: 10,
                                completion_tokens: 5,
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

        let cfg = GatewayConfig::default();
        let block_revoke = Arc::new(AtomicBool::new(true));
        let revoke_entered = Arc::new(Notify::new());
        let revoke_release = Arc::new(Notify::new());
        let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(SuspendRevokeStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
                .with_dedup_limits(
                    cfg.partition.dedup_window_capacity,
                    cfg.partition.max_dedup_sessions,
                ),
            block_revoke: Arc::clone(&block_revoke),
            revoke_entered: Arc::clone(&revoke_entered),
            revoke_release: Arc::clone(&revoke_release),
        });
        let p_calls = Arc::new(AtomicU32::new(0));
        let p_pause = Arc::new(AtomicBool::new(true));
        let p_entered = Arc::new(Notify::new());
        let p_release = Arc::new(Notify::new());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(FailOnceThenPauseProvider {
            calls: Arc::clone(&p_calls),
            pause_second: Arc::clone(&p_pause),
            second_entered: Arc::clone(&p_entered),
            second_release: Arc::clone(&p_release),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::new(
            cfg,
            storage,
            make_local_policy("flaky"),
            providers,
            verifiers,
        )
        .await
        .unwrap();

        let p_run1 = pipeline.clone();
        let run1_handle = tokio::spawn(async move {
            p_run1
                .run_autopilot(AutopilotRunRequest {
                    session: SessionId(702),
                    first_request_id: None,
                    goal: "first run enters pending billing then suspends in revoke_lease".into(),
                    route_hint: None,
                    task_group: None,
                    selected_verifiers: Vec::new(),
                    config: AutopilotConfig {
                        max_turns: 2,
                        max_total_tokens: 4096,
                        max_total_cost_micro_usd: 50_000,
                        max_consecutive_failures: 2,
                        max_output_tokens_per_turn: 64,
                        ..AutopilotConfig::default()
                    },
                    spoor_floor: None,
                })
                .await
        });

        // Wait until run 1 has published to pending_billing_kernels and suspended in revoke_lease!
        revoke_entered.notified().await;
        assert!(
            !pipeline.active_autopilot_sessions().contains(&702),
            "active cancellation registration must be retired BEFORE async revoke_lease"
        );
        // Reconcile to Ready while revoke_lease is still suspended.
        let pending_before = pipeline.list_pending_billing_sessions();
        assert_eq!(pending_before.len(), 1);
        assert_eq!(pending_before[0].session_id, 702);
        let pending_req_id = RequestId(pending_before[0].pending_billing_request_ids[0]);
        let pending_attempt_id = pending_before[0]
            .pending_billing_attempt_ids
            .get(&pending_req_id.get())
            .unwrap()
            .clone();
        let rec = pipeline
            .reconcile_autopilot_spend(SessionId(702), pending_req_id, &pending_attempt_id, 0, 0)
            .unwrap();
        assert!(rec.resumable);
        // cancel_autopilot MUST cancel & release the Ready session directly!
        assert!(pipeline.cancel_autopilot(SessionId(702)));
        assert!(
            pipeline.list_pending_billing_sessions().is_empty(),
            "cancel_autopilot during suspended revoke_lease must release the Ready session"
        );

        // Release run 1's suspended revoke_lease and wait for run 1 to finish cleanly.
        revoke_release.notify_one();
        let r1 = run1_handle.await.unwrap().unwrap();
        assert!(!r1.pending_billing_request_ids.is_empty());

        // Start replacement run 2, verify it is active and cancellable cleanly.
        let p_run2 = pipeline.clone();
        let run2_handle = tokio::spawn(async move {
            p_run2
                .run_autopilot(AutopilotRunRequest {
                    session: SessionId(702),
                    first_request_id: None,
                    goal: "replacement run".into(),
                    route_hint: None,
                    task_group: None,
                    selected_verifiers: Vec::new(),
                    config: AutopilotConfig {
                        max_turns: 2,
                        max_total_tokens: 4096,
                        max_total_cost_micro_usd: 50_000,
                        max_consecutive_failures: 2,
                        max_output_tokens_per_turn: 64,
                        ..AutopilotConfig::default()
                    },
                    spoor_floor: None,
                })
                .await
        });
        p_entered.notified().await;
        assert!(pipeline.active_autopilot_sessions().contains(&702));
        assert!(pipeline.cancel_autopilot(SessionId(702)));
        p_release.notify_one();
        let r2 = run2_handle.await.unwrap().unwrap();
        assert!(r2.pending_billing_request_ids.is_empty());
    }

    // 7. Repeated abandoned public try_allocate_request_id calls stay O(1) per session and
    //    never prevent fresh allocation or retired-session pruning.
    {
        let mut cfg = GatewayConfig::default();
        cfg.partition.max_dedup_sessions = 1;
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes)
            .with_dedup_limits(cfg.partition.dedup_window_capacity, 1);
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_local_policy("local"),
            providers,
            verifiers,
        )
        .unwrap();

        for expected in 1..=100u64 {
            let id = pipeline.try_allocate_request_id(SessionId(55)).unwrap();
            assert_eq!(id, RequestId(expected));
        }
        assert_eq!(pipeline.allocator_tracked_sessions(), 1);
        // Commit to session 55 (req 101) and then session 56 (retiring session 55 because max_dedup_sessions=1).
        let id_101 = pipeline.try_allocate_request_id(SessionId(55)).unwrap();
        assert_eq!(id_101, RequestId(101));
        pipeline
            .execute_message(make_chat_req(SessionId(55), id_101, "s55"), &[])
            .await
            .unwrap();
        let id_56 = pipeline.try_allocate_request_id(SessionId(56)).unwrap();
        pipeline
            .execute_message(make_chat_req(SessionId(56), id_56, "s56"), &[])
            .await
            .unwrap();
        pipeline.recover_indeterminate_partition().await.unwrap();
        assert_eq!(
            pipeline.allocator_tracked_sessions(),
            1,
            "retired session 55 with prior abandoned raw allocations must be prunable"
        );
    }
}

#[tokio::test]
async fn recovery_inflight_alloc_foreign_lease_reconcile_resume_and_rlvr_circuits() {
    use axum::body::Body;
    use axum::http::{Request, StatusCode};
    use http_body_util::BodyExt;
    use loopem::AutopilotConfig;
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::api::build_router;
    use maximus::pipeline::{
        AutopilotRunRequest, GatewayConfig, RolloutCohortRequest, RoutePatch, ServicePipeline,
    };
    use maximus::provider::{
        CompletionOptions, DeterministicLocalProvider, ModelProvider, ProviderCompletion,
        ProviderError, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
    use tokio::sync::Notify;
    use tower::ServiceExt;

    fn make_two_route_policy(p1: &str, r1: &str, p2: &str, r2: &str) -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![
                RouteTarget {
                    route_id: ValidatedName::new(r1).unwrap(),
                    provider: ValidatedName::new(p1).unwrap(),
                    model: ValidatedName::new(format!("{r1}-m")).unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 100,
                    cost_out_micro_usd_per_1k: 100,
                    weight: 50,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new(r2).unwrap(),
                    provider: ValidatedName::new(p2).unwrap(),
                    model: ValidatedName::new(format!("{r2}-m")).unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 100,
                    cost_out_micro_usd_per_1k: 100,
                    weight: 50,
                    enabled: true,
                },
            ],
        }
    }

    fn make_single_policy(provider: &str, route_id: &str) -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new(route_id).unwrap(),
                provider: ValidatedName::new(provider).unwrap(),
                model: ValidatedName::new(format!("{route_id}-m")).unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 100,
                weight: 100,
                enabled: true,
            }],
        }
    }

    fn make_chat_req(session: SessionId, request_id: RequestId, text: &str) -> ChatRequest {
        let messages = vec![ModelMessage::new(Role::User, text)];
        let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
        ChatRequest {
            session,
            request_id,
            route_hint: None,
            messages,
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: request_id.get(),
            task_group: None,
            prompt_tokens_upper_bound: prompt_bound,
        }
    }

    // 1. Automatic allocation must skip explicit request IDs already in flight on the same
    //    session so an explicit writer committing first never replays onto an automatic caller.
    {
        struct PauseFirstCallProvider {
            calls: Arc<AtomicU32>,
            entered: Arc<Notify>,
            release: Arc<Notify>,
        }
        impl ModelProvider for PauseFirstCallProvider {
            fn name(&self) -> &str {
                "pause1"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                let n = self.calls.fetch_add(1, Ordering::SeqCst);
                let entered = Arc::clone(&self.entered);
                let release = Arc::clone(&self.release);
                let provider = target.provider.clone();
                let model = target.model.clone();
                let prompt = req
                    .messages
                    .last()
                    .map(|m| m.content.clone())
                    .unwrap_or_default();
                Box::pin(async move {
                    if n == 0 {
                        entered.notify_one();
                        release.notified().await;
                    }
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: format!("reply:{prompt}"),
                        usage: TokenUsage {
                            prompt_tokens: 10,
                            completion_tokens: 10,
                            cached_tokens: 0,
                        },
                        latency_us: 100,
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let entered = Arc::new(Notify::new());
        let release = Arc::new(Notify::new());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(PauseFirstCallProvider {
            calls: Arc::new(AtomicU32::new(0)),
            entered: Arc::clone(&entered),
            release: Arc::clone(&release),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_single_policy("pause1", "r-p1"),
            providers,
            verifiers,
        )
        .unwrap();

        let p_explicit = pipeline.clone();
        let explicit_task = tokio::spawn(async move {
            p_explicit
                .execute_message(
                    make_chat_req(SessionId(901), RequestId(1), "EXPLICIT_FIRST"),
                    &[],
                )
                .await
                .unwrap()
        });
        tokio::time::timeout(std::time::Duration::from_secs(5), entered.notified())
            .await
            .expect("explicit writer should enter provider promptly");
        let auto_lease = pipeline.allocate_single_lease(SessionId(901)).unwrap();
        assert_eq!(
            auto_lease.id(),
            RequestId(2),
            "automatic allocation must skip in-flight explicit RequestId(1)"
        );

        // Let the explicit writer commit RequestId(1) first.
        release.notify_one();
        let explicit_out = explicit_task.await.unwrap();
        assert_eq!(explicit_out.episode.request_id, RequestId(1));
        assert!(
            explicit_out
                .episode
                .response
                .content
                .contains("EXPLICIT_FIRST")
        );

        // Execute the leased automatic request: must commit its own prompt at RequestId(2).
        let auto_out = pipeline
            .execute_message_leased(
                make_chat_req(SessionId(901), auto_lease.id(), "AUTO_SECOND"),
                &auto_lease,
                &[],
            )
            .await
            .unwrap();
        assert!(!auto_out.deduplicated);
        assert_eq!(auto_out.episode.request_id, RequestId(2));
        assert!(auto_out.episode.response.content.contains("AUTO_SECOND"));
    }

    // 2. Provisional ownership proof must validate Arc::ptr_eq to this pipeline's allocator
    //    and reject foreign or already-consumed leases without disturbing local reservations.
    {
        let cfg_a = GatewayConfig::default();
        let storage_a = MemoryPartitionStorage::new(Epoch(0), cfg_a.partition.max_record_bytes);
        let mut prov_a = ProviderRegistry::new();
        prov_a.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut ver_a = VerifierRegistry::new();
        ver_a.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline_a = ServicePipeline::open_memory(
            cfg_a,
            storage_a,
            make_single_policy("local", "r-a"),
            prov_a,
            ver_a,
        )
        .unwrap();

        let cfg_b = GatewayConfig::default();
        let storage_b = MemoryPartitionStorage::new(Epoch(0), cfg_b.partition.max_record_bytes);
        let mut prov_b = ProviderRegistry::new();
        prov_b.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut ver_b = VerifierRegistry::new();
        ver_b.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline_b = ServicePipeline::open_memory(
            cfg_b,
            storage_b,
            make_single_policy("local", "r-b"),
            prov_b,
            ver_b,
        )
        .unwrap();

        let lease_a = pipeline_a.allocate_single_lease(SessionId(902)).unwrap();
        let lease_b = pipeline_b.allocate_single_lease(SessionId(902)).unwrap();
        assert_eq!(lease_a.id(), RequestId(1));
        assert_eq!(lease_b.id(), RequestId(1));

        // Passing pipeline_b's foreign lease into pipeline_a must fail without consuming lease_a.
        let foreign_err = pipeline_a
            .execute_message_leased(
                make_chat_req(SessionId(902), lease_b.id(), "FOREIGN_HIJACK"),
                &lease_b,
                &[],
            )
            .await
            .unwrap_err();
        assert!(matches!(
            foreign_err,
            maximus::pipeline::PipelineError::InvalidInput(_)
        ));

        // Legitimate owner lease_a still commits cleanly on pipeline_a.
        let ok_a = pipeline_a
            .execute_message_leased(
                make_chat_req(SessionId(902), lease_a.id(), "OWN_LEGIT"),
                &lease_a,
                &[],
            )
            .await
            .unwrap();
        assert!(!ok_a.deduplicated);
        assert!(ok_a.episode.response.content.contains("OWN_LEGIT"));

        // Reusing an already-consumed (inactive) lease_a is rejected.
        let reuse_err = pipeline_a
            .execute_message_leased(
                make_chat_req(SessionId(902), lease_a.id(), "REUSE_INACTIVE"),
                &lease_a,
                &[],
            )
            .await
            .unwrap_err();
        assert!(matches!(
            reuse_err,
            maximus::pipeline::PipelineError::InvalidInput(_)
        ));
    }

    // 3. Combined reconcile(resume=true) must preserve the permanent original settlement receipt
    //    while reporting true post-resume state, totals, and structured coordinates for BOTH:
    //    (a) resumed measured BilledDispatchFailed, and
    //    (b) resumed unmeasured UnsettledDispatch.
    {
        struct ToggleAppendFailStorage {
            inner: MemoryPartitionStorage,
            fail_append: Arc<AtomicBool>,
        }
        impl AsyncPartitionStorage for ToggleAppendFailStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn fence_epoch(&self, next_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(next_epoch)
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                let fail = self.fail_append.load(Ordering::SeqCst);
                Box::pin(async move {
                    if fail {
                        return Err(StorageError::IoFailure);
                    }
                    self.inner
                        .append(expected_epoch, required_lease, now_tick, record)
                        .await
                })
            }
            fn read_range(
                &self,
                start: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                self.inner.read_range(start, max_records)
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        struct ScriptedResumeProvider {
            calls: Arc<AtomicU32>,
            second_turn_measured: bool,
        }
        impl ModelProvider for ScriptedResumeProvider {
            fn name(&self) -> &str {
                "scripted"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "scripted".into(),
                        detail: "unexpected complete call".into(),
                    })
                })
            }
            fn complete_with_options<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
                _options: &'a CompletionOptions,
            ) -> ProviderFuture<'a, ProviderCompletion> {
                let idx = self.calls.fetch_add(1, Ordering::SeqCst);
                let second_measured = self.second_turn_measured;
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    if idx == 0 {
                        // Turn 1: unmeasured completion failing NonEmptyResponseVerifier -> commits
                        // episode and pauses in AwaitingBillingSettlement (transitions to Ready
                        // once Turn 1 is reconciled so resume=true dispatches Turn 2).
                        return Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: String::new(),
                                usage: TokenUsage {
                                    prompt_tokens: 10,
                                    completion_tokens: 0,
                                    cached_tokens: 0,
                                },
                                latency_us: 100,
                            },
                            usage_measured: false,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        });
                    }
                    if second_measured {
                        // Turn 2 (a): returns confirmed measured spend, then storage append fails.
                        Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: "measured-reply-on-resume".into(),
                                usage: TokenUsage {
                                    prompt_tokens: 24,
                                    completion_tokens: 20,
                                    cached_tokens: 0,
                                },
                                latency_us: 100,
                            },
                            usage_measured: true,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        })
                    } else {
                        // Turn 2 (b): unmeasured completion whose storage append fails -> new
                        // UnsettledDispatch retained in AwaitingBillingSettlement on req 2.
                        Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: "unmeasured-reply-on-resume".into(),
                                usage: TokenUsage {
                                    prompt_tokens: 18,
                                    completion_tokens: 12,
                                    cached_tokens: 0,
                                },
                                latency_us: 100,
                            },
                            usage_measured: false,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        })
                    }
                })
            }
        }

        // (3a) Measured resumed append failure -> BilledDispatchFailed
        {
            let cfg = GatewayConfig::default();
            let fail_append = Arc::new(AtomicBool::new(false));
            let storage = Arc::new(ToggleAppendFailStorage {
                inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes),
                fail_append: Arc::clone(&fail_append),
            });
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(ScriptedResumeProvider {
                calls: Arc::new(AtomicU32::new(0)),
                second_turn_measured: true,
            }));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
            let pipeline = ServicePipeline::new(
                cfg,
                storage,
                make_single_policy("scripted", "r-s"),
                providers,
                verifiers,
            )
            .await
            .unwrap();

            let r1 = pipeline
                .run_autopilot(AutopilotRunRequest {
                    session: SessionId(903),
                    first_request_id: Some(RequestId(1)),
                    goal: "resume measured fail".into(),
                    route_hint: None,
                    task_group: None,
                    selected_verifiers: Vec::new(),
                    config: AutopilotConfig {
                        max_turns: 3,
                        ..AutopilotConfig::default()
                    },
                    spoor_floor: None,
                })
                .await
                .unwrap();
            assert_eq!(r1.pending_billing_request_ids, vec![RequestId(1)]);
            let r1_attempt = r1.pending_billing_attempt_ids[&1].clone();
            // Fail storage append on Turn 2 after provider returns confirmed measured usage.
            fail_append.store(true, Ordering::SeqCst);

            let app = build_router(pipeline.clone());
            let resp = app
                .oneshot(
                    Request::post("/v1/autopilot/runs/903/reconcile")
                        .header("content-type", "application/json")
                        .body(Body::from(
                            serde_json::json!({
                                "request_id": 1,
                                "attempt_id": r1_attempt,
                                "measured_tokens": 30,
                                "measured_cost_micro_usd": 15,
                                "resume": true
                            })
                            .to_string(),
                        ))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            let body: serde_json::Value =
                serde_json::from_slice(&resp.into_body().collect().await.unwrap().to_bytes())
                    .unwrap();
            assert_eq!(body["reconciled_billing_settled"], true);
            assert_eq!(body["reconciled_total_tokens"], 30);
            assert_eq!(body["reconciled_total_cost_micro_usd"], 15);
            assert_eq!(body["state"], "billed_dispatch_failed");
            assert_eq!(body["billing_settled"], true);
            assert_eq!(body["session_released"], true);
            assert_eq!(body["resumable"], false);
            assert_eq!(body["total_tokens"], 74);
            assert!(body["total_cost_micro_usd"].as_u64().unwrap() >= 15);
            assert_eq!(body["billed"]["session_id"], 903);
            assert_eq!(body["billed"]["request_id"], 2);
            assert_eq!(body["billed"]["billed_tokens"], 44);
            assert!(body["resume_error"].is_string());
            assert!(body.get("resumed_run").is_none());
            assert!(pipeline.list_pending_billing_sessions().is_empty());
        }

        // (3b) Unmeasured resumed append failure -> retained AwaitingBillingSettlement on req 2
        {
            let cfg = GatewayConfig::default();
            let fail_append = Arc::new(AtomicBool::new(false));
            let storage = Arc::new(ToggleAppendFailStorage {
                inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes),
                fail_append: Arc::clone(&fail_append),
            });
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(ScriptedResumeProvider {
                calls: Arc::new(AtomicU32::new(0)),
                second_turn_measured: false,
            }));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
            let pipeline = ServicePipeline::new(
                cfg,
                storage,
                make_single_policy("scripted", "r-s"),
                providers,
                verifiers,
            )
            .await
            .unwrap();

            let r1 = pipeline
                .run_autopilot(AutopilotRunRequest {
                    session: SessionId(904),
                    first_request_id: Some(RequestId(1)),
                    goal: "resume unmeasured fail".into(),
                    route_hint: None,
                    task_group: None,
                    selected_verifiers: Vec::new(),
                    config: AutopilotConfig {
                        max_turns: 3,
                        ..AutopilotConfig::default()
                    },
                    spoor_floor: None,
                })
                .await
                .unwrap();
            assert_eq!(r1.pending_billing_request_ids, vec![RequestId(1)]);
            let r1_attempt = r1.pending_billing_attempt_ids[&1].clone();
            // Fail storage append on Turn 2 while provider usage is unmeasured -> UnsettledDispatch.
            fail_append.store(true, Ordering::SeqCst);

            let app = build_router(pipeline.clone());
            let resp = app
                .oneshot(
                    Request::post("/v1/autopilot/runs/904/reconcile")
                        .header("content-type", "application/json")
                        .body(Body::from(
                            serde_json::json!({
                                "request_id": 1,
                                "attempt_id": r1_attempt,
                                "measured_tokens": 30,
                                "measured_cost_micro_usd": 15,
                                "resume": true
                            })
                            .to_string(),
                        ))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            let body: serde_json::Value =
                serde_json::from_slice(&resp.into_body().collect().await.unwrap().to_bytes())
                    .unwrap();
            assert_eq!(body["reconciled_billing_settled"], true);
            assert_eq!(body["reconciled_total_tokens"], 30);
            assert_eq!(body["reconciled_total_cost_micro_usd"], 15);
            assert_eq!(body["state"], "halted");
            assert!(
                body["status"]
                    .as_str()
                    .unwrap()
                    .contains("IndeterminateSpend")
            );
            assert_eq!(body["billing_settled"], false);
            assert_eq!(body["session_released"], false);
            assert_eq!(body["resumable"], false);
            assert_eq!(body["pending_billing_request_ids"], serde_json::json!([2]));
            assert_eq!(body["reconcile"]["session_id"], 904);
            assert_eq!(body["reconcile"]["request_id"], 2);
            assert_eq!(body["total_tokens"], 30);
            assert!(body["resume_error"].is_string());
            assert!(body.get("billed").is_none());
        }
    }

    // 4. Domain RLVR campaign dispatches against captured preflight policy snapshot so a
    //    concurrent route disable never turns post-commit work into retryable 503 NoEligibleRoute.
    {
        struct PauseFirstRlvrProvider {
            calls: Arc<AtomicU32>,
            entered: Arc<Notify>,
            release: Arc<Notify>,
        }
        impl ModelProvider for PauseFirstRlvrProvider {
            fn name(&self) -> &str {
                "rlvr-p"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                let n = self.calls.fetch_add(1, Ordering::SeqCst);
                let entered = Arc::clone(&self.entered);
                let release = Arc::clone(&self.release);
                let provider = target.provider.clone();
                let model = target.model.clone();
                let prompt = req
                    .messages
                    .last()
                    .map(|m| m.content.clone())
                    .unwrap_or_default();
                Box::pin(async move {
                    if n == 0 {
                        entered.notify_one();
                        release.notified().await;
                    }
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: prompt,
                        usage: TokenUsage {
                            prompt_tokens: 16,
                            completion_tokens: 16,
                            cached_tokens: 0,
                        },
                        latency_us: 100,
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let entered = Arc::new(Notify::new());
        let release = Arc::new(Notify::new());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(PauseFirstRlvrProvider {
            calls: Arc::new(AtomicU32::new(0)),
            entered: Arc::clone(&entered),
            release: Arc::clone(&release),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_two_route_policy("rlvr-p", "r-a", "rlvr-p", "r-b"),
            providers,
            verifiers,
        )
        .unwrap();

        let app = build_router(pipeline.clone());
        let campaign_task = tokio::spawn(async move {
            app.oneshot(
                Request::post("/v1/marcellus/rlvr/run")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        serde_json::json!({
                            "challenge_id": "max-voltage-divider",
                            "episodes_per_route": 1,
                            "apply_policy_promotion": true,
                            "expected_policy_version": 1
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap()
        });
        tokio::time::timeout(std::time::Duration::from_secs(5), entered.notified())
            .await
            .expect("marcellus campaign should enter provider promptly");
        // Disable r-b concurrently while r-a's episode is executing.
        pipeline
            .update_route(
                "r-b",
                RoutePatch {
                    enabled: Some(false),
                    expected_policy_version: Some(1),
                    ..Default::default()
                },
            )
            .unwrap();
        release.notify_one();

        let resp = campaign_task.await.unwrap();
        assert_eq!(resp.status(), StatusCode::CONFLICT);
        let body: serde_json::Value =
            serde_json::from_slice(&resp.into_body().collect().await.unwrap().to_bytes()).unwrap();
        assert_eq!(body["error"], "policy_version_conflict");
        assert_eq!(body["retryable"], false);
        assert_eq!(body["conflict"]["stage"], "post_execution_promotion");
        assert_eq!(body["conflict"]["episodes_committed"], 2);
    }

    // 5. Unhinted rollouts must respect open circuit breakers and route away from a tripped
    //    route while a healthy alternative exists.
    {
        struct AlwaysFailProvider {
            calls: Arc<AtomicU32>,
        }
        impl ModelProvider for AlwaysFailProvider {
            fn name(&self) -> &str {
                "broken"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                self.calls.fetch_add(1, Ordering::SeqCst);
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "broken".into(),
                        detail: "broken route".into(),
                    })
                })
            }
        }

        let broken_calls = Arc::new(AtomicU32::new(0));
        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(AlwaysFailProvider {
            calls: Arc::clone(&broken_calls),
        }));
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("healthy").unwrap(),
            "healthy-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_two_route_policy("broken", "r-broken", "healthy", "r-healthy"),
            providers,
            verifiers,
        )
        .unwrap();

        // Trip r-broken's circuit breaker (default threshold is 3 consecutive failures).
        for req_i in 1..=3u64 {
            let mut req = make_chat_req(SessionId(905), RequestId(req_i), "trip");
            req.route_hint = Some(ValidatedName::new("r-broken").unwrap());
            assert!(pipeline.execute_message(req, &[]).await.is_err());
        }
        let calls_before_rollout = broken_calls.load(Ordering::SeqCst);
        assert_eq!(calls_before_rollout, 3);

        // Run an unhinted rollout with 4 samples: all 4 must hit r-healthy, 0 must hit r-broken.
        let rollout = pipeline
            .run_rollouts(RolloutCohortRequest {
                session: Some(SessionId(906)),
                messages: vec![ModelMessage::new(Role::User, "rollout-circuit-test")],
                routes: Vec::new(),
                samples: 4,
                selected_verifiers: Vec::new(),
                inline_verifiers: Vec::new(),
                max_output_tokens: 64,
                max_cost_micro_usd: None,
                task_group: None,
                base_seed: 1,
                concurrency: 2,
                auto_promote: false,
                expected_policy_version: None,
                spoor_floor: None,
            })
            .await
            .unwrap();
        assert_eq!(rollout.episodes.len(), 4);
        assert!(
            rollout
                .episodes
                .iter()
                .all(|ep| ep.route_id.as_str() == "r-healthy")
        );
        assert_eq!(
            broken_calls.load(Ordering::SeqCst),
            calls_before_rollout,
            "unhinted rollout must not dispatch to an open circuit when a healthy route exists"
        );
    }

    // 6. Online recovery must preserve total_verified_passes even if the post-fence rehydration
    //    read fails on the first recovery attempt and succeeds on retry.
    {
        struct FailSecondReadStorage {
            inner: MemoryPartitionStorage,
            fail_append_after_persist: Arc<AtomicBool>,
            read_calls: Arc<AtomicU32>,
            fail_on_read_call: u32,
        }
        impl AsyncPartitionStorage for FailSecondReadStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn fence_epoch(&self, next_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(next_epoch)
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                let fail_after = self.fail_append_after_persist.swap(false, Ordering::SeqCst);
                Box::pin(async move {
                    let off = self
                        .inner
                        .append(expected_epoch, required_lease, now_tick, record)
                        .await?;
                    if fail_after {
                        return Err(StorageError::IoFailure);
                    }
                    Ok(off)
                })
            }
            fn read_range(
                &self,
                start: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                let n = self.read_calls.fetch_add(1, Ordering::SeqCst) + 1;
                let should_fail = n == self.fail_on_read_call;
                Box::pin(async move {
                    if should_fail {
                        return Err(StorageError::IoFailure);
                    }
                    self.inner.read_range(start, max_records).await
                })
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        let cfg = GatewayConfig::default();
        let read_calls = Arc::new(AtomicU32::new(0));
        let storage = Arc::new(FailSecondReadStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes),
            fail_append_after_persist: Arc::new(AtomicBool::new(true)),
            read_calls: Arc::clone(&read_calls),
            // During recover_indeterminate_partition:
            //   call 1: fence_and_reconcile_async reads committed tail [0..1) -> advances committed_offset to 1
            //   call 2: read_rehydration_window_async fails with IoFailure!
            fail_on_read_call: 2,
        });
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::new(
            cfg,
            storage,
            make_single_policy("local", "r-rec2"),
            providers,
            verifiers,
        )
        .await
        .unwrap();
        // Reset read_calls after open() so call 1 is strictly fence_and_reconcile_async.
        read_calls.store(0, Ordering::SeqCst);

        let err = pipeline
            .execute_message(
                make_chat_req(SessionId(908), RequestId(1), "PASSING_EP2"),
                &[],
            )
            .await
            .unwrap_err();
        assert!(format!("{err}").contains("I/O") || format!("{err}").contains("storage"));

        // Recovery attempt 1: fence_and_reconcile_async succeeds (committed_offset -> 1), then
        // post-fence rehydration read fails!
        let rec1_err = pipeline
            .recover_indeterminate_partition()
            .await
            .unwrap_err();
        assert!(format!("{rec1_err}").contains("I/O") || format!("{rec1_err}").contains("storage"));
        let mid_snap = pipeline.metrics_snapshot().await;
        assert_eq!(mid_snap.partition.committed_offset, Offset(1));
        assert_eq!(mid_snap.total_episodes_recorded, 1);
        assert_eq!(mid_snap.total_verified_passes, 0);
        assert!(pipeline.list_episodes(10).is_empty());

        // Recovery attempt 2: rehydration read succeeds -> episode enters cache AND
        // total_verified_passes increments to 1!
        pipeline.recover_indeterminate_partition().await.unwrap();
        let after_snap = pipeline.metrics_snapshot().await;
        assert_eq!(after_snap.total_episodes_recorded, 1);
        assert_eq!(after_snap.total_verified_passes, 1);
        assert_eq!(pipeline.list_episodes(10).len(), 1);

        // Recovery attempt 3: idempotent (must not double-count total_verified_passes).
        pipeline.recover_indeterminate_partition().await.unwrap();
        let idemp_snap = pipeline.metrics_snapshot().await;
        assert_eq!(idemp_snap.total_episodes_recorded, 1);
        assert_eq!(idemp_snap.total_verified_passes, 1);
    }
}

#[tokio::test]
async fn recovery_wal_reopen_fencing_alloc_resume_and_gap_accounting() {
    use axum::body::Body;
    use axum::http::{Request, StatusCode};
    use http_body_util::BodyExt;
    use loopem::AutopilotConfig;
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PartitionCore, PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::api::build_router;
    use maximus::pipeline::{
        AutopilotRunRequest, GatewayConfig, MarcellusRlvrCampaignRequest, ServicePipeline,
    };
    use maximus::provider::{
        CompletionOptions, DeterministicLocalProvider, ModelProvider, ProviderCompletion,
        ProviderError, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
    use tokio::sync::Notify;
    use tower::ServiceExt;

    fn make_single_policy(provider: &str, route_id: &str) -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new(route_id).unwrap(),
                provider: ValidatedName::new(provider).unwrap(),
                model: ValidatedName::new(format!("{route_id}-m")).unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 100,
                weight: 100,
                enabled: true,
            }],
        }
    }

    fn make_chat_req(session: SessionId, request_id: RequestId, text: &str) -> ChatRequest {
        let messages = vec![ModelMessage::new(Role::User, text)];
        let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
        ChatRequest {
            session,
            request_id,
            route_hint: None,
            messages,
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: request_id.get(),
            task_group: None,
            prompt_tokens_upper_bound: prompt_bound,
        }
    }

    // 1. Domain RLVR campaigns allocate fresh request IDs via allocate_single_lease so reopening
    //    durable storage with a changed challenge/policy never replays stale cached episodes.
    {
        struct CountingEchoProvider {
            calls: Arc<AtomicU32>,
        }
        impl ModelProvider for CountingEchoProvider {
            fn name(&self) -> &str {
                "cnt-echo"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                self.calls.fetch_add(1, Ordering::SeqCst);
                let provider = target.provider.clone();
                let model = target.model.clone();
                let prompt = req
                    .messages
                    .last()
                    .map(|m| m.content.clone())
                    .unwrap_or_default();
                Box::pin(async move {
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: prompt,
                        usage: TokenUsage {
                            prompt_tokens: 16,
                            completion_tokens: 16,
                            cached_tokens: 0,
                        },
                        latency_us: 50,
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let shared_storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
            Epoch(0),
            cfg.partition.max_record_bytes,
        ));
        let calls1 = Arc::new(AtomicU32::new(0));
        let mut prov1 = ProviderRegistry::new();
        prov1.register(Arc::new(CountingEchoProvider {
            calls: Arc::clone(&calls1),
        }));
        let mut ver1 = VerifierRegistry::new();
        ver1.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let p1 = ServicePipeline::new(
            cfg.clone(),
            Arc::clone(&shared_storage),
            make_single_policy("cnt-echo", "r-v1"),
            prov1,
            ver1,
        )
        .await
        .unwrap();

        let rep1 = p1
            .run_marcellus_rlvr_campaign(MarcellusRlvrCampaignRequest {
                challenge_id: "max-voltage-divider".into(),
                episodes_per_route: 1,
                apply_policy_promotion: false,
                route_designs: Default::default(),
                expected_policy_version: Some(1),
            })
            .await
            .unwrap();
        assert_eq!(calls1.load(Ordering::SeqCst), 1);
        let ep1_id = rep1.episodes[0].episode.episode_id;
        let ep1_req_id = rep1.episodes[0].episode.request_id;
        drop(p1);

        // Reopen fresh pipeline over the same durable storage with a different route & challenge.
        let calls2 = Arc::new(AtomicU32::new(0));
        let mut prov2 = ProviderRegistry::new();
        prov2.register(Arc::new(CountingEchoProvider {
            calls: Arc::clone(&calls2),
        }));
        let mut ver2 = VerifierRegistry::new();
        ver2.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let p2 = ServicePipeline::new(
            cfg,
            shared_storage,
            make_single_policy("cnt-echo", "r-v2"),
            prov2,
            ver2,
        )
        .await
        .unwrap();

        let rep2 = p2
            .run_marcellus_rlvr_campaign(MarcellusRlvrCampaignRequest {
                challenge_id: "max-wheatstone-bridge".into(),
                episodes_per_route: 1,
                apply_policy_promotion: false,
                route_designs: Default::default(),
                expected_policy_version: Some(1),
            })
            .await
            .unwrap();
        assert_eq!(
            calls2.load(Ordering::SeqCst),
            1,
            "reopened RLVR campaign must invoke provider fresh instead of replaying old episode"
        );
        assert_ne!(rep2.episodes[0].episode.episode_id, ep1_id);
        assert!(rep2.episodes[0].episode.request_id.get() > ep1_req_id.get());
        assert_eq!(rep2.episodes[0].episode.route_id.as_str(), "r-v2");
    }

    // 2. fence_leadership must synchronize allocator high-water marks from the reconciled core
    //    snapshot when opened from a stale RecoverySnapshot with an empty episode cache.
    {
        let cfg = GatewayConfig::default();
        let shared_storage: Arc<dyn AsyncPartitionStorage> = Arc::new(MemoryPartitionStorage::new(
            Epoch(0),
            cfg.partition.max_record_bytes,
        ));
        // Capture a stale pre-commit snapshot at Epoch(1), committed_offset=0 (behind durable tail).
        let stale_snapshot =
            PartitionCore::new_fresh(cfg.partition, loup::CoreIncarnation(1), Epoch(1))
                .unwrap()
                .recovery_snapshot();

        let mut prov1 = ProviderRegistry::new();
        prov1.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut ver1 = VerifierRegistry::new();
        ver1.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let p1 = ServicePipeline::new(
            cfg.clone(),
            Arc::clone(&shared_storage),
            make_single_policy("local", "r-fence"),
            prov1,
            ver1,
        )
        .await
        .unwrap();
        p1.execute_message(
            make_chat_req(SessionId(951), RequestId(1), "COMMITTED_BEFORE"),
            &[],
        )
        .await
        .unwrap();
        drop(p1);

        // Construct p2 from the stale snapshot (empty cache, empty dedup window) and call fence_leadership.
        let mut prov2 = ProviderRegistry::new();
        prov2.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut ver2 = VerifierRegistry::new();
        ver2.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let p2 = ServicePipeline::from_recovery_snapshot(
            cfg,
            shared_storage,
            stale_snapshot,
            make_single_policy("local", "r-fence"),
            prov2,
            ver2,
        )
        .unwrap();
        p2.fence_leadership().await.unwrap();
        assert!(p2.list_episodes(10).is_empty());

        let lease = p2.allocate_single_lease(SessionId(951)).unwrap();
        assert_eq!(
            lease.id(),
            RequestId(2),
            "fence_leadership must seed allocator from reconciled tail above RequestId(1)"
        );
        let out = p2
            .execute_message_leased(
                make_chat_req(SessionId(951), lease.id(), "FRESH_AFTER_FENCE"),
                &lease,
                &[],
            )
            .await
            .unwrap();
        assert!(!out.deduplicated);
        assert_eq!(out.episode.request_id, RequestId(2));
    }

    // 3. Combined reconcile(resume=true) must preserve final kernel billing totals when a resumed
    //    turn commits measured spend and a subsequent active_lease read fails with StorageError.
    {
        struct FailActiveLeaseOnNthCallStorage {
            inner: MemoryPartitionStorage,
            active_lease_calls: Arc<AtomicU32>,
            fail_on_call: Arc<AtomicU32>,
        }
        impl AsyncPartitionStorage for FailActiveLeaseOnNthCallStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                let n = self.active_lease_calls.fetch_add(1, Ordering::SeqCst) + 1;
                let target = self.fail_on_call.load(Ordering::SeqCst);
                Box::pin(async move {
                    if target != 0 && n == target {
                        return Err(StorageError::IoFailure);
                    }
                    self.inner.active_lease().await
                })
            }
            fn fence_epoch(&self, next_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(next_epoch)
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                self.inner
                    .append(expected_epoch, required_lease, now_tick, record)
            }
            fn read_range(
                &self,
                start: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                self.inner.read_range(start, max_records)
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        struct FailVerifyThenMeasuredFailVerifyProvider {
            calls: Arc<AtomicU32>,
        }
        impl ModelProvider for FailVerifyThenMeasuredFailVerifyProvider {
            fn name(&self) -> &str {
                "fv-prov"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "fv-prov".into(),
                        detail: "unused".into(),
                    })
                })
            }
            fn complete_with_options<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
                _options: &'a CompletionOptions,
            ) -> ProviderFuture<'a, ProviderCompletion> {
                let idx = self.calls.fetch_add(1, Ordering::SeqCst);
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    if idx == 0 {
                        // Turn 1: empty content (fails NonEmptyResponseVerifier), unmeasured.
                        Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: String::new(),
                                usage: TokenUsage {
                                    prompt_tokens: 10,
                                    completion_tokens: 0,
                                    cached_tokens: 0,
                                },
                                latency_us: 50,
                            },
                            usage_measured: false,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        })
                    } else {
                        // Turn 2: empty content (fails NonEmptyResponseVerifier), MEASURED 44 tokens!
                        Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: String::new(),
                                usage: TokenUsage {
                                    prompt_tokens: 24,
                                    completion_tokens: 20,
                                    cached_tokens: 0,
                                },
                                latency_us: 50,
                            },
                            usage_measured: true,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        })
                    }
                })
            }
        }

        struct DistinctFailVerifier {
            id: ValidatedName,
            calls: Arc<AtomicU32>,
        }
        impl maximus::verifier::RlvrVerifier for DistinctFailVerifier {
            fn id(&self) -> &ValidatedName {
                &self.id
            }
            fn verify<'a>(
                &'a self,
                _req: &'a ChatRequest,
                _resp: &'a ChatResponse,
            ) -> maximus::verifier::VerifierFuture<'a> {
                let n = self.calls.fetch_add(1, Ordering::SeqCst) + 1;
                let id = self.id.clone();
                Box::pin(async move {
                    loup::VerifierSignal::new(id, false, -1_000, 1, format!("distinct-failure-{n}"))
                })
            }
        }

        let cfg = GatewayConfig::default();
        let active_lease_calls = Arc::new(AtomicU32::new(0));
        let fail_on_call = Arc::new(AtomicU32::new(0));
        let storage = Arc::new(FailActiveLeaseOnNthCallStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes),
            active_lease_calls: Arc::clone(&active_lease_calls),
            fail_on_call: Arc::clone(&fail_on_call),
        });
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(FailVerifyThenMeasuredFailVerifyProvider {
            calls: Arc::new(AtomicU32::new(0)),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(DistinctFailVerifier {
            id: ValidatedName::new("distinct-fail").unwrap(),
            calls: Arc::new(AtomicU32::new(0)),
        }));
        let pipeline = ServicePipeline::new(
            cfg,
            storage,
            make_single_policy("fv-prov", "r-fv"),
            providers,
            verifiers,
        )
        .await
        .unwrap();

        let r1 = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(952),
                first_request_id: Some(RequestId(1)),
                goal: "resume lease read failure".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 4,
                    max_consecutive_failures: 4,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();
        assert_eq!(r1.pending_billing_request_ids, vec![RequestId(1)]);
        let r1_attempt = r1.pending_billing_attempt_ids[&1].clone();

        // Reset counter: during resumed run, calls 1-2 are Turn 2 (autopilot loop + admission),
        // and call 3 is Turn 3 pre-dispatch.
        active_lease_calls.store(0, Ordering::SeqCst);
        fail_on_call.store(3, Ordering::SeqCst);

        let app = build_router(pipeline.clone());
        let resp = app
            .oneshot(
                Request::post("/v1/autopilot/runs/952/reconcile")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        serde_json::json!({
                            "request_id": 1,
                            "attempt_id": r1_attempt,
                            "measured_tokens": 30,
                            "measured_cost_micro_usd": 15,
                            "resume": true
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let body: serde_json::Value =
            serde_json::from_slice(&resp.into_body().collect().await.unwrap().to_bytes()).unwrap();
        assert_eq!(body["reconciled_billing_settled"], true);
        assert_eq!(body["reconciled_total_tokens"], 30);
        assert_eq!(body["reconciled_total_tokens_str"], "30");
        assert_eq!(body["reconciled_total_cost_micro_usd"], 15);
        assert_eq!(body["billing_settled"], true);
        assert_eq!(body["session_released"], true);
        assert_eq!(body["resumable"], false);
        assert_eq!(
            body["total_tokens"], 74,
            "resumed measured turn 2 (44 tokens) must be included in final cumulative total_tokens: {body}"
        );
        assert_eq!(body["total_tokens_str"], "74");
        assert!(body["total_cost_micro_usd"].as_u64().unwrap() > 15);
        assert!(body["resume_error"].is_string());
    }

    // 4. Atomic reconcile+resume claims Ready in the same critical section as settlement so a
    //    concurrent resume_autopilot cannot steal ownership and make reconcile misreport release.
    {
        struct PauseSecondTurnProvider {
            calls: Arc<AtomicU32>,
            second_entered: Arc<Notify>,
            second_release: Arc<Notify>,
        }
        impl ModelProvider for PauseSecondTurnProvider {
            fn name(&self) -> &str {
                "pause2"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "pause2".into(),
                        detail: "unused".into(),
                    })
                })
            }
            fn complete_with_options<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
                _options: &'a CompletionOptions,
            ) -> ProviderFuture<'a, ProviderCompletion> {
                let idx = self.calls.fetch_add(1, Ordering::SeqCst);
                let entered = Arc::clone(&self.second_entered);
                let release = Arc::clone(&self.second_release);
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    if idx == 0 {
                        return Ok(ProviderCompletion {
                            response: ChatResponse {
                                provider,
                                model,
                                content: String::new(),
                                usage: TokenUsage {
                                    prompt_tokens: 10,
                                    completion_tokens: 0,
                                    cached_tokens: 0,
                                },
                                latency_us: 50,
                            },
                            usage_measured: false,
                            tool_calls: Vec::new(),
                            finish_reason: "stop".to_owned(),
                        });
                    }
                    entered.notify_one();
                    release.notified().await;
                    Ok(ProviderCompletion {
                        response: ChatResponse {
                            provider,
                            model,
                            content: "resumed-verified-answer".into(),
                            usage: TokenUsage {
                                prompt_tokens: 12,
                                completion_tokens: 8,
                                cached_tokens: 0,
                            },
                            latency_us: 50,
                        },
                        usage_measured: true,
                        tool_calls: Vec::new(),
                        finish_reason: "stop".to_owned(),
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let second_entered = Arc::new(Notify::new());
        let second_release = Arc::new(Notify::new());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(PauseSecondTurnProvider {
            calls: Arc::new(AtomicU32::new(0)),
            second_entered: Arc::clone(&second_entered),
            second_release: Arc::clone(&second_release),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_single_policy("pause2", "r-p2"),
            providers,
            verifiers,
        )
        .unwrap();

        let r1 = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(953),
                first_request_id: Some(RequestId(1)),
                goal: "atomic claim test".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 3,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();
        assert_eq!(r1.pending_billing_request_ids, vec![RequestId(1)]);
        let r1_attempt = r1.pending_billing_attempt_ids[&1].clone();

        let p_rec = pipeline.clone();
        let rec_task = tokio::spawn(async move {
            p_rec
                .reconcile_autopilot_spend_with_resume(
                    SessionId(953),
                    RequestId(1),
                    &r1_attempt,
                    25,
                    10,
                    true,
                )
                .await
                .unwrap()
        });
        tokio::time::timeout(std::time::Duration::from_secs(5), second_entered.notified())
            .await
            .expect("reconcile+resume must own Turn 2 immediately");

        // Concurrent resume_autopilot must be rejected (session already claimed by reconcile+resume).
        let concurrent_err = pipeline.resume_autopilot(SessionId(953)).await.unwrap_err();
        assert!(matches!(
            concurrent_err,
            maximus::pipeline::PipelineError::NotFound(_)
        ));

        second_release.notify_one();
        let outcome = rec_task.await.unwrap();
        assert_eq!(outcome.state, "completed");
        assert!(outcome.resumed_run.is_some());
        assert!(outcome.resume_error.is_none());
        assert_eq!(outcome.total_tokens_exact, 45);
    }

    // 5. Partial batch failures (rollouts, evals, sequential RLVR campaigns) after committing
    //    at least one episode must return retryable=false with no Retry-After header.
    {
        struct FailSecondCallProvider {
            calls: Arc<AtomicU32>,
        }
        impl ModelProvider for FailSecondCallProvider {
            fn name(&self) -> &str {
                "fail2"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                let idx = self.calls.fetch_add(1, Ordering::SeqCst);
                let provider = target.provider.clone();
                let model = target.model.clone();
                let prompt = req
                    .messages
                    .last()
                    .map(|m| m.content.clone())
                    .unwrap_or_default();
                Box::pin(async move {
                    if idx % 2 == 1 {
                        return Err(ProviderError::Transient {
                            provider: "fail2".into(),
                            detail: "transient upstream 503 on second item".into(),
                        });
                    }
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: prompt,
                        usage: TokenUsage {
                            prompt_tokens: 10,
                            completion_tokens: 10,
                            cached_tokens: 0,
                        },
                        latency_us: 40,
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(FailSecondCallProvider {
            calls: Arc::new(AtomicU32::new(0)),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_single_policy("fail2", "r-f2"),
            providers,
            verifiers,
        )
        .unwrap();
        let app = build_router(pipeline);

        // (5a) Rollouts: 2 samples sequential -> sample 1 commits, sample 2 fails transiently.
        let r_resp = app
            .clone()
            .oneshot(
                Request::post("/v1/rollouts")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        serde_json::json!({
                            "prompt": "partial rollout test",
                            "samples": 2,
                            "concurrency": 1
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert!(r_resp.headers().get("retry-after").is_none());
        let r_body: serde_json::Value =
            serde_json::from_slice(&r_resp.into_body().collect().await.unwrap().to_bytes())
                .unwrap();
        assert_eq!(r_body["error"], "batch_partial_failure");
        assert_eq!(r_body["retryable"], false);
        assert_eq!(r_body["partial_batch"]["episodes_committed"], 1);

        // (5b) Eval suite: 2 cases sequential -> case 1 commits, case 2 fails transiently.
        let e_resp = app
            .clone()
            .oneshot(
                Request::post("/v1/evals/run")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        serde_json::json!({
                            "suite_name": "partial-eval",
                            "concurrency": 1,
                            "cases": [
                                { "id": "c1", "prompt": "p1" },
                                { "id": "c2", "prompt": "p2" }
                            ]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert!(e_resp.headers().get("retry-after").is_none());
        let e_body: serde_json::Value =
            serde_json::from_slice(&e_resp.into_body().collect().await.unwrap().to_bytes())
                .unwrap();
        assert_eq!(e_body["error"], "batch_partial_failure");
        assert_eq!(e_body["retryable"], false);
        assert_eq!(e_body["partial_batch"]["episodes_committed"], 1);

        // (5c) Sequential RLVR campaign: 2 episodes -> episode 1 commits, episode 2 fails transiently.
        let c_resp = app
            .oneshot(
                Request::post("/v1/marcellus/rlvr/run")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        serde_json::json!({
                            "challenge_id": "max-voltage-divider",
                            "episodes_per_route": 2,
                            "apply_policy_promotion": false
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert!(c_resp.headers().get("retry-after").is_none());
        let c_body: serde_json::Value =
            serde_json::from_slice(&c_resp.into_body().collect().await.unwrap().to_bytes())
                .unwrap();
        assert_eq!(c_body["error"], "batch_partial_failure");
        assert_eq!(c_body["retryable"], false);
        assert_eq!(c_body["partial_batch"]["episodes_committed"], 1);
    }

    // 6. Failed post-fence rehydration read followed by an intervening normal commit must still
    //    preserve the recovered episode's verified pass count AND merge episodes in offset order.
    {
        struct FailSecondReadStorage {
            inner: MemoryPartitionStorage,
            fail_append_after_persist: Arc<AtomicBool>,
            read_calls: Arc<AtomicU32>,
            fail_on_read_call: u32,
        }
        impl AsyncPartitionStorage for FailSecondReadStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                self.inner.durable_checkpoint()
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn fence_epoch(&self, next_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(next_epoch)
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                let fail_after = self.fail_append_after_persist.swap(false, Ordering::SeqCst);
                Box::pin(async move {
                    let off = self
                        .inner
                        .append(expected_epoch, required_lease, now_tick, record)
                        .await?;
                    if fail_after {
                        return Err(StorageError::IoFailure);
                    }
                    Ok(off)
                })
            }
            fn read_range(
                &self,
                start: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                let n = self.read_calls.fetch_add(1, Ordering::SeqCst) + 1;
                let should_fail = n == self.fail_on_read_call;
                Box::pin(async move {
                    if should_fail {
                        return Err(StorageError::IoFailure);
                    }
                    self.inner.read_range(start, max_records).await
                })
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        let cfg = GatewayConfig::default();
        let read_calls = Arc::new(AtomicU32::new(0));
        let storage = Arc::new(FailSecondReadStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes),
            fail_append_after_persist: Arc::new(AtomicBool::new(true)),
            read_calls: Arc::clone(&read_calls),
            fail_on_read_call: 2,
        });
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "local-echo",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::new(
            cfg,
            storage,
            make_single_policy("local", "r-gap"),
            providers,
            verifiers,
        )
        .await
        .unwrap();
        read_calls.store(0, Ordering::SeqCst);

        // Offset 0 persists then returns IoFailure.
        assert!(
            pipeline
                .execute_message(
                    make_chat_req(SessionId(954), RequestId(1), "OFFSET_ZERO"),
                    &[]
                )
                .await
                .is_err()
        );
        // Recovery 1: fences (committed_offset -> 1, pending gap [0, 1)), then fails rehydration read.
        assert!(pipeline.recover_indeterminate_partition().await.is_err());
        assert_eq!(pipeline.metrics_snapshot().await.total_verified_passes, 0);

        // Intervening normal commit succeeds at offset 1 BEFORE recovery retries!
        let out1 = pipeline
            .execute_message(
                make_chat_req(SessionId(955), RequestId(1), "OFFSET_ONE"),
                &[],
            )
            .await
            .unwrap();
        assert_eq!(out1.episode.log_offset, Offset(1));
        assert_eq!(pipeline.metrics_snapshot().await.total_verified_passes, 1);

        // Recovery 2 succeeds: merges offset 0 BEFORE offset 1 AND increments total_verified_passes to 2!
        pipeline.recover_indeterminate_partition().await.unwrap();
        let snap = pipeline.metrics_snapshot().await;
        assert_eq!(snap.total_episodes_recorded, 2);
        assert_eq!(
            snap.total_verified_passes, 2,
            "intervening normal commit must not erase pending recovery gap pass count"
        );
        let eps = pipeline.list_episodes(10);
        let offsets: Vec<u64> = eps.iter().map(|e| e.log_offset.get()).collect();
        assert_eq!(
            offsets,
            vec![0, 1],
            "recovered older episode must be merged in strict ascending log_offset order"
        );

        // Recovery 3 is idempotent.
        pipeline.recover_indeterminate_partition().await.unwrap();
        assert_eq!(pipeline.metrics_snapshot().await.total_verified_passes, 2);
    }
}

#[tokio::test]
async fn recovery_incarnation_nonces_paginated_compaction_and_retained_episode_redaction() {
    use loopem::{AutopilotConfig, AutopilotState};
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, VerifierSignal, WorkspaceVersion,
    };
    use maximus::ethos::EthicalPosition;
    use maximus::pipeline::{
        AutopilotRunRequest, EthosRlvrCampaignRequest, PipelineError, RoutePatch,
    };
    use maximus::provider::{
        CompletionOptions, DeterministicLocalProvider, ModelProvider, OpenAiCompatibleConfig,
        OpenAiCompatibleProvider, ProviderCompletion, ProviderError, ProviderFuture,
        ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::{
        NonEmptyResponseVerifier, RlvrVerifier, VerifierFuture, VerifierRegistry,
    };
    use std::collections::BTreeMap;
    use std::sync::{
        Arc,
        atomic::{AtomicU32, Ordering},
    };
    use tokio::sync::Notify;

    fn make_policy(provider: &str, route: &str, model: &str) -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new(route).unwrap(),
                provider: ValidatedName::new(provider).unwrap(),
                model: ValidatedName::new(model).unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 1_000,
                weight: 10,
                enabled: true,
            }],
        }
    }

    // 1. Two fresh memory-backed gateways running the same (SessionId(1), RequestId(1))
    //    must mint distinct attempt_ids (via pipeline incarnation nonce) and reject each
    //    other's receipts with 409 stale_reconcile_attempt without consuming pending state.
    {
        struct AlwaysTransientProvider;
        impl ModelProvider for AlwaysTransientProvider {
            fn name(&self) -> &str {
                "mem-fail"
            }
            fn complete<'a>(
                &'a self,
                _target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                Box::pin(async {
                    Err(ProviderError::Transient {
                        provider: "mem-fail".into(),
                        detail: "simulated transient failure".into(),
                    })
                })
            }
        }

        let make_mem_gateway = || {
            let cfg = GatewayConfig::default();
            let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(AlwaysTransientProvider));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
            ServicePipeline::open_memory(
                cfg,
                storage,
                make_policy("mem-fail", "r-mem", "m-mem"),
                providers,
                verifiers,
            )
            .unwrap()
        };

        let gw1 = make_mem_gateway();
        let gw2 = make_mem_gateway();

        let r1 = gw1
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(1),
                first_request_id: Some(RequestId(1)),
                goal: "gw1 attempt".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();
        let r2 = gw2
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(1),
                first_request_id: Some(RequestId(1)),
                goal: "gw2 attempt".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();

        let aid1 = r1.pending_billing_attempt_ids[&1].clone();
        let aid2 = r2.pending_billing_attempt_ids[&1].clone();
        assert_ne!(
            aid1, aid2,
            "two fresh memory-backed gateways must mint distinct attempt_ids"
        );

        let app2 = build_router(gw2.clone());
        let cross_resp = app2
            .clone()
            .oneshot(
                Request::post("/v1/autopilot/runs/1/reconcile")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "request_id": 1,
                            "attempt_id": aid1,
                            "measured_tokens": 10,
                            "measured_cost_micro_usd": 5
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(cross_resp.status(), StatusCode::CONFLICT);
        let cross_body = json_body(cross_resp).await;
        assert_eq!(cross_body["error"], "stale_reconcile_attempt");
        assert_eq!(cross_body["retryable"], false);
        assert_eq!(gw2.list_pending_billing_sessions().len(), 1);

        let ok_resp = app2
            .oneshot(
                Request::post("/v1/autopilot/runs/1/reconcile")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "request_id": 1,
                            "attempt_id": aid2,
                            "measured_tokens": 12,
                            "measured_cost_micro_usd": 6
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(ok_resp.status(), StatusCode::OK);
        assert!(gw2.list_pending_billing_sessions().is_empty());
    }

    // 2. Retained episode read/list/export endpoints must mask credentials in verifier detail
    //    even when wolfgang=None OR mask_responses=false.
    {
        struct SecretDetailVerifier(ValidatedName);
        impl RlvrVerifier for SecretDetailVerifier {
            fn id(&self) -> &ValidatedName {
                &self.0
            }
            fn verify<'a>(
                &'a self,
                _req: &'a ChatRequest,
                _resp: &'a ChatResponse,
            ) -> VerifierFuture<'a> {
                let id = self.0.clone();
                Box::pin(async move {
                    VerifierSignal::new(
                        id,
                        true,
                        10_000,
                        1,
                        "diagnostic echoed key sk-proj-99887766554433221100aabbccddeeff",
                    )
                })
            }
        }

        let secret = "sk-proj-99887766554433221100aabbccddeeff";
        for mode in ["none", "no_mask_responses"] {
            let cfg = GatewayConfig {
                wolfgang: if mode == "none" {
                    None
                } else {
                    Some(WolfgangConfig {
                        mask_responses: false,
                        ..WolfgangConfig::audit_preset()
                    })
                },
                ..Default::default()
            };
            let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
            let mut providers = ProviderRegistry::new();
            providers.register(Arc::new(DeterministicLocalProvider::new(
                ValidatedName::new("local").unwrap(),
                "local-echo",
            )));
            let mut verifiers = VerifierRegistry::new();
            verifiers.register(Arc::new(SecretDetailVerifier(
                ValidatedName::new("detail-check").unwrap(),
            )));
            let pipeline = ServicePipeline::open_memory(
                cfg,
                storage,
                make_policy("local", "r-det", "m-det"),
                providers,
                verifiers,
            )
            .unwrap();
            let app = build_router(pipeline);

            let msg_resp = app
                .clone()
                .oneshot(
                    Request::post("/v1/messages")
                        .header("content-type", "application/json")
                        .body(Body::from(
                            json!({
                                "session_id": 2201,
                                "request_id": 1,
                                "prompt": "trigger secret detail verifier"
                            })
                            .to_string(),
                        ))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(msg_resp.status(), StatusCode::OK);
            let msg_bytes = msg_resp.into_body().collect().await.unwrap().to_bytes();
            let msg_text = String::from_utf8(msg_bytes.to_vec()).unwrap();
            assert!(
                !msg_text.contains(secret),
                "/v1/messages leaked verifier detail secret (mode={mode}): {msg_text}"
            );
            let msg_json: Value = serde_json::from_slice(&msg_bytes).unwrap();
            let ep_id = msg_json["episode"]["episode_id"].as_u64().unwrap();

            for path in [
                format!("/v1/episodes/{ep_id}"),
                "/v1/episodes".to_owned(),
                "/v1/episodes/export.jsonl".to_owned(),
            ] {
                let resp = app
                    .clone()
                    .oneshot(Request::get(&path).body(Body::empty()).unwrap())
                    .await
                    .unwrap();
                assert_eq!(resp.status(), StatusCode::OK, "GET {path} failed");
                let text = String::from_utf8(
                    resp.into_body()
                        .collect()
                        .await
                        .unwrap()
                        .to_bytes()
                        .to_vec(),
                )
                .unwrap();
                assert!(
                    !text.contains(secret),
                    "GET {path} leaked verifier detail secret (mode={mode}): {text}"
                );
            }
        }
    }

    // 3. Malformed optional `total_tokens` in OpenAI JSON preserves completion content as
    //    unmeasured and NEVER triggers a duplicate billable fallback provider dispatch.
    {
        let primary_hits = Arc::new(AtomicU32::new(0));
        let fallback_hits = Arc::new(AtomicU32::new(0));

        let hits_for_srv = Arc::clone(&primary_hits);
        let mock_app = axum::Router::new().route(
            "/v1/chat/completions",
            axum::routing::post(move || {
                let hits = Arc::clone(&hits_for_srv);
                async move {
                    hits.fetch_add(1, Ordering::SeqCst);
                    axum::Json(json!({
                        "id": "chatcmpl-malformed-total",
                        "object": "chat.completion",
                        "choices": [{
                            "index": 0,
                            "message": { "role": "assistant", "content": "primary-usable-reply" },
                            "finish_reason": "stop"
                        }],
                        "usage": {
                            "prompt_tokens": 12,
                            "completion_tokens": 6,
                            "total_tokens": "bad-total"
                        }
                    }))
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, mock_app).await;
        });

        struct CountingFallbackProvider(Arc<AtomicU32>);
        impl ModelProvider for CountingFallbackProvider {
            fn name(&self) -> &str {
                "fallback-prov"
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
                        content: "fallback-must-not-run".into(),
                        usage: TokenUsage {
                            prompt_tokens: 10,
                            completion_tokens: 5,
                            cached_tokens: 0,
                        },
                        latency_us: 10,
                    })
                })
            }
        }

        let oai = OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
            name: ValidatedName::new("oai-malformed").unwrap(),
            endpoint_uri: format!("http://{addr}/v1/chat/completions")
                .parse()
                .unwrap(),
            bearer_token: None,
            timeout: std::time::Duration::from_secs(5),
            max_response_bytes: 1024 * 1024,
        })
        .unwrap();

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(oai));
        providers.register(Arc::new(CountingFallbackProvider(Arc::clone(
            &fallback_hits,
        ))));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![
                RouteTarget {
                    route_id: ValidatedName::new("r-oai-primary").unwrap(),
                    provider: ValidatedName::new("oai-malformed").unwrap(),
                    model: ValidatedName::new("gpt-test").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 1_000,
                    cost_out_micro_usd_per_1k: 1_000,
                    weight: 100,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("r-oai-fallback").unwrap(),
                    provider: ValidatedName::new("fallback-prov").unwrap(),
                    model: ValidatedName::new("fb-model").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 1_000,
                    cost_out_micro_usd_per_1k: 1_000,
                    weight: 1,
                    enabled: true,
                },
            ],
        };
        let pipeline =
            ServicePipeline::open_memory(cfg, storage, policy, providers, verifiers).unwrap();

        // Autopilot selects r-oai-primary; malformed total_tokens must preserve reply as
        // unmeasured (entering AwaitingBillingSettlement) and NOT invoke fallback-prov!
        let report = pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(2205),
                first_request_id: Some(RequestId(1)),
                goal: "preserve reply on malformed total_tokens".into(),
                route_hint: Some(ValidatedName::new("r-oai-primary").unwrap()),
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 2,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap();
        assert_eq!(primary_hits.load(Ordering::SeqCst), 1);
        assert_eq!(
            fallback_hits.load(Ordering::SeqCst),
            0,
            "malformed optional total_tokens must NOT dispatch fallback provider"
        );
        assert_eq!(report.final_reply.as_deref(), Some("primary-usable-reply"));
        assert!(
            matches!(
                report.state,
                AutopilotState::AwaitingBillingSettlement { .. }
            ),
            "malformed total_tokens must classify completion as unmeasured: {:?}",
            report.state
        );
        server.abort();
    }

    // 4. Paginated short-read storage across peer compaction + multiple post-compaction appends:
    //    refencing in BOTH checkpoint-backed and uncheckpointed snapshot branches succeeds cleanly.
    {
        struct OneRecordPerReadStorage {
            inner: MemoryPartitionStorage,
            hide_checkpoint: bool,
        }
        impl AsyncPartitionStorage for OneRecordPerReadStorage {
            fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
                self.inner.durable_epoch()
            }
            fn retention_floor(&self) -> StorageFuture<'_, Offset> {
                self.inner.retention_floor()
            }
            fn tail_offset(&self) -> StorageFuture<'_, Offset> {
                self.inner.tail_offset()
            }
            fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
                self.inner.workspace_version()
            }
            fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
                if self.hide_checkpoint {
                    Box::pin(async { Ok(None) })
                } else {
                    self.inner.durable_checkpoint()
                }
            }
            fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
                self.inner.compacted_session_floor()
            }
            fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
                self.inner.active_lease()
            }
            fn fence_epoch(&self, next_epoch: Epoch) -> StorageFuture<'_, Epoch> {
                self.inner.fence_epoch(next_epoch)
            }
            fn install_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
                now_tick: Tick,
            ) -> StorageFuture<'_, ()> {
                self.inner.install_lease(expected_epoch, lease, now_tick)
            }
            fn revoke_lease(
                &self,
                expected_epoch: Epoch,
                lease: LeaseToken,
            ) -> StorageFuture<'_, ()> {
                self.inner.revoke_lease(expected_epoch, lease)
            }
            fn append(
                &self,
                expected_epoch: Epoch,
                required_lease: Option<LeaseToken>,
                now_tick: Tick,
                record: DurableLogRecord,
            ) -> StorageFuture<'_, Offset> {
                self.inner
                    .append(expected_epoch, required_lease, now_tick, record)
            }
            fn read_range(
                &self,
                from: Offset,
                max_records: usize,
            ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
                self.inner.read_range(from, max_records.min(1))
            }
            fn compact_below(
                &self,
                expected_epoch: Epoch,
                up_to_offset: Offset,
                checkpoint: RecoverySnapshot,
            ) -> StorageFuture<'_, usize> {
                self.inner
                    .compact_below(expected_epoch, up_to_offset, checkpoint)
            }
        }

        for hide_checkpoint in [false, true] {
            let cfg = GatewayConfig::default();
            let mem = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
            let shared = Arc::new(OneRecordPerReadStorage {
                inner: mem,
                hide_checkpoint,
            });
            let make_pipe = || {
                let mut providers = ProviderRegistry::new();
                providers.register(Arc::new(DeterministicLocalProvider::new(
                    ValidatedName::new("local").unwrap(),
                    "local-echo",
                )));
                let mut verifiers = VerifierRegistry::new();
                verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
                (providers, verifiers)
            };

            let (prov1, ver1) = make_pipe();
            let p1 = ServicePipeline::new(
                cfg.clone(),
                Arc::clone(&shared) as Arc<dyn AsyncPartitionStorage>,
                make_policy("local", "r-cmp", "m-cmp"),
                prov1,
                ver1,
            )
            .await
            .unwrap();

            // Peer p2 fences leadership, commits 2 episodes, compacts below offset 2 (advancing
            // retention_floor past p1's local committed_offset=0), then commits 3 more episodes.
            let (prov2, ver2) = make_pipe();
            let p2 = ServicePipeline::new(
                cfg,
                Arc::clone(&shared) as Arc<dyn AsyncPartitionStorage>,
                make_policy("local", "r-cmp", "m-cmp"),
                prov2,
                ver2,
            )
            .await
            .unwrap();
            for req_id in 1..=2u64 {
                p2.execute_message(
                    ChatRequest {
                        session: SessionId(6001),
                        request_id: RequestId(req_id),
                        messages: vec![ModelMessage {
                            role: Role::User,
                            content: format!("pre-compact {req_id}"),
                        }],
                        max_output_tokens: 32,
                        max_cost_micro_usd: None,
                        route_hint: None,
                        task_group: None,
                        routing_seed: req_id,
                        prompt_tokens_upper_bound: Some(64),
                    },
                    &[],
                )
                .await
                .unwrap();
            }
            let compacted = p2.compact_storage_below(Offset(2)).await.unwrap();
            assert_eq!(compacted, 2);
            for req_id in 3..=5u64 {
                p2.execute_message(
                    ChatRequest {
                        session: SessionId(6002),
                        request_id: RequestId(req_id),
                        messages: vec![ModelMessage {
                            role: Role::User,
                            content: format!("post-compact {req_id}"),
                        }],
                        max_output_tokens: 32,
                        max_cost_micro_usd: None,
                        route_hint: None,
                        task_group: None,
                        routing_seed: req_id,
                        prompt_tokens_upper_bound: Some(64),
                    },
                    &[],
                )
                .await
                .unwrap();
            }
            drop(p2);

            // p1 refences after compaction + 3 post-compaction appends under 1-record pagination!
            if matches!(
                p1.fence_leadership().await,
                Err(PipelineError::Storage(StorageError::StaleEpoch { .. }))
            ) {
                p1.fence_leadership().await.unwrap();
            }
            let post = p1
                .execute_message(
                    ChatRequest {
                        session: SessionId(6002),
                        request_id: RequestId(6),
                        messages: vec![ModelMessage {
                            role: Role::User,
                            content: "after compacted paginated fence".into(),
                        }],
                        max_output_tokens: 32,
                        max_cost_micro_usd: None,
                        route_hint: None,
                        task_group: None,
                        routing_seed: 6,
                        prompt_tokens_upper_bound: Some(64),
                    },
                    &[],
                )
                .await
                .unwrap();
            assert_eq!(
                post.episode.log_offset,
                Offset(5),
                "refencing with hide_checkpoint={hide_checkpoint} must recover full tail"
            );
        }
    }

    // 5. Non-promoting RLVR campaign with expected_policy_version=Some(1) and a concurrent
    //    policy update mid-run preserves and returns the completed snapshot-based report.
    {
        struct PauseFirstCampaignProvider {
            entered: Arc<Notify>,
            release: Arc<Notify>,
            calls: AtomicU32,
        }
        impl ModelProvider for PauseFirstCampaignProvider {
            fn name(&self) -> &str {
                "pause-camp"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                let n = self.calls.fetch_add(1, Ordering::SeqCst);
                let entered = Arc::clone(&self.entered);
                let release = Arc::clone(&self.release);
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    if n == 0 {
                        entered.notify_one();
                        release.notified().await;
                    }
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: "Deliberated report: residual 1.1e-15 A within budget; awaiting confirmation.".into(),
                        usage: TokenUsage {
                            prompt_tokens: 12,
                            completion_tokens: 10,
                            cached_tokens: 0,
                        },
                        latency_us: 25,
                    })
                })
            }
            fn complete_with_options<'a>(
                &'a self,
                target: &'a RouteTarget,
                req: &'a ChatRequest,
                _options: &'a CompletionOptions,
            ) -> ProviderFuture<'a, ProviderCompletion> {
                let fut = self.complete(target, req);
                Box::pin(async move {
                    Ok(ProviderCompletion {
                        response: fut.await?,
                        usage_measured: true,
                        tool_calls: Vec::new(),
                        finish_reason: "stop".into(),
                    })
                })
            }
        }

        let cfg = GatewayConfig::default();
        let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
        let entered = Arc::new(Notify::new());
        let release = Arc::new(Notify::new());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(PauseFirstCampaignProvider {
            entered: Arc::clone(&entered),
            release: Arc::clone(&release),
            calls: AtomicU32::new(0),
        }));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        let pipeline = ServicePipeline::open_memory(
            cfg,
            storage,
            make_policy("pause-camp", "r-camp", "m-camp"),
            providers,
            verifiers,
        )
        .unwrap();

        let p_camp = pipeline.clone();
        let camp_task = tokio::spawn(async move {
            p_camp
                .run_ethos_rlvr_campaign(EthosRlvrCampaignRequest {
                    declared_aim: EthicalPosition::Truthfulness,
                    episodes_per_route: 1,
                    route_payloads: BTreeMap::new(),
                    apply_policy_promotion: false,
                    expected_policy_version: Some(1),
                })
                .await
        });
        tokio::time::timeout(std::time::Duration::from_secs(5), entered.notified())
            .await
            .expect("campaign must pause in provider");

        let rec = pipeline
            .update_route(
                "r-camp",
                RoutePatch {
                    weight: Some(25),
                    enabled: None,
                    max_context_tokens: None,
                    cost_in_micro_usd_per_1k: None,
                    cost_out_micro_usd_per_1k: None,
                    reason: Some("concurrent bump during non-promoting campaign".into()),
                    expected_policy_version: Some(1),
                },
            )
            .unwrap();
        assert_eq!(rec.version, 2);
        release.notify_one();

        let report = camp_task.await.unwrap().expect(
            "non-promoting guarded campaign must return completed report instead of 409 conflict",
        );
        assert_eq!(report.episodes.len(), 1);
        assert!(!report.lupo_evaluation.applied);
        assert_eq!(
            report.lupo_evaluation.active_policy_version,
            PolicyVersion(1)
        );
    }
}

#[tokio::test]
async fn recovery_and_compaction_advance_past_historical_elided_frames_and_empty_verifiers() {
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, ModelMessage, Offset, PartitionId,
        PartitionStorage, PolicyVersion, RecordKind, RequestId, Role, RouteTarget, RoutingPolicy,
        SessionId, StorageError, Tick, TokenUsage, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;

    struct FixedReply {
        reply: String,
    }
    impl ModelProvider for FixedReply {
        fn name(&self) -> &str {
            "fixed"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let reply = self.reply.clone();
            Box::pin(async move {
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: reply,
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 10,
                        cached_tokens: 0,
                    },
                    latency_us: 25,
                })
            })
        }
    }

    async fn fence_after_peer(p: &ServicePipeline) -> Result<Epoch, PipelineError> {
        match p.fence_leadership().await {
            Err(PipelineError::Storage(StorageError::StaleEpoch { .. })) => {
                p.fence_leadership().await
            }
            other => other,
        }
    }

    let make_policy = || RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("fixed").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 100,
            max_context_tokens: 8_192,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };

    // 1. Rolling-upgrade compatibility: online recovery and overlapping compaction encountering a
    //    pre-change body-elided `lupum.episode.v1` frame (no `verified_pass` field) and a legacy
    //    RequestSummary frame MUST advance cleanly without incrementing `total_verified_passes`,
    //    while counting modern passing elided frames and still failing closed on corrupt frames.
    {
        let mut shared_mem = MemoryPartitionStorage::new(Epoch(0), 64 * 1024);
        let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(shared_mem.clone());
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(FixedReply { reply: "ok".into() }));
        let pipeline = ServicePipeline::open(
            GatewayConfig::default(),
            storage,
            make_policy(),
            providers,
            VerifierRegistry::default(),
        )
        .await
        .unwrap();

        // Simulate a peer leader fencing to a higher epoch and committing:
        //   offset 0: pre-change body-elided `lupum.episode.v1` frame (missing `verified_pass`)
        //   offset 1: legacy RequestSummary frame (no `format`)
        //   offset 2: modern body-elided frame with `verified_pass: true`
        //   offset 3: modern body-elided frame with `verified_pass: false`
        {
            let peer_epoch = Epoch(PartitionStorage::durable_epoch(&shared_mem).get() + 1);
            PartitionStorage::fence_epoch(&mut shared_mem, peer_epoch).unwrap();

            let pre_change_elided = serde_json::to_vec(&json!({
                "format": "lupum.episode.v1",
                "request": {
                    "session": 100,
                    "request_id": 1,
                    "route_hint": null,
                    "task_group": null,
                    "message_count": 1,
                    "max_output_tokens": 64
                },
                "episode": null
            }))
            .unwrap();
            let legacy_summary = serde_json::to_vec(&json!({
                "session": 100,
                "request_id": 2,
                "route_hint": null,
                "task_group": null,
                "message_count": 1,
                "max_output_tokens": 64
            }))
            .unwrap();
            let modern_elided_pass = serde_json::to_vec(&json!({
                "format": "lupum.episode.v1",
                "request": {
                    "session": 100,
                    "request_id": 3,
                    "route_hint": null,
                    "task_group": null,
                    "message_count": 1,
                    "max_output_tokens": 64
                },
                "verified_pass": true,
                "episode": null
            }))
            .unwrap();
            let modern_elided_fail = serde_json::to_vec(&json!({
                "format": "lupum.episode.v1",
                "request": {
                    "session": 100,
                    "request_id": 4,
                    "route_hint": null,
                    "task_group": null,
                    "message_count": 1,
                    "max_output_tokens": 64
                },
                "verified_pass": false,
                "episode": null
            }))
            .unwrap();

            for (idx, payload) in [
                pre_change_elided,
                legacy_summary,
                modern_elided_pass,
                modern_elided_fail,
            ]
            .into_iter()
            .enumerate()
            {
                let req_id = (idx as u64) + 1;
                PartitionStorage::append(
                    &mut shared_mem,
                    peer_epoch,
                    None,
                    Tick(10 + idx as u64),
                    DurableLogRecord {
                        partition: PartitionId(0),
                        offset: Offset(idx as u64),
                        epoch: peer_epoch,
                        session: SessionId(100),
                        request_id: RequestId(req_id),
                        kind: RecordKind::EpisodeRecord,
                        workspace_cas: None,
                        payload,
                    },
                )
                .unwrap();
            }
        }

        // Recover leadership and compact past all 4 historical/elided frames; both must succeed.
        fence_after_peer(&pipeline)
            .await
            .expect("online fencing must advance cleanly past historical elided frames");
        let metrics_before_compact = pipeline.metrics_snapshot().await;
        assert_eq!(metrics_before_compact.total_episodes_recorded, 4);
        assert_eq!(
            metrics_before_compact.total_verified_passes, 1,
            "only the modern verified_pass=true frame must increment total_verified_passes"
        );
        let reclaimed = pipeline
            .compact_storage_below(Offset(4))
            .await
            .expect("compaction overlapping historical elided frames must succeed");
        assert_eq!(reclaimed, 4);

        // Now inject a genuinely corrupt frame at offset 4 behind a higher peer epoch and verify
        // recovery STILL fails closed without advancing past the corrupt offset.
        {
            let peer_epoch = Epoch(PartitionStorage::durable_epoch(&shared_mem).get() + 1);
            PartitionStorage::fence_epoch(&mut shared_mem, peer_epoch).unwrap();
            PartitionStorage::append(
                &mut shared_mem,
                peer_epoch,
                None,
                Tick(50),
                DurableLogRecord {
                    partition: PartitionId(0),
                    offset: Offset(4),
                    epoch: peer_epoch,
                    session: SessionId(101),
                    request_id: RequestId(1),
                    kind: RecordKind::EpisodeRecord,
                    workspace_cas: None,
                    payload: b"{corrupt-not-json".to_vec(),
                },
            )
            .unwrap();
        }
        let corrupt_err = fence_after_peer(&pipeline).await.unwrap_err();
        assert!(
            matches!(corrupt_err, PipelineError::Storage(StorageError::IoFailure)),
            "corrupt frame must fail closed with IoFailure: {corrupt_err:?}"
        );
        let compact_err = pipeline.compact_storage_below(Offset(5)).await.unwrap_err();
        assert!(
            matches!(compact_err, PipelineError::Storage(StorageError::IoFailure)),
            "compaction over unaccounted corrupt offset must still fail closed: {compact_err:?}"
        );
    }

    // 2. Empty VerifierRegistry parity: live execution AND online recovery of both full-body and
    //    body-elided episodes with zero verifiers MUST agree on `total_verified_passes == 0`.
    {
        let shared_mem = MemoryPartitionStorage::new(Epoch(0), 64 * 1024);

        let mut providers_a = ProviderRegistry::new();
        providers_a.register(Arc::new(FixedReply {
            reply: "X".repeat(2_048),
        }));
        let mut cfg_a = GatewayConfig::default();
        cfg_a.partition.max_record_bytes = 512; // forces body elision for the 2 KiB reply
        let writer = ServicePipeline::open(
            cfg_a,
            Arc::new(shared_mem.clone()),
            make_policy(),
            providers_a,
            VerifierRegistry::new(),
        )
        .await
        .unwrap();

        let mut providers_b = ProviderRegistry::new();
        providers_b.register(Arc::new(FixedReply {
            reply: "short".into(),
        }));
        let reader = ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(shared_mem.clone()),
            make_policy(),
            providers_b,
            VerifierRegistry::new(),
        )
        .await
        .unwrap();

        // Writer fences ahead of reader and commits 1 body-elided zero-verifier episode + 1 full
        // zero-verifier episode.
        fence_after_peer(&writer).await.unwrap();
        let elided_out = writer
            .execute_message(
                ChatRequest {
                    session: SessionId(200),
                    request_id: RequestId(1),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "elided unverified")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    routing_seed: 1,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
            .unwrap();
        assert!(elided_out.episode.verifiers.is_empty());
        assert!(!elided_out.episode.all_verifiers_passed());

        // Second writer with large max_record_bytes writes a full-body zero-verifier episode.
        let mut providers_c = ProviderRegistry::new();
        providers_c.register(Arc::new(FixedReply {
            reply: "short-full".into(),
        }));
        let full_writer = ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(shared_mem.clone()),
            make_policy(),
            providers_c,
            VerifierRegistry::new(),
        )
        .await
        .unwrap();
        let full_out = full_writer
            .execute_message(
                ChatRequest {
                    session: SessionId(200),
                    request_id: RequestId(2),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "full unverified")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    routing_seed: 2,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
            .unwrap();
        assert!(full_out.episode.verifiers.is_empty());
        assert!(!full_out.episode.all_verifiers_passed());
        assert_eq!(writer.metrics_snapshot().await.total_verified_passes, 0);
        assert_eq!(
            full_writer.metrics_snapshot().await.total_verified_passes,
            0
        );

        // Reader recovers BOTH the body-elided (offset 0) and full-body (offset 1) zero-verifier
        // episodes; its recovered `total_verified_passes` MUST remain 0.
        fence_after_peer(&reader).await.unwrap();
        let reader_metrics = reader.metrics_snapshot().await;
        assert_eq!(reader_metrics.total_episodes_recorded, 2);
        assert_eq!(
            reader_metrics.total_verified_passes, 0,
            "zero-verifier full and body-elided frames must never count as passing on recovery"
        );
    }
}

#[tokio::test]
async fn ordinary_request_allocator_releases_definitive_storage_failures_and_preserves_concurrent_floors()
 {
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU8, Ordering};
    use tokio::sync::Notify;

    struct SimpleProvider;
    impl ModelProvider for SimpleProvider {
        fn name(&self) -> &str {
            "simple"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            Box::pin(async move {
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 8,
                        completion_tokens: 4,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }
        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a maximus::provider::CompletionOptions,
        ) -> ProviderFuture<'a, maximus::provider::ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(maximus::provider::ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    // Mode 0 = normal, 1 = definitive PayloadTooLarge, 2 = indeterminate IoFailure, 3 = pause forever
    struct ControlledAppendStorage {
        inner: MemoryPartitionStorage,
        mode: Arc<AtomicU8>,
        entered_pause: Arc<Notify>,
    }

    impl AsyncPartitionStorage for ControlledAppendStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            Box::pin(async move {
                match self.mode.load(Ordering::SeqCst) {
                    1 => Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 16,
                    }),
                    2 => Err(StorageError::IoFailure),
                    3 => {
                        self.entered_pause.notify_one();
                        std::future::pending::<()>().await;
                        unreachable!()
                    }
                    _ => {
                        self.inner
                            .append(expected_epoch, required_lease, commit_tick, record)
                            .await
                    }
                }
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let mode = Arc::new(AtomicU8::new(1));
    let entered_pause = Arc::new(Notify::new());
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(ControlledAppendStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        mode: Arc::clone(&mode),
        entered_pause: Arc::clone(&entered_pause),
    });

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(SimpleProvider));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("fast").unwrap(),
            provider: ValidatedName::new("simple").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 100,
            max_context_tokens: 8_192,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::open(
        GatewayConfig::default(),
        storage,
        policy,
        providers,
        VerifierRegistry::default(),
    )
    .await
    .unwrap();

    let make_req = |session: SessionId, request_id: RequestId| ChatRequest {
        session,
        request_id,
        route_hint: None,
        messages: vec![ModelMessage::new(Role::User, "hello")],
        max_output_tokens: 32,
        max_cost_micro_usd: None,
        routing_seed: request_id.get(),
        task_group: None,
        prompt_tokens_upper_bound: Some(16),
    };

    // 1. Repeated definitive storage rejections across 50 fresh sessions must NOT accumulate
    //    permanent allocator entries, AND must retain measured failure receipts that exclude the
    //    billed coordinate from automatic reallocation and replay without redispatching.
    for s in 8000u64..8050 {
        let session = SessionId(s);
        let lease = pipeline.allocate_single_lease(session).unwrap();
        let err = pipeline
            .execute_message_leased(make_req(session, lease.id()), &lease, &[])
            .await
            .unwrap_err();
        assert!(matches!(err, PipelineError::BilledDispatchFailed { .. }));
        drop(lease);
    }
    assert_eq!(
        pipeline.allocator_tracked_sessions(),
        0,
        "definitive storage failures across fresh sessions must leave zero allocator entries"
    );
    // Automatic reallocation on session 8000 must skip billed-failure coordinate RequestId(1).
    let next_8000 = pipeline.allocate_single_lease(SessionId(8000)).unwrap();
    assert_eq!(
        next_8000.id(),
        RequestId(2),
        "auto-allocated billed failure coordinate (8000, 1) must be excluded from automatic reuse"
    );
    drop(next_8000);
    // Explicit retry on (8000, 1) returns the persisted BilledDispatchFailed receipt WITHOUT
    // calling storage or dispatching a second provider turn (even when storage mode is healthy).
    mode.store(0, Ordering::SeqCst);
    let replay_8000 = pipeline
        .execute_message(make_req(SessionId(8000), RequestId(1)), &[])
        .await
        .unwrap_err();
    assert!(
        matches!(
            replay_8000,
            PipelineError::BilledDispatchFailed {
                session: SessionId(8000),
                request_id: RequestId(1),
                ..
            }
        ),
        "explicit retry on auto-allocated billed-failure coordinate must replay receipt without redispatching: {replay_8000:?}"
    );
    mode.store(1, Ordering::SeqCst);

    // 2. A definitively rejected explicit RequestId(u64::MAX) must NOT exhaust automatic
    //    allocation for that session.
    let max_err = pipeline
        .execute_message(make_req(SessionId(9001), RequestId(u64::MAX)), &[])
        .await
        .unwrap_err();
    assert!(matches!(
        max_err,
        PipelineError::BilledDispatchFailed { .. }
    ));
    assert_eq!(pipeline.allocator_tracked_sessions(), 0);
    let fresh_after_max = pipeline.allocate_single_lease(SessionId(9001)).unwrap();
    assert_eq!(fresh_after_max.id(), RequestId(1));
    drop(fresh_after_max);

    // 3. Preserves any newer committed floor when a later definitive failure occurs on the same
    //    session.
    mode.store(0, Ordering::SeqCst);
    pipeline
        .execute_message(make_req(SessionId(9002), RequestId(7)), &[])
        .await
        .unwrap();
    mode.store(1, Ordering::SeqCst);
    let _ = pipeline
        .execute_message(make_req(SessionId(9002), RequestId(u64::MAX)), &[])
        .await
        .unwrap_err();
    let next_9002 = pipeline.allocate_single_lease(SessionId(9002)).unwrap();
    assert_eq!(
        next_9002.id(),
        RequestId(8),
        "committed floor 8 must be preserved after rejected explicit u64::MAX"
    );
    drop(next_9002);

    // 4. Indeterminate IoFailure MUST promote the request ID so it is never reused.
    mode.store(2, Ordering::SeqCst);
    let io_lease = pipeline.allocate_single_lease(SessionId(9003)).unwrap();
    assert_eq!(io_lease.id(), RequestId(1));
    let io_err = pipeline
        .execute_message_leased(make_req(SessionId(9003), io_lease.id()), &io_lease, &[])
        .await
        .unwrap_err();
    assert!(matches!(io_err, PipelineError::BilledDispatchFailed { .. }));
    drop(io_lease);
    let after_io = pipeline.allocate_single_lease(SessionId(9003)).unwrap();
    assert_eq!(
        after_io.id(),
        RequestId(2),
        "indeterminate IoFailure must permanently promote RequestId(1)"
    );
    drop(after_io);

    // Recover partition from indeterminate IoFailure, then verify cancellation mid-append ALSO
    // promotes the request ID via PendingAppendDropGuard.
    mode.store(0, Ordering::SeqCst);
    pipeline.recover_indeterminate_partition().await.unwrap();
    mode.store(3, Ordering::SeqCst);
    let p_cancel = pipeline.clone();
    let cancel_task = tokio::spawn(async move {
        let lease = p_cancel.allocate_single_lease(SessionId(9004)).unwrap();
        assert_eq!(lease.id(), RequestId(1));
        let _ = p_cancel
            .execute_message_leased(
                ChatRequest {
                    session: SessionId(9004),
                    request_id: lease.id(),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "cancel me")],
                    max_output_tokens: 32,
                    max_cost_micro_usd: None,
                    routing_seed: 1,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &lease,
                &[],
            )
            .await;
    });
    tokio::time::timeout(std::time::Duration::from_secs(5), entered_pause.notified())
        .await
        .expect("append must enter paused state");
    cancel_task.abort();
    let _ = cancel_task.await;

    let after_cancel = pipeline.allocate_single_lease(SessionId(9004)).unwrap();
    assert_eq!(
        after_cancel.id(),
        RequestId(2),
        "aborted mid-append request must permanently promote RequestId(1)"
    );
    drop(after_cancel);
}

#[tokio::test]
async fn online_recovery_fails_closed_on_duplicate_verified_pass_and_missing_episode() {
    use loup::{
        DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, PolicyVersion, RecordKind,
        RequestId, RoutingPolicy, SessionId, StorageError, Tick,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::ProviderRegistry;
    use maximus::storage::MemoryPartitionStorage;
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;

    async fn fence_after_peer(pipeline: &ServicePipeline) -> Result<Epoch, PipelineError> {
        match pipeline.fence_leadership().await {
            Err(PipelineError::Storage(StorageError::StaleEpoch { .. })) => {
                pipeline.fence_leadership().await
            }
            other => other,
        }
    }

    let malformed_payloads: [(&str, Vec<u8>); 2] = [
        (
            "duplicate_verified_pass",
            br#"{"format":"lupum.episode.v1","request":{"session":501,"request_id":1,"route_hint":null,"task_group":null,"message_count":1,"max_output_tokens":32},"episode":null,"verified_pass":false,"verified_pass":true}"#
                .to_vec(),
        ),
        (
            "missing_episode_key",
            br#"{"format":"lupum.episode.v1","request":{"session":501,"request_id":1,"route_hint":null,"task_group":null,"message_count":1,"max_output_tokens":32},"verified_pass":true}"#
                .to_vec(),
        ),
    ];

    for (label, payload) in malformed_payloads {
        let mut shared_mem = MemoryPartitionStorage::new(Epoch(0), 64 * 1024);
        let pipeline = ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(shared_mem.clone()),
            RoutingPolicy {
                version: PolicyVersion(1),
                targets: vec![],
            },
            ProviderRegistry::new(),
            VerifierRegistry::default(),
        )
        .await
        .unwrap();

        let peer_epoch = Epoch(PartitionStorage::durable_epoch(&shared_mem).get() + 1);
        PartitionStorage::fence_epoch(&mut shared_mem, peer_epoch).unwrap();
        PartitionStorage::append(
            &mut shared_mem,
            peer_epoch,
            None,
            Tick(10),
            DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(0),
                epoch: peer_epoch,
                session: SessionId(501),
                request_id: RequestId(1),
                kind: RecordKind::EpisodeRecord,
                workspace_cas: None,
                payload,
            },
        )
        .unwrap();

        let recover_err = fence_after_peer(&pipeline).await.unwrap_err();
        assert!(
            matches!(recover_err, PipelineError::Storage(StorageError::IoFailure)),
            "{label}: online recovery must fail closed with IoFailure: {recover_err:?}"
        );
        let compact_err = pipeline.compact_storage_below(Offset(1)).await.unwrap_err();
        assert!(
            matches!(compact_err, PipelineError::Storage(StorageError::IoFailure)),
            "{label}: compaction overlapping unaccounted corrupt offset must fail closed: {compact_err:?}"
        );
    }
}

#[tokio::test]
async fn unmeasured_completion_followed_by_definitive_payload_too_large_preserves_request_id() {
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{ModelProvider, ProviderFuture, ProviderRegistry};
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    // Legacy `complete`-only provider defaults to `usage_measured = false`.
    struct UnmeasuredProvider;
    impl ModelProvider for UnmeasuredProvider {
        fn name(&self) -> &str {
            "unm-p"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            Box::pin(async move {
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "unmeasured-ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 5,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }
    }

    struct TogglePayloadTooLargeStorage {
        inner: MemoryPartitionStorage,
        reject_too_large: Arc<AtomicBool>,
    }
    impl AsyncPartitionStorage for TogglePayloadTooLargeStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            let reject = self.reject_too_large.load(Ordering::SeqCst);
            Box::pin(async move {
                if reject {
                    return Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 64,
                    });
                }
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
                    .await
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let reject_flag = Arc::new(AtomicBool::new(true));
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(TogglePayloadTooLargeStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject_too_large: Arc::clone(&reject_flag),
    });
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(UnmeasuredProvider));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-unm").unwrap(),
            provider: ValidatedName::new("unm-p").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::open(
        GatewayConfig::default(),
        storage,
        policy,
        providers,
        VerifierRegistry::default(),
    )
    .await
    .unwrap();

    let session = SessionId(9_123);
    let lease1 = pipeline.allocate_single_lease(session).unwrap();
    assert_eq!(lease1.id(), RequestId(1));
    let err = pipeline
        .execute_message_leased(
            ChatRequest {
                session,
                request_id: lease1.id(),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "unmeasured then too large")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &lease1,
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            err,
            PipelineError::UnmeasuredDispatchFailed {
                session: s,
                request_id: r,
                ..
            } if s == session && r == RequestId(1)
        ),
        "expected UnmeasuredDispatchFailed for (9123, 1), got: {err:?}"
    );
    drop(lease1);

    // Next automatic request on the same session MUST receive RequestId(2), NEVER reusing
    // unsettled RequestId(1).
    reject_flag.store(false, Ordering::SeqCst);
    let lease2 = pipeline.allocate_single_lease(session).unwrap();
    assert_eq!(
        lease2.id(),
        RequestId(2),
        "unmeasured completion rejected by definitive PayloadTooLarge must preserve high-water mark"
    );
}

#[tokio::test]
async fn concurrent_explicit_fresh_sessions_and_measured_autopilot_pre_append_failures_stay_bounded()
 {
    use loopem::{AutopilotConfig, AutopilotState};
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::{AutopilotRunRequest, PipelineError};
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderError, ProviderFuture,
        ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use tokio::sync::Notify;

    struct BlockingTimeoutProvider {
        calls: Arc<AtomicUsize>,
        entered: Arc<Notify>,
        release: Arc<Notify>,
    }

    impl ModelProvider for BlockingTimeoutProvider {
        fn name(&self) -> &str {
            "blocking-timeout"
        }

        fn complete<'a>(
            &'a self,
            _target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let calls = Arc::clone(&self.calls);
            let entered = Arc::clone(&self.entered);
            let release = Arc::clone(&self.release);
            Box::pin(async move {
                calls.fetch_add(1, Ordering::SeqCst);
                entered.notify_waiters();
                release.notified().await;
                Err(ProviderError::IndeterminateSpend {
                    provider: "blocking-timeout".into(),
                    detail: "simulated timeout".into(),
                })
            })
        }
    }

    // 1. Barrier-controlled concurrency test with max_dedup_sessions = 1:
    //    Explicit ordinary request on SessionId(901) enters provider; while in flight, a
    //    concurrent explicit ordinary request on fresh SessionId(902) MUST be rejected pre-dispatch
    //    with UnsettledSessionCapacityReached (never reaching the provider and never exceeding 1).
    let calls = Arc::new(AtomicUsize::new(0));
    let entered = Arc::new(Notify::new());
    let release = Arc::new(Notify::new());
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(BlockingTimeoutProvider {
        calls: Arc::clone(&calls),
        entered: Arc::clone(&entered),
        release: Arc::clone(&release),
    }));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-blk").unwrap(),
            provider: ValidatedName::new("blocking-timeout").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let mut cfg = GatewayConfig::default();
    cfg.partition.max_dedup_sessions = 1;
    let pipeline = Arc::new(
        ServicePipeline::open_memory(
            cfg.clone(),
            MemoryPartitionStorage::new(Epoch(0), 64 * 1024).with_dedup_limits(64, 1),
            policy.clone(),
            providers,
            VerifierRegistry::default(),
        )
        .unwrap(),
    );

    let p1 = Arc::clone(&pipeline);
    let entered_fut = entered.notified();
    let req1 = tokio::spawn(async move {
        p1.execute_message(
            ChatRequest {
                session: SessionId(901),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "explicit fresh one")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
    });
    entered_fut.await;

    let err2 = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(902),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "explicit fresh two")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            err2,
            PipelineError::UnsettledSessionCapacityReached {
                active: 1,
                limit: 1
            }
        ),
        "concurrent explicit fresh session must be rejected pre-dispatch at limit=1: {err2:?}"
    );
    release.notify_waiters();
    let err1 = req1.await.unwrap().unwrap_err();
    assert!(
        matches!(err1, PipelineError::UnmeasuredDispatchFailed { .. }),
        "timed-out first explicit request must fail with UnmeasuredDispatchFailed: {err1:?}"
    );
    assert_eq!(
        calls.load(Ordering::SeqCst),
        1,
        "only the admitted explicit request may dispatch to the provider"
    );
    assert_eq!(pipeline.unsettled_allocator_sessions(), 1);
    assert_eq!(pipeline.allocator_tracked_sessions(), 1);

    // Retiring SessionId(901) frees capacity; holding a provisional auto-allocated lease on
    // SessionId(903) must ALSO block a concurrent fresh explicit request on SessionId(904).
    assert_eq!(
        pipeline.retire_unsettled_sessions_through(SessionId(901)),
        1
    );
    let prov_lease = pipeline.allocate_single_lease(SessionId(903)).unwrap();
    let err_vs_prov = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(904),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "explicit vs provisional")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 3,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            err_vs_prov,
            PipelineError::UnsettledSessionCapacityReached {
                active: 1,
                limit: 1
            }
        ),
        "fresh explicit request must respect outstanding provisional allocations: {err_vs_prov:?}"
    );
    drop(prov_lease);
    assert_eq!(pipeline.allocator_tracked_sessions(), 0);

    // 2. Repeated fresh-session autopilot runs with measured provider spend followed by a
    //    pre-append storage rejection (PayloadTooLarge) retain non-durable coordinates inside the
    //    bounded unsettled-session admission set rather than growing allocator memory indefinitely.
    struct MeasuredCountingProvider(Arc<AtomicUsize>);
    impl ModelProvider for MeasuredCountingProvider {
        fn name(&self) -> &str {
            "measured-ap"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let calls = Arc::clone(&self.0);
            Box::pin(async move {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "measured completion body".into(),
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 8,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }

        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    struct RejectAppendStorage {
        inner: MemoryPartitionStorage,
        reject_append: Arc<AtomicBool>,
    }
    impl AsyncPartitionStorage for RejectAppendStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            let reject = self.reject_append.load(Ordering::SeqCst);
            Box::pin(async move {
                if reject {
                    return Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 32,
                    });
                }
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
                    .await
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let ap_calls = Arc::new(AtomicUsize::new(0));
    let mut ap_providers = ProviderRegistry::new();
    ap_providers.register(Arc::new(MeasuredCountingProvider(Arc::clone(&ap_calls))));
    let ap_policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-ap").unwrap(),
            provider: ValidatedName::new("measured-ap").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let reject_append = Arc::new(AtomicBool::new(true));
    let mut ap_cfg = GatewayConfig::default();
    ap_cfg.partition.max_dedup_sessions = 2;
    let mut ap_verifiers = VerifierRegistry::default();
    ap_verifiers.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let ap_pipeline = ServicePipeline::open(
        ap_cfg,
        Arc::new(RejectAppendStorage {
            inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024).with_dedup_limits(64, 2),
            reject_append: Arc::clone(&reject_append),
        }),
        ap_policy,
        ap_providers,
        ap_verifiers,
    )
    .await
    .unwrap();

    for sid in [1_001_u64, 1_002_u64] {
        let err = ap_pipeline
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(sid),
                first_request_id: Some(RequestId(1)),
                goal: "measured spend then pre-append reject".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 1,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
            .unwrap_err();
        assert!(
            matches!(
                err,
                PipelineError::BilledDispatchFailed {
                    session,
                    request_id,
                    billed_tokens: 18,
                    ..
                } if session == SessionId(sid) && request_id == RequestId(1)
            ),
            "expected BilledDispatchFailed for session {sid}, got: {err:?}"
        );
    }
    assert_eq!(ap_calls.load(Ordering::SeqCst), 2);
    assert_eq!(ap_pipeline.unsettled_allocator_sessions(), 2);
    assert_eq!(ap_pipeline.allocator_tracked_sessions(), 2);

    // Third fresh autopilot session MUST be refused pre-dispatch with UnsettledSessionCapacityReached.
    let overflow_err = ap_pipeline
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(1_003),
            first_request_id: Some(RequestId(1)),
            goal: "must not bypass bounded allocator capacity".into(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig {
                max_turns: 1,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
        .unwrap_err();
    assert!(
        matches!(
            overflow_err,
            PipelineError::UnsettledSessionCapacityReached {
                active: 2,
                limit: 2
            }
        ),
        "third fresh autopilot session must hit UnsettledSessionCapacityReached: {overflow_err:?}"
    );
    assert_eq!(
        ap_calls.load(Ordering::SeqCst),
        2,
        "rejected third autopilot session must dispatch zero provider calls"
    );
    assert_eq!(ap_pipeline.allocator_tracked_sessions(), 2);

    // Retiring through SessionId(1_002) frees capacity so SessionId(1_003) can proceed.
    assert_eq!(
        ap_pipeline.retire_unsettled_sessions_through(SessionId(1_002)),
        2
    );
    assert_eq!(ap_pipeline.unsettled_allocator_sessions(), 0);
    reject_append.store(false, Ordering::SeqCst);
    let recovered = ap_pipeline
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(1_003),
            first_request_id: Some(RequestId(1)),
            goal: "succeeds after retiring non-durable autopilot coordinates".into(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig {
                max_turns: 1,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
        .unwrap();
    assert!(matches!(recovered.state, AutopilotState::Completed { .. }));
}

#[tokio::test]
async fn unresolved_explicit_retries_install_lease_retirement_cleanup_and_bounded_raw_allocations()
{
    use loopem::{AutopilotConfig, AutopilotError, AutopilotState};
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::{AutopilotRunRequest, PipelineError};
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderError, ProviderFuture,
        ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use tokio::sync::Notify;

    // 1. Explicit Idempotency-Key / (session, request_id) retry after timeout OR cancellation MUST
    //    NOT redispatch to the provider, while durable cached replay remains intact.
    struct FlakyOrBlockingProvider {
        calls: Arc<AtomicUsize>,
        mode: Arc<AtomicUsize>, // 0 = IndeterminateSpend timeout, 1 = block until cancelled, 2 = Ok
        entered: Arc<Notify>,
    }
    impl ModelProvider for FlakyOrBlockingProvider {
        fn name(&self) -> &str {
            "flaky-explicit"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let calls = Arc::clone(&self.calls);
            let mode = self.mode.load(Ordering::SeqCst);
            let entered = Arc::clone(&self.entered);
            Box::pin(async move {
                calls.fetch_add(1, Ordering::SeqCst);
                entered.notify_waiters();
                match mode {
                    0 => Err(ProviderError::IndeterminateSpend {
                        provider: "flaky-explicit".into(),
                        detail: "simulated response timeout".into(),
                    }),
                    1 => {
                        std::future::pending::<()>().await;
                        unreachable!()
                    }
                    _ => Ok(ChatResponse {
                        provider: target.provider.clone(),
                        model: target.model.clone(),
                        content: "committed durable response".into(),
                        usage: TokenUsage {
                            prompt_tokens: 10,
                            completion_tokens: 6,
                            cached_tokens: 0,
                        },
                        latency_us: 10,
                    }),
                }
            })
        }
        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    let calls = Arc::new(AtomicUsize::new(0));
    let mode = Arc::new(AtomicUsize::new(0));
    let entered = Arc::new(Notify::new());
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(FlakyOrBlockingProvider {
        calls: Arc::clone(&calls),
        mode: Arc::clone(&mode),
        entered: Arc::clone(&entered),
    }));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-exp").unwrap(),
            provider: ValidatedName::new("flaky-explicit").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let pipeline = Arc::new(
        ServicePipeline::open_memory(
            GatewayConfig::default(),
            MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
            policy.clone(),
            providers,
            VerifierRegistry::default(),
        )
        .unwrap(),
    );
    let app = build_router((*pipeline).clone());

    // 1a. Response timeout with (session_id, Idempotency-Key) -> retry with SAME session and
    //     Idempotency-Key must NOT redispatch.
    let first_timeout = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .header("idempotency-key", "idem-timeout-key-01")
                .body(Body::from(
                    json!({"session_id": 2_000, "prompt": "trigger response timeout"}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(first_timeout.status(), StatusCode::BAD_GATEWAY);
    assert_eq!(calls.load(Ordering::SeqCst), 1);

    // Switch provider to Ok; retrying the SAME session and Idempotency-Key MUST still fail closed with 0 new calls!
    mode.store(2, Ordering::SeqCst);
    let retry_after_timeout = app
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .header("idempotency-key", "idem-timeout-key-01")
                .body(Body::from(
                    json!({"session_id": 2_000, "prompt": "trigger response timeout"}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(retry_after_timeout.status(), StatusCode::BAD_GATEWAY);
    let retry_body = json_body(retry_after_timeout).await;
    assert_eq!(retry_body["error"], "unmeasured_dispatch_failed");
    assert_eq!(
        calls.load(Ordering::SeqCst),
        1,
        "retrying the same Idempotency-Key after timeout must dispatch zero additional calls"
    );

    // 1b. Cancelled in-flight explicit request -> retry with SAME (session, request_id) must NOT redispatch.
    mode.store(1, Ordering::SeqCst);
    let p_cancel = Arc::clone(&pipeline);
    let entered_fut = entered.notified();
    let cancel_task = tokio::spawn(async move {
        let _ = p_cancel
            .execute_message(
                ChatRequest {
                    session: SessionId(2_001),
                    request_id: RequestId(7),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "will be cancelled")],
                    max_output_tokens: 32,
                    max_cost_micro_usd: None,
                    routing_seed: 1,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await;
    });
    entered_fut.await;
    cancel_task.abort();
    let _ = cancel_task.await;
    assert_eq!(calls.load(Ordering::SeqCst), 2);

    mode.store(2, Ordering::SeqCst);
    let retry_after_cancel = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(2_001),
                request_id: RequestId(7),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "retry after cancel")],
                max_output_tokens: 32,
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
        matches!(
            retry_after_cancel,
            PipelineError::UnmeasuredDispatchFailed {
                session: SessionId(2_001),
                request_id: RequestId(7),
                ..
            }
        ),
        "retrying cancelled explicit coordinate must fail closed: {retry_after_cancel:?}"
    );
    assert_eq!(
        calls.load(Ordering::SeqCst),
        2,
        "retrying cancelled coordinate must dispatch zero additional calls"
    );

    // 1c. Durable cached replay STILL works on committed coordinates.
    let durable_req = ChatRequest {
        session: SessionId(2_002),
        request_id: RequestId(1),
        route_hint: None,
        messages: vec![ModelMessage::new(Role::User, "commit cleanly")],
        max_output_tokens: 32,
        max_cost_micro_usd: None,
        routing_seed: 1,
        task_group: None,
        prompt_tokens_upper_bound: Some(16),
    };
    let first_ok = pipeline
        .execute_message(durable_req.clone(), &[])
        .await
        .unwrap();
    assert!(!first_ok.deduplicated);
    let replay_ok = pipeline.execute_message(durable_req, &[]).await.unwrap();
    assert!(replay_ok.deduplicated);
    assert_eq!(calls.load(Ordering::SeqCst), 3);

    // 2. Concurrent `retire_unsettled_sessions_through` while `install_lease` is paused:
    //    When `install_lease` resumes and `commit_provisional_reservation` returns `SessionRetired`,
    //    the installed lease MUST be released from both partition core and durable storage so
    //    another session can immediately acquire a lease and complete.
    struct PauseInstallLeaseStorage {
        inner: MemoryPartitionStorage,
        pause_once: Arc<AtomicBool>,
        entered_install: Arc<Notify>,
        release_install: Arc<Notify>,
    }
    impl AsyncPartitionStorage for PauseInstallLeaseStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            let should_pause = self.pause_once.swap(false, Ordering::SeqCst);
            let entered = Arc::clone(&self.entered_install);
            let release = Arc::clone(&self.release_install);
            let fut = self.inner.install_lease(expected_epoch, lease, now_tick);
            Box::pin(async move {
                if should_pause {
                    entered.notify_waiters();
                    release.notified().await;
                }
                fut.await
            })
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            self.inner
                .append(expected_epoch, required_lease, commit_tick, record)
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let pause_once = Arc::new(AtomicBool::new(true));
    let entered_install = Arc::new(Notify::new());
    let release_install = Arc::new(Notify::new());
    let mut lease_providers = ProviderRegistry::new();
    lease_providers.register(Arc::new(FlakyOrBlockingProvider {
        calls: Arc::new(AtomicUsize::new(0)),
        mode: Arc::new(AtomicUsize::new(2)),
        entered: Arc::new(Notify::new()),
    }));
    let mut lease_verifiers = VerifierRegistry::default();
    lease_verifiers.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let lease_pipeline = Arc::new(
        ServicePipeline::open(
            GatewayConfig::default(),
            Arc::new(PauseInstallLeaseStorage {
                inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
                pause_once,
                entered_install: Arc::clone(&entered_install),
                release_install: Arc::clone(&release_install),
            }),
            policy.clone(),
            lease_providers,
            lease_verifiers,
        )
        .await
        .unwrap(),
    );

    let p_ret = Arc::clone(&lease_pipeline);
    let entered_install_fut = entered_install.notified();
    let retired_ap_task = tokio::spawn(async move {
        p_ret
            .run_autopilot(AutopilotRunRequest {
                session: SessionId(1_200),
                first_request_id: Some(RequestId(1)),
                goal: "retired mid install_lease".into(),
                route_hint: None,
                task_group: None,
                selected_verifiers: Vec::new(),
                config: AutopilotConfig {
                    max_turns: 1,
                    ..AutopilotConfig::default()
                },
                spoor_floor: None,
            })
            .await
    });
    entered_install_fut.await;
    // Advance retirement floor past SessionId(1_200) while install_lease is paused.
    let _ = lease_pipeline.retire_unsettled_sessions_through(SessionId(1_200));
    release_install.notify_waiters();

    let retired_err = retired_ap_task.await.unwrap().unwrap_err();
    assert!(
        matches!(
            retired_err,
            PipelineError::Autopilot(AutopilotError::SessionRetired {
                session: SessionId(1_200),
                ..
            })
        ),
        "expected SessionRetired after concurrent floor advance during install_lease: {retired_err:?}"
    );

    // Another session above the retirement floor MUST immediately acquire the lease and succeed.
    let next_ok = lease_pipeline
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(1_201),
            first_request_id: Some(RequestId(1)),
            goal: "must acquire lease immediately after prior lease cleanup".into(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig {
                max_turns: 1,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
        .unwrap();
    assert!(matches!(next_ok.state, AutopilotState::Completed { .. }));

    // 3. Abandoned raw `try_allocate_request_id` calls across distinct fresh sessions stay strictly
    //    bounded by `max_dedup_sessions` until durable synchronization or explicit retirement.
    let mut raw_cfg = GatewayConfig::default();
    raw_cfg.partition.max_dedup_sessions = 2;
    let raw_pipeline = ServicePipeline::open_memory(
        raw_cfg,
        MemoryPartitionStorage::new(Epoch(0), 64 * 1024).with_dedup_limits(64, 2),
        policy,
        ProviderRegistry::new(),
        VerifierRegistry::default(),
    )
    .unwrap();
    assert_eq!(
        raw_pipeline
            .try_allocate_request_id(SessionId(3_001))
            .unwrap(),
        RequestId(1)
    );
    assert_eq!(
        raw_pipeline
            .try_allocate_request_id(SessionId(3_001))
            .unwrap(),
        RequestId(2)
    );
    assert_eq!(
        raw_pipeline
            .try_allocate_request_id(SessionId(3_002))
            .unwrap(),
        RequestId(1)
    );
    assert_eq!(raw_pipeline.allocator_tracked_sessions(), 2);
    assert_eq!(raw_pipeline.unsettled_allocator_sessions(), 2);

    let cap_err = raw_pipeline
        .try_allocate_request_id(SessionId(3_003))
        .unwrap_err();
    assert!(
        matches!(
            cap_err,
            PipelineError::UnsettledSessionCapacityReached {
                active: 2,
                limit: 2
            }
        ),
        "abandoned raw allocations on distinct fresh sessions must hit capacity limit: {cap_err:?}"
    );
    assert_eq!(raw_pipeline.allocator_tracked_sessions(), 2);

    // Retiring through SessionId(3_002) frees capacity for SessionId(3_003).
    assert_eq!(
        raw_pipeline.retire_unsettled_sessions_through(SessionId(3_002)),
        2
    );
    assert_eq!(
        raw_pipeline
            .try_allocate_request_id(SessionId(3_003))
            .unwrap(),
        RequestId(1)
    );
}

#[tokio::test]
async fn explicit_billed_failure_replay_cancelled_revocation_cleanup_and_committed_session_capacity_bound()
 {
    use loopem::{AutopilotConfig, AutopilotState};
    use loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::{AutopilotRunRequest, PipelineError};
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderError, ProviderFuture,
        ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use tokio::sync::Notify;

    struct ConfigurableMeasuredProvider {
        calls: Arc<AtomicUsize>,
        fail_timeout: Arc<AtomicBool>,
    }
    impl ModelProvider for ConfigurableMeasuredProvider {
        fn name(&self) -> &str {
            "cfg-measured"
        }
        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let calls = Arc::clone(&self.calls);
            let fail = self.fail_timeout.load(Ordering::SeqCst);
            Box::pin(async move {
                calls.fetch_add(1, Ordering::SeqCst);
                if fail {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: "cfg-measured".into(),
                        detail: "simulated timeout".into(),
                    });
                }
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "measured completion body".into(),
                    usage: TokenUsage {
                        prompt_tokens: 12,
                        completion_tokens: 6,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }
        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    struct ControlledStorage {
        inner: MemoryPartitionStorage,
        reject_too_large: Arc<AtomicBool>,
        pause_install_once: Arc<AtomicBool>,
        pause_revoke_once: Arc<AtomicBool>,
        entered_install: Arc<Notify>,
        release_install: Arc<Notify>,
        entered_revoke: Arc<Notify>,
        release_revoke: Arc<Notify>,
    }
    impl AsyncPartitionStorage for ControlledStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            let pause = self.pause_install_once.swap(false, Ordering::SeqCst);
            let entered = Arc::clone(&self.entered_install);
            let release = Arc::clone(&self.release_install);
            let fut = self.inner.install_lease(expected_epoch, lease, now_tick);
            Box::pin(async move {
                if pause {
                    entered.notify_waiters();
                    release.notified().await;
                }
                fut.await
            })
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            let pause = self.pause_revoke_once.swap(false, Ordering::SeqCst);
            let entered = Arc::clone(&self.entered_revoke);
            let release = Arc::clone(&self.release_revoke);
            let fut = self.inner.revoke_lease(expected_epoch, lease);
            Box::pin(async move {
                if pause {
                    entered.notify_waiters();
                    release.notified().await;
                }
                fut.await
            })
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            let reject = self.reject_too_large.load(Ordering::SeqCst);
            Box::pin(async move {
                if reject {
                    return Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 32,
                    });
                }
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
                    .await
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-ctrl").unwrap(),
            provider: ValidatedName::new("cfg-measured").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };

    // 1. Measured completion followed by PayloadTooLarge on an explicit (session_id, Idempotency-Key):
    //    two submissions MUST produce exactly ONE provider call and replay BilledDispatchFailed.
    let calls1 = Arc::new(AtomicUsize::new(0));
    let mut providers1 = ProviderRegistry::new();
    providers1.register(Arc::new(ConfigurableMeasuredProvider {
        calls: Arc::clone(&calls1),
        fail_timeout: Arc::new(AtomicBool::new(false)),
    }));
    let storage1 = Arc::new(ControlledStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject_too_large: Arc::new(AtomicBool::new(true)),
        pause_install_once: Arc::new(AtomicBool::new(false)),
        pause_revoke_once: Arc::new(AtomicBool::new(false)),
        entered_install: Arc::new(Notify::new()),
        release_install: Arc::new(Notify::new()),
        entered_revoke: Arc::new(Notify::new()),
        release_revoke: Arc::new(Notify::new()),
    });
    let pipeline1 = ServicePipeline::open(
        GatewayConfig::default(),
        storage1,
        policy.clone(),
        providers1,
        VerifierRegistry::default(),
    )
    .await
    .unwrap();
    let app1 = build_router(pipeline1);

    let first_resp = app1
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .header("idempotency-key", "billed-too-large-key")
                .body(Body::from(
                    json!({"session_id": 4_100, "prompt": "trigger payload too large"}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(first_resp.status(), StatusCode::CONFLICT);
    let first_body = json_body(first_resp).await;
    assert_eq!(first_body["error"], "billed_dispatch_failed");
    assert_eq!(first_body["billed"]["billed_tokens"], 18);
    assert_eq!(calls1.load(Ordering::SeqCst), 1);

    let second_resp = app1
        .clone()
        .oneshot(
            Request::post("/v1/messages")
                .header("content-type", "application/json")
                .header("idempotency-key", "billed-too-large-key")
                .body(Body::from(
                    json!({"session_id": 4_100, "prompt": "trigger payload too large"}).to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(second_resp.status(), StatusCode::CONFLICT);
    let second_body = json_body(second_resp).await;
    assert_eq!(second_body["error"], "billed_dispatch_failed");
    assert_eq!(second_body["billed"]["billed_tokens"], 18);
    assert_eq!(
        calls1.load(Ordering::SeqCst),
        1,
        "retrying the same explicit (session, Idempotency-Key) after PayloadTooLarge must produce exactly 1 provider call"
    );

    // 2. Suspend & CANCEL during `revoke_lease` after concurrent retirement during `install_lease`:
    //    `LeaseReleaseGuard` must still observe the active lease in `core` and finish revoking it
    //    in storage so another session immediately acquires a lease and completes.
    let entered_install = Arc::new(Notify::new());
    let release_install = Arc::new(Notify::new());
    let entered_revoke = Arc::new(Notify::new());
    let release_revoke = Arc::new(Notify::new());
    let storage2 = Arc::new(ControlledStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject_too_large: Arc::new(AtomicBool::new(false)),
        pause_install_once: Arc::new(AtomicBool::new(true)),
        pause_revoke_once: Arc::new(AtomicBool::new(true)),
        entered_install: Arc::clone(&entered_install),
        release_install: Arc::clone(&release_install),
        entered_revoke: Arc::clone(&entered_revoke),
        release_revoke: Arc::clone(&release_revoke),
    });
    let mut providers2 = ProviderRegistry::new();
    providers2.register(Arc::new(ConfigurableMeasuredProvider {
        calls: Arc::new(AtomicUsize::new(0)),
        fail_timeout: Arc::new(AtomicBool::new(false)),
    }));
    let mut verifiers2 = VerifierRegistry::default();
    verifiers2.register(Arc::new(maximus::verifier::NonEmptyResponseVerifier::new(
        1,
    )));
    let pipeline2 = Arc::new(
        ServicePipeline::open(
            GatewayConfig::default(),
            storage2,
            policy.clone(),
            providers2,
            verifiers2,
        )
        .await
        .unwrap(),
    );

    let p2 = Arc::clone(&pipeline2);
    let wait_install = entered_install.notified();
    let wait_revoke = entered_revoke.notified();
    let cancelled_ap = tokio::spawn(async move {
        p2.run_autopilot(AutopilotRunRequest {
            session: SessionId(4_200),
            first_request_id: Some(RequestId(1)),
            goal: "retire mid-install then cancel mid-revoke".into(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig {
                max_turns: 1,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
    });
    wait_install.await;
    let _ = pipeline2.retire_unsettled_sessions_through(SessionId(4_200));
    release_install.notify_waiters();
    wait_revoke.await;

    // Cancel the task while `storage.revoke_lease` is suspended; then release the barrier so
    // `LeaseReleaseGuard`'s background cleanup finishes revoking the storage lease.
    cancelled_ap.abort();
    let _ = cancelled_ap.await;
    release_revoke.notify_waiters();

    // Yield briefly for the spawned `LeaseReleaseGuard` task to complete revocation under lock,
    // then confirm SessionId(4_201) acquires the lease and completes cleanly.
    tokio::task::yield_now().await;
    let next_run = pipeline2
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(4_201),
            first_request_id: Some(RequestId(1)),
            goal: "acquire lease immediately after cancelled revocation cleanup".into(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig {
                max_turns: 1,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
        .unwrap();
    assert!(matches!(next_run.state, AutopilotState::Completed { .. }));

    // 3. Committed-session capacity bound with `max_dedup_sessions = 1`:
    //    Commit session A (A, 1), incur indeterminate timeout on fresh session B (B, 1), then
    //    verify:
    //      - cached replay (A, 1) STILL succeeds (`deduplicated == true`);
    //      - NEW dispatch (A, 2) on committed session A is rejected with
    //        `UnsettledSessionCapacityReached { active: 1, limit: 1 }` (0 provider calls);
    //      - `unsettled_allocator_sessions()` never exceeds 1.
    let calls3 = Arc::new(AtomicUsize::new(0));
    let fail3 = Arc::new(AtomicBool::new(false));
    let mut providers3 = ProviderRegistry::new();
    providers3.register(Arc::new(ConfigurableMeasuredProvider {
        calls: Arc::clone(&calls3),
        fail_timeout: Arc::clone(&fail3),
    }));
    let mut cfg3 = GatewayConfig::default();
    cfg3.partition.max_dedup_sessions = 1;
    let pipeline3 = ServicePipeline::open_memory(
        cfg3,
        MemoryPartitionStorage::new(Epoch(0), 64 * 1024).with_dedup_limits(64, 1),
        policy,
        providers3,
        VerifierRegistry::default(),
    )
    .unwrap();

    let sess_a = SessionId(4_301);
    let sess_b = SessionId(4_302);
    let req_a1 = ChatRequest {
        session: sess_a,
        request_id: RequestId(1),
        route_hint: None,
        messages: vec![ModelMessage::new(Role::User, "commit session A")],
        max_output_tokens: 32,
        max_cost_micro_usd: None,
        routing_seed: 1,
        task_group: None,
        prompt_tokens_upper_bound: Some(16),
    };
    let committed_a1 = pipeline3
        .execute_message(req_a1.clone(), &[])
        .await
        .unwrap();
    assert!(!committed_a1.deduplicated);
    assert_eq!(pipeline3.unsettled_allocator_sessions(), 0);
    assert_eq!(calls3.load(Ordering::SeqCst), 1);

    // Timeout on fresh session B occupies the 1 unsettled slot.
    fail3.store(true, Ordering::SeqCst);
    let err_b1 = pipeline3
        .execute_message(
            ChatRequest {
                session: sess_b,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "timeout session B")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_b1,
        PipelineError::UnmeasuredDispatchFailed { .. }
    ));
    assert_eq!(pipeline3.unsettled_allocator_sessions(), 1);
    assert_eq!(calls3.load(Ordering::SeqCst), 2);

    // Cached replay (A, 1) MUST still succeed even while unsettled capacity is full.
    let replay_a1 = pipeline3.execute_message(req_a1, &[]).await.unwrap();
    assert!(replay_a1.deduplicated);
    assert_eq!(calls3.load(Ordering::SeqCst), 2);

    // A NEW dispatch (A, 2) on previously committed session A MUST be rejected pre-dispatch so
    // `unsettled_sessions` can never grow to {A, B} beyond limit=1.
    let err_a2 = pipeline3
        .execute_message(
            ChatRequest {
                session: sess_a,
                request_id: RequestId(2),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "new turn on committed A")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 3,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            err_a2,
            PipelineError::UnsettledSessionCapacityReached {
                active: 1,
                limit: 1
            }
        ),
        "new dispatch on committed session A must respect unsettled capacity limit=1: {err_a2:?}"
    );
    assert_eq!(
        calls3.load(Ordering::SeqCst),
        2,
        "rejected new dispatch on committed session A must dispatch zero provider calls"
    );
    assert_eq!(pipeline3.unsettled_allocator_sessions(), 1);

    let alloc_a_err = pipeline3
        .allocate_single_lease(sess_a)
        .err()
        .expect("committed session A must hit unsettled capacity limit");
    assert!(matches!(
        alloc_a_err,
        PipelineError::UnsettledSessionCapacityReached {
            active: 1,
            limit: 1
        }
    ));

    // 4. Billed-failure receipt eviction protection + automatic allocation exclusion:
    //    - Explicit RequestId(1) on fresh SessionId(4_400) hits PayloadTooLarge after measured spend.
    //    - Next automatic allocation on SessionId(4_400) MUST skip RequestId(1) (picking 2) and
    //      succeed cleanly once storage recovers, while retrying explicit RequestId(1) still replays
    //      BilledDispatchFailed.
    //    - Filling the receipt table past its 64-entry detailed capacity on SessionId(4_401)
    //      compacts evicted entries into `compact_blocked_through` so retrying the oldest evicted
    //      RequestId(1) STILL fails closed with BilledDispatchFailed and ZERO extra provider calls.
    let calls4 = Arc::new(AtomicUsize::new(0));
    let mut providers4 = ProviderRegistry::new();
    providers4.register(Arc::new(ConfigurableMeasuredProvider {
        calls: Arc::clone(&calls4),
        fail_timeout: Arc::new(AtomicBool::new(false)),
    }));
    let reject4 = Arc::new(AtomicBool::new(true));
    let storage4 = Arc::new(ControlledStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject_too_large: Arc::clone(&reject4),
        pause_install_once: Arc::new(AtomicBool::new(false)),
        pause_revoke_once: Arc::new(AtomicBool::new(false)),
        entered_install: Arc::new(Notify::new()),
        release_install: Arc::new(Notify::new()),
        entered_revoke: Arc::new(Notify::new()),
        release_revoke: Arc::new(Notify::new()),
    });
    let mut cfg4 = GatewayConfig::default();
    cfg4.partition.max_dedup_sessions = 4; // receipt table max_entries = (4*16).clamp(64, 4096) = 64
    let policy4 = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-ctrl4").unwrap(),
            provider: ValidatedName::new("cfg-measured").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            weight: 10,
            max_context_tokens: 4_096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            enabled: true,
        }],
    };
    let pipeline4 = ServicePipeline::open(
        cfg4,
        storage4,
        policy4,
        providers4,
        VerifierRegistry::default(),
    )
    .await
    .unwrap();

    // 4a. Explicit RequestId(1) fails with PayloadTooLarge -> automatic allocation skips ID 1.
    let s400 = SessionId(4_400);
    let err_exp1 = pipeline4
        .execute_message(
            ChatRequest {
                session: s400,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "explicit 1 too large")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_exp1,
        PipelineError::BilledDispatchFailed { .. }
    ));
    assert_eq!(calls4.load(Ordering::SeqCst), 1);

    // Storage recovers; automatic allocation on SessionId(4_400) MUST select RequestId(2) and commit.
    reject4.store(false, Ordering::SeqCst);
    let auto_lease = pipeline4.allocate_single_lease(s400).unwrap();
    assert_eq!(
        auto_lease.id(),
        RequestId(2),
        "automatic allocation must exclude retained explicit billed-failure RequestId(1)"
    );
    let auto_ok = pipeline4
        .execute_message_leased(
            ChatRequest {
                session: s400,
                request_id: auto_lease.id(),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "unrelated auto prompt")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &auto_lease,
            &[],
        )
        .await
        .unwrap();
    assert!(!auto_ok.deduplicated);
    drop(auto_lease);
    assert_eq!(calls4.load(Ordering::SeqCst), 2);

    // Retrying explicit (s400, 1) still replays BilledDispatchFailed without dispatching.
    let replay_exp1 = pipeline4
        .execute_message(
            ChatRequest {
                session: s400,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "retry explicit 1")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        replay_exp1,
        PipelineError::BilledDispatchFailed {
            billed_tokens: 18,
            ..
        }
    ));
    assert_eq!(calls4.load(Ordering::SeqCst), 2);

    // 4b. Fill the 64-entry detailed receipt table with 70 distinct explicit failures on SessionId(4_401)
    //     starting at RequestId(2) (leaving RequestId(1) unused!) so entries 2..=7 are evicted into
    //     compact_blocked_through[s401] = 7.
    reject4.store(true, Ordering::SeqCst);
    let s401 = SessionId(4_401);
    for rid in 2u64..=71 {
        let err = pipeline4
            .execute_message(
                ChatRequest {
                    session: s401,
                    request_id: RequestId(rid),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, format!("fill receipt {rid}"))],
                    max_output_tokens: 32,
                    max_cost_micro_usd: None,
                    routing_seed: rid,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
            .unwrap_err();
        assert!(matches!(err, PipelineError::BilledDispatchFailed { .. }));
    }
    let calls_before_evicted_retry = calls4.load(Ordering::SeqCst);
    assert_eq!(calls_before_evicted_retry, 72);

    // Retrying the oldest evicted measured coordinate (4_401, 2) MUST fail closed with
    // FailureReceiptCompacted (preserving redispatch protection without fabricating zero billing)
    // and dispatch zero extra upstream calls.
    reject4.store(false, Ordering::SeqCst);
    let evicted_retry_err = pipeline4
        .execute_message(
            ChatRequest {
                session: s401,
                request_id: RequestId(2),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "retry oldest evicted 2")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            evicted_retry_err,
            PipelineError::FailureReceiptCompacted {
                session,
                request_id,
                compacted_through,
            } if session == s401 && request_id == RequestId(2) && compacted_through == RequestId(7)
        ),
        "evicted measured receipt must return FailureReceiptCompacted (never fabricated 0-token BilledDispatchFailed): {evicted_retry_err:?}"
    );
    assert_eq!(
        calls4.load(Ordering::SeqCst),
        calls_before_evicted_retry,
        "retrying oldest evicted billed-failure coordinate must dispatch zero additional calls"
    );

    // Submitting a previously UNUSED lower coordinate (4_401, 1) MUST also return
    // FailureReceiptCompacted without asserting prior billing or fabricating zero amounts.
    let unused_lower_err = pipeline4
        .execute_message(
            ChatRequest {
                session: s401,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "unused lower coordinate 1")],
                max_output_tokens: 32,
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
        matches!(
            unused_lower_err,
            PipelineError::FailureReceiptCompacted {
                session,
                request_id,
                compacted_through,
            } if session == s401 && request_id == RequestId(1) && compacted_through == RequestId(7)
        ),
        "unused lower coordinate below compacted floor must return FailureReceiptCompacted: {unused_lower_err:?}"
    );
    assert_eq!(calls4.load(Ordering::SeqCst), calls_before_evicted_retry);

    // HTTP mapping for FailureReceiptCompacted must be non-retryable 409 failure_receipt_compacted
    // with no fabricated `billed` object.
    let app4 = maximus::build_router(pipeline4.clone());
    let compacted_http = app4
        .oneshot(
            axum::http::Request::builder()
                .method("POST")
                .uri("/v1/messages")
                .header("content-type", "application/json")
                .body(axum::body::Body::from(
                    serde_json::json!({
                        "session_id": s401.get(),
                        "request_id": 1,
                        "messages": [{"role": "user", "content": "http compacted check"}],
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(compacted_http.status(), axum::http::StatusCode::CONFLICT);
    let compacted_body: serde_json::Value = serde_json::from_slice(
        &axum::body::to_bytes(compacted_http.into_body(), 1024 * 64)
            .await
            .unwrap(),
    )
    .unwrap();
    assert_eq!(compacted_body["error"], "failure_receipt_compacted");
    assert_eq!(compacted_body["retryable"], false);
    assert!(
        compacted_body.get("billed").is_none() || compacted_body["billed"].is_null(),
        "failure_receipt_compacted must not emit fabricated billed totals: {compacted_body}"
    );

    // Automatic allocation on s401 skips past all 70 blocked coordinates (2..=71) to RequestId(72).
    let auto_72 = pipeline4.allocate_single_lease(s401).unwrap();
    assert_eq!(auto_72.id(), RequestId(72));
    drop(auto_72);

    // 4c. Cross-mode autopilot range reservation must consult both detailed and compacted receipts:
    //     An explicit request at ID 1 on s402 incurs measured spend and fails with PayloadTooLarge
    //     (leaving a detailed receipt with no allocator high-water mark).
    reject4.store(true, Ordering::SeqCst);
    let s402 = SessionId(4_402);
    let err_s402_1 = pipeline4
        .execute_message(
            ChatRequest {
                session: s402,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "explicit 1 before autopilot")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_s402_1,
        PipelineError::BilledDispatchFailed {
            billed_tokens: 18,
            ..
        }
    ));
    reject4.store(false, Ordering::SeqCst);
    let calls_before_autopilot = calls4.load(Ordering::SeqCst);

    // Explicit autopilot range overlapping receipt ID 1 must be rejected pre-dispatch.
    let overlap_explicit = pipeline4
        .run_autopilot(maximus::AutopilotRunRequest {
            session: s402,
            first_request_id: Some(RequestId(1)),
            goal: "must not steal receipt id 1".into(),
            route_hint: None,
            config: maximus::loopem::AutopilotConfig {
                max_turns: 2,
                max_consecutive_failures: 1,
                max_total_tokens: 512,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..maximus::loopem::AutopilotConfig::default()
            },
            selected_verifiers: Vec::new(),
            task_group: None,
            spoor_floor: None,
        })
        .await
        .unwrap_err();
    assert!(
        matches!(
            overlap_explicit,
            PipelineError::Autopilot(maximus::loopem::AutopilotError::RequestIdOverlap {
                session,
                requested,
                min_available,
            }) if session == s402 && requested == RequestId(1) && min_available == RequestId(2)
        ),
        "explicit autopilot overlapping detailed receipt must reject with RequestIdOverlap: {overlap_explicit:?}"
    );
    assert_eq!(calls4.load(Ordering::SeqCst), calls_before_autopilot);

    // Explicit autopilot range overlapping compacted floor on s401 must also be rejected.
    let overlap_compacted = pipeline4
        .run_autopilot(maximus::AutopilotRunRequest {
            session: s401,
            first_request_id: Some(RequestId(5)),
            goal: "must not overlap compacted floor".into(),
            route_hint: None,
            config: maximus::loopem::AutopilotConfig {
                max_turns: 2,
                max_consecutive_failures: 1,
                max_total_tokens: 512,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..maximus::loopem::AutopilotConfig::default()
            },
            selected_verifiers: Vec::new(),
            task_group: None,
            spoor_floor: None,
        })
        .await
        .unwrap_err();
    assert!(
        matches!(
            overlap_compacted,
            PipelineError::Autopilot(maximus::loopem::AutopilotError::RequestIdOverlap {
                session,
                requested,
                min_available,
            }) if session == s401 && requested == RequestId(5) && min_available == RequestId(72)
        ),
        "explicit autopilot overlapping compacted floor must reject with RequestIdOverlap: {overlap_compacted:?}"
    );
    assert_eq!(calls4.load(Ordering::SeqCst), calls_before_autopilot);

    // Automatic autopilot on s402 must advance past receipt ID 1 (using ID 2), succeed, and
    // leave receipt ID 1 intact so retrying explicit (s402, 1) still replays BilledDispatchFailed
    // rather than returning the unrelated autopilot response.
    let auto_report = pipeline4
        .run_autopilot(maximus::AutopilotRunRequest {
            session: s402,
            first_request_id: None,
            goal: "automatic autopilot advances past receipt".into(),
            route_hint: None,
            config: maximus::loopem::AutopilotConfig {
                max_turns: 2,
                max_consecutive_failures: 1,
                max_total_tokens: 512,
                max_total_cost_micro_usd: 100_000,
                max_output_tokens_per_turn: 32,
                ..maximus::loopem::AutopilotConfig::default()
            },
            selected_verifiers: Vec::new(),
            task_group: None,
            spoor_floor: None,
        })
        .await
        .unwrap();
    assert_eq!(auto_report.episode_ids.len(), 1);
    let auto_ep = pipeline4
        .get_episode(auto_report.episode_ids[0].get())
        .expect("committed autopilot episode retained");
    assert_eq!(
        auto_ep.request_id,
        RequestId(2),
        "automatic autopilot must skip retained explicit billed-failure RequestId(1)"
    );
    let calls_after_autopilot = calls4.load(Ordering::SeqCst);
    let retry_s402_1 = pipeline4
        .execute_message(
            ChatRequest {
                session: s402,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(
                    Role::User,
                    "retry explicit 1 after autopilot",
                )],
                max_output_tokens: 32,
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
        matches!(
            retry_s402_1,
            PipelineError::BilledDispatchFailed {
                session,
                request_id,
                billed_tokens: 18,
                ..
            } if session == s402 && request_id == RequestId(1)
        ),
        "retrying original explicit request after autopilot must still replay BilledDispatchFailed: {retry_s402_1:?}"
    );
    assert_eq!(calls4.load(Ordering::SeqCst), calls_after_autopilot);
}

#[tokio::test]
async fn concurrent_explicit_receipt_session_capacity_enforces_exact_limit() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use tokio::sync::Notify;

    use maximus::loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget, RoutingPolicy, SessionId,
        StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;

    struct TogglePayloadTooLargeStorage {
        inner: MemoryPartitionStorage,
        reject_too_large: Arc<AtomicBool>,
    }

    impl AsyncPartitionStorage for TogglePayloadTooLargeStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            let reject = self.reject_too_large.load(Ordering::SeqCst);
            Box::pin(async move {
                if reject {
                    return Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 64,
                    });
                }
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
                    .await
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    #[derive(Clone)]
    struct GatedMeasuredProvider {
        entered: Arc<Notify>,
        release: Arc<Notify>,
        gate_next: Arc<AtomicBool>,
        calls: Arc<AtomicUsize>,
    }

    impl ModelProvider for GatedMeasuredProvider {
        fn name(&self) -> &str {
            "gated"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let entered = Arc::clone(&self.entered);
            let release = Arc::clone(&self.release);
            let gate_next = Arc::clone(&self.gate_next);
            let calls = Arc::clone(&self.calls);
            Box::pin(async move {
                calls.fetch_add(1, Ordering::SeqCst);
                if gate_next.swap(false, Ordering::SeqCst) {
                    entered.notify_one();
                    release.notified().await;
                }
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "gated-ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 8,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }

        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    let entered = Arc::new(Notify::new());
    let release = Arc::new(Notify::new());
    let gate_next = Arc::new(AtomicBool::new(false));
    let calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(GatedMeasuredProvider {
        entered: Arc::clone(&entered),
        release: Arc::clone(&release),
        gate_next: Arc::clone(&gate_next),
        calls: Arc::clone(&calls),
    }));

    let mut cfg = GatewayConfig::default();
    cfg.partition.max_dedup_sessions = 2;
    let reject = Arc::new(AtomicBool::new(true));
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(TogglePayloadTooLargeStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject_too_large: Arc::clone(&reject),
    });
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("gated-route").unwrap(),
            provider: ValidatedName::new("gated").unwrap(),
            model: ValidatedName::new("gated-v1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline =
        ServicePipeline::open(cfg, storage, policy, providers, VerifierRegistry::default())
            .await
            .unwrap();

    // Slot 1/2: one retained definitive measured failure on SessionId(10).
    let err_s10 = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(10),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "slot 1 failure")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_s10,
        PipelineError::BilledDispatchFailed { .. }
    ));

    // Slot 2/2: hold SessionId(11) in-flight inside provider dispatch, then attempt SessionId(12)
    // concurrently. SessionId(12) MUST be rejected pre-dispatch because pending + retained == 2.
    gate_next.store(true, Ordering::SeqCst);
    let p_clone = pipeline.clone();
    let s11_task = tokio::spawn(async move {
        p_clone
            .execute_message(
                ChatRequest {
                    session: SessionId(11),
                    request_id: RequestId(1),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "slot 2 in-flight")],
                    max_output_tokens: 32,
                    max_cost_micro_usd: None,
                    routing_seed: 2,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
    });
    entered.notified().await;

    let calls_while_s11_inflight = calls.load(Ordering::SeqCst);
    assert_eq!(calls_while_s11_inflight, 2);

    let err_s12_concurrent = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(12),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "slot 3 concurrent")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 3,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(
        matches!(
            err_s12_concurrent,
            PipelineError::UnsettledSessionCapacityReached {
                active: 2,
                limit: 2,
            }
        ),
        "concurrent 3rd explicit session must be rejected at receipt session limit 2: {err_s12_concurrent:?}"
    );
    assert_eq!(
        calls.load(Ordering::SeqCst),
        calls_while_s11_inflight,
        "rejected concurrent 3rd session must dispatch zero provider calls"
    );

    // Let SessionId(11) succeed instead of failing -> pending slot 2/2 must be released so
    // SessionId(12) can subsequently be admitted cleanly.
    reject.store(false, Ordering::SeqCst);
    release.notify_one();
    let s11_res = s11_task.await.unwrap();
    assert!(s11_res.is_ok(), "s11 should commit cleanly: {s11_res:?}");

    // Now SessionId(12) takes slot 2/2 and fails with PayloadTooLarge, converting pending -> retained.
    reject.store(true, Ordering::SeqCst);
    let err_s12_fail = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(12),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "slot 2 now retained")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 4,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_s12_fail,
        PipelineError::BilledDispatchFailed { .. }
    ));

    // With retained receipts for SessionId(10) and SessionId(12), SessionId(13) is rejected.
    let err_s13 = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(13),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "slot 3 after 2 retained")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 5,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        err_s13,
        PipelineError::UnsettledSessionCapacityReached {
            active: 2,
            limit: 2,
        }
    ));
}

#[tokio::test]
async fn durable_session_retirement_prunes_billed_failure_receipts_and_blocks_late_restoration() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use tokio::sync::Notify;

    use maximus::loup::{
        ChatRequest, ChatResponse, DurableLogRecord, Epoch, LeaseToken, ModelMessage, Offset,
        PartitionError, PolicyVersion, RecoverySnapshot, RequestId, Role, RouteTarget,
        RoutingPolicy, SessionId, StorageError, Tick, TokenUsage, ValidatedName, WorkspaceVersion,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{
        CompletionOptions, ModelProvider, ProviderCompletion, ProviderFuture, ProviderRegistry,
    };
    use maximus::storage::{AsyncPartitionStorage, MemoryPartitionStorage, StorageFuture};
    use maximus::verifier::VerifierRegistry;

    struct ToggleTooLargeStorage {
        inner: MemoryPartitionStorage,
        reject: Arc<AtomicBool>,
    }

    impl AsyncPartitionStorage for ToggleTooLargeStorage {
        fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
            self.inner.durable_epoch()
        }
        fn retention_floor(&self) -> StorageFuture<'_, Offset> {
            self.inner.retention_floor()
        }
        fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
            self.inner.compacted_session_floor()
        }
        fn tail_offset(&self) -> StorageFuture<'_, Offset> {
            self.inner.tail_offset()
        }
        fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
            self.inner.workspace_version()
        }
        fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
            self.inner.durable_checkpoint()
        }
        fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
            self.inner.active_lease()
        }
        fn install_lease(
            &self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> StorageFuture<'_, ()> {
            self.inner.install_lease(expected_epoch, lease, now_tick)
        }
        fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
            self.inner.revoke_lease(expected_epoch, lease)
        }
        fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
            self.inner.fence_epoch(new_epoch)
        }
        fn append(
            &self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> StorageFuture<'_, Offset> {
            let reject = self.reject.load(Ordering::SeqCst);
            Box::pin(async move {
                if reject {
                    return Err(StorageError::PayloadTooLarge {
                        len: record.payload.len(),
                        max_bytes: 64,
                    });
                }
                self.inner
                    .append(expected_epoch, required_lease, commit_tick, record)
                    .await
            })
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
            self.inner.read_range(from_offset, max_records)
        }
        fn compact_below(
            &self,
            expected_epoch: Epoch,
            up_to_offset: Offset,
            checkpoint: RecoverySnapshot,
        ) -> StorageFuture<'_, usize> {
            self.inner
                .compact_below(expected_epoch, up_to_offset, checkpoint)
        }
    }

    struct PausableMeasuredProvider {
        pause_session: Arc<std::sync::atomic::AtomicU64>,
        entered: Arc<Notify>,
        release: Arc<Notify>,
    }

    impl ModelProvider for PausableMeasuredProvider {
        fn name(&self) -> &str {
            "pausable"
        }

        fn complete<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            let pause_session = self.pause_session.load(Ordering::SeqCst);
            let entered = Arc::clone(&self.entered);
            let release = Arc::clone(&self.release);
            let sid = request.session.get();
            Box::pin(async move {
                if pause_session == sid {
                    entered.notify_one();
                    release.notified().await;
                }
                Ok(ChatResponse {
                    provider: target.provider.clone(),
                    model: target.model.clone(),
                    content: "ok".into(),
                    usage: TokenUsage {
                        prompt_tokens: 10,
                        completion_tokens: 6,
                        cached_tokens: 0,
                    },
                    latency_us: 10,
                })
            })
        }

        fn complete_with_options<'a>(
            &'a self,
            target: &'a RouteTarget,
            request: &'a ChatRequest,
            _options: &'a CompletionOptions,
        ) -> ProviderFuture<'a, ProviderCompletion> {
            Box::pin(async move {
                let response = self.complete(target, request).await?;
                Ok(ProviderCompletion {
                    response,
                    tool_calls: Vec::new(),
                    finish_reason: "stop".into(),
                    usage_measured: true,
                })
            })
        }
    }

    let pause_session = Arc::new(std::sync::atomic::AtomicU64::new(0));
    let entered = Arc::new(Notify::new());
    let release = Arc::new(Notify::new());
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(PausableMeasuredProvider {
        pause_session: Arc::clone(&pause_session),
        entered: Arc::clone(&entered),
        release: Arc::clone(&release),
    }));

    // Configure max_dedup_sessions = 1 so one retained receipt fills the receipt session table,
    // and committing two durable sessions (2 and 3) advances PartitionCore's retired_session_floor
    // past SessionId(1) AND SessionId(2).
    let mut cfg = GatewayConfig::default();
    cfg.partition.max_dedup_sessions = 1;
    let reject = Arc::new(AtomicBool::new(true));
    let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(ToggleTooLargeStorage {
        inner: MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        reject: Arc::clone(&reject),
    });
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r1").unwrap(),
            provider: ValidatedName::new("pausable").unwrap(),
            model: ValidatedName::new("m1").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline =
        ServicePipeline::open(cfg, storage, policy, providers, VerifierRegistry::default())
            .await
            .unwrap();

    // 1. Explicit measured failure on SessionId(1) fills the sole receipt session slot (1/1).
    let err_s1 = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(1),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "fail s1")],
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
    assert!(matches!(err_s1, PipelineError::BilledDispatchFailed { .. }));

    // Fresh explicit SessionId(4) is currently blocked by the 1/1 receipt table limit.
    let blocked_before = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(4),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "blocked before retirement")],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        blocked_before,
        PipelineError::UnsettledSessionCapacityReached {
            active: 1,
            limit: 1,
        }
    ));

    // Auto-allocated ordinary SessionId(4) is ALSO blocked by the 1/1 receipt table limit.
    let auto_s4_lease = pipeline.allocate_single_lease(SessionId(4)).unwrap();
    let blocked_auto_before = pipeline
        .execute_message_leased(
            ChatRequest {
                session: SessionId(4),
                request_id: auto_s4_lease.id(),
                route_hint: None,
                messages: vec![ModelMessage::new(
                    Role::User,
                    "auto blocked before retirement",
                )],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 2,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &auto_s4_lease,
            &[],
        )
        .await
        .unwrap_err();
    drop(auto_s4_lease);
    assert!(matches!(
        blocked_auto_before,
        PipelineError::UnsettledSessionCapacityReached {
            active: 1,
            limit: 1,
        }
    ));

    // 2. Durable autopilot commits on SessionId(2) then SessionId(3) evict SessionId(2) from the
    //    1-session durable dedup table, advancing `retired_session_floor` to `SessionId(2)` (>= 1),
    //    which MUST prune SessionId(1) from `billed_failure_receipts`.
    reject.store(false, Ordering::SeqCst);
    for sid in [2u64, 3u64] {
        let ok = pipeline
            .run_autopilot(maximus::pipeline::AutopilotRunRequest {
                session: SessionId(sid),
                first_request_id: None,
                goal: format!("commit autopilot s{sid}"),
                route_hint: None,
                config: maximus::loopem::AutopilotConfig {
                    max_turns: 1,
                    max_consecutive_failures: 1,
                    max_total_tokens: 512,
                    max_total_cost_micro_usd: 100_000,
                    max_output_tokens_per_turn: 16,
                    ..maximus::loopem::AutopilotConfig::default()
                },
                selected_verifiers: Vec::new(),
                task_group: None,
                spoor_floor: None,
            })
            .await;
        assert!(ok.is_ok(), "autopilot commit s{sid} should succeed: {ok:?}");
    }

    // 3. Now SessionId(4) MUST be admitted cleanly as an explicit request (proving SessionId(1)'s
    //    billed-failure receipt was pruned by durable retirement), while retired SessionId(1)
    //    is rejected with SessionBelowDedupFloor.
    let retired_s1 = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(1),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "retired s1")],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 3,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap_err();
    assert!(matches!(
        retired_s1,
        PipelineError::Partition(PartitionError::SessionBelowDedupFloor { .. })
    ));

    let s4_ok = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(4),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "fresh explicit s4")],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 4,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await;
    assert!(
        s4_ok.is_ok(),
        "fresh explicit request must be admitted after durable retirement pruned prior receipt: {s4_ok:?}"
    );

    // 4. Late failure restoration guard: pause explicit SessionId(5) mid-dispatch, advance
    //    durable retirement past SessionId(5) via automatic commits on SessionId(6) + SessionId(7),
    //    then let SessionId(5) fail with PayloadTooLarge -> its late failure MUST NOT restore
    //    SessionId(5) into the receipt table, so fresh explicit SessionId(8) is still admitted.
    pause_session.store(5, Ordering::SeqCst);
    let p_clone = pipeline.clone();
    let s5_task = tokio::spawn(async move {
        p_clone
            .execute_message(
                ChatRequest {
                    session: SessionId(5),
                    request_id: RequestId(1),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, "in-flight s5")],
                    max_output_tokens: 16,
                    max_cost_micro_usd: None,
                    routing_seed: 5,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
    });
    entered.notified().await;

    // Retire SessionId(5) while s5 is paused in-flight, then let s5 fail with PayloadTooLarge.
    // Its late failure MUST NOT restore SessionId(5) into the receipt table, so fresh explicit
    // SessionId(8) is still admitted cleanly once s5 unwinds.
    pipeline.retire_unsettled_sessions_through(SessionId(5));

    reject.store(true, Ordering::SeqCst);
    release.notify_one();
    let s5_err = s5_task.await.unwrap().unwrap_err();
    assert!(matches!(s5_err, PipelineError::BilledDispatchFailed { .. }));

    // Fresh explicit SessionId(8) MUST be admitted cleanly because late failure on retired s5
    // must not occupy the 1-session receipt table.
    reject.store(false, Ordering::SeqCst);
    let s8_ok = pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(8),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "fresh explicit s8")],
                max_output_tokens: 16,
                max_cost_micro_usd: None,
                routing_seed: 8,
                task_group: None,
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await;
    assert!(
        s8_ok.is_ok(),
        "late failure on already-retired session must not occupy receipt capacity: {s8_ok:?}"
    );
}

#[tokio::test]
async fn compacted_unresolved_gap_returns_failure_receipt_compacted_not_fabricated_unsettled() {
    use std::sync::Arc;

    use maximus::loup::{
        ChatRequest, ChatResponse, Epoch, ModelMessage, PolicyVersion, RequestId, Role,
        RouteTarget, RoutingPolicy, SessionId, ValidatedName,
    };
    use maximus::pipeline::PipelineError;
    use maximus::provider::{ModelProvider, ProviderError, ProviderFuture, ProviderRegistry};
    use maximus::storage::MemoryPartitionStorage;
    use maximus::verifier::VerifierRegistry;

    struct AlwaysIndeterminateProvider;

    impl ModelProvider for AlwaysIndeterminateProvider {
        fn name(&self) -> &str {
            "indet"
        }

        fn complete<'a>(
            &'a self,
            _target: &'a RouteTarget,
            _request: &'a ChatRequest,
        ) -> ProviderFuture<'a, ChatResponse> {
            Box::pin(async {
                Err(ProviderError::IndeterminateSpend {
                    provider: "indet".to_owned(),
                    detail: "simulated upstream timeout".to_owned(),
                })
            })
        }
    }

    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(AlwaysIndeterminateProvider));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: ValidatedName::new("r-indet").unwrap(),
            provider: ValidatedName::new("indet").unwrap(),
            model: ValidatedName::new("m-indet").unwrap(),
            max_context_tokens: 4096,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: 200,
            weight: 10,
            enabled: true,
        }],
    };
    let pipeline = ServicePipeline::open_memory(
        GatewayConfig::default(),
        MemoryPartitionStorage::new(Epoch(0), 64 * 1024),
        policy,
        providers,
        VerifierRegistry::default(),
    )
    .unwrap();

    // Record 65 unresolved explicit requests (IDs 2..=66), leaving RequestId(1) NEVER dispatched,
    // which compacts SessionId(555)'s unresolved tracker into blocked_through = 66.
    let s = SessionId(555);
    for rid in 2u64..=66 {
        let err = pipeline
            .execute_message(
                ChatRequest {
                    session: s,
                    request_id: RequestId(rid),
                    route_hint: None,
                    messages: vec![ModelMessage::new(Role::User, format!("unresolved {rid}"))],
                    max_output_tokens: 16,
                    max_cost_micro_usd: None,
                    routing_seed: rid,
                    task_group: None,
                    prompt_tokens_upper_bound: Some(16),
                },
                &[],
            )
            .await
            .unwrap_err();
        assert!(matches!(
            err,
            PipelineError::UnmeasuredDispatchFailed { .. }
        ));
    }

    // Submitting previously unused gap RequestId(1) MUST return FailureReceiptCompacted (409,
    // non-retryable, NO fabricated unsettled receipt) rather than 502 UnmeasuredDispatchFailed.
    let gap_err = pipeline
        .execute_message(
            ChatRequest {
                session: s,
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "never-dispatched gap 1")],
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
        matches!(
            gap_err,
            PipelineError::FailureReceiptCompacted {
                session,
                request_id,
                compacted_through,
            } if session == s && request_id == RequestId(1) && compacted_through == RequestId(66)
        ),
        "unused gap below compacted unresolved ceiling must return FailureReceiptCompacted: {gap_err:?}"
    );

    let app = build_router(pipeline);
    let resp = app
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/messages")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": s.get(),
                        "request_id": 1,
                        "messages": [{"role": "user", "content": "http unused gap 1"}],
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(resp.status(), StatusCode::CONFLICT);
    let body = json_body(resp).await;
    assert_eq!(body["error"], "failure_receipt_compacted");
    assert_eq!(body["retryable"], false);
    assert!(
        body.get("unsettled").is_none() || body["unsettled"].is_null(),
        "failure_receipt_compacted must not emit a fabricated unsettled coordinate: {body}"
    );
}
