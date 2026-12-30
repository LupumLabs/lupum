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
    let ckpt_full = PartitionStorage::durable_checkpoint(&reopened).expect("partial checkpoint");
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
        PartitionStorage, RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError, Tick,
        WorkspaceCasTransition, WorkspaceVersion,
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
        PartitionStorage, RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError, Tick,
        WorkspaceCasTransition, WorkspaceVersion,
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
    use loup::{DurableLogRecord, Offset, PartitionId, PartitionStorage, RecordKind, StorageError};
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
async fn offline_replay_counts_modern_elided_verified_passes_and_agrees_with_online_recovery() {
    use maximus::loup::{
        ChatRequest, DurableLogRecord, Epoch, ModelMessage, Offset, PartitionId, PartitionStorage,
        PolicyVersion, RecordKind, RequestId, Role, RouteTarget, RoutingPolicy, SessionId, Tick,
        ValidatedName,
    };
    use maximus::lupo::OptimizerConfig;
    use maximus::pipeline::{GatewayConfig, ServicePipeline, replay_wal_directory};
    use maximus::provider::{DeterministicLocalProvider, ProviderRegistry};
    use maximus::verifier::{NonEmptyResponseVerifier, VerifierRegistry};

    let dir = std::env::temp_dir().join(format!(
        "lupum_replay_elided_passes_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let make_providers = || {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        providers
    };
    let make_verifiers = || {
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        verifiers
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

    // 1. Commit offset 0 through ServicePipeline as a genuine full passing episode frame.
    let wal_init = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
    let seed_pipeline = ServicePipeline::open_file_wal(
        GatewayConfig::default(),
        wal_init,
        make_policy(),
        make_providers(),
        make_verifiers(),
    )
    .unwrap();
    let seed_outcome = seed_pipeline
        .execute_message(
            ChatRequest {
                session: SessionId(1),
                request_id: RequestId(1),
                route_hint: None,
                messages: vec![ModelMessage::new(Role::User, "full passing episode")],
                max_output_tokens: 32,
                max_cost_micro_usd: None,
                routing_seed: 1,
                task_group: Some(ValidatedName::new("grp-full").unwrap()),
                prompt_tokens_upper_bound: Some(16),
            },
            &[],
        )
        .await
        .unwrap();
    assert!(seed_outcome.episode.all_verifiers_passed());

    // 2. Peer handle fences epoch 2 and appends three body-elided frames at offsets 1..=3:
    //    - offset 1: modern elided passing (`verified_pass: true`)
    //    - offset 2: modern elided failing (`verified_pass: false`)
    //    - offset 3: historical elided unknown (`verified_pass` omitted)
    let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
    assert_eq!(
        PartitionStorage::fence_epoch(&mut wal, Epoch(2)),
        Ok(Epoch(2))
    );
    let elided_pass_payload = serde_json::json!({
        "format": "lupum.episode.v1",
        "request": {
            "session": 1,
            "request_id": 2,
            "route_hint": null,
            "task_group": "grp-elided",
            "message_count": 1,
            "max_output_tokens": 32
        },
        "verified_pass": true,
        "episode": null
    });
    let elided_fail_payload = serde_json::json!({
        "format": "lupum.episode.v1",
        "request": {
            "session": 1,
            "request_id": 3,
            "route_hint": null,
            "task_group": "grp-elided",
            "message_count": 1,
            "max_output_tokens": 32
        },
        "verified_pass": false,
        "episode": null
    });
    let historical_elided_payload = serde_json::json!({
        "format": "lupum.episode.v1",
        "request": {
            "session": 1,
            "request_id": 4,
            "route_hint": null,
            "task_group": "grp-legacy",
            "message_count": 1,
            "max_output_tokens": 32
        },
        "episode": null
    });

    for (idx, payload) in [
        elided_pass_payload,
        elided_fail_payload,
        historical_elided_payload,
    ]
    .into_iter()
    .enumerate()
    {
        let off = (idx + 1) as u64;
        let rec = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(off),
            epoch: Epoch(2),
            session: SessionId(1),
            request_id: RequestId(off + 1),
            kind: RecordKind::EpisodeRecord,
            workspace_cas: None,
            payload: serde_json::to_vec(&payload).unwrap(),
        };
        PartitionStorage::append(&mut wal, Epoch(2), None, Tick(off + 1), rec).unwrap();
    }

    // Offline replay must count full passing + modern elided passing = 2 verified passes,
    // while keeping episodes_rehydrated == 1 and groups limited to complete bodies.
    let report = replay_wal_directory(&dir, OptimizerConfig::default()).unwrap();
    assert_eq!(report.frames_verified, 4);
    assert_eq!(report.episodes_rehydrated, 1);
    assert_eq!(
        report.verified_passes, 2,
        "offline replay must count known passing modern elided frames without counting failing or historical-unknown elided frames"
    );
    assert_eq!(report.groups.len(), 1);
    assert_eq!(report.groups[0].task_group, "grp-full");
    assert_eq!(report.groups[0].rollout_count, 1);

    // Online recovery of the exact same WAL on `seed_pipeline` must agree on
    // `total_verified_passes == 2` (offset 0 local + offset 1 modern elided pass recovered online).
    // First call observes peer's Epoch(2); second fences Epoch(3) and reconciles offsets 1..=3.
    let _ = seed_pipeline.recover_indeterminate_partition().await;
    seed_pipeline
        .recover_indeterminate_partition()
        .await
        .unwrap();
    let snap = seed_pipeline.metrics_snapshot().await;
    assert_eq!(
        snap.total_verified_passes, report.verified_passes as u64,
        "online recovery and offline replay must agree on verified pass counts across elided frames"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn offline_replay_fails_closed_on_checksum_valid_corrupt_or_mismatched_episode_frames() {
    use maximus::loup::{
        DurableLogRecord, Epoch, Offset, PartitionId, PartitionStorage, RecordKind, RequestId,
        SessionId, Tick,
    };
    use maximus::lupo::OptimizerConfig;
    use maximus::pipeline::replay_wal_directory;
    use maximus::storage::FilePartitionStorage;

    let base_dir = std::env::temp_dir().join(format!(
        "lupum-offline-corrupt-frames-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&base_dir).unwrap();

    let cases: [(&str, Vec<u8>); 3] = [
        ("malformed-json", b"{not valid json".to_vec()),
        (
            "unknown-format",
            serde_json::to_vec(&serde_json::json!({
                "format": "lupum.episode.v99",
                "request": {
                    "session": 1,
                    "request_id": 1,
                    "route_hint": null,
                    "task_group": null,
                    "message_count": 1,
                    "max_output_tokens": 16
                }
            }))
            .unwrap(),
        ),
        (
            "identity-mismatch",
            serde_json::to_vec(&serde_json::json!({
                "format": "lupum.episode.v1",
                "request": {
                    "session": 999,
                    "request_id": 1,
                    "route_hint": null,
                    "task_group": null,
                    "message_count": 1,
                    "max_output_tokens": 16
                },
                "verified_pass": true
            }))
            .unwrap(),
        ),
    ];

    for (label, payload) in cases {
        let dir = base_dir.join(label);
        let mut wal = FilePartitionStorage::open(&dir, 64 * 1024).unwrap();
        PartitionStorage::fence_epoch(&mut wal, Epoch(1)).unwrap();
        PartitionStorage::append(
            &mut wal,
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
                payload,
            },
        )
        .unwrap();
        drop(wal);

        let err = replay_wal_directory(&dir, OptimizerConfig::default()).expect_err(&format!(
            "{label}: offline replay must fail closed on corrupt episode frame"
        ));
        assert!(
            err.contains("offset 0"),
            "{label}: error must identify offending WAL offset 0, got: {err}"
        );
    }

    let _ = std::fs::remove_dir_all(&base_dir);
}
