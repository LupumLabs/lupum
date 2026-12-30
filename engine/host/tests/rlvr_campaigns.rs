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
async fn rlvr_proof_gateway_config_and_lean_verifier_drive_lupo_route_promotion() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../examples/rlvr-proof-gateway.json");
    let cfg = GatewayFileConfig::from_file(&path).expect("valid rlvr-proof-gateway.json");
    let pipeline = cfg
        .build_pipeline()
        .expect("rlvr-proof-gateway builds pipeline");
    assert_eq!(pipeline.metrics_snapshot().await.routes.len(), 2);

    // Leading-dash test_filter injection must be rejected at config validation.
    let bad_json = br#"{
        "providers": [{"kind": "local", "name": "local"}],
        "routes": [{"route_id": "r1", "provider": "local", "model": "m1", "weight": 10}],
        "verifiers": [{
            "kind": "cargo",
            "id": "cargo-test",
            "mode": "test",
            "manifest_path": "Cargo.toml",
            "package": "wolfgang",
            "test_filter": "--nocapture"
        }]
    }"#;
    let bad_cfg = GatewayFileConfig::from_json_slice(bad_json).unwrap();
    assert!(bad_cfg.build_pipeline().is_err());

    // Wire two deterministic providers where `reasoner` emits sorry-free Lean proofs
    // and `fast` emits `sorry` stubs, then verify `lupo` promotes `reasoner` over `fast`.
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("fast-prov").unwrap(),
        "```lean\ntheorem stub : True := by sorry\n```",
    )));
    providers.register(Arc::new(DeterministicLocalProvider::new(
        ValidatedName::new("reasoner-prov").unwrap(),
        "```lean\ntheorem ok : True := trivial\n```",
    )));
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![
            RouteTarget {
                route_id: ValidatedName::new("marcellus-fast").unwrap(),
                provider: ValidatedName::new("fast-prov").unwrap(),
                model: ValidatedName::new("fast-1").unwrap(),
                max_context_tokens: 32_768,
                cost_in_micro_usd_per_1k: 50,
                cost_out_micro_usd_per_1k: 150,
                weight: 10,
                enabled: true,
            },
            RouteTarget {
                route_id: ValidatedName::new("marcellus-reasoner").unwrap(),
                provider: ValidatedName::new("reasoner-prov").unwrap(),
                model: ValidatedName::new("reasoner-1").unwrap(),
                max_context_tokens: 131_072,
                cost_in_micro_usd_per_1k: 200,
                cost_out_micro_usd_per_1k: 600,
                weight: 10,
                enabled: true,
            },
        ],
    };
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(LeanProofVerifier::new(LeanVerifierConfig {
        id: ValidatedName::new("merci-lean").unwrap(),
        command: String::from("/bin/sh"),
        args: vec![
            String::from("-c"),
            String::from("test -s \"$1\""),
            String::from("--"),
        ],
        working_dir: None,
        timeout: std::time::Duration::from_secs(5),
        max_source_bytes: 4096,
        forbid_sorry: true,
    })));
    let gw_cfg = GatewayConfig::default();
    let storage = MemoryPartitionStorage::new(Epoch(0), gw_cfg.partition.max_record_bytes);
    let opt_pipeline =
        ServicePipeline::open_memory(gw_cfg, storage, policy, providers, verifiers).unwrap();

    for i in 0..8u64 {
        let hint = if i % 2 == 0 {
            "marcellus-fast"
        } else {
            "marcellus-reasoner"
        };
        let req = ChatRequest {
            session: loup::SessionId(1),
            request_id: loup::RequestId(i),
            route_hint: Some(ValidatedName::new(hint).unwrap()),
            messages: vec![loup::ModelMessage::new(
                loup::Role::User,
                format!("goal {i}"),
            )],
            max_output_tokens: 128,
            max_cost_micro_usd: None,
            routing_seed: i,
            task_group: Some(ValidatedName::new("lean-proofs").unwrap()),
            prompt_tokens_upper_bound: Some(32),
        };
        let out = opt_pipeline.execute_message(req, &[]).await.unwrap();
        if hint == "marcellus-reasoner" {
            assert!(out.episode.all_verifiers_passed());
        } else {
            assert!(!out.episode.all_verifiers_passed());
        }
    }
    let eval = opt_pipeline.evaluate_optimizer(true).unwrap();
    assert_eq!(eval.proposal.episodes_analyzed, 8);
    assert!(
        eval.proposal
            .weight_deltas
            .iter()
            .any(|d| d.route_id.as_str() == "marcellus-reasoner" && d.new_weight > d.old_weight),
        "lupo must increase weight of proof-certified reasoner route: {:?}",
        eval.proposal.weight_deltas
    );
}

#[tokio::test]
async fn marcellus_circuit_and_lupo_rlvr_campaign_promotes_route_policy_end_to_end() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    // 1. Discover built-in Marcellus design challenges across max, navier, and mhd.
    let catalog = json_body(
        app.clone()
            .oneshot(
                Request::get("/v1/marcellus/challenges")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(catalog["count"], 6);

    // 2. Evaluate the Wheatstone bridge reference design directly via the live physics solver.
    let bridge = json_body(
        app.clone()
            .oneshot(
                Request::get("/v1/marcellus/challenges/max-wheatstone-bridge")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    let eval_resp = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/marcellus/design/evaluate")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "challenge_id": "max-wheatstone-bridge",
                            "design": bridge["reference_design"]
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(eval_resp["passed"], true);
    assert_eq!(eval_resp["score_bps"], 10_000);
    assert!(
        eval_resp["solved"]["max_rust_snippet"]
            .as_str()
            .unwrap()
            .contains("Circuit::new")
    );

    // 3. Run a closed-loop lupo ExactSum64 GRPO/RLOO campaign on max-voltage-divider with
    //    live policy promotion enabled -> verifies all 4 episodes, computes distinct +/- RLOO
    //    advantages, and promotes policy version v1 -> v2 favoring the passing route!
    let campaign = json_body(
        app.oneshot(
            Request::post("/v1/marcellus/rlvr/run")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "challenge_id": "max-voltage-divider",
                        "episodes_per_route": 2,
                        "apply_policy_promotion": true
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    assert_eq!(campaign["episodes"].as_array().unwrap().len(), 4);
    let eval = &campaign["policy_evaluation"];
    assert_eq!(eval["approved"], true);
    assert_eq!(eval["applied"], true);
    assert_eq!(eval["gate"]["status"], "approved");
    assert_eq!(eval["base_version"], 1);
    assert_eq!(eval["active_policy_version"], 2);
    let group = &eval["groups"][0];
    assert_eq!(group["task_group"], "marcellus-max-voltage-divider");
    let advs = group["advantages"].as_array().unwrap();
    assert_eq!(advs.len(), 4);
    assert!(
        advs.iter()
            .any(|a| a["rloo_advantage"].as_f64().unwrap() > 0.0)
    );
    assert!(
        advs.iter()
            .any(|a| a["rloo_advantage"].as_f64().unwrap() < 0.0)
    );
    assert!(advs.iter().any(|a| a["z_score"].as_f64().unwrap() > 0.5));
    assert_eq!(eval["arm_stats"].as_array().unwrap().len(), 2);

    // 4. Multi-turn closed-loop adjoint refinement recorded into loup + lupo trajectory!
    let app2 =
        build_router(ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap());
    let refine_loop = json_body(
        app2.oneshot(
            Request::post("/v1/marcellus/rlvr/refine-loop")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "challenge_id": "max-voltage-divider",
                        "max_iterations": 10
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    assert_eq!(refine_loop["refinement"]["converged"], true);
    assert_eq!(refine_loop["refinement"]["final_score_bps"], 10_000);
    let traj_advs = refine_loop["trajectory_group"]["advantages"]
        .as_array()
        .unwrap();
    assert!(traj_advs.len() >= 2);
    // Final converged turn must have strictly higher RLOO advantage than Turn 0 baseline.
    assert!(
        traj_advs.last().unwrap()["rloo_advantage"]
            .as_f64()
            .unwrap()
            > traj_advs.first().unwrap()["rloo_advantage"]
                .as_f64()
                .unwrap()
    );
}

#[tokio::test]
async fn helena_audio_voice_alerting_and_lupo_rlvr_campaign_work_end_to_end() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    // 1. Discover built-in Helena audio/voice/signaling challenges.
    let catalog = json_body(
        app.clone()
            .oneshot(
                Request::get("/v1/helena/challenges")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(catalog["count"], 4);

    // 2. Synthesize a verified operational alert for a Wolfgang security block.
    let alert = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/helena/alert/synthesize")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({"event_kind": "wolfgang_security_block"}).to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert!(!alert["wav_base64"].as_str().unwrap().is_empty());
    assert!(
        alert["analyzed"]["haar_profile"]["parseval_defect"]
            .as_f64()
            .unwrap()
            < 1e-10
    );

    // 3. Verify raw RIFF/WAVE binary endpoint.
    let ref_spec = &catalog["challenges"][0]["reference_design"];
    let wav_resp = app
        .clone()
        .oneshot(
            Request::post("/v1/helena/design/wav")
                .header("content-type", "application/json")
                .body(Body::from(ref_spec.to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(wav_resp.status(), StatusCode::OK);
    let wav_bytes = to_bytes(wav_resp.into_body(), 1024 * 1024).await.unwrap();
    assert_eq!(&wav_bytes[0..4], b"RIFF");
    assert_eq!(&wav_bytes[8..12], b"WAVE");

    // 4. Run closed-loop lupo audio RLVR campaign on voice formant vowel -> promotes policy v1 -> v2!
    let campaign = json_body(
        app.oneshot(
            Request::post("/v1/helena/rlvr/run")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "challenge_id": "helena-voice-formant-vowel",
                        "episodes_per_route": 2,
                        "apply_policy_promotion": true
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    assert_eq!(campaign["episodes"].as_array().unwrap().len(), 4);
    let eval = &campaign["policy_evaluation"];
    assert_eq!(eval["approved"], true);
    assert_eq!(eval["applied"], true);
    assert_eq!(eval["gate"]["status"], "approved");
    assert_eq!(eval["active_policy_version"], 2);
    let advs = eval["groups"][0]["advantages"].as_array().unwrap();
    assert!(
        advs.iter()
            .any(|a| a["rloo_advantage"].as_f64().unwrap() > 0.0)
    );
    assert!(
        advs.iter()
            .any(|a| a["rloo_advantage"].as_f64().unwrap() < 0.0)
    );
}

#[tokio::test]
async fn helena_acoustic_notifications_fire_on_conflicts_and_support_model_configurable_interaction_chime()
 {
    let cfg = GatewayConfig {
        wolfgang: Some(WolfgangConfig::default()),
        ..Default::default()
    };
    let pipeline = ServicePipeline::with_local_defaults(cfg).unwrap();
    let app = build_router(pipeline);

    // 1. Create a Polis thread and record incompatible dispositions -> Contested triggers conflict cue!
    let root = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/polis/facts")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "author": "agent-alpha",
                            "fact": {
                                "kind": "petition",
                                "repository": "LupumLabs/lupum",
                                "subject": "Deploy acoustic notifier",
                                "body": "Verify conflict and non-warning interaction chimes."
                            }
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    let tid = root["thread_id"].as_u64().unwrap();
    let root_fid = root["fact_id"].as_u64().unwrap();

    let _ = app
        .clone()
        .oneshot(
            Request::post("/v1/polis/facts")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "thread_id": tid,
                        "author": "agent-alpha",
                        "fact": {
                            "kind": "disposition",
                            "decision": "accept"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    let _ = app
        .clone()
        .oneshot(
            Request::post("/v1/polis/facts")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "thread_id": tid,
                        "author": "agent-beta",
                        "fact": {
                            "kind": "disposition",
                            "decision": "decline",
                            "rationale": "Needs safe speaker headroom check"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();

    // 2. Record a Polis Attention fact -> triggers non-warning UserInteractionNeeded cue!
    let _ = app
        .clone()
        .oneshot(
            Request::post("/v1/polis/facts")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "thread_id": tid,
                        "author": "agent-beta",
                        "fact": {
                            "kind": "attention",
                            "subject_fact_id": root_fid,
                            "recipients": ["human-operator"],
                            "note": "Please confirm rollout window"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();

    // 3. Send a conflicting same-dot Polis sync payload -> triggers ConflictPolisSameDot cue!
    let conflict_kind = PolisFactKind::Response {
        parent_fact_id: root_fid,
        body: "equivocated content".into(),
    };
    let conflict_sha = compute_fact_content_sha256(
        "lupum-polis-main",
        root["origin_replica"].as_str().unwrap(),
        root["origin_seq"].as_u64().unwrap(),
        tid,
        "rogue-peer",
        &conflict_kind,
    );
    let _ = app
        .clone()
        .oneshot(
            Request::post("/v1/polis/sync")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "peer_replica_id": "replica-rogue",
                        "peer_frontier": {},
                        "facts": [{
                            "thread_id": tid,
                            "origin_replica": root["origin_replica"],
                            "origin_seq": root["origin_seq"],
                            "author": "rogue-peer",
                            "content_sha256": conflict_sha,
                            "kind": "response",
                            "parent_fact_id": root_fid,
                            "body": "equivocated content"
                        }]
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();

    // 4. Reject unsafe clipping/DC model sound on POST /v1/helena/notifications/profile (HTTP 400).
    let bad_prof = app
        .clone()
        .oneshot(
            Request::post("/v1/helena/notifications/profile")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "kind": "user_interaction_needed",
                        "label": "Unsafe Clip",
                        "sound": {
                            "sample_rate_hz": 16000,
                            "duration_ms": 300,
                            "attack_ms": 0.0,
                            "release_ms": 0.0,
                            "dc_offset": 0.3,
                            "components": [{
                                "kind": "sine",
                                "freq_hz": 2400.0,
                                "amplitude": 1.6
                            }]
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(bad_prof.status(), StatusCode::BAD_REQUEST);

    // 5. Configure safe non-warning preset (`soft_voice_hum`) for UserInteractionNeeded -> HTTP 200.
    let good_prof = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/helena/notifications/profile")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "kind": "user_interaction_needed",
                            "label": "Soft Voice Hum (Model Preferred)",
                            "preset": "soft_voice_hum"
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(good_prof["profile"]["severity"], "interaction_needed");
    assert!(!good_prof["wav_base64"].as_str().unwrap().is_empty());

    // 6. Model triggers explicit non-warning interaction cue with an inline safe custom chime.
    let explicit = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/helena/notify")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "kind": "user_interaction_needed",
                            "source": "model:marcellus-reasoner",
                            "detail": "Choice needed: proceed with 5 A or 6 A thermal busbar target?",
                            "preset": "gentle_bell_duo"
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(explicit["severity"], "interaction_needed");
    assert_eq!(explicit["model_customized"], true);
    assert!(explicit["peak_amplitude"].as_f64().unwrap() <= 0.92);

    // 7. Inspect GET /v1/helena/notifications and verify all expected live events were captured.
    let feed = json_body(
        app.oneshot(
            Request::get("/v1/helena/notifications?limit=20")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    assert_eq!(feed["profiles"].as_array().unwrap().len(), 8);
    assert_eq!(feed["interaction_presets"].as_array().unwrap().len(), 3);
    let history = feed["history"].as_array().unwrap();
    let kinds: Vec<&str> = history
        .iter()
        .map(|h| h["kind"].as_str().unwrap())
        .collect();
    assert!(kinds.contains(&"conflict_polis_contested"));
    assert!(kinds.contains(&"conflict_polis_same_dot"));
    assert!(kinds.contains(&"user_interaction_needed"));
}

#[tokio::test]
async fn mary_vision_world_model_lupo_rlvr_and_patch_review_gate_work_end_to_end() {
    let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
    let app = build_router(pipeline);

    // 1. Exact Daemon Mary RGB adaptation (#001DF7 -> #0826FF).
    let color = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/mary/color/adapt")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "initial_phase": "bleary",
                            "stimulus": { "r": 0, "g": 29, "b": 247 },
                            "steps": 2,
                            "circadian_hour_bin": 14
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(color["stimulus_hex"], "#001DF7");
    assert_eq!(color["matched_hex"], "#0826FF");

    // 2. Closed-loop Mary vision + causal world-model RLVR campaign promotes route v1 -> v2!
    let campaign = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/mary/rlvr/run")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "challenge_id": "mary-blue-adaptation-causal",
                            "episodes_per_route": 2,
                            "apply_policy_promotion": true
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(campaign["episodes"].as_array().unwrap().len(), 4);
    let eval = &campaign["policy_evaluation"];
    assert_eq!(eval["approved"], true);
    assert_eq!(eval["applied"], true);
    assert_eq!(eval["gate"]["status"], "approved");
    assert_eq!(eval["active_policy_version"], 2);

    // 3. Patch review gate: unsafe triggers RequireRiskAcceptance -> Helena non-warning chime!
    let risk = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/review/patch")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "author": "agent-dev",
                            "diff": "--- a/src/ffi.rs\n+++ b/src/ffi.rs\n@@ -1,2 +1,4 @@\n+pub fn f() { unsafe { std::hint::black_box(1); } }\n"
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(risk["decision"], "require_risk_acceptance");

    // 4. Patch review gate: leaked API key triggers Block -> Ethos audit deed + conflict alert!
    let blocked = json_body(
        app.clone()
            .oneshot(
                Request::post("/v1/review/patch")
                    .header("content-type", "application/json")
                    .body(Body::from(
                        json!({
                            "author": "agent-dev",
                            "diff": "--- a/src/cfg.rs\n+++ b/src/cfg.rs\n@@ -1,1 +1,2 @@\n+const SECRET: &str = \"sk-proj-synthetic0123456789abcdef0123\";\n"
                        })
                        .to_string(),
                    ))
                    .unwrap(),
            )
            .await
            .unwrap(),
    )
    .await;
    assert_eq!(blocked["decision"], "block");

    let notifs = json_body(
        app.oneshot(
            Request::get("/v1/helena/notifications?limit=15")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap(),
    )
    .await;
    let kinds: Vec<&str> = notifs["history"]
        .as_array()
        .unwrap()
        .iter()
        .map(|h| h["kind"].as_str().unwrap())
        .collect();
    assert!(kinds.contains(&"user_interaction_needed"));
    assert!(kinds.contains(&"conflict_ethos_misalignment"));
}
