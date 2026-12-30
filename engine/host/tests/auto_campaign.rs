//! Campaign governance through the host's own auto mode, with a scripted local provider.

mod common;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use axum::body::Body;
use axum::http::{Request, StatusCode};
use common::json_body;
use loopem::{
    AutopilotConfig, AutopilotError, AutopilotState, CampaignLimits, CampaignPhase,
    CampaignRefusal, CampaignState, EscalationKind, HaltReason,
};
use loup::{
    ChatRequest, ChatResponse, Epoch, PolicyVersion, RequestId, RouteTarget, RoutingPolicy,
    SessionId, TokenUsage, ValidatedName, VerifierSignal,
};
use maximus::api::build_router;
use maximus::provider::{
    CompletionOptions, ModelProvider, ProviderCompletion, ProviderError, ProviderFuture,
    ProviderRegistry,
};
use maximus::storage::MemoryPartitionStorage;
use maximus::verifier::{RlvrVerifier, VerifierFuture, VerifierRegistry};
use maximus::{
    AutopilotRunRequest, CampaignError, GatewayConfig, GovernedRunError, PipelineError,
    ServicePipeline,
};
use serde_json::{Value, json};
use tokio::sync::Notify;
use tower::ServiceExt;

const SESSION: SessionId = SessionId(41);
/// Lines a turn may write: `max_output_tokens_per_turn`, being below `max_turn_loc`.
const BUDGET: u64 = 64;

#[derive(Clone, Copy)]
enum Turn {
    /// A reply of this many lines that the verifier fails.
    Wrong(u64),
    /// A one-line reply that the verifier passes.
    Pass,
    /// The same two replies, with usage that the provider does not report.
    WrongUnmeasured(u64),
    PassUnmeasured,
    /// A passing reply, sent only once the test allows it.
    PassWhenReleased,
    /// A reply too large for the log to accept.
    Oversized,
    Rejected,
    NotConnected,
    TimedOut,
}

/// Plays `script` in order, then repeats its last turn.
struct Scripted {
    name: ValidatedName,
    script: Vec<Turn>,
    calls: AtomicUsize,
    /// `max_output_tokens` of each request received.
    caps: Mutex<Vec<u32>>,
    entered: Notify,
    release: Notify,
}

impl ModelProvider for Scripted {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        Box::pin(async move {
            let options = CompletionOptions::default();
            let completion = self.complete_with_options(target, request, &options);
            Ok(completion.await?.response)
        })
    }

    fn complete_with_options<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        _options: &'a CompletionOptions,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            self.caps.lock().unwrap().push(request.max_output_tokens);
            let call = self.calls.fetch_add(1, Ordering::SeqCst);
            let turn = self.script[call.min(self.script.len() - 1)];
            let (provider, detail) = (String::from("scripted"), String::from("scripted failure"));
            self.entered.notify_one();
            let content = match turn {
                Turn::Wrong(lines) | Turn::WrongUnmeasured(lines) => {
                    (0..lines).map(|line| format!("{call}.{line}\n")).collect()
                }
                Turn::Pass | Turn::PassUnmeasured => "QED".to_owned(),
                Turn::PassWhenReleased => {
                    self.release.notified().await;
                    "QED".to_owned()
                }
                Turn::Oversized => "x".repeat(64 * 1024),
                Turn::Rejected => return Err(ProviderError::Rejected { provider, detail }),
                Turn::NotConnected => {
                    return Err(ProviderError::PreDispatchConnect { provider, detail });
                }
                Turn::TimedOut => {
                    return Err(ProviderError::IndeterminateSpend { provider, detail });
                }
            };
            Ok(ProviderCompletion {
                response: ChatResponse {
                    provider: self.name.clone(),
                    model: target.model.clone(),
                    content,
                    usage: TokenUsage {
                        prompt_tokens: 16,
                        completion_tokens: 8,
                        cached_tokens: 0,
                    },
                    latency_us: 1_000,
                },
                tool_calls: Vec::new(),
                finish_reason: "stop".to_owned(),
                usage_measured: !matches!(turn, Turn::WrongUnmeasured(_) | Turn::PassUnmeasured),
            })
        })
    }
}

struct QedVerifier(ValidatedName);

impl RlvrVerifier for QedVerifier {
    fn id(&self) -> &ValidatedName {
        &self.0
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let passed = response.content.contains("QED");
        let score_bps = if passed { 10_000 } else { -5_000 };
        let signal = VerifierSignal::new(self.0.clone(), passed, score_bps, 1, "checked");
        Box::pin(async move { signal })
    }
}

fn name(text: &str) -> ValidatedName {
    ValidatedName::new(text).unwrap()
}

fn gateway(script: &[Turn]) -> (ServicePipeline, Arc<Scripted>) {
    let provider = Arc::new(Scripted {
        name: name("scripted"),
        script: script.to_vec(),
        calls: AtomicUsize::new(0),
        caps: Mutex::default(),
        entered: Notify::new(),
        release: Notify::new(),
    });
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::clone(&provider) as Arc<dyn ModelProvider>);
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(Arc::new(QedVerifier(name("qed"))));
    let cfg = GatewayConfig::default();
    // Stricter than the gateway expects, so that `Turn::Oversized` fails in the append.
    let storage = MemoryPartitionStorage::new(Epoch(0), 48 * 1024);
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets: vec![RouteTarget {
            route_id: name("scripted"),
            provider: name("scripted"),
            model: name("scripted"),
            max_context_tokens: 10_000_000,
            cost_in_micro_usd_per_1k: 0,
            cost_out_micro_usd_per_1k: 0,
            weight: 1,
            enabled: true,
        }],
    };
    let pipeline =
        ServicePipeline::open_memory(cfg, storage, policy, providers, verifiers).unwrap();
    (pipeline, provider)
}

fn request(session: SessionId) -> AutopilotRunRequest {
    AutopilotRunRequest {
        session,
        first_request_id: None,
        goal: "prove the milestone".into(),
        route_hint: None,
        task_group: None,
        selected_verifiers: Vec::new(),
        config: AutopilotConfig {
            max_turns: 32,
            max_consecutive_failures: 32,
            max_total_tokens: 10_000_000,
            max_output_tokens_per_turn: BUDGET as u32,
            ..AutopilotConfig::default()
        },
        spoor_floor: None,
    }
}

const LIMITS: CampaignLimits = CampaignLimits::strict_research(0);

fn with<T>(mut base: T, change: impl FnOnce(&mut T)) -> T {
    change(&mut base);
    base
}

/// State an operator opens once red team and owner have cleared the campaign to write.
fn formalize() -> CampaignState {
    with(CampaignState::new(7), |state| {
        state.phase = CampaignPhase::Formalize;
        state.red_team_passed = true;
    })
}

/// `(entries, lines, stalled turns)` on record for the session.
fn debt(pipeline: &ServicePipeline) -> (u32, u64, u32) {
    let state = pipeline.campaign(SESSION).unwrap().state;
    assert_eq!(state.headline_score, 7, "the host never credits progress");
    (
        state.pending_entries,
        state.unreviewed_loc,
        state.stalled_turns,
    )
}

/// Settles the only bill the held run waits for.
async fn settle_bill(pipeline: &ServicePipeline, tokens: u64, resume: bool) -> Value {
    let held = pipeline.list_pending_billing_sessions().remove(0);
    let (bill, attempt) = held.pending_billing_attempt_ids.first_key_value().unwrap();
    let (status, settled) = post(
        pipeline,
        &format!("/v1/autopilot/runs/{}/reconcile", SESSION.get()),
        json!({
            "request_id": bill,
            "attempt_id": attempt,
            "measured_tokens": tokens,
            "measured_cost_micro_usd": 0,
            "resume": resume,
        }),
    )
    .await;
    assert_eq!(status, StatusCode::OK, "{settled}");
    settled
}

async fn post(pipeline: &ServicePipeline, uri: &str, body: Value) -> (StatusCode, Value) {
    let response = build_router(pipeline.clone())
        .oneshot(
            Request::post(uri)
                .header("content-type", "application/json")
                .body(Body::from(body.to_string()))
                .unwrap(),
        )
        .await
        .unwrap();
    (response.status(), json_body(response).await)
}

/// Lines per commit of the recorded spiral that `campaign_spiral_replay.rs` replays.
const SPIRAL_LINES: [u64; 10] = [85, 811, 713, 344, 304, 760, 408, 477, 499, 407];

#[tokio::test]
async fn governed_auto_mode_halts_the_recorded_spiral() {
    let (pipeline, provider) = gateway(&SPIRAL_LINES.map(Turn::Wrong));
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let mut spiral = request(SESSION);
    spiral.config.max_output_tokens_per_turn = 1_500;
    let report = pipeline.run_governed_auto(spiral, None).await.unwrap();

    let turns = report.run.turns_executed as usize;
    assert_eq!(provider.calls.load(Ordering::SeqCst), turns);
    assert!((1..=10).contains(&turns), "{turns} turns");
    let written: u64 = SPIRAL_LINES[..turns].iter().sum();
    assert!(written < 5_000, "{written} lines");
    assert!(matches!(
        report.campaign.refusal,
        Some(CampaignRefusal::StallLocExceeded { .. })
    ));
    assert_eq!(
        report.run.state,
        AutopilotState::Halted(HaltReason::Cancelled)
    );
    let detail = report.run.halt_detail.unwrap();
    assert!(
        detail.starts_with(&format!(
            "campaign_halted: {written} lines without an advance"
        )),
        "{detail}"
    );
    assert_eq!(debt(&pipeline), (turns as u32, written, turns as u32));
    assert!(pipeline.list_pending_billing_sessions().is_empty());
}

#[tokio::test]
async fn a_latched_campaign_outlives_the_run_and_governs_plain_runs() {
    let (pipeline, provider) = gateway(&[Turn::Wrong(1)]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    // No mention of a campaign, and governed all the same.
    let first = pipeline.run_autopilot(request(SESSION)).await.unwrap();
    assert_eq!(first.turns_executed, LIMITS.max_stalled_turns);
    assert_eq!(debt(&pipeline), (8, 8, 8));

    let again = pipeline
        .run_governed_auto(request(SESSION), None)
        .await
        .unwrap();
    assert_eq!(again.run.turns_executed, 0);
    assert_eq!(
        again.campaign.refusal,
        Some(CampaignRefusal::WritesLocked {
            phase: CampaignPhase::Escalated(EscalationKind::StallLimit),
        })
    );
    assert_eq!(provider.calls.load(Ordering::SeqCst), 8);

    // Only the operator reopens it.
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let reopened = pipeline.run_autopilot(request(SESSION)).await.unwrap();
    assert_eq!(reopened.turns_executed, 8);
}

#[tokio::test]
async fn completion_waits_for_the_write_and_gives_way_to_a_refusal() {
    let (pipeline, provider) = gateway(&[Turn::Wrong(3), Turn::Pass]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let passed = pipeline
        .run_governed_auto(request(SESSION), None)
        .await
        .unwrap();
    assert!(matches!(passed.run.state, AutopilotState::Completed { .. }));
    assert_eq!(passed.campaign.refusal, None);
    assert_eq!(debt(&pipeline), (2, 4, 2));

    // The verifier passes, but this turn is the one that reaches the stall ceiling.
    let tighter = with(LIMITS, |limits| limits.max_stalled_turns = 3);
    let refused = pipeline
        .run_governed_auto(request(SESSION), Some(tighter))
        .await
        .unwrap();
    assert_eq!(
        refused.campaign.refusal,
        Some(CampaignRefusal::StallTurnsExceeded {
            stalled_turns: 3,
            max: 3,
        })
    );
    assert_eq!(
        refused.run.state,
        AutopilotState::Halted(HaltReason::Cancelled)
    );
    assert_eq!(refused.campaign.limits, tighter);

    // The debt is the campaign's, the tighter latch only that run's.
    assert_eq!(debt(&pipeline), (3, 5, 3));
    assert_eq!(provider.calls.load(Ordering::SeqCst), 3);
    let state = pipeline.campaign(SESSION).unwrap().state;
    assert_eq!(state.escalation_latch, None);
}

#[tokio::test]
async fn requests_cannot_loosen_limits_or_supply_state() {
    let (pipeline, provider) = gateway(&[Turn::Pass]);
    let refusal = |result| match result {
        Err(GovernedRunError::Campaign(err)) => err,
        other => panic!("expected a campaign error, got {other:?}"),
    };
    assert_eq!(
        refusal(
            pipeline
                .run_governed_auto(request(SESSION), Some(LIMITS))
                .await
        ),
        CampaignError::NotOpen { session: SESSION }
    );

    let operator = CampaignLimits::strict_research(0b10);
    let state = with(formalize(), |state| {
        state.discharged_obstructions_mask = 0b10
    });
    pipeline.open_campaign(SESSION, operator, state).unwrap();
    for (ceiling, limits) in [
        (
            "max_pending_entries",
            with(operator, |limits| limits.max_pending_entries = 11),
        ),
        (
            "max_unreviewed_loc",
            with(operator, |limits| limits.max_unreviewed_loc = 5_001),
        ),
        (
            "max_stalled_turns",
            with(operator, |limits| limits.max_stalled_turns = 9),
        ),
        (
            "max_stalled_loc",
            with(operator, |limits| limits.max_stalled_loc = 4_001),
        ),
        (
            "max_turn_entries",
            with(operator, |limits| limits.max_turn_entries = 6),
        ),
        (
            "max_turn_loc",
            with(operator, |limits| limits.max_turn_loc = 1_501),
        ),
        (
            "max_paper_revisions",
            with(operator, |limits| limits.max_paper_revisions = 3),
        ),
        (
            "required_obstructions_mask",
            with(operator, |limits| limits.required_obstructions_mask = 0b01),
        ),
    ] {
        let err = refusal(
            pipeline
                .run_governed_auto(request(SESSION), Some(limits))
                .await,
        );
        assert!(
            matches!(err, CampaignError::LoosensLimit { ceiling: field, .. } if field == ceiling),
            "{ceiling}: {err:?}"
        );
    }
    let zero = with(operator, |limits| limits.max_turn_loc = 0);
    assert_eq!(
        refusal(
            pipeline
                .run_governed_auto(request(SESSION), Some(zero))
                .await
        ),
        CampaignError::ZeroCeiling {
            ceiling: "max_turn_loc",
        }
    );
    let undischarged = with(operator, |limits| limits.required_obstructions_mask = 0b11);
    assert_eq!(
        refusal(
            pipeline
                .run_governed_auto(request(SESSION), Some(undischarged))
                .await
        ),
        CampaignError::InvalidState(CampaignRefusal::UndischargedObstructions {
            missing_mask: 0b01,
        })
    );

    // Over HTTP, state, roles, and transitions are not even fields.
    let session = SESSION.get();
    for forged in [
        json!({ "campaign_state": { "phase": "formalize", "red_team_passed": true } }),
        json!({ "role": "owner" }),
        json!({ "campaign_limits": { "max_stalled_turns": 9 } }),
        json!({ "campaign_limits": { "max_stalled_turns": 0 } }),
        json!({ "campaign_limits": { "red_team_passed": true } }),
    ] {
        let mut body = json!({ "session_id": session, "goal": "forge" });
        body.as_object_mut()
            .unwrap()
            .extend(forged.as_object().unwrap().clone());
        let (status, error) = post(&pipeline, "/v1/autopilot/runs", body).await;
        assert!(status.is_client_error(), "{forged}: {status} {error}");
    }
    assert_eq!(provider.calls.load(Ordering::SeqCst), 0);
    assert_eq!(pipeline.campaign(SESSION).unwrap().state, state);

    // Nothing above took the session or its request ids.
    let run = pipeline
        .run_governed_auto(request(SESSION), None)
        .await
        .unwrap();
    assert!(matches!(run.run.state, AutopilotState::Completed { .. }));
}

#[tokio::test]
async fn operator_cannot_open_an_unusable_or_held_campaign() {
    let (pipeline, provider) = gateway(&[Turn::PassWhenReleased]);
    let zero = with(LIMITS, |limits| limits.max_stalled_loc = 0);
    assert_eq!(
        pipeline.open_campaign(SESSION, zero, formalize()),
        Err(CampaignError::ZeroCeiling {
            ceiling: "max_stalled_loc",
        })
    );
    let unreviewed = with(formalize(), |state| state.red_team_passed = false);
    assert_eq!(
        pipeline.open_campaign(SESSION, LIMITS, unreviewed),
        Err(CampaignError::InvalidState(
            CampaignRefusal::MissingRedTeamPass
        ))
    );
    assert_eq!(pipeline.campaign(SESSION), None);

    // An ungoverned run that is already under way cannot be adopted or replaced.
    let running = tokio::spawn({
        let pipeline = pipeline.clone();
        async move { pipeline.run_autopilot(request(SESSION)).await }
    });
    provider.entered.notified().await;
    assert_eq!(
        pipeline.open_campaign(SESSION, LIMITS, formalize()),
        Err(CampaignError::RunActive { session: SESSION })
    );
    provider.release.notify_one();
    running.await.unwrap().unwrap();
    pipeline
        .open_campaign(SESSION, LIMITS, CampaignState::new(0))
        .unwrap();

    // Opened in triage, it stays locked: no provider call, whoever asks.
    provider.release.notify_one(); // A call made in error must fail this test, not hang it.
    let locked = pipeline
        .run_governed_auto(request(SESSION), None)
        .await
        .unwrap();
    assert_eq!(
        locked.campaign.refusal,
        Some(CampaignRefusal::WritesLocked {
            phase: CampaignPhase::Triage,
        })
    );
    assert_eq!(provider.calls.load(Ordering::SeqCst), 1);
}

/// Every way a dispatched turn can end leaves its write on record, or on record as no write.
#[tokio::test]
async fn every_turn_outcome_is_recorded() {
    let nothing = (0, 0, 0);
    let worst_case = (1, BUDGET, 1);
    for (label, turn, expected) in [
        ("success", Turn::Pass, (1, 1, 1)),
        ("rejected", Turn::Rejected, nothing),
        ("not connected", Turn::NotConnected, nothing),
        ("timed out", Turn::TimedOut, worst_case),
        ("append failed", Turn::Oversized, worst_case),
    ] {
        let (pipeline, provider) = gateway(&[turn]);
        pipeline
            .open_campaign(SESSION, LIMITS, formalize())
            .unwrap();
        let _ = pipeline.run_autopilot(request(SESSION)).await;
        assert_eq!(provider.calls.load(Ordering::SeqCst), 1, "{label}");
        assert_eq!(debt(&pipeline), expected, "{label}");
    }

    for (label, cancelled) in [("cancelled", true), ("dropped", false)] {
        let (pipeline, provider) = gateway(&[Turn::PassWhenReleased]);
        pipeline
            .open_campaign(SESSION, LIMITS, formalize())
            .unwrap();
        let running = tokio::spawn({
            let pipeline = pipeline.clone();
            async move { pipeline.run_autopilot(request(SESSION)).await }
        });
        provider.entered.notified().await;
        if cancelled {
            assert!(pipeline.cancel_autopilot(SESSION));
            provider.release.notify_one();
            let _ = running.await.unwrap();
        } else {
            running.abort();
            assert!(running.await.unwrap_err().is_cancelled());
        }
        assert_eq!(debt(&pipeline), worst_case, "{label}");
        assert_eq!(provider.calls.load(Ordering::SeqCst), 1, "{label}");
    }
}

#[tokio::test]
async fn a_reply_is_capped_at_what_its_turn_may_write() {
    let one_line = with(LIMITS, |limits| limits.max_turn_loc = 1);
    for (operator, tighter) in [(one_line, None), (LIMITS, Some(one_line))] {
        let (pipeline, provider) = gateway(&[Turn::TimedOut]);
        pipeline
            .open_campaign(SESSION, operator, formalize())
            .unwrap();
        let _ = pipeline.run_governed_auto(request(SESSION), tighter).await;
        assert_eq!(*provider.caps.lock().unwrap(), [1]);
        assert_eq!(debt(&pipeline), (1, 1, 1));
    }
}

#[tokio::test]
async fn a_run_sees_every_signal_that_its_campaign_does() {
    let refuted = EscalationKind::FallbackRefuted { fallback_id: 275 };
    let bit = |bit| EscalationKind::NewObstruction { bit };
    let state = with(formalize(), |state| {
        state.discharged_obstructions_mask = 0b111
    });
    for (signals, max_stalled_turns) in [
        // Coincides with the ceiling that this turn reaches.
        (vec![refuted], 1),
        (vec![bit(1), refuted, bit(2), bit(1)], 8),
    ] {
        let operator = with(LIMITS, |limits| {
            limits.max_stalled_turns = max_stalled_turns
        });
        let (pipeline, provider) = gateway(&[Turn::PassWhenReleased]);
        pipeline.open_campaign(SESSION, operator, state).unwrap();
        let running = tokio::spawn({
            let pipeline = pipeline.clone();
            async move { pipeline.run_governed_auto(request(SESSION), None).await }
        });
        provider.entered.notified().await;
        for &signal in &signals {
            pipeline.signal_campaign(SESSION, signal).unwrap();
        }
        // A second run is turned away without taking the signals of the first.
        assert!(pipeline.run_autopilot(request(SESSION)).await.is_err());
        provider.release.notify_one();
        let ended = running.await.unwrap().unwrap().campaign;
        assert_eq!(ended.state, pipeline.campaign(SESSION).unwrap().state);
        assert!(!ended.state.red_team_passed);
        assert_eq!(
            ended.refusal,
            Some(CampaignRefusal::EscalationRequired(signals[0]))
        );

        // Signals from before a run are in the state it starts from, not news to it.
        pipeline.signal_campaign(SESSION, refuted).unwrap();
        let locked = pipeline.run_governed_auto(request(SESSION), None).await;
        assert_eq!(
            locked.unwrap().campaign.refusal,
            Some(CampaignRefusal::WritesLocked {
                phase: CampaignPhase::Escalated(refuted),
            })
        );
    }
}

#[tokio::test]
async fn reconciliation_reports_the_verdict_and_limits_of_the_run() {
    let run = |script: &[Turn]| {
        let (pipeline, _) = gateway(script);
        pipeline
            .open_campaign(SESSION, LIMITS, formalize())
            .unwrap();
        pipeline
    };
    let tighter = |max_stalled_turns| {
        with(LIMITS, |limits| {
            limits.max_stalled_turns = max_stalled_turns
        })
    };
    let (refusal, status) = (
        "stall_turns_exceeded",
        "halted:campaign:stall_turns_exceeded",
    );

    // Settlement alone ends the run. A later signal changes its state, not its first refusal.
    let pipeline = run(&[Turn::WrongUnmeasured(1)]);
    let held = pipeline
        .run_governed_auto(request(SESSION), Some(tighter(1)))
        .await
        .unwrap();
    assert_eq!(held.campaign.refusal, None);
    pipeline
        .signal_campaign(SESSION, EscalationKind::EquivalenceCollapse)
        .unwrap();
    let settled = settle_bill(&pipeline, 24, false).await;
    assert_eq!(settled["status"], status);
    assert_eq!(settled["session_released"], true);
    assert_eq!(settled["campaign"]["refusal"], refusal);
    assert_eq!(settled["campaign"]["escalation"], "equivalence_collapse");
    assert_eq!(settled["campaign"]["limits"]["max_stalled_turns"], 1);

    // The resumed run reaches the ceiling, or fails on the same turn with no report of its own.
    for last in [Turn::Wrong(1), Turn::Oversized] {
        let pipeline = run(&[Turn::WrongUnmeasured(1), last]);
        pipeline
            .run_governed_auto(request(SESSION), Some(tighter(2)))
            .await
            .unwrap();
        let settled = settle_bill(&pipeline, 24, true).await;
        assert_eq!(settled["campaign"]["stalled_turns"], 2, "{settled}");
        assert_eq!(settled["campaign"]["limits"]["max_stalled_turns"], 2);
        if let Turn::Wrong(_) = last {
            let resumed = &settled["resumed_run"];
            assert_eq!(settled["status"], status);
            assert_eq!(settled["campaign"]["refusal"], refusal);
            assert_eq!(resumed["status"], settled["status"]);
            assert_eq!(resumed["campaign"], settled["campaign"]);
        } else {
            assert!(settled.get("resumed_run").is_none(), "{settled}");
        }
    }
}

#[tokio::test]
async fn a_signal_stops_a_run_in_flight_and_one_that_waits_for_its_bill() {
    let refuted = EscalationKind::FallbackRefuted { fallback_id: 275 };
    let (pipeline, provider) = gateway(&[Turn::PassWhenReleased]);
    assert_eq!(
        pipeline.signal_campaign(SESSION, refuted),
        Err(CampaignError::NotOpen { session: SESSION })
    );
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let running = tokio::spawn({
        let pipeline = pipeline.clone();
        async move { pipeline.run_governed_auto(request(SESSION), None).await }
    });
    provider.entered.notified().await;
    pipeline.signal_campaign(SESSION, refuted).unwrap();
    provider.release.notify_one();
    let report = running.await.unwrap().unwrap();
    assert_eq!(
        report.campaign.refusal,
        Some(CampaignRefusal::EscalationRequired(refuted))
    );
    assert_eq!(report.campaign.state.escalation_latch, Some(refuted));
    assert_eq!(debt(&pipeline), (1, 1, 1));

    // The passing episode is on hold for its bill when the signal arrives.
    let (pipeline, _) = gateway(&[Turn::PassUnmeasured]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    pipeline.run_autopilot(request(SESSION)).await.unwrap();
    assert_eq!(
        pipeline.open_campaign(SESSION, LIMITS, formalize()),
        Err(CampaignError::RunActive { session: SESSION })
    );
    // The first signal halts it. The second takes the latch, and must not hide the first.
    for kind in [refuted, EscalationKind::EquivalenceCollapse] {
        pipeline.signal_campaign(SESSION, kind).unwrap();
    }
    let settled = settle_bill(&pipeline, 24, false).await;
    assert_eq!(settled["state"], "halted");
    assert_eq!(settled["session_released"], true);
    assert_eq!(settled["campaign"]["refusal"], "escalation_required");
    assert_eq!(settled["campaign"]["escalation"], "equivalence_collapse");
    let detail = settled["halt_detail"].as_str().unwrap();
    assert!(
        detail.contains("an owner must act first: fallback 275 refuted"),
        "{detail}"
    );
}

#[tokio::test]
async fn a_resumed_run_answers_to_the_same_campaign() {
    let refuted = EscalationKind::FallbackRefuted { fallback_id: 275 };
    let (pipeline, provider) = gateway(&[Turn::WrongUnmeasured(2)]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let resume = format!("/v1/autopilot/runs/{}/resume", SESSION.get());
    pipeline.run_autopilot(request(SESSION)).await.unwrap();
    assert_eq!(settle_bill(&pipeline, 24, false).await["resumable"], true);
    let (_, resumed) = post(&pipeline, &resume, json!({})).await;
    assert_eq!(resumed["state"], "awaiting_billing_settlement", "{resumed}");
    assert_eq!(debt(&pipeline), (2, 4, 2));

    // Signalled while it sits idle between turns.
    assert_eq!(settle_bill(&pipeline, 24, false).await["resumable"], true);
    pipeline.signal_campaign(SESSION, refuted).unwrap();
    let (_, stopped) = post(&pipeline, &resume, json!({})).await;
    assert_eq!(
        stopped["campaign"]["refusal"], "escalation_required",
        "{stopped}"
    );
    let detail = stopped["halt_detail"].as_str().unwrap();
    assert!(detail.contains("fallback 275 refuted"), "{detail}");
    assert_eq!(provider.calls.load(Ordering::SeqCst), 2);
    assert!(pipeline.list_pending_billing_sessions().is_empty());
}

#[tokio::test]
async fn a_bill_settled_after_a_campaign_halt_can_still_break_the_budget() {
    let (pipeline, _) = gateway(&[Turn::WrongUnmeasured(1)]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let mut last_turn = request(SESSION);
    last_turn.config.max_turns = 1;
    let tighter = with(LIMITS, |limits| limits.max_stalled_turns = 1);
    let halted = pipeline
        .run_governed_auto(last_turn, Some(tighter))
        .await
        .unwrap();
    assert!(!halted.run.billing_settled);
    assert_eq!(
        halted.campaign.refusal,
        Some(CampaignRefusal::StallTurnsExceeded {
            stalled_turns: 1,
            max: 1,
        })
    );
    assert_eq!(
        pipeline.list_pending_billing_sessions()[0].status,
        "halted:campaign:stall_turns_exceeded"
    );
    let settled = settle_bill(&pipeline, 20_000_000, false).await;
    assert_eq!(settled["status"], "halted:TokenBudgetExhausted");
    assert_eq!(settled.get("halt_detail"), None);
    assert_eq!(settled["session_released"], true);
}

#[tokio::test]
async fn a_governed_run_never_reuses_a_dispatched_request_id() {
    let (pipeline, provider) = gateway(&[Turn::NotConnected, Turn::Pass]);
    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let mut unspent = request(SESSION);
    unspent.first_request_id = Some(RequestId(7));
    let first = pipeline.run_autopilot(unspent.clone()).await.unwrap();
    assert_eq!((first.turns_executed, first.billing_settled), (1, true));
    assert_eq!(debt(&pipeline), (0, 0, 0));
    let reused = pipeline.run_autopilot(unspent).await;
    assert!(
        matches!(
            reused,
            Err(PipelineError::Autopilot(
                AutopilotError::RequestIdOverlap { .. }
            ))
        ),
        "{reused:?}"
    );
    assert_eq!(provider.calls.load(Ordering::SeqCst), 1);

    // Left to the gateway, the next run starts past it.
    let next = pipeline.run_autopilot(request(SESSION)).await.unwrap();
    assert!(matches!(next.state, AutopilotState::Completed { .. }));
    assert_eq!(debt(&pipeline), (1, 1, 1));
}

#[tokio::test]
async fn http_runs_report_the_campaign_only_when_one_is_open() {
    let (pipeline, _) = gateway(&[Turn::Wrong(2)]);
    let run = |body: Value| post(&pipeline, "/v1/autopilot/runs", body);

    // Ungoverned: the same halt and the same shape as before campaigns existed.
    let (status, plain) = run(json!({ "session_id": 5, "goal": "g", "max_turns": 2 })).await;
    assert_eq!(status, StatusCode::OK, "{plain}");
    assert_eq!(plain["status"], "halted:MaxTurnsReached");
    assert_eq!(plain["turns_executed"], 2);
    for absent in ["campaign", "halt_detail"] {
        assert!(plain.get(absent).is_none(), "{absent}: {plain}");
    }
    let (status, error) = run(json!({ "session_id": 5, "goal": "g", "campaign_limits": {} })).await;
    assert_eq!(status, StatusCode::BAD_REQUEST, "{error}");

    pipeline
        .open_campaign(SESSION, LIMITS, formalize())
        .unwrap();
    let (status, governed) = run(json!({
        "session_id": SESSION.get(),
        "goal": "g",
        "max_consecutive_failures": 64,
        "campaign_limits": { "max_stalled_turns": 2 },
    }))
    .await;
    assert_eq!(status, StatusCode::OK, "{governed}");
    assert_eq!(governed["state"], "halted");
    assert_eq!(governed["halt_reason"], "stall_turns_exceeded");
    let campaign = &governed["campaign"];
    assert_eq!(campaign["refusal"], governed["halt_reason"]);
    assert_eq!(campaign["escalation"], "stall_limit");
    assert_eq!(campaign["unreviewed_loc"], 4);
    assert_eq!(campaign["limits"]["max_stalled_turns"], 2);
    assert_eq!(campaign["limits"]["max_unreviewed_loc"], 5_000);
}

/// What a client may store and compare is a stable tag, never Rust syntax.
#[tokio::test]
async fn http_names_a_campaign_by_its_tags() {
    let (pipeline, provider) = gateway(&[Turn::Pass]);
    for (phase, signal, phase_tag, escalation_tag) in [
        (CampaignPhase::Triage, None, "triage", None),
        (
            CampaignPhase::PaperRedTeam { revision: 0 },
            None,
            "paper_red_team",
            None,
        ),
        (CampaignPhase::Retired, None, "retired", None),
        (
            CampaignPhase::Formalize,
            Some(EscalationKind::FallbackRefuted { fallback_id: 275 }),
            "escalated",
            Some("fallback_refuted"),
        ),
        (
            CampaignPhase::Formalize,
            Some(EscalationKind::NewObstruction { bit: 3 }),
            "escalated",
            Some("new_obstruction"),
        ),
    ] {
        let state = with(formalize(), |state| state.phase = phase);
        pipeline.open_campaign(SESSION, LIMITS, state).unwrap();
        if let Some(signal) = signal {
            pipeline.signal_campaign(SESSION, signal).unwrap();
        }
        let body = json!({ "session_id": SESSION.get(), "goal": "g" });
        let (_, halted) = post(&pipeline, "/v1/autopilot/runs", body).await;
        let campaign = &halted["campaign"];
        assert_eq!(halted["status"], "halted:campaign:writes_locked");
        assert_eq!(halted["halt_reason"], "writes_locked");
        assert_eq!(campaign["refusal"], "writes_locked");
        assert_eq!(campaign["phase"], phase_tag);
        assert_eq!(
            campaign.get("escalation").and_then(Value::as_str),
            escalation_tag
        );
        for field in ["status", "state", "halt_reason", "halt_detail"] {
            let text = halted[field].as_str().unwrap();
            assert!(
                !text.contains(|c: char| c == '{' || c.is_uppercase()),
                "{field}: {text}"
            );
        }
    }
    assert_eq!(provider.calls.load(Ordering::SeqCst), 0);
}

#[tokio::test]
async fn openapi_lists_every_campaign_tag_and_leaves_the_sets_open() {
    let (pipeline, _) = gateway(&[Turn::Pass]);
    let response = build_router(pipeline)
        .oneshot(
            Request::get("/v1/openapi.json")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    let spec = json_body(response).await;
    let fields = &spec["components"]["schemas"]["CampaignStatus"]["properties"];
    for (field, tags) in [
        ("phase", CampaignPhase::TAGS),
        ("escalation", EscalationKind::TAGS),
        ("refusal", CampaignRefusal::TAGS),
    ] {
        assert!(fields[field].get("enum").is_none(), "{field}");
        let description = fields[field]["description"].as_str().unwrap();
        assert!(description.contains(&tags.join(", ")), "{description}");
        assert!(description.contains("accept ones you do not know"));
    }
}

#[tokio::test]
async fn ungoverned_runs_are_unchanged() {
    let (pipeline, provider) = gateway(&[Turn::Wrong(500)]);
    let mut plain = request(SESSION);
    plain.config.max_turns = 12;
    let report = pipeline.run_autopilot(plain).await.unwrap();
    // Past every campaign ceiling, and stopped only by its own turn limit.
    assert_eq!(
        report.state,
        AutopilotState::Halted(HaltReason::MaxTurnsReached)
    );
    assert_eq!(report.turns_executed, 12);
    assert_eq!(*provider.caps.lock().unwrap(), [BUDGET as u32; 12]);
    assert_eq!(report.halt_detail, None);
    assert_eq!(pipeline.campaign(SESSION), None);
    assert!(matches!(
        pipeline.resume_autopilot(SESSION).await,
        Err(PipelineError::NotFound(_))
    ));
}
