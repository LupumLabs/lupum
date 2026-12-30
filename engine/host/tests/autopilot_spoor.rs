//! Integration and invariant tests for `wolves::spoor` information-flow enforcement inside
//! `lupum`'s closed-loop `loopem` autopilot (`ServicePipeline::run_autopilot`,
//! `reconcile_autopilot_spend`, `resume_autopilot`, `list_pending_billing_sessions`, and HTTP
//! `/v1/autopilot/*` endpoints).

use std::sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering},
};

use axum::body::Body;
use axum::http::{Request, StatusCode};
use http_body_util::BodyExt;
use loopem::{AutopilotConfig, AutopilotState, HaltReason};
use maximus::loup::{
    ChatRequest, ChatResponse, Epoch, PolicyVersion, RequestId, RouteTarget, RoutingPolicy,
    SessionId, TokenUsage, ValidatedName, VerifierSignal,
};
use maximus::provider::{
    CompletionOptions, ModelProvider, ProviderCompletion, ProviderFuture, ProviderRegistry,
    ToolCall,
};
use maximus::verifier::{RlvrVerifier, VerifierFuture, VerifierRegistry};
use maximus::{
    AutopilotRunRequest, GatewayConfig, Integrity, MemoryPartitionStorage, PipelineError,
    PolicyDataClassification, Reach, ServicePipeline, SourceSet, Spoor, WolfgangConfig,
    build_router,
};
use serde_json::{Value, json};
use tokio::sync::Notify;
use tower::ServiceExt;

async fn json_body(resp: axum::response::Response) -> Value {
    let bytes = resp.into_body().collect().await.unwrap().to_bytes();
    serde_json::from_slice(&bytes).unwrap()
}

struct ScriptedTurnProvider {
    name: ValidatedName,
    reach: Reach,
    calls: Arc<AtomicUsize>,
    replies: Mutex<Vec<(String, bool)>>,
}

impl ScriptedTurnProvider {
    fn new(
        name: &str,
        reach: Reach,
        calls: Arc<AtomicUsize>,
        replies: Vec<(&str, bool)>,
    ) -> Arc<Self> {
        Arc::new(Self {
            name: ValidatedName::new(name).unwrap(),
            reach,
            calls,
            replies: Mutex::new(
                replies
                    .into_iter()
                    .map(|(text, measured)| (text.to_owned(), measured))
                    .collect(),
            ),
        })
    }
}

impl ModelProvider for ScriptedTurnProvider {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn reach(&self) -> Reach {
        self.reach
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        Box::pin(async move {
            let opts = CompletionOptions::default();
            Ok(self
                .complete_with_options(target, request, &opts)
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
        let idx = self.calls.fetch_add(1, Ordering::SeqCst);
        let (content, usage_measured) = {
            let guard = self.replies.lock().unwrap();
            guard
                .get(idx)
                .or_else(|| guard.last())
                .cloned()
                .unwrap_or_else(|| ("QED".to_owned(), true))
        };
        let provider = self.name.clone();
        let model = target.model.clone();
        Box::pin(async move {
            Ok(ProviderCompletion {
                response: ChatResponse {
                    provider,
                    model,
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
                usage_measured,
            })
        })
    }
}

/// First call returns a secret-bearing unverified reply immediately; second call signals
/// `second_entered` and blocks forever so a test can drop the autopilot future deterministically.
struct PauseOnSecondTurnProvider {
    name: ValidatedName,
    reach: Reach,
    calls: Arc<AtomicUsize>,
    second_entered: Arc<Notify>,
}

impl ModelProvider for PauseOnSecondTurnProvider {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn reach(&self) -> Reach {
        self.reach
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        Box::pin(async move {
            let opts = CompletionOptions::default();
            Ok(self
                .complete_with_options(target, request, &opts)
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
        let idx = self.calls.fetch_add(1, Ordering::SeqCst);
        let provider = self.name.clone();
        let model = target.model.clone();
        let notify = Arc::clone(&self.second_entered);
        Box::pin(async move {
            if idx == 0 {
                Ok(ProviderCompletion {
                    response: ChatResponse {
                        provider,
                        model,
                        content: "draft token AKIAIOSFODNN7EXAMPLE".to_owned(),
                        usage: TokenUsage {
                            prompt_tokens: 16,
                            completion_tokens: 8,
                            cached_tokens: 0,
                        },
                        latency_us: 1_000,
                    },
                    tool_calls: Vec::new(),
                    finish_reason: "stop".to_owned(),
                    usage_measured: true,
                })
            } else {
                notify.notify_one();
                std::future::pending::<()>().await;
                unreachable!()
            }
        })
    }
}

struct ExactTokenVerifier {
    id: ValidatedName,
    required_substring: String,
    fail_detail: String,
}

impl ExactTokenVerifier {
    fn new(id: &str, required_substring: &str, fail_detail: &str) -> Arc<Self> {
        Arc::new(Self {
            id: ValidatedName::new(id).unwrap(),
            required_substring: required_substring.to_owned(),
            fail_detail: fail_detail.to_owned(),
        })
    }
}

impl RlvrVerifier for ExactTokenVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let passed = response.content.contains(&self.required_substring);
        let score_bps = if passed { 10_000 } else { -5_000 };
        let detail = if passed {
            "verified".to_owned()
        } else {
            self.fail_detail.clone()
        };
        let id = self.id.clone();
        Box::pin(async move { VerifierSignal::new(id, passed, score_bps, 1, detail) })
    }
}

fn route(id: &str, provider: &str, model: &str, weight: u32) -> RouteTarget {
    RouteTarget {
        route_id: ValidatedName::new(id).unwrap(),
        provider: ValidatedName::new(provider).unwrap(),
        model: ValidatedName::new(model).unwrap(),
        max_context_tokens: 16_384,
        cost_in_micro_usd_per_1k: 100,
        cost_out_micro_usd_per_1k: 200,
        weight,
        enabled: true,
    }
}

fn build_pipeline(
    targets: Vec<RouteTarget>,
    providers: ProviderRegistry,
    verifiers: VerifierRegistry,
    wolfgang: Option<WolfgangConfig>,
) -> ServicePipeline {
    let cfg = GatewayConfig {
        wolfgang,
        ..GatewayConfig::default()
    };
    let storage = MemoryPartitionStorage::new(Epoch(0), cfg.partition.max_record_bytes);
    let policy = RoutingPolicy {
        version: PolicyVersion(1),
        targets,
    };
    ServicePipeline::open_memory(cfg, storage, policy, providers, verifiers).unwrap()
}

#[tokio::test]
async fn restricted_spoor_floor_blocks_external_only_and_reclaims_allocator_reservation() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let session = SessionId(701);
    let denied = pipeline
        .run_autopilot(AutopilotRunRequest {
            session,
            first_request_id: Some(RequestId(0)),
            goal: "verify theorem".to_owned(),
            route_hint: None,
            task_group: None,
            selected_verifiers: vec![ValidatedName::new("qed").unwrap()],
            config: AutopilotConfig {
                max_turns: 3,
                max_consecutive_failures: 3,
                ..AutopilotConfig::default()
            },
            spoor_floor: Some(Spoor::new(
                PolicyDataClassification::Restricted,
                Integrity::Trusted,
                SourceSet::EMPTY,
            )),
        })
        .await
        .expect("spoor denial halts cleanly with structured report");

    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert_eq!(
        denied.state,
        AutopilotState::Halted(HaltReason::DispatchFailed)
    );
    assert!(denied.spoor_flow_denied);
    assert!(
        denied
            .halt_detail
            .as_deref()
            .is_some_and(|d| d.contains("spoor_flow_denied"))
    );
    assert_eq!(
        denied.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(denied.spoor_rises, 0);
    assert!(denied.episode_ids.is_empty());
    assert_eq!(denied.total_tokens, 0);
    assert_eq!(denied.total_cost_micro_usd, 0);
    assert!(denied.billing_settled);
    assert!(pipeline.list_pending_billing_sessions().is_empty());

    // Zero provider dispatches occurred, so RequestId(0) on the same session must be reclaimed.
    let benign = pipeline
        .run_autopilot(AutopilotRunRequest {
            session,
            first_request_id: Some(RequestId(0)),
            goal: "verify theorem".to_owned(),
            route_hint: None,
            task_group: None,
            selected_verifiers: vec![ValidatedName::new("qed").unwrap()],
            config: AutopilotConfig {
                max_turns: 2,
                max_consecutive_failures: 2,
                ..AutopilotConfig::default()
            },
            spoor_floor: None,
        })
        .await
        .expect("reclaimed RequestId(0) must succeed for benign run");
    assert!(matches!(benign.state, AutopilotState::Completed { .. }));
    assert!(!benign.spoor_flow_denied);
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
}

#[tokio::test]
async fn restricted_spoor_floor_filters_high_weight_external_to_local_provider() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let local_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED from external", true)],
    ));
    providers.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&local_calls),
        vec![("QED from local", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![
            route("ext-heavy", "ext-cloud", "cloud-v1", 10_000),
            route("local-safe", "local-gpu", "local-v1", 1),
        ],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let report = pipeline
        .autopilot("solve privately")
        .session(702)
        .verifier("qed")
        .max_turns(3)
        .spoor_floor(Spoor::new(
            PolicyDataClassification::Restricted,
            Integrity::Trusted,
            SourceSet::EMPTY,
        ))
        .run()
        .await
        .unwrap();

    assert!(matches!(report.state, AutopilotState::Completed { .. }));
    assert!(!report.spoor_flow_denied);
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert_eq!(local_calls.load(Ordering::SeqCst), 1);
    assert_eq!(report.final_reply.as_deref(), Some("QED from local"));
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
}

#[tokio::test]
async fn raw_goal_secret_raises_trail_before_wolfgang_audit_masking() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    // audit_preset masks sensitive data without blocking ingress; spoor must still raise to
    // Restricted from the raw goal and block external egress.
    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let report = pipeline
        .autopilot("rotate key AKIAIOSFODNN7EXAMPLE and reply QED")
        .session(703)
        .verifier("qed")
        .max_turns(2)
        .run()
        .await
        .unwrap();

    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert!(report.spoor_flow_denied);
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(report.spoor_rises, 1);
}

#[tokio::test]
async fn confidential_ssn_blocks_external_when_masking_off_and_allows_when_masking_on() {
    // 1. Gateway with wolfgang = None (mask_sensitive = false): Confidential SSN must not egress.
    let ext_calls_unmasked = Arc::new(AtomicUsize::new(0));
    let mut providers_unmasked = ProviderRegistry::new();
    providers_unmasked.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls_unmasked),
        vec![("QED", true)],
    ));
    let mut verifiers_unmasked = VerifierRegistry::new();
    verifiers_unmasked.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let unmasked_pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers_unmasked,
        verifiers_unmasked,
        None,
    );

    let denied = unmasked_pipeline
        .autopilot("verify record for 123-45-6789 and reply QED")
        .session(704)
        .verifier("qed")
        .max_turns(2)
        .run()
        .await
        .unwrap();
    assert_eq!(ext_calls_unmasked.load(Ordering::SeqCst), 0);
    assert!(denied.spoor_flow_denied);
    assert_eq!(
        denied.spoor_trail.confidentiality,
        PolicyDataClassification::Confidential
    );
    assert_eq!(denied.spoor_rises, 1);

    // 2. Gateway with audit_preset (mask_sensitive = true): Confidential SSN is masked before
    // dispatch, so external egress is permitted while trail records Confidential.
    let ext_calls_masked = Arc::new(AtomicUsize::new(0));
    let mut providers_masked = ProviderRegistry::new();
    providers_masked.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls_masked),
        vec![("QED", true)],
    ));
    let mut verifiers_masked = VerifierRegistry::new();
    verifiers_masked.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let masked_pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers_masked,
        verifiers_masked,
        Some(WolfgangConfig::audit_preset()),
    );

    let allowed = masked_pipeline
        .autopilot("verify record for 123-45-6789 and reply QED")
        .session(705)
        .verifier("qed")
        .max_turns(2)
        .run()
        .await
        .unwrap();
    assert!(matches!(allowed.state, AutopilotState::Completed { .. }));
    assert!(!allowed.spoor_flow_denied);
    assert_eq!(ext_calls_masked.load(Ordering::SeqCst), 1);
    assert_eq!(
        allowed.spoor_trail.confidentiality,
        PolicyDataClassification::Confidential
    );
}

#[tokio::test]
async fn turn1_secret_assistant_reply_blocks_turn2_even_when_response_masking_is_enabled() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![
            ("draft without target containing AKIAIOSFODNN7EXAMPLE", true),
            ("QED", true),
        ],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let mut wolfgang = WolfgangConfig::audit_preset();
    wolfgang.mask_responses = true;
    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(wolfgang),
    );

    let report = pipeline
        .autopilot("prove lemma and conclude with QED")
        .session(706)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();

    // Turn 1 executed and committed one episode; raw_assistant_spoor raised trail to Restricted
    // before response masking, so Turn 2 was denied before calling the external provider again.
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert_eq!(report.episode_ids.len(), 1);
    assert_eq!(
        report.state,
        AutopilotState::Halted(HaltReason::DispatchFailed)
    );
    assert!(report.spoor_flow_denied);
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(report.spoor_rises, 1);
}

#[tokio::test]
async fn turn1_secret_verifier_feedback_reroutes_turn2_from_external_to_local() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let local_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("incomplete draft", true), ("QED from external", true)],
    ));
    providers.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&local_calls),
        vec![("QED from local", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    // Verifier failure detail leaks a secret; autopilot masks it before loopem history,
    // yet must raise the spoor trail BEFORE masking so Turn 2 cannot return to ext-cloud.
    verifiers.register(ExactTokenVerifier::new(
        "qed-with-secret-hint",
        "QED",
        "expected QED; diagnostic credential AKIAIOSFODNN7EXAMPLE",
    ));

    let pipeline = build_pipeline(
        vec![
            route("ext-heavy", "ext-cloud", "cloud-v1", 10_000),
            route("local-safe", "local-gpu", "local-v1", 1),
        ],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let report = pipeline
        .autopilot("produce QED")
        .session(707)
        .verifier("qed-with-secret-hint")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();

    assert!(matches!(report.state, AutopilotState::Completed { .. }));
    assert!(!report.spoor_flow_denied);
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert_eq!(local_calls.load(Ordering::SeqCst), 1);
    assert_eq!(report.episode_ids.len(), 2);
    assert_eq!(report.final_reply.as_deref(), Some("QED from local"));
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(report.spoor_rises, 1);
}

#[tokio::test]
async fn reconcile_and_resume_preserves_monotonic_spoor_trail_and_blocks_external_egress() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    // Turn 1 returns usage_measured = false (Estimated spend) + secret-bearing failing reply,
    // pausing the session in AwaitingBillingSettlement before Turn 2 can run.
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![
            ("unmeasured draft AKIAIOSFODNN7EXAMPLE", false),
            ("QED", true),
        ],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let session = SessionId(708);
    let paused = pipeline
        .autopilot("produce QED")
        .session(session.get())
        .first_request_id(0)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();

    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert!(matches!(
        paused.state,
        AutopilotState::AwaitingBillingSettlement {
            candidate_episode: None,
            pending_attempts: 1,
            cancelled: false,
        }
    ));
    assert_eq!(
        paused.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(paused.spoor_rises, 1);

    // Pending billing listing must expose the retained Restricted spoor trail.
    let pending = pipeline.list_pending_billing_sessions();
    assert_eq!(pending.len(), 1);
    assert_eq!(pending[0].session_id, session.get());
    assert_eq!(
        pending[0].spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(pending[0].spoor_rises, 1);

    let req_id = paused.pending_billing_request_ids[0];
    let attempt_id = paused.pending_billing_attempt_ids[&req_id.get()].clone();

    // Reconcile without immediate resume: session transitions to Ready and keeps Restricted trail.
    let settled = pipeline
        .reconcile_autopilot_spend(session, req_id, &attempt_id, 24, 10)
        .unwrap();
    assert!(settled.billing_settled);
    assert!(settled.resumable);
    assert!(!settled.session_released);

    let ready_pending = pipeline.list_pending_billing_sessions();
    assert_eq!(ready_pending.len(), 1);
    assert_eq!(ready_pending[0].state, "ready");
    assert_eq!(
        ready_pending[0].spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(ready_pending[0].spoor_rises, 1);

    // Resuming must enforce the retained Restricted trail and halt BEFORE calling ext-cloud again.
    let resumed = pipeline.resume_autopilot(session).await.unwrap();
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert_eq!(
        resumed.state,
        AutopilotState::Halted(HaltReason::DispatchFailed)
    );
    assert!(resumed.spoor_flow_denied);
    assert_eq!(
        resumed.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(resumed.spoor_rises, 1);
    assert!(pipeline.list_pending_billing_sessions().is_empty());
}

#[tokio::test]
async fn reconcile_with_resume_reroutes_resumed_turn_to_local_using_retained_trail() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let local_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![
            ("unmeasured draft AKIAIOSFODNN7EXAMPLE", false),
            ("QED from external", true),
        ],
    ));
    providers.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&local_calls),
        vec![("QED from local", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![
            route("ext-heavy", "ext-cloud", "cloud-v1", 10_000),
            route("local-safe", "local-gpu", "local-v1", 1),
        ],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let session = SessionId(709);
    let paused = pipeline
        .autopilot("produce QED")
        .session(session.get())
        .first_request_id(0)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert_eq!(local_calls.load(Ordering::SeqCst), 0);

    let req_id = paused.pending_billing_request_ids[0];
    let attempt_id = paused.pending_billing_attempt_ids[&req_id.get()].clone();
    let combined = pipeline
        .reconcile_autopilot_spend_with_resume(session, req_id, &attempt_id, 24, 10, true)
        .await
        .unwrap();

    assert!(combined.billing_settled);
    assert!(combined.session_released);
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);
    assert_eq!(local_calls.load(Ordering::SeqCst), 1);
    let resumed = combined.resumed_run.expect("resumed_run present");
    assert!(matches!(resumed.state, AutopilotState::Completed { .. }));
    assert!(!resumed.spoor_flow_denied);
    assert_eq!(resumed.final_reply.as_deref(), Some("QED from local"));
    assert_eq!(
        resumed.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
}

#[tokio::test]
async fn dropping_in_flight_autopilot_future_preserves_raised_spoor_trail_in_pending_session() {
    let calls = Arc::new(AtomicUsize::new(0));
    let second_entered = Arc::new(Notify::new());
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(PauseOnSecondTurnProvider {
        name: ValidatedName::new("local-slow").unwrap(),
        reach: Reach::Local,
        calls: Arc::clone(&calls),
        second_entered: Arc::clone(&second_entered),
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("local-slow", "local-slow", "local-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let session = SessionId(710);
    let run_pipeline = pipeline.clone();
    let handle = tokio::spawn(async move {
        let _ = run_pipeline
            .autopilot("produce QED")
            .session(session.get())
            .first_request_id(0)
            .verifier("qed")
            .max_turns(3)
            .max_consecutive_failures(3)
            .run()
            .await;
    });

    // Wait deterministically until Turn 1 has raised trail to Restricted and Turn 2 is in flight.
    second_entered.notified().await;
    handle.abort();
    let _ = handle.await;

    let pending = pipeline.list_pending_billing_sessions();
    assert_eq!(pending.len(), 1);
    assert_eq!(pending[0].session_id, session.get());
    assert_eq!(
        pending[0].spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(pending[0].spoor_rises, 1);
}

#[tokio::test]
async fn unknown_route_hint_preserves_invalid_input_even_with_restricted_spoor_floor() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED", true)],
    ));
    let verifiers = VerifierRegistry::new();
    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let err = pipeline
        .run_autopilot(AutopilotRunRequest {
            session: SessionId(711),
            first_request_id: Some(RequestId(0)),
            goal: "verify".to_owned(),
            route_hint: Some(ValidatedName::new("nonexistent-route").unwrap()),
            task_group: None,
            selected_verifiers: Vec::new(),
            config: AutopilotConfig::default(),
            spoor_floor: Some(Spoor::new(
                PolicyDataClassification::Restricted,
                Integrity::Trusted,
                SourceSet::EMPTY,
            )),
        })
        .await
        .expect_err("unknown route_hint must return InvalidInput");

    assert!(matches!(err, PipelineError::InvalidInput(_)));
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
}

#[tokio::test]
async fn http_autopilot_spoor_floor_pending_view_and_openapi_contracts() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("unmeasured AKIAIOSFODNN7EXAMPLE", false)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );
    let app = build_router(pipeline);

    // 1. Valid spoor_floor = restricted blocks external-only gateway via HTTP 200 report.
    let resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 720,
                        "goal": "check theorem",
                        "verifiers": ["qed"],
                        "max_turns": 2,
                        "spoor_floor": {
                            "confidentiality": "restricted",
                            "integrity": "trusted"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(resp.status(), StatusCode::OK);
    let body = json_body(resp).await;
    assert_eq!(body["spoor_flow_denied"], true);
    assert_eq!(body["spoor_trail"]["confidentiality"], "restricted");
    assert_eq!(body["spoor_trail"]["integrity"], "trusted");
    assert_eq!(body["spoor_rises"], 0);
    assert!(
        body["halt_detail"]
            .as_str()
            .is_some_and(|s| s.contains("spoor_flow_denied"))
    );
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);

    // 2. Malformed spoor_floor (unknown field) fails closed with HTTP 422.
    let bad_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 721,
                        "goal": "check theorem",
                        "spoor_floor": {
                            "confidentiality": "restricted",
                            "integrity": "trusted",
                            "extra": true
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(bad_resp.status(), StatusCode::UNPROCESSABLE_ENTITY);

    // 3. Estimated turn 1 pauses in pending billing; GET /v1/autopilot/pending exposes spoor_trail.
    let pause_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 722,
                        "goal": "produce QED",
                        "verifiers": ["qed"],
                        "max_turns": 3
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(pause_resp.status(), StatusCode::OK);
    let pause_body = json_body(pause_resp).await;
    assert_eq!(pause_body["state"], "awaiting_billing_settlement");
    assert_eq!(pause_body["spoor_trail"]["confidentiality"], "restricted");
    assert_eq!(pause_body["spoor_rises"], 1);

    let pending_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("GET")
                .uri("/v1/autopilot/runs/pending")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(pending_resp.status(), StatusCode::OK);
    let pending_body = json_body(pending_resp).await;
    assert_eq!(pending_body["count"], 1);
    assert_eq!(
        pending_body["sessions"][0]["spoor_trail"]["confidentiality"],
        "restricted"
    );
    assert_eq!(pending_body["sessions"][0]["spoor_rises"], 1);

    // 4. Reconciling with resume=true over HTTP preserves the Restricted trail and denies egress.
    let req_id = pending_body["sessions"][0]["pending_billing_request_ids"][0]
        .as_u64()
        .unwrap();
    let attempt_id = pending_body["sessions"][0]["pending_billing_attempt_ids"][req_id.to_string()]
        .as_str()
        .unwrap()
        .to_owned();
    let reconcile_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs/722/reconcile")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "request_id": req_id,
                        "attempt_id": attempt_id,
                        "measured_tokens": 24,
                        "measured_cost_micro_usd": 10,
                        "resume": true
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(reconcile_resp.status(), StatusCode::OK);
    let reconcile_body = json_body(reconcile_resp).await;
    assert_eq!(reconcile_body["billing_settled"], true);
    assert_eq!(reconcile_body["session_released"], true);
    assert_eq!(reconcile_body["resumed_run"]["spoor_flow_denied"], true);
    assert_eq!(
        reconcile_body["resumed_run"]["spoor_trail"]["confidentiality"],
        "restricted"
    );
    assert_eq!(ext_calls.load(Ordering::SeqCst), 1);

    // 5. OpenAPI schema exposes SpoorFloor, PostAutopilotRequest, AgentSpoorSnapshot, and autopilot spoor fields.
    let openapi_resp = app
        .oneshot(
            Request::builder()
                .method("GET")
                .uri("/v1/openapi.json")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(openapi_resp.status(), StatusCode::OK);
    let spec = json_body(openapi_resp).await;
    let schemas = &spec["components"]["schemas"];
    assert_eq!(
        spec["paths"]["/v1/autopilot/runs"]["post"]["requestBody"]["content"]["application/json"]["schema"]
            ["$ref"],
        "#/components/schemas/PostAutopilotRequest"
    );
    assert!(schemas["SpoorFloor"].is_object());
    assert_eq!(
        schemas["PostAutopilotRequest"]["properties"]["spoor_floor"]["$ref"],
        "#/components/schemas/SpoorFloor"
    );
    assert!(schemas["AgentSpoorSnapshot"].is_object());
    assert!(schemas["PostAutopilotResponse"]["properties"]["spoor_trail"].is_object());
    assert!(schemas["PostAutopilotResponse"]["properties"]["spoor_rises"].is_object());
    assert!(schemas["PostAutopilotResponse"]["properties"]["spoor_flow_denied"].is_object());
    assert!(schemas["PendingBillingSessionView"]["properties"]["spoor_trail"].is_object());
    assert!(schemas["PendingBillingSessionView"]["properties"]["spoor_rises"].is_object());
}

struct CapturingToolProvider {
    name: ValidatedName,
    reach: Reach,
    calls: Arc<AtomicUsize>,
    seen_requests: Arc<Mutex<Vec<ChatRequest>>>,
    turns: Mutex<Vec<(String, Vec<ToolCall>, bool)>>,
}

impl ModelProvider for CapturingToolProvider {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn reach(&self) -> Reach {
        self.reach
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        Box::pin(async move {
            let opts = CompletionOptions::default();
            Ok(self
                .complete_with_options(target, request, &opts)
                .await?
                .response)
        })
    }

    fn complete_with_options<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        _options: &'a CompletionOptions,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        let idx = self.calls.fetch_add(1, Ordering::SeqCst);
        self.seen_requests.lock().unwrap().push(request.clone());
        let (content, tool_calls, usage_measured) = {
            let guard = self.turns.lock().unwrap();
            guard
                .get(idx)
                .or_else(|| guard.last())
                .cloned()
                .unwrap_or_else(|| ("QED".to_owned(), Vec::new(), true))
        };
        let provider = self.name.clone();
        let model = target.model.clone();
        let has_tools = !tool_calls.is_empty();
        Box::pin(async move {
            Ok(ProviderCompletion {
                response: ChatResponse {
                    provider,
                    model,
                    content,
                    usage: TokenUsage {
                        prompt_tokens: 16,
                        completion_tokens: 8,
                        cached_tokens: 0,
                    },
                    latency_us: 1_000,
                },
                tool_calls,
                finish_reason: if has_tools {
                    "tool_calls".to_owned()
                } else {
                    "stop".to_owned()
                },
                usage_measured,
            })
        })
    }
}

struct BlockingVerifier {
    id: ValidatedName,
    entered: Arc<Notify>,
}

impl RlvrVerifier for BlockingVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        _response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let entered = Arc::clone(&self.entered);
        Box::pin(async move {
            entered.notify_one();
            std::future::pending::<()>().await;
            VerifierSignal::new(id, false, 0, 1, "unreachable")
        })
    }
}

#[tokio::test]
async fn synthetic_tool_envelope_sanitizes_escaped_newline_ssn_and_fails_closed_on_mismatch() {
    // 1. Tool-only turn containing an escaped-newline SSN under audit_preset (mask_sensitive = true):
    //    decoded arguments are Confidential, so Turn 2 may still run externally, and the ACTUAL
    //    Turn 2 ChatRequest must structurally mask the SSN and omit raw_arguments.
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let seen_requests = Arc::new(Mutex::new(Vec::new()));
    let ssn_args = json!({ "note": "prefix\n123-45-6789" });
    let ssn_call = ToolCall {
        id: "call_1".to_owned(),
        name: "lookup".to_owned(),
        raw_arguments: serde_json::to_string(&ssn_args).unwrap(),
        arguments: ssn_args,
    };
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(CapturingToolProvider {
        name: ValidatedName::new("ext-cloud").unwrap(),
        reach: Reach::External,
        calls: Arc::clone(&ext_calls),
        seen_requests: Arc::clone(&seen_requests),
        turns: Mutex::new(vec![
            (String::new(), vec![ssn_call], true),
            ("QED".to_owned(), Vec::new(), true),
        ]),
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let report = pipeline
        .autopilot("produce QED")
        .session(730)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();

    assert!(matches!(report.state, AutopilotState::Completed { .. }));
    assert_eq!(ext_calls.load(Ordering::SeqCst), 2);
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Confidential
    );
    let turn2_serialized = {
        let captured = seen_requests.lock().unwrap();
        assert_eq!(captured.len(), 2);
        captured[1]
            .messages
            .iter()
            .map(|m| m.content.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(
        !turn2_serialized.contains("123-45-6789"),
        "escaped-newline SSN must be structurally masked in Turn 2 retry history: {turn2_serialized}"
    );
    assert!(
        !turn2_serialized.contains("raw_arguments"),
        "synthetic tool retry history must omit raw_arguments: {turn2_serialized}"
    );

    // 2. Mismatched raw_arguments vs arguments fails closed to (Restricted, Untrusted) and denies Turn 2.
    let mismatch_calls = Arc::new(AtomicUsize::new(0));
    let mismatch_seen = Arc::new(Mutex::new(Vec::new()));
    let mismatch_call = ToolCall {
        id: "call_2".to_owned(),
        name: "lookup".to_owned(),
        raw_arguments: r#"{"note":"benign"}"#.to_owned(),
        arguments: json!({ "note": "divergent" }),
    };
    let mut providers2 = ProviderRegistry::new();
    providers2.register(Arc::new(CapturingToolProvider {
        name: ValidatedName::new("ext-cloud").unwrap(),
        reach: Reach::External,
        calls: Arc::clone(&mismatch_calls),
        seen_requests: Arc::clone(&mismatch_seen),
        turns: Mutex::new(vec![
            (String::new(), vec![mismatch_call], true),
            ("QED".to_owned(), Vec::new(), true),
        ]),
    }));
    let mut verifiers2 = VerifierRegistry::new();
    verifiers2.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline2 = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers2,
        verifiers2,
        Some(WolfgangConfig::audit_preset()),
    );

    let denied = pipeline2
        .autopilot("produce QED")
        .session(731)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();
    assert_eq!(mismatch_calls.load(Ordering::SeqCst), 1);
    assert!(denied.spoor_flow_denied);
    assert_eq!(
        denied.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(denied.spoor_trail.integrity, Integrity::Untrusted);
    assert_eq!(
        denied.final_reply.as_deref(),
        Some("[redacted-tool-envelope]")
    );
}

#[tokio::test]
async fn credential_shaped_task_group_never_reaches_external_provider() {
    // 1. With Wolfgang masking enabled, sensitive task_group is rejected pre-dispatch as InvalidInput.
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));
    let masked_pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    let err = masked_pipeline
        .autopilot("produce QED")
        .session(732)
        .task_group("AKIAIOSFODNN7EXAMPLE")
        .verifier("qed")
        .max_turns(2)
        .run()
        .await
        .expect_err("sensitive task_group must be rejected before external dispatch");
    assert!(matches!(err, PipelineError::InvalidInput(_)));
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);

    // 2. With Wolfgang disabled, credential-shaped task_group still raises spoor_trail to
    //    Restricted and blocks external egress via spoor_flow_denied.
    let ext_calls_unmasked = Arc::new(AtomicUsize::new(0));
    let mut providers2 = ProviderRegistry::new();
    providers2.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls_unmasked),
        vec![("QED", true)],
    ));
    let mut verifiers2 = VerifierRegistry::new();
    verifiers2.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));
    let unmasked_pipeline = build_pipeline(
        vec![route("ext-route", "ext-cloud", "cloud-v1", 100)],
        providers2,
        verifiers2,
        None,
    );

    let denied = unmasked_pipeline
        .autopilot("produce QED")
        .session(733)
        .task_group("AKIAIOSFODNN7EXAMPLE")
        .verifier("qed")
        .max_turns(2)
        .run()
        .await
        .unwrap();
    assert_eq!(ext_calls_unmasked.load(Ordering::SeqCst), 0);
    assert!(denied.spoor_flow_denied);
    assert_eq!(
        denied.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(denied.spoor_rises, 1);
}

#[tokio::test]
async fn post_dispatch_tool_block_and_mid_verifier_drop_preserve_raw_completion_spoor() {
    // 1. Turn 1 succeeds (unverified) so Turn 2 runs; Turn 2 returns a Restricted assistant reply
    //    AND a separately exploit-blocked tool call with no secret in raw_arguments. The resulting
    //    report must record BOTH Restricted confidentiality (from assistant text) and Untrusted
    //    integrity (from the blocked exploit).
    let calls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::new(Mutex::new(Vec::new()));
    let exploit_args = json!({ "html": "<script>alert(1)</script>" });
    let exploit_call = ToolCall {
        id: "call_exploit".to_owned(),
        name: "render".to_owned(),
        raw_arguments: serde_json::to_string(&exploit_args).unwrap(),
        arguments: exploit_args,
    };
    let mut providers = ProviderRegistry::new();
    providers.register(Arc::new(CapturingToolProvider {
        name: ValidatedName::new("local-gpu").unwrap(),
        reach: Reach::Local,
        calls: Arc::clone(&calls),
        seen_requests: Arc::clone(&seen),
        turns: Mutex::new(vec![
            ("draft without target".to_owned(), Vec::new(), true),
            (
                "secret AKIAIOSFODNN7EXAMPLE".to_owned(),
                vec![exploit_call],
                true,
            ),
        ]),
    }));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    let pipeline = build_pipeline(
        vec![route("local-route", "local-gpu", "local-v1", 100)],
        providers,
        verifiers,
        Some(WolfgangConfig::strict_preset()),
    );

    let report = pipeline
        .autopilot("produce QED")
        .session(734)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert_eq!(
        report.state,
        AutopilotState::Halted(HaltReason::DispatchFailed)
    );
    assert!(report.security_report.is_some());
    assert_eq!(
        report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(report.spoor_trail.integrity, Integrity::Untrusted);

    // 2. Dropping an unmeasured turn mid-verifier retains the Restricted completion spoor in
    //    PendingBillingSession even though execute_message_with_lease_tracked never returned.
    let drop_calls = Arc::new(AtomicUsize::new(0));
    let verifier_entered = Arc::new(Notify::new());
    let mut providers2 = ProviderRegistry::new();
    providers2.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&drop_calls),
        vec![("unmeasured secret AKIAIOSFODNN7EXAMPLE", false)],
    ));
    let mut verifiers2 = VerifierRegistry::new();
    verifiers2.register(Arc::new(BlockingVerifier {
        id: ValidatedName::new("slow-verify").unwrap(),
        entered: Arc::clone(&verifier_entered),
    }));
    let pipeline2 = build_pipeline(
        vec![route("local-route", "local-gpu", "local-v1", 100)],
        providers2,
        verifiers2,
        Some(WolfgangConfig::audit_preset()),
    );

    let session = SessionId(735);
    let run_pipeline = pipeline2.clone();
    let handle = tokio::spawn(async move {
        let _ = run_pipeline
            .autopilot("produce QED")
            .session(session.get())
            .first_request_id(0)
            .verifier("slow-verify")
            .max_turns(3)
            .run()
            .await;
    });

    verifier_entered.notified().await;
    handle.abort();
    let _ = handle.await;

    let pending = pipeline2.list_pending_billing_sessions();
    assert_eq!(pending.len(), 1);
    assert_eq!(pending[0].session_id, session.get());
    assert_eq!(
        pending[0].spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert!(pending[0].spoor_rises >= 1);

    // 3. Two-verifier incremental spoor publication: benign unmeasured completion, Verifier 1
    //    emits a Restricted diagnostic, Verifier 2 blocks, and future is aborted during Verifier 2.
    //    Retained pending-billing session must preserve Verifier 1's Restricted confidentiality.
    let v2_calls = Arc::new(AtomicUsize::new(0));
    let v2_entered = Arc::new(Notify::new());
    let mut providers3 = ProviderRegistry::new();
    providers3.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&v2_calls),
        vec![("benign unmeasured draft", false)],
    ));
    let mut verifiers3 = VerifierRegistry::new();
    verifiers3.register(ExactTokenVerifier::new(
        "first-sensitive-diag",
        "QED",
        "verifier diagnostic secret AKIAIOSFODNN7EXAMPLE",
    ));
    verifiers3.register(Arc::new(BlockingVerifier {
        id: ValidatedName::new("second-blocking").unwrap(),
        entered: Arc::clone(&v2_entered),
    }));
    let pipeline3 = build_pipeline(
        vec![route("local-route", "local-gpu", "local-v1", 100)],
        providers3,
        verifiers3,
        Some(WolfgangConfig::audit_preset()),
    );

    let session3 = SessionId(736);
    let run_pipeline3 = pipeline3.clone();
    let handle3 = tokio::spawn(async move {
        let _ = run_pipeline3
            .autopilot("produce QED")
            .session(session3.get())
            .first_request_id(0)
            .verifier("first-sensitive-diag")
            .verifier("second-blocking")
            .max_turns(3)
            .run()
            .await;
    });

    v2_entered.notified().await;
    handle3.abort();
    let _ = handle3.await;

    let pending3 = pipeline3.list_pending_billing_sessions();
    assert_eq!(pending3.len(), 1);
    assert_eq!(pending3[0].session_id, session3.get());
    assert_eq!(
        pending3[0].spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert!(pending3[0].spoor_rises >= 1);

    // 4. Duplicate-key raw_arguments shadowing a credential before an exploit-blocked value:
    //    serde_json discards the earlier key so parsed_raw == call.arguments, yet the early
    //    completion classifier must still inspect raw_arguments and retain Restricted + Untrusted
    //    when PostDispatchSecurityBlocked terminates the turn early.
    let dup_calls = Arc::new(AtomicUsize::new(0));
    let dup_seen = Arc::new(Mutex::new(Vec::new()));
    let dup_raw = r#"{"x":"AKIAIOSFODNN7EXAMPLE","x":"<script>alert(1)</script>"}"#;
    let dup_parsed: Value = serde_json::from_str(dup_raw).unwrap();
    let dup_call = ToolCall {
        id: "call_dup".to_owned(),
        name: "render".to_owned(),
        raw_arguments: dup_raw.to_owned(),
        arguments: dup_parsed,
    };
    let mut providers4 = ProviderRegistry::new();
    providers4.register(Arc::new(CapturingToolProvider {
        name: ValidatedName::new("local-gpu").unwrap(),
        reach: Reach::Local,
        calls: Arc::clone(&dup_calls),
        seen_requests: Arc::clone(&dup_seen),
        turns: Mutex::new(vec![
            ("draft without target".to_owned(), Vec::new(), true),
            ("benign assistant text".to_owned(), vec![dup_call], true),
        ]),
    }));
    let mut verifiers4 = VerifierRegistry::new();
    verifiers4.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));
    let pipeline4 = build_pipeline(
        vec![route("local-route", "local-gpu", "local-v1", 100)],
        providers4,
        verifiers4,
        Some(WolfgangConfig::strict_preset()),
    );

    let dup_report = pipeline4
        .autopilot("produce QED")
        .session(737)
        .verifier("qed")
        .max_turns(3)
        .max_consecutive_failures(3)
        .run()
        .await
        .unwrap();
    assert_eq!(dup_calls.load(Ordering::SeqCst), 2);
    assert_eq!(
        dup_report.state,
        AutopilotState::Halted(HaltReason::DispatchFailed)
    );
    assert!(dup_report.security_report.is_some());
    assert_eq!(
        dup_report.spoor_trail.confidentiality,
        PolicyDataClassification::Restricted
    );
    assert_eq!(dup_report.spoor_trail.integrity, Integrity::Untrusted);
}

#[tokio::test]
async fn shared_model_hint_with_external_listed_first_routes_to_local_via_builder_and_http() {
    let ext_calls = Arc::new(AtomicUsize::new(0));
    let local_calls = Arc::new(AtomicUsize::new(0));
    let mut providers = ProviderRegistry::new();
    providers.register(ScriptedTurnProvider::new(
        "ext-cloud",
        Reach::External,
        Arc::clone(&ext_calls),
        vec![("QED from external", true)],
    ));
    providers.register(ScriptedTurnProvider::new(
        "local-gpu",
        Reach::Local,
        Arc::clone(&local_calls),
        vec![("QED from local", true)],
    ));
    let mut verifiers = VerifierRegistry::new();
    verifiers.register(ExactTokenVerifier::new("qed", "QED", "missing QED"));

    // External route is listed FIRST and has higher weight, sharing model "shared-model" with local.
    let pipeline = build_pipeline(
        vec![
            route("ext-first", "ext-cloud", "shared-model", 10_000),
            route("local-second", "local-gpu", "shared-model", 10),
        ],
        providers,
        verifiers,
        Some(WolfgangConfig::audit_preset()),
    );

    // 1. AutopilotBuilder with model hint "shared-model" selects local-second under Restricted floor.
    let builder_report = pipeline
        .autopilot("solve privately")
        .session(740)
        .route("shared-model")
        .verifier("qed")
        .max_turns(2)
        .spoor_floor(Spoor::new(
            PolicyDataClassification::Restricted,
            Integrity::Trusted,
            SourceSet::EMPTY,
        ))
        .run()
        .await
        .unwrap();
    assert!(matches!(
        builder_report.state,
        AutopilotState::Completed { .. }
    ));
    assert!(!builder_report.spoor_flow_denied);
    assert_eq!(
        builder_report.final_reply.as_deref(),
        Some("QED from local")
    );
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert_eq!(local_calls.load(Ordering::SeqCst), 1);

    // 2. HTTP POST /v1/autopilot/runs with model hint "shared-model" also selects local-second.
    let app = build_router(pipeline);
    let http_resp = app
        .clone()
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 741,
                        "goal": "solve privately over http",
                        "route_hint": "shared-model",
                        "verifiers": ["qed"],
                        "max_turns": 2,
                        "spoor_floor": {
                            "confidentiality": "restricted",
                            "integrity": "trusted"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(http_resp.status(), StatusCode::OK);
    let http_body = json_body(http_resp).await;
    assert_eq!(http_body["state"], "completed");
    assert_eq!(http_body["spoor_flow_denied"], false);
    assert_eq!(http_body["final_reply"], "QED from local");
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert_eq!(local_calls.load(Ordering::SeqCst), 2);

    // 3. Explicit external route-ID pinning ("ext-first") still fails closed with spoor_flow_denied.
    let pinned_resp = app
        .oneshot(
            Request::builder()
                .method("POST")
                .uri("/v1/autopilot/runs")
                .header("content-type", "application/json")
                .body(Body::from(
                    json!({
                        "session_id": 742,
                        "goal": "must deny explicit external route",
                        "route_hint": "ext-first",
                        "verifiers": ["qed"],
                        "max_turns": 2,
                        "spoor_floor": {
                            "confidentiality": "restricted",
                            "integrity": "trusted"
                        }
                    })
                    .to_string(),
                ))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(pinned_resp.status(), StatusCode::OK);
    let pinned_body = json_body(pinned_resp).await;
    assert_eq!(pinned_body["spoor_flow_denied"], true);
    assert_eq!(ext_calls.load(Ordering::SeqCst), 0);
    assert_eq!(local_calls.load(Ordering::SeqCst), 2);
}
