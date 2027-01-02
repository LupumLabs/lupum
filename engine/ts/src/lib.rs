//! Node-API bindings for the `lupum` deterministic model-routing gateway.

use std::{
    collections::{BTreeSet, HashMap},
    net::SocketAddr,
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU8, Ordering},
    },
    time::Duration,
};

use lupum::{
    AgentHaltReason, AgentRunRequest, AgentSpoorSnapshot,
    AutopilotReconcileWithResumeReport as CoreAutopilotReconcileOutcome,
    AutopilotRunReport as CoreAutopilotRunReport, AutopilotRunRequest, CapabilityPlugin,
    CircuitState, CompletionOptions, DEFAULT_AGENT_MAX_STEPS, DEFAULT_AGENT_MAX_TOOL_CALLS,
    EpisodeSpoorProvenance, EvalCase, EvalMessage, EvalRouteLeaderboardRow,
    EvalSuiteReport as CoreEvalSuiteReport, EvalSuiteRequest, GatewayConfig, GatewayFileConfig,
    GatewayMetricsSnapshot, LicensePolicy, OperationName,
    OptimizerEvaluation as CoreOptimizerEvaluation, PLUGIN_ABI_VERSION,
    PendingBillingSessionView as CorePendingBillingSessionView, PipelineError,
    PluginExecutionError, PluginId, PluginInvocationPermit, PluginInvokeRequest, PluginLicense,
    PluginManifest, PluginVersion, PolicyDataClassification, RegistrationHandle,
    RolloutCohortReport as CoreRolloutCohortReport, RolloutCohortRequest, RouteCircuitStatus,
    RoutePatch, RouteTelemetryView, RoutedOutcome as CoreRoutedOutcome, ServicePipeline,
    build_router, handle_mcp_json,
    loopem::{AutopilotConfig, AutopilotState, HaltReason},
    loup::{
        ChatRequest, EpisodeRecord as CoreEpisodeRecord, ModelMessage, Offset, RequestId, Role,
        RouteTarget, SessionId, ValidatedName, VerifierSignal,
    },
    lupo::{PromotionGate, RejectionReason},
    parse_verify_rules_json, resolve_cost_ceiling,
    wolves::{BudgetCeiling, Capability, CapabilitySet, Integrity, SourceId, SourceSet, Spoor},
};
use napi::{
    Either, Env, Error, JsValue, Result, Status, Unknown, ValueType,
    bindgen_prelude::{
        Array, FnArgs, Function, FunctionRef, JsObjectValue, Object, PromiseRaw, ToNapiValue,
    },
    threadsafe_function::{ThreadsafeFunction, ThreadsafeFunctionCallMode},
};
use napi_derive::napi;
use tokio::{
    net::TcpListener,
    sync::{OwnedSemaphorePermit, Semaphore, oneshot},
    task::JoinHandle,
};

const MAX_SAFE_INT_F64: f64 = 9_007_199_254_740_991.0;
const JS_PLUGIN_MAX_INFLIGHT: usize = 16;
const DEFAULT_JS_PLUGIN_TIMEOUT_MS: u64 = 30_000;
const MAX_JS_PLUGIN_TIMEOUT_MS: u64 = 60_000;

const JS_CALL_QUEUED: u8 = 0;
const JS_CALL_RUNNING: u8 = 1;
const JS_CALL_EXPIRED: u8 = 2;

type JsHandlerRef = FunctionRef<FnArgs<(String, String, bool)>, String>;

struct JsPluginCall {
    op: String,
    args: String,
    egress: bool,
    state: Arc<AtomicU8>,
    tx: std::sync::mpsc::SyncSender<std::result::Result<String, PluginExecutionError>>,
    _slot: OwnedSemaphorePermit,
}

type JsPluginCallback =
    ThreadsafeFunction<JsPluginCall, (), (), Status, false, true, JS_PLUGIN_MAX_INFLIGHT>;

struct JsCapabilityPlugin {
    registration: RegistrationHandle,
    callback: JsPluginCallback,
    handler_ref: Arc<Mutex<Option<JsHandlerRef>>>,
    inflight_slots: Arc<Semaphore>,
    callback_timeout: Duration,
}

impl Drop for JsCapabilityPlugin {
    fn drop(&mut self) {
        let removed = self
            .handler_ref
            .lock()
            .ok()
            .and_then(|mut guard| guard.take());
        drop(removed);
    }
}

impl CapabilityPlugin for JsCapabilityPlugin {
    fn invoke(
        &self,
        permit: PluginInvocationPermit,
    ) -> std::result::Result<String, PluginExecutionError> {
        let call = permit.consume_for(&self.registration)?;
        let (op, args, egress) = call.into_parts();
        let slot = Arc::clone(&self.inflight_slots)
            .try_acquire_owned()
            .map_err(|_| PluginExecutionError::ResourceExhausted)?;
        let state = Arc::new(AtomicU8::new(JS_CALL_QUEUED));
        let (tx, rx) =
            std::sync::mpsc::sync_channel::<std::result::Result<String, PluginExecutionError>>(1);
        let status = self.callback.call(
            JsPluginCall {
                op,
                args,
                egress,
                state: Arc::clone(&state),
                tx,
                _slot: slot,
            },
            ThreadsafeFunctionCallMode::NonBlocking,
        );
        if status == Status::QueueFull {
            return Err(PluginExecutionError::ResourceExhausted);
        }
        if status != Status::Ok {
            return Err(PluginExecutionError::InternalError);
        }
        match rx.recv_timeout(self.callback_timeout) {
            Ok(res) => res,
            Err(_) => {
                let _ = state.compare_exchange(
                    JS_CALL_QUEUED,
                    JS_CALL_EXPIRED,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                );
                Err(PluginExecutionError::ResourceExhausted)
            }
        }
    }
}

fn parse_safe_u16(value: f64, name: &str) -> Result<u16> {
    if !value.is_finite() || value.fract() != 0.0 || value < 0.0 || value > f64::from(u16::MAX) {
        return Err(Error::new(
            Status::InvalidArg,
            format!("{name} must be an integer within 0..=65535"),
        ));
    }
    Ok(value as u16)
}

fn parse_plugin_license(raw: &str) -> Result<PluginLicense> {
    match raw {
        "mit_or_apache2" => Ok(PluginLicense::MitOrApache2),
        "agpl3" => Ok(PluginLicense::Agpl3),
        "proprietary" => Ok(PluginLicense::Proprietary),
        "other" => Ok(PluginLicense::Other),
        _ => Err(Error::new(
            Status::InvalidArg,
            "license must be 'mit_or_apache2', 'agpl3', 'proprietary', or 'other'",
        )),
    }
}

fn parse_policy_classification(raw: &str) -> Result<PolicyDataClassification> {
    match raw {
        "public" => Ok(PolicyDataClassification::Public),
        "internal" => Ok(PolicyDataClassification::Internal),
        "confidential" => Ok(PolicyDataClassification::Confidential),
        "restricted" => Ok(PolicyDataClassification::Restricted),
        _ => Err(Error::new(
            Status::InvalidArg,
            "classification must be 'public', 'internal', 'confidential', or 'restricted'",
        )),
    }
}

fn parse_capability_atom(raw: &str) -> Result<Capability> {
    match raw {
        "model_route" => Ok(Capability::ModelRoute),
        "tool_invoke" => Ok(Capability::ToolInvoke),
        "data_egress" => Ok(Capability::DataEgress),
        "storage_read" => Ok(Capability::StorageRead),
        "storage_write" => Ok(Capability::StorageWrite),
        "policy_mutate" => Ok(Capability::PolicyMutate),
        "agent_loop" => Ok(Capability::AgentLoop),
        "domain_plugin" => Ok(Capability::DomainPlugin),
        _ => Err(Error::new(
            Status::InvalidArg,
            "requestedCapabilities entries must be 'model_route', 'tool_invoke', 'data_egress', 'storage_read', 'storage_write', 'policy_mutate', 'agent_loop', or 'domain_plugin'",
        )),
    }
}

fn plugin_license_str(license: PluginLicense) -> &'static str {
    match license {
        PluginLicense::MitOrApache2 => "mit_or_apache2",
        PluginLicense::Agpl3 => "agpl3",
        PluginLicense::Proprietary => "proprietary",
        PluginLicense::Other => "other",
    }
}

fn policy_classification_str(c: PolicyDataClassification) -> &'static str {
    match c {
        PolicyDataClassification::Public => "public",
        PolicyDataClassification::Internal => "internal",
        PolicyDataClassification::Confidential => "confidential",
        PolicyDataClassification::Restricted => "restricted",
    }
}

fn parse_spoor_integrity(raw: &str) -> Result<Integrity> {
    match raw {
        "trusted" => Ok(Integrity::Trusted),
        "untrusted" => Ok(Integrity::Untrusted),
        _ => Err(Error::new(
            Status::InvalidArg,
            "spoorFloor.integrity must be 'trusted' or 'untrusted'",
        )),
    }
}

fn parse_spoor_floor(input: Option<SpoorFloorInput>) -> Result<Option<Spoor>> {
    let Some(floor) = input else {
        return Ok(None);
    };
    let confidentiality = parse_policy_classification(&floor.confidentiality)?;
    let integrity = parse_spoor_integrity(&floor.integrity)?;
    let mut sources = SourceSet::EMPTY;
    if let Some(raw_sources) = floor.sources {
        for raw in raw_sources {
            let idx_u32 = parse_u32(raw, "spoorFloor.sources")?;
            let source = u8::try_from(idx_u32)
                .ok()
                .and_then(SourceId::new)
                .ok_or_else(|| {
                    Error::new(
                        Status::InvalidArg,
                        "spoorFloor.sources entries must be integers in 0..128",
                    )
                })?;
            sources = sources.with(source);
        }
    }
    Ok(Some(Spoor::new(confidentiality, integrity, sources)))
}

fn spoor_sources_to_u32(sources: &[u8]) -> Vec<u32> {
    sources.iter().copied().map(u32::from).collect()
}

/// Validated `wolves::spoor` trail snapshot attached to structured spoor denial errors.
#[napi(object)]
pub struct SpoorTrail {
    /// Final confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub confidentiality: String,
    /// Final integrity (`"trusted"` or `"untrusted"`).
    pub integrity: String,
    /// Registered source indices in ascending order (`0..128`).
    pub sources: Vec<u32>,
}

/// Structured error rejected when `wolves::spoor` policy denies routing or egress.
///
/// Structurally compatible with standard JavaScript `Error` (`name`, `message`, `stack`, `cause`)
/// and narrowed cleanly at runtime via `isSpoorFlowDeniedError(err)`.
#[napi(object)]
pub struct SpoorFlowDeniedError {
    /// Error name (`"SpoorFlowDeniedError"`).
    #[napi(ts_type = "'SpoorFlowDeniedError'")]
    pub name: String,
    /// Human-readable diagnostic message.
    pub message: String,
    /// Optional V8 stack trace.
    pub stack: Option<String>,
    /// Machine-readable denial code (`"spoor_flow_denied"`).
    #[napi(ts_type = "'spoor_flow_denied'")]
    pub code: String,
    /// Final `wolves::spoor` trail confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Full structured `wolves::spoor` trail snapshot.
    pub spoor_trail: SpoorTrail,
}

fn read_strict_string_prop(obj: &Object<'_>, key: &str) -> Option<String> {
    let raw = obj.get_named_property::<Unknown<'_>>(key).ok()?;
    if raw.get_type().ok()? != ValueType::String {
        return None;
    }
    obj.get_named_property::<String>(key).ok()
}

fn read_strict_spoor_sources_prop(obj: &Object<'_>, key: &str) -> Option<Vec<u8>> {
    let raw = obj.get_named_property::<Unknown<'_>>(key).ok()?;
    if !raw.is_array().unwrap_or(false) {
        return None;
    }
    let arr = obj.get_named_property::<Array<'_>>(key).ok()?;
    let len = arr.len();
    if usize::try_from(len).ok()? > lupum::wolves::MAX_SOURCES {
        return None;
    }
    let mut out = Vec::with_capacity(len as usize);
    let mut prev: Option<u8> = None;
    for idx in 0..len {
        let elem = arr.get::<Unknown<'_>>(idx).ok()??;
        if elem.get_type().ok()? != ValueType::Number {
            return None;
        }
        let num = arr.get::<f64>(idx).ok()??;
        if !num.is_finite() || num.fract() != 0.0 || !(0.0..128.0).contains(&num) {
            return None;
        }
        let source = num as u8;
        if prev.is_some_and(|p| source <= p) {
            return None;
        }
        prev = Some(source);
        out.push(source);
    }
    Some(out)
}

/// Runtime type guard returning `true` iff `err` is an `Error` instance carrying Lupum's
/// structured `SpoorFlowDeniedError` fields (`code === "spoor_flow_denied"` and valid,
/// consistent `spoorTrail`).
#[napi(ts_return_type = "err is SpoorFlowDeniedError")]
pub fn is_spoor_flow_denied_error(err: Unknown<'_>) -> bool {
    if !err.is_error().unwrap_or(false) {
        return false;
    }
    let Ok(obj) = err.coerce_to_object() else {
        return false;
    };
    let Some(name) = read_strict_string_prop(&obj, "name") else {
        return false;
    };
    let Some(code) = read_strict_string_prop(&obj, "code") else {
        return false;
    };
    if name != "SpoorFlowDeniedError" || code != "spoor_flow_denied" {
        return false;
    }
    if read_strict_string_prop(&obj, "message").is_none() {
        return false;
    }
    match obj
        .get_named_property::<Unknown<'_>>("stack")
        .and_then(|v| v.get_type())
    {
        Ok(ValueType::Undefined | ValueType::String) => {}
        _ => return false,
    }

    let Some(conf) = read_strict_string_prop(&obj, "spoorConfidentiality") else {
        return false;
    };
    let Some(integ) = read_strict_string_prop(&obj, "spoorIntegrity") else {
        return false;
    };
    let Some(sources) = read_strict_spoor_sources_prop(&obj, "spoorSources") else {
        return false;
    };

    let Ok(trail_raw) = obj.get_named_property::<Unknown<'_>>("spoorTrail") else {
        return false;
    };
    if trail_raw.get_type().ok() != Some(ValueType::Object) || trail_raw.is_array().unwrap_or(false)
    {
        return false;
    }
    let Ok(trail_obj) = obj.get_named_property::<Object<'_>>("spoorTrail") else {
        return false;
    };
    let Some(trail_conf) = read_strict_string_prop(&trail_obj, "confidentiality") else {
        return false;
    };
    let Some(trail_integ) = read_strict_string_prop(&trail_obj, "integrity") else {
        return false;
    };
    let Some(trail_sources) = read_strict_spoor_sources_prop(&trail_obj, "sources") else {
        return false;
    };

    parse_policy_classification(&conf).is_ok()
        && parse_spoor_integrity(&integ).is_ok()
        && conf == trail_conf
        && integ == trail_integ
        && sources == trail_sources
}

enum TsPipelineOutcome<T> {
    Ok(T),
    Validation(Error),
    Pipeline(PipelineError),
}

fn build_spoor_denied_napi_err(
    env: &Env,
    msg: String,
    trail: &lupum::tools::AgentSpoorSnapshot,
) -> Result<Error> {
    let mut js_err = env.create_error(Error::new(Status::GenericFailure, msg))?;
    let conf = policy_classification_str(trail.confidentiality).to_owned();
    let integ = trail.integrity.as_str().to_owned();
    let sources = spoor_sources_to_u32(&trail.sources);
    js_err.set_named_property("name", "SpoorFlowDeniedError")?;
    js_err.set_named_property("code", "spoor_flow_denied")?;
    js_err.set_named_property("spoorConfidentiality", conf.clone())?;
    js_err.set_named_property("spoorIntegrity", integ.clone())?;
    js_err.set_named_property("spoorSources", sources.clone())?;
    js_err.set_named_property(
        "spoorTrail",
        SpoorTrail {
            confidentiality: conf,
            integrity: integ,
            sources,
        },
    )?;
    Ok(Error::from(js_err.to_unknown()))
}

fn pipeline_err_to_napi(env: &Env, err: PipelineError) -> Error {
    match err {
        PipelineError::SpoorFlowDenied { ref trail, .. } => {
            match build_spoor_denied_napi_err(env, err.to_string(), trail) {
                Ok(js_err) | Err(js_err) => js_err,
            }
        }
        other => Error::new(Status::GenericFailure, other.to_string()),
    }
}

fn spawn_pipeline_promise<'env, T, V, F, M>(
    env: &'env Env,
    fut: F,
    map_ok: M,
) -> Result<PromiseRaw<'env, V>>
where
    T: 'static + Send,
    V: 'static + Send + ToNapiValue,
    F: 'static + Send + std::future::Future<Output = TsPipelineOutcome<T>>,
    M: 'static + Send + FnOnce(T) -> V,
{
    env.spawn_future_with_callback(
        async move {
            Ok(match fut.await {
                TsPipelineOutcome::Ok(val) => TsPipelineOutcome::Ok(map_ok(val)),
                TsPipelineOutcome::Validation(err) => TsPipelineOutcome::Validation(err),
                TsPipelineOutcome::Pipeline(err) => TsPipelineOutcome::Pipeline(err),
            })
        },
        move |env, outcome| match outcome {
            TsPipelineOutcome::Ok(mapped) => Ok(mapped),
            TsPipelineOutcome::Validation(err) => Err(err),
            TsPipelineOutcome::Pipeline(err) => Err(pipeline_err_to_napi(env, err)),
        },
    )
}

fn parse_safe_u64(value: f64, name: &str) -> Result<u64> {
    if !value.is_finite() || value.fract() != 0.0 || value < 0.0 || value > MAX_SAFE_INT_F64 {
        return Err(Error::new(
            Status::InvalidArg,
            format!("{name} must be a non-negative safe integer"),
        ));
    }
    Ok(value as u64)
}

fn parse_exact_u64(value: Either<f64, String>, name: &str) -> Result<u64> {
    match value {
        Either::A(num) => parse_safe_u64(num, name),
        Either::B(raw) => raw.trim().parse::<u64>().map_err(|_| {
            Error::new(
                Status::InvalidArg,
                format!("{name} must be an unsigned 64-bit integer decimal string"),
            )
        }),
    }
}

fn parse_exact_u128(value: Either<f64, String>, name: &str) -> Result<u128> {
    match value {
        Either::A(num) => parse_safe_u64(num, name).map(u128::from),
        Either::B(raw) => raw.trim().parse::<u128>().map_err(|_| {
            Error::new(
                Status::InvalidArg,
                format!("{name} must be an unsigned 128-bit integer decimal string"),
            )
        }),
    }
}

fn parse_u32(value: f64, name: &str) -> Result<u32> {
    if !value.is_finite() || value.fract() != 0.0 || value < 0.0 || value > f64::from(u32::MAX) {
        return Err(Error::new(
            Status::InvalidArg,
            format!("{name} must be an integer in 0..={}", u32::MAX),
        ));
    }
    Ok(value as u32)
}

fn parse_usize(value: f64, name: &str) -> Result<usize> {
    let raw = parse_safe_u64(value, name)?;
    usize::try_from(raw)
        .map_err(|_| Error::new(Status::InvalidArg, format!("{name} exceeds platform usize")))
}

fn parse_name(raw: &str, field: &str) -> Result<ValidatedName> {
    ValidatedName::new(raw)
        .map_err(|err| Error::new(Status::InvalidArg, format!("invalid {field}: {err}")))
}

fn parse_role(raw: &str) -> Result<Role> {
    match raw {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        _ => Err(Error::new(
            Status::InvalidArg,
            format!("unknown role {raw:?}; expected 'system', 'user', 'assistant', or 'tool'"),
        )),
    }
}

fn parse_messages(messages: &[ChatMessage]) -> Result<Vec<ModelMessage>> {
    let mut out = Vec::with_capacity(messages.len());
    for msg in messages {
        out.push(ModelMessage::new(
            parse_role(&msg.role)?,
            msg.content.clone(),
        ));
    }
    Ok(out)
}

fn parse_verifiers(verifiers: Option<&[String]>) -> Result<Vec<ValidatedName>> {
    let Some(list) = verifiers else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(list.len());
    for item in list {
        out.push(parse_name(item, "verifiers")?);
    }
    Ok(out)
}

fn state_name(state: AutopilotState) -> &'static str {
    match state {
        AutopilotState::Ready => "ready",
        AutopilotState::AwaitingTurn { .. } => "awaiting_turn",
        AutopilotState::Cancelling { .. } => "cancelling",
        AutopilotState::AwaitingBillingSettlement { .. } => "awaiting_billing_settlement",
        AutopilotState::Completed { .. } => "completed",
        AutopilotState::Halted(_) => "halted",
    }
}

fn halt_reason_name(reason: HaltReason) -> String {
    match reason {
        HaltReason::MaxTurnsReached => "max_turns_reached".to_owned(),
        HaltReason::TokenBudgetExhausted => "token_budget_exhausted".to_owned(),
        HaltReason::CostBudgetExhausted => "cost_budget_exhausted".to_owned(),
        HaltReason::WorkBudgetExceeded(exceeded) => format!("work_budget_exceeded({exceeded})"),
        HaltReason::ConsecutiveFailuresTripped => "consecutive_failures_tripped".to_owned(),
        HaltReason::OscillationDetected { fingerprint } => {
            format!("oscillation_detected(0x{fingerprint:016x})")
        }
        HaltReason::LeaseExpired {
            expires_at,
            now_tick,
        } => format!(
            "lease_expired(expires_at={}, now_tick={})",
            expires_at.get(),
            now_tick.get()
        ),
        HaltReason::EpochFenced {
            lease_epoch,
            current_epoch,
        } => format!(
            "epoch_fenced(lease_epoch={}, current_epoch={})",
            lease_epoch.get(),
            current_epoch.get()
        ),
        HaltReason::LeaseRevoked => "lease_revoked".to_owned(),
        HaltReason::DispatchFailed => "dispatch_failed".to_owned(),
        HaltReason::Cancelled => "cancelled".to_owned(),
        HaltReason::IndeterminateSpend {
            partition,
            session,
            request_id,
            cancelled,
        } => format!(
            "indeterminate_spend(partition={}, session={}, request_id={}, cancelled={})",
            partition.get(),
            session.get(),
            request_id.get(),
            cancelled
        ),
    }
}

fn rejection_reason_str(reason: RejectionReason) -> String {
    match reason {
        RejectionReason::NoEpisodes => "no_episodes".to_owned(),
        RejectionReason::InsufficientTotalSamples { observed, required } => {
            format!("insufficient_total_samples(observed={observed}, required={required})")
        }
        RejectionReason::PassRateBelowFloor {
            observed_bps,
            floor_bps,
        } => format!("pass_rate_below_floor(observed_bps={observed_bps}, floor_bps={floor_bps})"),
        RejectionReason::ProjectedPassRateBelowFloor {
            projected_bps,
            floor_bps,
        } => format!(
            "projected_pass_rate_below_floor(projected_bps={projected_bps}, floor_bps={floor_bps})"
        ),
        RejectionReason::MissingEligibilityEvidence => "missing_eligibility_evidence".to_owned(),
        RejectionReason::NoWeightChange => "no_weight_change".to_owned(),
        RejectionReason::UtilityRegression => "utility_regression".to_owned(),
    }
}

fn map_verifier(v: &VerifierSignal) -> VerifierResult {
    VerifierResult {
        verifier_id: v.verifier_id.as_str().to_owned(),
        passed: v.passed,
        score_bps: v.score_bps(),
        cost_work: v.cost_work as f64,
        detail: v.detail.clone(),
    }
}

fn map_episode(ep: &CoreEpisodeRecord, spoor: Option<&EpisodeSpoorProvenance>) -> EpisodeRecord {
    EpisodeRecord {
        episode_id: ep.episode_id.get() as f64,
        partition: ep.partition.get(),
        log_offset: ep.log_offset.get() as f64,
        session_id: ep.session.get() as f64,
        request_id: ep.request_id.get() as f64,
        policy_version: ep.policy_version.get() as f64,
        policy_version_str: ep.policy_version.get().to_string(),
        route_id: ep.route_id.as_str().to_owned(),
        provider: ep.response.provider.as_str().to_owned(),
        model: ep.response.model.as_str().to_owned(),
        content: ep.response.content.clone(),
        prompt_tokens: ep.response.usage.prompt_tokens as f64,
        completion_tokens: ep.response.usage.completion_tokens as f64,
        cost_micro_usd: ep.cost_micro_usd as f64,
        all_verifiers_passed: ep.all_verifiers_passed(),
        mean_score_bps: ep.mean_score_bps(),
        total_tokens: ep.total_tokens() as f64,
        verifiers: ep.verifiers.iter().map(map_verifier).collect(),
        spoor_confidentiality: spoor
            .map(|s| policy_classification_str(s.trail.confidentiality).to_owned()),
        spoor_integrity: spoor.map(|s| s.trail.integrity.as_str().to_owned()),
        spoor_sources: spoor.map(|s| spoor_sources_to_u32(&s.trail.sources)),
        spoor_rises: spoor.map(|s| s.rises),
    }
}

fn map_route_info(target: &RouteTarget) -> RouteInfo {
    RouteInfo {
        route_id: target.route_id.as_str().to_owned(),
        provider: target.provider.as_str().to_owned(),
        model: target.model.as_str().to_owned(),
        max_context_tokens: target.max_context_tokens,
        cost_in_micro_usd_per_1k: target.cost_in_micro_usd_per_1k as f64,
        cost_in_micro_usd_per_1k_str: target.cost_in_micro_usd_per_1k.to_string(),
        cost_out_micro_usd_per_1k: target.cost_out_micro_usd_per_1k as f64,
        cost_out_micro_usd_per_1k_str: target.cost_out_micro_usd_per_1k.to_string(),
        weight: target.weight,
        enabled: target.enabled,
    }
}

fn map_metrics(snap: GatewayMetricsSnapshot) -> GatewayMetrics {
    GatewayMetrics {
        partition: snap.partition.partition.get(),
        epoch: snap.partition.epoch.get() as f64,
        committed_offset: snap.partition.committed_offset.get() as f64,
        workspace_version: snap.partition.workspace_version.get() as f64,
        policy_version: snap.policy_version.get() as f64,
        policy_version_str: snap.policy_version.get().to_string(),
        current_tick: snap.current_tick.get() as f64,
        total_episodes_recorded: snap.total_episodes_recorded as f64,
        retained_episodes: snap.retained_episodes as u32,
        total_verified_passes: snap.total_verified_passes as f64,
        total_spoor_flow_denials: snap.total_spoor_flow_denials as f64,
        subscribers: snap.partition.subscriber_count as u32,
        routes: snap.routes.iter().map(map_route_info).collect(),
    }
}

fn map_outcome(out: CoreRoutedOutcome) -> RoutedOutcome {
    let episode = map_episode(&out.episode, out.committed_spoor());
    RoutedOutcome {
        deduplicated: out.deduplicated,
        episode,
        spoor_confidentiality: policy_classification_str(out.spoor_trail.confidentiality)
            .to_owned(),
        spoor_integrity: out.spoor_trail.integrity.as_str().to_owned(),
        spoor_sources: spoor_sources_to_u32(&out.spoor_trail.sources),
        spoor_rises: out.spoor_rises,
    }
}

fn map_autopilot_report(report: CoreAutopilotRunReport) -> AutopilotRunReport {
    let halt_reason = match report.state {
        AutopilotState::Halted(reason) => Some(halt_reason_name(reason)),
        _ => None,
    };
    AutopilotRunReport {
        session_id: report.session.get() as f64,
        session_id_str: report.session.get().to_string(),
        state: state_name(report.state).to_owned(),
        halt_reason,
        turns_executed: report.turns_executed,
        total_tokens: report.total_tokens as f64,
        total_tokens_str: report.total_tokens_exact.to_string(),
        measured_tokens: report.measured_tokens as f64,
        measured_tokens_str: report.measured_tokens_exact.to_string(),
        total_cost_micro_usd: report.total_cost_micro_usd as f64,
        total_cost_micro_usd_str: report.total_cost_micro_usd_exact.to_string(),
        measured_cost_micro_usd: report.measured_cost_micro_usd as f64,
        measured_cost_micro_usd_str: report.measured_cost_micro_usd_exact.to_string(),
        billing_settled: report.billing_settled,
        unresolved_spend_request: report.unresolved_spend_request.map(|r| r.get() as f64),
        unresolved_spend_request_str: report.unresolved_spend_request.map(|r| r.get().to_string()),
        pending_billing_request_ids: report
            .pending_billing_request_ids
            .iter()
            .map(|id| id.get().to_string())
            .collect(),
        pending_billing_attempt_ids: report
            .pending_billing_attempt_ids
            .into_iter()
            .map(|(req_id, attempt_id)| (req_id.to_string(), attempt_id))
            .collect(),
        episode_ids: report
            .episode_ids
            .iter()
            .map(|id| id.get() as f64)
            .collect(),
        final_reply: report.final_reply,
        spoor_confidentiality: policy_classification_str(report.spoor_trail.confidentiality)
            .to_owned(),
        spoor_integrity: report.spoor_trail.integrity.as_str().to_owned(),
        spoor_sources: spoor_sources_to_u32(&report.spoor_trail.sources),
        spoor_rises: report.spoor_rises,
        spoor_flow_denied: report.spoor_flow_denied,
    }
}

fn map_pending_billing_session(view: CorePendingBillingSessionView) -> PendingBillingSessionInfo {
    PendingBillingSessionInfo {
        session_id: view.session_id.to_string(),
        state: view.state.to_owned(),
        status: view.status,
        resumable: view.resumable,
        pending_billing_request_ids: view
            .pending_billing_request_ids
            .into_iter()
            .map(|id| id.to_string())
            .collect(),
        pending_billing_attempt_ids: view
            .pending_billing_attempt_ids
            .into_iter()
            .map(|(req_id, attempt_id)| (req_id.to_string(), attempt_id))
            .collect(),
        turns_executed: view.turns_executed,
        total_tokens: view.total_tokens as f64,
        total_tokens_str: view.total_tokens_exact.to_string(),
        total_cost_micro_usd: view.total_cost_micro_usd as f64,
        total_cost_micro_usd_str: view.total_cost_micro_usd_exact.to_string(),
        spoor_confidentiality: policy_classification_str(view.spoor_trail.confidentiality)
            .to_owned(),
        spoor_integrity: view.spoor_trail.integrity.as_str().to_owned(),
        spoor_sources: spoor_sources_to_u32(&view.spoor_trail.sources),
        spoor_rises: view.spoor_rises,
    }
}

fn map_reconcile_outcome(outcome: CoreAutopilotReconcileOutcome) -> AutopilotReconcileResult {
    let settled = outcome.settlement;
    AutopilotReconcileResult {
        session_id: settled.session.get().to_string(),
        request_id: settled.request_id.get().to_string(),
        state: outcome.state.to_owned(),
        billing_settled: outcome.billing_settled,
        session_released: outcome.session_released,
        resumable: outcome.resumable,
        total_tokens: outcome.total_tokens as f64,
        total_tokens_str: outcome.total_tokens_exact.to_string(),
        total_cost_micro_usd: outcome.total_cost_micro_usd as f64,
        total_cost_micro_usd_str: outcome.total_cost_micro_usd_exact.to_string(),
        reconciled_billing_settled: settled.billing_settled,
        reconciled_total_tokens: settled.total_tokens as f64,
        reconciled_total_tokens_str: settled.total_tokens_exact.to_string(),
        reconciled_total_cost_micro_usd: settled.total_cost_micro_usd as f64,
        reconciled_total_cost_micro_usd_str: settled.total_cost_micro_usd_exact.to_string(),
        pending_billing_request_ids: outcome
            .pending_billing_request_ids
            .into_iter()
            .map(|r| r.get().to_string())
            .collect(),
        pending_billing_attempt_ids: outcome
            .pending_billing_attempt_ids
            .into_iter()
            .map(|(req_id, attempt_id)| (req_id.to_string(), attempt_id))
            .collect(),
        unresolved_request_id: outcome
            .unresolved_attempt
            .as_ref()
            .map(|(_, r, _)| r.get().to_string()),
        unresolved_attempt_id: outcome
            .unresolved_attempt
            .map(|(_, _, attempt_id)| attempt_id),
        billed: outcome.billed_attempt.map(|b| BilledAttemptInfo {
            session_id: b.session.get().to_string(),
            request_id: b.request_id.get().to_string(),
            billed_tokens: b.billed_tokens as f64,
            billed_tokens_str: b.billed_tokens.to_string(),
            billed_cost_micro_usd: b.billed_cost_micro_usd as f64,
            billed_cost_micro_usd_str: b.billed_cost_micro_usd.to_string(),
        }),
        resumed_run: outcome.resumed_run.map(map_autopilot_report),
        resume_error: outcome.resume_error,
    }
}

fn map_optimizer_eval(eval: CoreOptimizerEvaluation) -> OptimizerEvaluation {
    let (approved, rejection_reason) = match eval.proposal.gate {
        PromotionGate::Approved => (true, None),
        PromotionGate::Rejected(reason) => (false, Some(rejection_reason_str(reason))),
    };
    OptimizerEvaluation {
        group_count: eval.groups.len() as u32,
        base_version: eval.proposal.base_version.get() as f64,
        base_version_str: eval.proposal.base_version.get().to_string(),
        next_version: eval.proposal.next_version.get() as f64,
        next_version_str: eval.proposal.next_version.get().to_string(),
        episodes_analyzed: eval.proposal.episodes_analyzed as f64,
        verified_episodes_analyzed: eval.proposal.verified_episodes_analyzed as f64,
        overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
        approved,
        rejection_reason,
        applied: eval.applied,
        active_policy_version: eval.active_policy_version.get() as f64,
        active_policy_version_str: eval.active_policy_version.get().to_string(),
    }
}

/// Normalized chat message in a model conversation.
#[napi(object)]
pub struct ChatMessage {
    /// Speaker role: `"system"`, `"user"`, `"assistant"`, or `"tool"`.
    pub role: String,
    /// UTF-8 message body.
    pub content: String,
}

/// Unified input options for `Gateway.chat` (supports `prompt` shorthand or full `messages`).
#[napi(object)]
pub struct ChatInput {
    /// Shorthand user prompt (appended after `messages` when present).
    pub prompt: Option<String>,
    /// Optional system instruction prepended ahead of conversation turns.
    pub system: Option<String>,
    /// Optional explicit ordered conversation messages.
    pub messages: Option<Vec<ChatMessage>>,
    /// Optional explicit session ID (auto-allocated when omitted).
    pub session_id: Option<f64>,
    /// Optional explicit per-session idempotency request ID (auto-allocated when omitted).
    pub request_id: Option<f64>,
    /// Optional route ID or model name (`"auto"` selects via active policy weights).
    pub model: Option<String>,
    /// Alias for `model` specifying an explicit route ID or model hint.
    pub route_hint: Option<String>,
    /// Optional RLVR task group key.
    pub task_group: Option<String>,
    /// Maximum output tokens (defaults to `1024`).
    pub max_tokens: Option<f64>,
    /// Optional hard USD cost ceiling (e.g. `0.05` for 5 cents).
    pub max_cost_usd: Option<f64>,
    /// Optional hard micro-USD cost ceiling.
    pub max_cost_micro_usd: Option<f64>,
    /// Optional sampling temperature (`0.0..=2.0`).
    pub temperature: Option<f64>,
    /// Optional nucleus sampling parameter (`0.0..=1.0`).
    pub top_p: Option<f64>,
    /// Deterministic routing tie-break seed.
    pub routing_seed: Option<f64>,
    /// Optional JSON array of unified `VerifyRule` items (IDs + composable inline combinators).
    pub verify_json: Option<String>,
    /// Optional registered verifier IDs (merged with `verifyJson`).
    pub verifiers: Option<Vec<String>>,
    /// Optional initial `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Optional initial `wolves::spoor` information-flow floor.
#[napi(object)]
pub struct SpoorFloorInput {
    /// Minimum confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub confidentiality: String,
    /// Minimum integrity (`"trusted"` or `"untrusted"`).
    pub integrity: String,
    /// Optional registered source indices in `0..128`.
    pub sources: Option<Vec<f64>>,
}

/// Input options for `Gateway.autopilot` (auto-allocates IDs when omitted).
#[napi(object)]
pub struct AutopilotInput {
    /// Goal prompt driving the closed-loop run.
    pub goal: String,
    /// Optional session bound to the monotonic-tick lease (safe integer or exact 64-bit decimal string).
    pub session_id: Option<Either<f64, String>>,
    /// Optional first per-session idempotency request ID (safe integer or exact 64-bit decimal string).
    pub first_request_id: Option<Either<f64, String>>,
    /// Maximum model turns permitted (defaults to `8`).
    pub max_turns: Option<f64>,
    /// Maximum cumulative tokens across all turns (defaults to `64000`).
    pub max_total_tokens: Option<f64>,
    /// Optional cumulative USD cost ceiling (e.g. `0.50`).
    pub max_cost_usd: Option<f64>,
    /// Maximum cumulative micro-USD cost across all turns (defaults to `500000`).
    pub max_total_cost_micro_usd: Option<f64>,
    /// Maximum consecutive verifier failures before circuit-breaking (defaults to `3`).
    pub max_consecutive_failures: Option<f64>,
    /// Per-turn output token ceiling (defaults to `1024`).
    pub max_output_tokens_per_turn: Option<f64>,
    /// Optional explicit route ID or model name.
    pub model: Option<String>,
    /// Alias for `model`.
    pub route_hint: Option<String>,
    /// Optional rollout task group key.
    pub task_group: Option<String>,
    /// Optional subset of verifier IDs to run per turn.
    pub verifiers: Option<Vec<String>>,
    /// Optional initial `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Outcome emitted by a single verifier hook on a completed model turn.
#[napi(object)]
pub struct VerifierResult {
    /// Stable verifier identifier.
    pub verifier_id: String,
    /// Hard binary verification verdict.
    pub passed: bool,
    /// Normalized integer reward in basis points (`-10000..=10000`).
    pub score_bps: i32,
    /// Logical verification work units consumed.
    pub cost_work: f64,
    /// Short diagnostic detail.
    pub detail: String,
}

/// Immutable episode record produced by the `lupum` gateway.
#[napi(object)]
pub struct EpisodeRecord {
    /// Unique episode identifier.
    pub episode_id: f64,
    /// Partition identifier where the episode committed.
    pub partition: u32,
    /// Durable log offset of the committed record.
    pub log_offset: f64,
    /// Originating session identifier.
    pub session_id: f64,
    /// Per-session idempotency request identifier.
    pub request_id: f64,
    /// Policy version that selected the route.
    pub policy_version: f64,
    /// Exact decimal string of the 64-bit policy version that selected the route.
    pub policy_version_str: String,
    /// Selected route identifier.
    pub route_id: String,
    /// Backend provider name.
    pub provider: String,
    /// Backend model name.
    pub model: String,
    /// Model reply content.
    pub content: String,
    /// Prompt tokens billed.
    pub prompt_tokens: f64,
    /// Completion tokens billed.
    pub completion_tokens: f64,
    /// Estimated or billed cost in micro-USD.
    pub cost_micro_usd: f64,
    /// Whether at least one verifier ran and all passed.
    pub all_verifiers_passed: bool,
    /// Average verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total prompt + completion tokens.
    pub total_tokens: f64,
    /// Individual verifier outcomes.
    pub verifiers: Vec<VerifierResult>,
    /// Committed `wolves::spoor` trail confidentiality captured before masking, when recorded.
    pub spoor_confidentiality: Option<String>,
    /// Committed `wolves::spoor` trail integrity (`"trusted"` or `"untrusted"`), when recorded.
    pub spoor_integrity: Option<String>,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`), when recorded.
    pub spoor_sources: Option<Vec<u32>>,
    /// Number of monotonic label rises recorded prior to commit, when recorded.
    pub spoor_rises: Option<u32>,
}

/// Result of executing one routed message through `Gateway.executeMessage`.
#[napi(object)]
pub struct RoutedOutcome {
    /// Whether this response was replayed idempotently from an earlier committed request.
    pub deduplicated: bool,
    /// Committed or replayed episode record.
    pub episode: EpisodeRecord,
    /// Final `wolves::spoor` trail confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Number of monotonic label rises recorded on the turn trail.
    pub spoor_rises: u32,
}

/// Complete report emitted when a closed-loop autopilot session terminates.
#[napi(object)]
pub struct AutopilotRunReport {
    /// Session identifier bound to the autopilot lease.
    pub session_id: f64,
    /// Exact decimal string encoding of the 64-bit `session_id` (lossless above `2^53 - 1`).
    pub session_id_str: String,
    /// Terminal state (`"completed"`, `"halted"`, `"awaiting_billing_settlement"`, etc.).
    pub state: String,
    /// Concrete halt reason when `state === "halted"`.
    pub halt_reason: Option<String>,
    /// Total turns executed.
    pub turns_executed: u32,
    /// Accounted cumulative tokens (including unsettled reservations while `!billingSettled`).
    pub total_tokens: f64,
    /// Exact decimal string of 128-bit accounted cumulative tokens.
    pub total_tokens_str: String,
    /// Confirmed provider-measured cumulative tokens (excluding unsettled reservations).
    pub measured_tokens: f64,
    /// Exact decimal string of 128-bit confirmed provider-measured cumulative tokens.
    pub measured_tokens_str: String,
    /// Accounted cumulative micro-USD cost (including unsettled reservations while `!billingSettled`).
    pub total_cost_micro_usd: f64,
    /// Exact decimal string of 128-bit accounted cumulative micro-USD cost.
    pub total_cost_micro_usd_str: String,
    /// Confirmed provider-measured cumulative micro-USD cost (excluding unsettled reservations).
    pub measured_cost_micro_usd: f64,
    /// Exact decimal string of 128-bit confirmed provider-measured cumulative micro-USD cost.
    pub measured_cost_micro_usd_str: String,
    /// True iff all billable attempts have confirmed provider-measured spend.
    pub billing_settled: bool,
    /// Unresolved billable attempt request ID if halted with indeterminate spend.
    pub unresolved_spend_request: Option<f64>,
    /// Exact decimal string encoding of `unresolved_spend_request` when present.
    pub unresolved_spend_request_str: Option<String>,
    /// Exact decimal strings of all request IDs awaiting billing reconciliation.
    pub pending_billing_request_ids: Vec<String>,
    /// Durable attempt IDs keyed by exact decimal request ID string for pending reconciliation.
    pub pending_billing_attempt_ids: HashMap<String, String>,
    /// Ordered episode IDs emitted during the run.
    pub episode_ids: Vec<f64>,
    /// Final model reply content if at least one turn completed.
    pub final_reply: Option<String>,
    /// Final `wolves::spoor` trail confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Number of monotonic label rises recorded on the session trail during this run.
    pub spoor_rises: u32,
    /// True when the run halted before provider dispatch because `wolves::spoor` forbade egress.
    pub spoor_flow_denied: bool,
}

/// Summary of one retained autopilot session awaiting billing settlement or delayed resume.
#[napi(object)]
pub struct PendingBillingSessionInfo {
    /// Exact decimal string of the retained 64-bit session ID.
    pub session_id: String,
    /// Current autopilot state (`"awaiting_billing_settlement"`, `"halted"`, or `"ready"`).
    pub state: String,
    /// Detailed status label.
    pub status: String,
    /// Whether the session is settled and eligible for `resumeAutopilot`.
    pub resumable: bool,
    /// Exact decimal strings of all request IDs awaiting billing reconciliation.
    pub pending_billing_request_ids: Vec<String>,
    /// Durable attempt IDs keyed by exact decimal request ID string for pending reconciliation.
    pub pending_billing_attempt_ids: HashMap<String, String>,
    /// Turns executed so far.
    pub turns_executed: u32,
    /// Cumulative accounted tokens so far (saturated JS number).
    pub total_tokens: f64,
    /// Exact 128-bit cumulative accounted tokens as a lossless base-10 decimal string.
    pub total_tokens_str: String,
    /// Cumulative accounted micro-USD cost so far (saturated JS number).
    pub total_cost_micro_usd: f64,
    /// Exact 128-bit cumulative accounted micro-USD cost as a lossless base-10 decimal string.
    pub total_cost_micro_usd_str: String,
    /// Retained `wolves::spoor` trail confidentiality preserved across reconcile and resume.
    pub spoor_confidentiality: String,
    /// Retained `wolves::spoor` trail integrity preserved across reconcile and resume.
    pub spoor_integrity: String,
    /// Retained `wolves::spoor` source indices preserved across reconcile and resume (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Cumulative monotonic `wolves::spoor` trail rises recorded for this session.
    pub spoor_rises: u32,
}

/// Input parameters for `Gateway.reconcileAutopilotSpend`.
#[napi(object)]
pub struct AutopilotReconcileInput {
    /// Target session ID (safe integer or exact 64-bit decimal string).
    pub session_id: Either<f64, String>,
    /// Target attempt request ID (safe integer or exact 64-bit decimal string).
    pub request_id: Either<f64, String>,
    /// Durable attempt ID issued for this pending dispatch (`pendingBillingAttemptIds[requestId]`).
    pub attempt_id: String,
    /// Provider-measured total tokens (safe integer or exact 128-bit decimal string).
    pub measured_tokens: Either<f64, String>,
    /// Provider-measured cost in micro-USD (safe integer or exact 64-bit decimal string).
    pub measured_cost_micro_usd: Either<f64, String>,
    /// Whether to immediately resume the session if reconciliation settles it into `ready`.
    pub resume: Option<bool>,
}

/// Result returned by `Gateway.reconcileAutopilotSpend`.
/// Structured post-resume billed attempt details when a resumed turn was billed upstream
/// before hitting a post-dispatch storage or commit failure.
#[napi(object)]
pub struct BilledAttemptInfo {
    /// Exact decimal string of the billed session ID.
    pub session_id: String,
    /// Exact decimal string of the billed attempt request ID.
    pub request_id: String,
    /// Confirmed provider-measured tokens billed for that attempt.
    pub billed_tokens: f64,
    /// Exact decimal string of confirmed provider-measured tokens billed for that attempt.
    pub billed_tokens_str: String,
    /// Confirmed provider-measured micro-USD cost billed for that attempt.
    pub billed_cost_micro_usd: f64,
    /// Exact decimal string of confirmed provider-measured micro-USD cost billed for that attempt.
    pub billed_cost_micro_usd_str: String,
}

/// Outcome of reconciling provider-measured spend for a retained autopilot attempt (and optionally resuming).
#[napi(object)]
pub struct AutopilotReconcileResult {
    /// Exact decimal string of the reconciled session ID.
    pub session_id: String,
    /// Exact decimal string of the reconciled request ID.
    pub request_id: String,
    /// Resulting autopilot state after reconciliation (or after resume when requested).
    pub state: String,
    /// Whether all pending billing attempts for this session have been settled.
    pub billing_settled: bool,
    /// Whether the exclusive session reservation has been released.
    pub session_released: bool,
    /// Whether the session remains retained in `ready` state for `resumeAutopilot`.
    pub resumable: bool,
    /// Resulting cumulative tokens billed across the session.
    pub total_tokens: f64,
    /// Exact decimal string of resulting cumulative tokens billed across the session.
    pub total_tokens_str: String,
    /// Resulting cumulative micro-USD cost across the session.
    pub total_cost_micro_usd: f64,
    /// Exact decimal string of resulting cumulative micro-USD cost across the session.
    pub total_cost_micro_usd_str: String,
    /// Whether the original reconciled attempt permanently settled billing.
    pub reconciled_billing_settled: bool,
    /// Cumulative tokens confirmed by the original settlement receipt.
    pub reconciled_total_tokens: f64,
    /// Exact decimal string of cumulative tokens confirmed by the original settlement receipt.
    pub reconciled_total_tokens_str: String,
    /// Cumulative micro-USD cost confirmed by the original settlement receipt.
    pub reconciled_total_cost_micro_usd: f64,
    /// Exact decimal string of cumulative micro-USD cost confirmed by the original settlement receipt.
    pub reconciled_total_cost_micro_usd_str: String,
    /// Exact decimal strings of attempt request IDs currently awaiting billing settlement.
    pub pending_billing_request_ids: Vec<String>,
    /// Durable attempt IDs keyed by exact decimal request ID string for pending reconciliation.
    pub pending_billing_attempt_ids: HashMap<String, String>,
    /// Next unresolved attempt request ID requiring reconciliation if resume hit an unmeasured failure.
    pub unresolved_request_id: Option<String>,
    /// Durable attempt ID for `unresolved_request_id` when present.
    pub unresolved_attempt_id: Option<String>,
    /// Billed attempt details if resume hit a measured post-dispatch failure.
    pub billed: Option<BilledAttemptInfo>,
    /// Resumed autopilot report when `resume: true` executed additional turns.
    pub resumed_run: Option<AutopilotRunReport>,
    /// Error message when reconciliation succeeded permanently but the optional `resume: true` failed.
    pub resume_error: Option<String>,
}

/// Active route summary reported in `GatewayMetrics` and `PolicyHistoryEntry`.
#[napi(object)]
pub struct RouteInfo {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Model identifier.
    pub model: String,
    /// Maximum total tokens accepted by this route.
    pub max_context_tokens: u32,
    /// Input cost in micro-USD per 1,000 tokens.
    pub cost_in_micro_usd_per_1k: f64,
    /// Exact decimal string of `costInMicroUsdPer1k`.
    pub cost_in_micro_usd_per_1k_str: String,
    /// Output cost in micro-USD per 1,000 tokens.
    pub cost_out_micro_usd_per_1k: f64,
    /// Exact decimal string of `costOutMicroUsdPer1k`.
    pub cost_out_micro_usd_per_1k_str: String,
    /// Current routing selection weight.
    pub weight: u32,
    /// Whether this route is currently enabled.
    pub enabled: bool,
}

/// Live monitoring snapshot aggregating partition, routing, and episode counters.
#[napi(object)]
pub struct GatewayMetrics {
    /// Partition identifier.
    pub partition: u32,
    /// Durable leader fencing epoch.
    pub epoch: f64,
    /// Committed partition log tail offset.
    pub committed_offset: f64,
    /// Whole-workspace CAS version counter.
    pub workspace_version: f64,
    /// Active routing policy version.
    pub policy_version: f64,
    /// Exact decimal string of the active 64-bit routing policy version.
    pub policy_version_str: String,
    /// Current logical monotonic tick.
    pub current_tick: f64,
    /// Total episodes observed since startup.
    pub total_episodes_recorded: f64,
    /// Currently retained episodes in memory.
    pub retained_episodes: u32,
    /// Total episodes passing all verifiers since startup.
    pub total_verified_passes: f64,
    /// Total `wolves::spoor` information-flow denials observed since startup.
    pub total_spoor_flow_denials: f64,
    /// Active registered stream subscribers.
    pub subscribers: u32,
    /// Active configured routes.
    pub routes: Vec<RouteInfo>,
}

/// Input options for concurrent multi-sample RLVR `Gateway.rollouts`.
#[napi(object)]
pub struct RolloutInput {
    /// User prompt evaluated across all samples.
    pub prompt: Option<String>,
    /// Optional explicit conversation messages.
    pub messages: Option<Vec<ChatMessage>>,
    /// Optional system instruction.
    pub system: Option<String>,
    /// Number of verified rollouts to run (`1..=16`, defaults to `4`).
    pub samples: Option<f64>,
    /// Optional explicit route IDs or model names cycled across samples.
    pub routes: Option<Vec<String>>,
    /// Optional RLVR task group key.
    pub task_group: Option<String>,
    /// Optional JSON array of unified `VerifyRule` items.
    pub verify_json: Option<String>,
    /// Optional registered verifier IDs.
    pub verifiers: Option<Vec<String>>,
    /// Maximum output tokens per rollout (defaults to `1024`).
    pub max_tokens: Option<f64>,
    /// Optional hard USD cost ceiling per rollout.
    pub max_cost_usd: Option<f64>,
    /// Optional hard micro-USD cost ceiling per rollout.
    pub max_cost_micro_usd: Option<f64>,
    /// Maximum concurrent dispatches (`1..=8`, defaults to `4`).
    pub concurrency: Option<f64>,
    /// Whether to run `lupo` optimizer promotion immediately after cohort completion.
    pub auto_promote: Option<bool>,
    /// Optional optimistic concurrency policy version guard when promoting (number or exact decimal string).
    pub expected_policy_version: Option<Either<f64, String>>,
    /// Optional initial `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Active route configuration combined with live RLVR, circuit breaker, and latency telemetry.
#[napi(object)]
pub struct RouteTelemetryInfo {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Context token ceiling.
    pub max_context_tokens: u32,
    /// Active routing selection weight.
    pub weight: u32,
    /// Whether this route is currently enabled.
    pub enabled: bool,
    /// Retained episodes served by this route.
    pub retained_episodes: f64,
    /// Verified pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Mean verifier score in basis points.
    pub mean_score_bps: i32,
    /// Adaptive circuit breaker state (`"closed"`, `"open"`, or `"half_open"`).
    pub circuit_state: String,
    /// Consecutive transient failures observed on this route.
    pub consecutive_failures: u32,
    /// Rolling median (p50) latency in microseconds.
    pub p50_latency_us: f64,
    /// Rolling 95th percentile (p95) latency in microseconds.
    pub p95_latency_us: f64,
    /// Rolling mean latency in microseconds.
    pub mean_latency_us: f64,
}

/// One benchmark case inside `EvalSuiteInput`.
#[napi(object)]
pub struct EvalCaseInput {
    /// Optional stable case identifier.
    pub id: Option<String>,
    /// Optional system prompt.
    pub system: Option<String>,
    /// User prompt string.
    pub prompt: Option<String>,
    /// Optional multi-turn messages.
    pub messages: Option<Vec<ChatMessage>>,
    /// Optional JSON array of unified `VerifyRule` items for this case.
    pub verify_json: Option<String>,
    /// Optional per-case output token cap.
    pub max_tokens: Option<f64>,
    /// Optional per-case USD cost cap.
    pub max_cost_usd: Option<f64>,
    /// Optional per-case `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Input options for multi-route RLVR benchmark `Gateway.eval`.
#[napi(object)]
pub struct EvalSuiteInput {
    /// Human-readable benchmark suite name.
    pub suite_name: String,
    /// Ordered evaluation cases (`1..=64`).
    pub cases: Vec<EvalCaseInput>,
    /// Optional explicit route IDs or model names (empty = all enabled routes).
    pub routes: Option<Vec<String>>,
    /// Optional JSON array of suite-level `VerifyRule` items.
    pub verify_json: Option<String>,
    /// Default per-case output token cap (defaults to `1024`).
    pub max_tokens: Option<f64>,
    /// Optional default per-case USD cost ceiling.
    pub max_cost_usd: Option<f64>,
    /// Maximum concurrent evaluations (`1..=8`, defaults to `4`).
    pub concurrency: Option<f64>,
    /// Automatically promote winning route weights via `lupo` when finished.
    pub auto_promote: Option<bool>,
    /// Optional optimistic concurrency policy version guard when promoting (number or exact decimal string).
    pub expected_policy_version: Option<Either<f64, String>>,
    /// Optional suite-wide minimum `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Ranked leaderboard row for one route in `EvalSuiteResult`.
#[napi(object)]
pub struct EvalLeaderboardRow {
    /// 1-based rank.
    pub rank: u32,
    /// Route identifier.
    pub route_id: String,
    /// Provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Number of cases run on this route.
    pub cases_run: f64,
    /// Number of cases passing all verifiers.
    pub passed_cases: f64,
    /// Verified pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Mean verifier score in basis points.
    pub mean_score_bps: i32,
    /// Median (p50) latency in microseconds.
    pub p50_latency_us: f64,
    /// 95th percentile (p95) latency in microseconds.
    pub p95_latency_us: f64,
    /// Total tokens billed across all cases on this route.
    pub total_tokens: f64,
    /// Total cost in micro-USD.
    pub total_cost_micro_usd: f64,
    /// Formatted USD cost string.
    pub total_cost_usd: String,
}

/// Certified benchmark report returned by `Gateway.eval`.
#[napi(object)]
pub struct EvalSuiteResult {
    /// Suite name.
    pub suite_name: String,
    /// Shared RLVR task group tagging every benchmark episode.
    pub task_group: String,
    /// Session identifier assigned to this benchmark run.
    pub session_id: f64,
    /// Number of distinct routes benchmarked.
    pub routes_evaluated: u32,
    /// Number of cases per route.
    pub cases_per_route: u32,
    /// Total committed episodes.
    pub total_episodes: u32,
    /// Top-ranked winning route ID, if any.
    pub winner_route_id: Option<String>,
    /// Ranked route leaderboard.
    pub leaderboard: Vec<EvalLeaderboardRow>,
    /// Whether `lupo` promoted a policy update.
    pub optimizer_promoted: bool,
    /// Active routing policy version after evaluation.
    pub active_policy_version: f64,
    /// Exact decimal string of the active 64-bit routing policy version after evaluation.
    pub active_policy_version_str: String,
    /// Final `wolves::spoor` trail confidentiality across the suite (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity across the suite (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Number of monotonic label rises recorded on the suite trail.
    pub spoor_rises: u32,
    /// Deterministic SHA-256 hex digest committing the leaderboard, outcomes, and spoor provenance.
    pub report_sha256: String,
}

/// Ranked report returned by `Gateway.runRollouts`.
#[napi(object)]
pub struct RolloutCohortReport {
    /// Shared RLVR task group assigned to all rollouts.
    pub task_group: String,
    /// Session ID assigned to this cohort.
    pub session_id: f64,
    /// Highest-ranked episode across all samples.
    pub best_episode: EpisodeRecord,
    /// All executed episodes in sample order.
    pub episodes: Vec<EpisodeRecord>,
    /// Optional `lupo` optimizer evaluation when `autoPromote` was true.
    pub optimizer_evaluation: Option<OptimizerEvaluation>,
    /// Final `wolves::spoor` trail confidentiality across the cohort (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity across the cohort (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices across the cohort in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Total monotonic label rises recorded across the cohort.
    pub spoor_rises: u32,
}

/// Atomic route update payload for `Gateway.updateRoute`.
#[napi(object)]
pub struct RoutePatchInput {
    /// New routing selection weight.
    pub weight: Option<f64>,
    /// Enable or disable the route.
    pub enabled: Option<bool>,
    /// Updated context token ceiling.
    pub max_context_tokens: Option<f64>,
    /// Updated input cost per 1k tokens in micro-USD.
    pub cost_in_micro_usd_per_1k: Option<f64>,
    /// Updated output cost per 1k tokens in micro-USD.
    pub cost_out_micro_usd_per_1k: Option<f64>,
    /// Optional audit reason recorded in `policy.history.jsonl`.
    pub reason: Option<String>,
    /// Optional optimistic-concurrency policy version guard (number or exact decimal string).
    pub expected_policy_version: Option<Either<f64, String>>,
}

/// Registered RLVR verifier descriptor returned by `Gateway.listVerifiers`.
#[napi(object)]
pub struct VerifierInfo {
    /// Validated verifier ID.
    pub id: String,
    /// Whether this verifier runs by default when `verifiers` is omitted.
    pub default_enabled: bool,
}

/// Tamper-evident hash-chained routing policy history record returned by `Gateway.policyHistory`.
#[napi(object)]
pub struct PolicyHistoryEntry {
    /// Monotonic routing policy version (`>= 1`).
    pub version: f64,
    /// Exact decimal string of the monotonic 64-bit routing policy version (`>= 1`).
    pub version_str: String,
    /// Committed WAL offset observed when this version took effect.
    pub committed_offset: f64,
    /// Exact decimal string of the committed 64-bit WAL offset.
    pub committed_offset_str: String,
    /// Audit reason (`initial`, `lupo_promotion`, `route_patch:...`, `rollback_to_vN`).
    pub reason: String,
    /// Previous entry SHA-256 hex digest.
    pub prev_sha256: String,
    /// Canonical SHA-256 hex digest committing this entry and its predecessor.
    pub entry_sha256: String,
    /// Ordered route snapshots active under this policy version.
    pub targets: Vec<RouteInfo>,
}

fn map_rollout_report(report: CoreRolloutCohortReport) -> RolloutCohortReport {
    let best_episode = map_episode(&report.best_episode, report.best_episode_spoor());
    let episode_spoor = report.episode_spoor();
    let episodes = report
        .episodes
        .iter()
        .enumerate()
        .map(|(idx, ep)| map_episode(ep, episode_spoor.get(idx).and_then(|s| s.as_ref())))
        .collect();
    RolloutCohortReport {
        task_group: report.task_group,
        session_id: report.session.get() as f64,
        best_episode,
        episodes,
        optimizer_evaluation: report.optimizer_evaluation.map(map_optimizer_eval),
        spoor_confidentiality: policy_classification_str(report.spoor_trail.confidentiality)
            .to_owned(),
        spoor_integrity: report.spoor_trail.integrity.as_str().to_owned(),
        spoor_sources: spoor_sources_to_u32(&report.spoor_trail.sources),
        spoor_rises: report.spoor_rises,
    }
}

/// Evaluation summary returned by `Gateway.evaluateOptimizer`.
#[napi(object)]
pub struct OptimizerEvaluation {
    /// Number of task groups evaluated.
    pub group_count: u32,
    /// Policy version evaluated against.
    pub base_version: f64,
    /// Exact decimal string of the 64-bit policy version evaluated against.
    pub base_version_str: String,
    /// Target policy version upon promotion.
    pub next_version: f64,
    /// Exact decimal string of the target 64-bit policy version upon promotion.
    pub next_version_str: String,
    /// Total eligible episodes analyzed.
    pub episodes_analyzed: f64,
    /// Verified eligible episodes analyzed.
    pub verified_episodes_analyzed: f64,
    /// Overall verified pass rate in basis points (`0..=10000`).
    pub overall_pass_rate_bps: u32,
    /// Whether the safety gate approved the policy update.
    pub approved: bool,
    /// Rejection reason when `approved === false`.
    pub rejection_reason: Option<String>,
    /// Whether the approved update was promoted to the live router.
    pub applied: bool,
    /// Active policy version after evaluation.
    pub active_policy_version: f64,
    /// Exact decimal string of the active 64-bit policy version after evaluation.
    pub active_policy_version_str: String,
}

/// Descriptor for one built-in or custom registered agent tool.
#[napi(object)]
pub struct ToolInfo {
    /// Stable tool name invoked by models.
    pub name: String,
    /// Human-readable description guiding model tool selection.
    pub description: String,
    /// Whether this is a built-in deterministic Lupum tool.
    pub builtin: bool,
}

/// Summary descriptor for one registered capability-gated `lupum-plugin` manifest.
#[napi(object)]
pub struct PluginManifestInfo {
    /// Declared plugin ABI version.
    pub abi_version: String,
    /// Validated unique plugin identifier.
    pub plugin_id: String,
    /// Validated plugin version string.
    pub version: String,
    /// License tier (`"mit_or_apache2"`, `"agpl3"`, `"proprietary"`, or `"other"`).
    pub license: String,
    /// Declared operation names permitted by this manifest.
    pub operations: Vec<String>,
    /// Maximum input/output JSON payload bytes declared by the plugin.
    pub max_payload_bytes: u32,
    /// Maximum external egress data classification declared by the plugin.
    pub max_data_classification: String,
}

/// Registered plugin listing and active host license boundary returned by `Gateway.plugins()`.
#[napi(object)]
pub struct PluginListInfo {
    /// Active host license policy mode (`"allow_all"` or `"allow_only"`).
    pub license_policy_mode: String,
    /// Explicitly allowed license tiers when `licensePolicyMode === "allow_only"`.
    pub allowed_licenses: Vec<String>,
    /// Number of registered capability-gated plugins.
    pub count: u32,
    /// Registered plugin manifests in deterministic `pluginId` order.
    pub plugins: Vec<PluginManifestInfo>,
}

/// Declarative manifest passed to `Gateway.registerPlugin(manifest, handler)`.
#[napi(object)]
pub struct PluginManifestInput {
    /// Optional ABI version string (defaults to `"lupum:capability/plugin@0.1.2"`).
    pub abi_version: Option<String>,
    /// Validated plugin identifier (`1..=120` bytes, `[a-z0-9._:-]`, no `..`).
    pub plugin_id: String,
    /// Validated release version string (e.g. `"0.1.2"`).
    pub version: String,
    /// License tier (`"mit_or_apache2"`, `"agpl3"`, `"proprietary"`, or `"other"`).
    pub license: String,
    /// Declared operation names permitted for this plugin.
    pub operations: Vec<String>,
    /// Optional requested capability atoms (defaults to `["domain_plugin", "tool_invoke"]`).
    pub requested_capabilities: Option<Vec<String>>,
    /// Optional maximum egress classification (defaults to `"internal"`).
    pub max_data_classification: Option<String>,
    /// Optional input/output payload byte cap (defaults to `65536`).
    pub max_payload_bytes: Option<f64>,
    /// Optional per-loop tool-call limit (`0..=65535`).
    pub max_tool_calls: Option<f64>,
    /// Optional JS callback wait timeout in milliseconds (`1..=60000`, defaults to `30000`).
    pub callback_timeout_ms: Option<f64>,
}

/// Optional invocation controls for `Gateway.invokePlugin(...)`.
#[napi(object)]
pub struct PluginInvokeOptions {
    /// Sensitivity classification (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub classification: Option<String>,
    /// Whether this invocation crosses an external egress boundary (defaults to `false`).
    pub is_external_egress: Option<bool>,
    /// Prior invocations already executed in the enclosing loop (exact integer in `0..=65535`).
    pub prior_calls: Option<f64>,
}

/// Bounded, redacted security inspection summary for plugin input or output.
#[napi(object)]
pub struct PluginSecuritySummary {
    /// Whether any blocking finding was triggered.
    pub blocked: bool,
    /// Total security findings observed.
    pub total_findings: u32,
    /// Total sensitive spans redacted.
    pub total_redactions: u32,
    /// Whether inspection hit `max_scan_bytes` before end of input.
    pub scan_truncated: bool,
}

/// Validated, bounded, and egress-sanitized output returned by `Gateway.invokePlugin(...)`.
#[napi(object)]
pub struct PluginInvokeResult {
    /// Raw RFC 8259 JSON payload emitted by the plugin after egress masking.
    pub payload_json: String,
    /// Number of sensitive spans masked in request arguments.
    pub input_redactions: u32,
    /// Number of sensitive spans masked in plugin output.
    pub output_redactions: u32,
    /// Bounded, redacted security summary for input inspection.
    pub input_security: PluginSecuritySummary,
    /// Bounded, redacted security summary for output inspection.
    pub output_security: PluginSecuritySummary,
    /// Whether this invocation was authorized for external egress.
    pub is_external_egress: bool,
}

/// Adaptive circuit breaker and rolling latency snapshot for one route.
#[napi(object)]
pub struct RouteCircuitInfo {
    /// Route identifier.
    pub route_id: String,
    /// Circuit state (`"closed"`, `"open"`, or `"half_open"`).
    pub state: String,
    /// Consecutive transient failures observed.
    pub consecutive_failures: u32,
    /// Total successful completions observed.
    pub total_successes: f64,
    /// Total transient failures observed.
    pub total_failures: f64,
    /// Rolling median (p50) latency in microseconds.
    pub p50_latency_us: f64,
    /// Rolling 95th percentile (p95) latency in microseconds.
    pub p95_latency_us: f64,
    /// Rolling mean latency in microseconds.
    pub mean_latency_us: f64,
    /// Remaining open-circuit cooldown in milliseconds.
    pub cooldown_remaining_ms: f64,
}

/// Real-time cost, token, RLVR quality, latency, and circuit-health analytics summary.
#[napi(object)]
pub struct AnalyticsSummary {
    /// Active routing policy version.
    pub policy_version: f64,
    /// Exact decimal string of the active 64-bit routing policy version.
    pub policy_version_str: String,
    /// Number of retained episodes aggregated.
    pub total_episodes: f64,
    /// Episodes passing all verifiers.
    pub verified_passes: f64,
    /// Overall pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Overall mean verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total prompt tokens billed.
    pub prompt_tokens: f64,
    /// Total completion tokens billed.
    pub completion_tokens: f64,
    /// Total tokens (`prompt + completion`).
    pub total_tokens: f64,
    /// Cumulative cost in micro-USD.
    pub total_cost_micro_usd: f64,
    /// Formatted cumulative USD cost string.
    pub total_cost_usd: String,
    /// Median (p50) execution latency in microseconds.
    pub p50_latency_us: f64,
    /// 95th percentile (p95) execution latency in microseconds.
    pub p95_latency_us: f64,
    /// Mean execution latency in microseconds.
    pub mean_latency_us: f64,
    /// Per-route adaptive circuit breaker and latency statuses.
    pub circuits: Vec<RouteCircuitInfo>,
}

/// Input options for `Gateway.runAgent`.
#[napi(object)]
pub struct AgentRunInput {
    /// Primary user goal prompt.
    pub goal: String,
    /// Optional system instruction.
    pub system: Option<String>,
    /// Optional route ID or model hint.
    pub route_hint: Option<String>,
    /// Optional RLVR task group key.
    pub task_group: Option<String>,
    /// Optional explicit allowlist of tool names.
    pub allowed_tools: Option<Vec<String>>,
    /// Maximum model steps (`1..=16`, default `6`).
    pub max_steps: Option<f64>,
    /// Maximum tool invocations (`1..=32`, default `12`).
    pub max_tool_calls: Option<f64>,
    /// Maximum output tokens per step (default `1024`).
    pub max_output_tokens: Option<f64>,
    /// Optional cumulative micro-USD cost ceiling.
    pub max_cost_micro_usd: Option<f64>,
    /// Optional explicit subset of verifier IDs.
    pub verifiers: Option<Vec<String>>,
    /// Optional initial `wolves::spoor` information-flow floor.
    pub spoor_floor: Option<SpoorFloorInput>,
}

/// Traceable report returned by `Gateway.runAgent`.
#[napi(object)]
pub struct AgentRunResult {
    /// Session identifier assigned to this agent run.
    pub session_id: f64,
    /// Shared RLVR task group tagging every step episode.
    pub task_group: String,
    /// `"completed"` or `"halted"`.
    pub status: String,
    /// Structured terminal halt reason.
    pub halt_reason: String,
    /// Number of model turns executed.
    pub steps_executed: u32,
    /// Total tool invocations executed.
    pub total_tool_calls: u32,
    /// Cumulative tokens billed.
    pub total_tokens: f64,
    /// Cumulative micro-USD cost.
    pub total_cost_micro_usd: f64,
    /// Final assistant reply text, if any.
    pub final_reply: Option<String>,
    /// Whether the final step passed all configured RLVR verifiers.
    pub final_verified_pass: bool,
    /// Final `wolves::spoor` trail confidentiality (`"public"`, `"internal"`, `"confidential"`, or `"restricted"`).
    pub spoor_confidentiality: String,
    /// Final `wolves::spoor` trail integrity (`"trusted"` or `"untrusted"`).
    pub spoor_integrity: String,
    /// Registered `wolves::spoor` source indices in ascending order (`0..128`).
    pub spoor_sources: Vec<u32>,
    /// Number of monotonic label rises recorded on the session trail during this run.
    pub spoor_rises: u32,
    /// Deterministic SHA-256 hex digest committing the ordered step, tool, and spoor trace.
    pub trace_sha256: String,
}

fn map_circuit_state(state: CircuitState) -> &'static str {
    match state {
        CircuitState::Closed => "closed",
        CircuitState::Open => "open",
        CircuitState::HalfOpen => "half_open",
    }
}

fn map_route_circuit(status: RouteCircuitStatus) -> RouteCircuitInfo {
    RouteCircuitInfo {
        route_id: status.route_id,
        state: map_circuit_state(status.state).to_owned(),
        consecutive_failures: status.consecutive_failures,
        total_successes: status.total_successes as f64,
        total_failures: status.total_failures as f64,
        p50_latency_us: status.p50_latency_us as f64,
        p95_latency_us: status.p95_latency_us as f64,
        mean_latency_us: status.mean_latency_us as f64,
        cooldown_remaining_ms: status.cooldown_remaining_ms as f64,
    }
}

fn map_agent_halt_reason(reason: AgentHaltReason) -> &'static str {
    match reason {
        AgentHaltReason::Completed => "completed",
        AgentHaltReason::MaxStepsReached => "max_steps_reached",
        AgentHaltReason::MaxToolCallsReached => "max_tool_calls_reached",
        AgentHaltReason::ToolNotAllowed => "tool_not_allowed",
        AgentHaltReason::SpoorFlowDenied => "spoor_flow_denied",
        AgentHaltReason::CostBudgetExceeded => "cost_budget_exceeded",
    }
}

fn map_route_telemetry(r: RouteTelemetryView) -> RouteTelemetryInfo {
    RouteTelemetryInfo {
        route_id: r.route_id,
        provider: r.provider,
        model: r.model,
        max_context_tokens: r.max_context_tokens,
        weight: r.weight,
        enabled: r.enabled,
        retained_episodes: r.retained_episodes as f64,
        pass_rate_bps: r.pass_rate_bps,
        mean_score_bps: r.mean_score_bps,
        circuit_state: map_circuit_state(r.circuit_state).to_owned(),
        consecutive_failures: r.consecutive_failures,
        p50_latency_us: r.p50_latency_us as f64,
        p95_latency_us: r.p95_latency_us as f64,
        mean_latency_us: r.mean_latency_us as f64,
    }
}

fn map_eval_row(row: EvalRouteLeaderboardRow) -> EvalLeaderboardRow {
    EvalLeaderboardRow {
        rank: row.rank as u32,
        route_id: row.route_id,
        provider: row.provider,
        model: row.model,
        cases_run: row.cases_run as f64,
        passed_cases: row.passed_cases as f64,
        pass_rate_bps: row.pass_rate_bps,
        mean_score_bps: row.mean_score_bps,
        p50_latency_us: row.p50_latency_us as f64,
        p95_latency_us: row.p95_latency_us as f64,
        total_tokens: row.total_tokens as f64,
        total_cost_micro_usd: row.total_cost_micro_usd as f64,
        total_cost_usd: row.total_cost_usd,
    }
}

fn map_eval_report(report: CoreEvalSuiteReport) -> EvalSuiteResult {
    EvalSuiteResult {
        suite_name: report.suite_name,
        task_group: report.task_group,
        session_id: report.session_id as f64,
        routes_evaluated: report.routes_evaluated as u32,
        cases_per_route: report.cases_per_route as u32,
        total_episodes: report.total_episodes as u32,
        winner_route_id: report.winner_route_id,
        leaderboard: report.leaderboard.into_iter().map(map_eval_row).collect(),
        optimizer_promoted: report.optimizer_promoted,
        active_policy_version: report.active_policy_version as f64,
        active_policy_version_str: report.active_policy_version.to_string(),
        spoor_confidentiality: policy_classification_str(report.spoor_trail.confidentiality)
            .to_owned(),
        spoor_integrity: report.spoor_trail.integrity.as_str().to_owned(),
        spoor_sources: spoor_sources_to_u32(&report.spoor_trail.sources),
        spoor_rises: report.spoor_rises,
        report_sha256: report.report_sha256,
    }
}

fn parse_verify_bundle(
    verify_json: Option<&str>,
    verifiers: Option<&[String]>,
) -> Result<(Vec<ValidatedName>, Vec<lupum::InlineVerifierSpec>)> {
    let (mut reg, inline) = match verify_json {
        Some(raw) => {
            parse_verify_rules_json(raw).map_err(|err| Error::new(Status::InvalidArg, err))?
        }
        None => (Vec::new(), Vec::new()),
    };
    for id in parse_verifiers(verifiers)? {
        if !reg.contains(&id) {
            reg.push(id);
        }
    }
    Ok((reg, inline))
}

struct ServerHandle {
    shutdown_tx: Option<oneshot::Sender<()>>,
    join_handle: Option<JoinHandle<std::io::Result<()>>>,
}

/// Running live HTTP/SSE `lupum` gateway server with graceful shutdown.
#[napi]
pub struct GatewayServer {
    address: SocketAddr,
    handle: Arc<Mutex<ServerHandle>>,
}

impl Drop for GatewayServer {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.handle.lock()
            && let Some(tx) = guard.shutdown_tx.take()
        {
            let _ = tx.send(());
        }
    }
}

#[napi]
impl GatewayServer {
    /// Bound `host:port` socket address.
    #[napi(getter)]
    pub fn address(&self) -> String {
        self.address.to_string()
    }

    /// Base HTTP URL (`http://<host>:<port>`).
    #[napi(getter)]
    pub fn url(&self) -> String {
        format!("http://{}", self.address)
    }

    /// Whether the server has not yet been shut down.
    #[napi(getter)]
    pub fn is_running(&self) -> bool {
        self.handle
            .lock()
            .map(|guard| guard.shutdown_tx.is_some())
            .unwrap_or(false)
    }

    /// Signals graceful shutdown and awaits server completion (idempotent).
    #[napi]
    pub async fn shutdown(&self) -> Result<()> {
        let (tx, join) = {
            let mut guard = self
                .handle
                .lock()
                .map_err(|_| Error::new(Status::GenericFailure, "server handle lock poisoned"))?;
            (guard.shutdown_tx.take(), guard.join_handle.take())
        };
        if let Some(tx) = tx {
            let _ = tx.send(());
        }
        if let Some(join) = join {
            match join.await {
                Ok(Ok(())) => Ok(()),
                Ok(Err(err)) => Err(Error::new(
                    Status::GenericFailure,
                    format!("gateway server failed: {err}"),
                )),
                Err(err) => Err(Error::new(
                    Status::GenericFailure,
                    format!("gateway server task aborted: {err}"),
                )),
            }
        } else {
            Ok(())
        }
    }
}

fn map_policy_history_record(r: lupum::PolicyHistoryRecord) -> PolicyHistoryEntry {
    PolicyHistoryEntry {
        version: r.version as f64,
        version_str: r.version.to_string(),
        committed_offset: r.committed_offset as f64,
        committed_offset_str: r.committed_offset.to_string(),
        reason: r.reason,
        prev_sha256: r.prev_sha256,
        entry_sha256: r.entry_sha256,
        targets: r
            .targets
            .into_iter()
            .map(|t| RouteInfo {
                route_id: t.route_id,
                provider: t.provider,
                model: t.model,
                max_context_tokens: t.max_context_tokens,
                cost_in_micro_usd_per_1k: t.cost_in_micro_usd_per_1k as f64,
                cost_in_micro_usd_per_1k_str: t.cost_in_micro_usd_per_1k.to_string(),
                cost_out_micro_usd_per_1k: t.cost_out_micro_usd_per_1k as f64,
                cost_out_micro_usd_per_1k_str: t.cost_out_micro_usd_per_1k.to_string(),
                weight: t.weight,
                enabled: t.enabled,
            })
            .collect(),
    }
}

/// Embedded `lupum` service pipeline with optional live HTTP/SSE server.
#[napi]
pub struct Gateway {
    pipeline: ServicePipeline,
    js_plugin_slots: Arc<Semaphore>,
}

impl Gateway {
    fn from_pipeline(pipeline: ServicePipeline) -> Self {
        Self {
            pipeline,
            js_plugin_slots: Arc::new(Semaphore::new(JS_PLUGIN_MAX_INFLIGHT)),
        }
    }
}

#[napi]
impl Gateway {
    /// Creates a ready-to-run local gateway with in-memory storage and deterministic local routes.
    #[napi(factory)]
    pub fn local_defaults() -> Result<Self> {
        let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default())
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(Self::from_pipeline(pipeline))
    }

    /// Parses a JSON gateway configuration string and builds a live `Gateway`.
    #[napi(factory)]
    pub fn from_config_json(config_json: String) -> Result<Self> {
        let cfg = GatewayFileConfig::from_json_slice(config_json.as_bytes())
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pipeline = cfg
            .build_pipeline()
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(Self::from_pipeline(pipeline))
    }

    /// Reads and validates a JSON gateway configuration file from `path` and builds a live `Gateway`.
    #[napi(factory)]
    pub fn from_config_file(path: String) -> Result<Self> {
        let cfg = GatewayFileConfig::from_file(Path::new(&path))
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let pipeline = cfg
            .build_pipeline()
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(Self::from_pipeline(pipeline))
    }

    /// Unified single-turn execution supporting `prompt` shorthand or explicit `messages`,
    /// composable `verifyJson` rules, USD/micro-USD cost ceilings, and optional idempotency IDs.
    #[napi]
    pub fn chat<'env>(
        &self,
        env: &'env Env,
        input: ChatInput,
    ) -> Result<PromiseRaw<'env, RoutedOutcome>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let prepared = (|| -> Result<_> {
                    let mut messages = Vec::new();
                    if let Some(sys) = input.system
                        && !sys.is_empty()
                    {
                        messages.push(ModelMessage::new(Role::System, sys));
                    }
                    if let Some(raw_msgs) = input.messages {
                        messages.extend(parse_messages(&raw_msgs)?);
                    }
                    if let Some(prompt) = input.prompt {
                        if prompt.is_empty() {
                            return Err(Error::new(Status::InvalidArg, "prompt must not be empty"));
                        }
                        messages.push(ModelMessage::new(Role::User, prompt));
                    }
                    if messages.is_empty() {
                        return Err(Error::new(
                            Status::InvalidArg,
                            "chat requires a non-empty `prompt` or `messages`",
                        ));
                    }
                    let hint_raw = input.model.as_deref().or(input.route_hint.as_deref());
                    let route_hint = match hint_raw {
                        Some(hint) => ServicePipeline::normalize_route_hint(hint)
                            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?,
                        None => None,
                    };
                    let max_cost_micro_usd = resolve_cost_ceiling(
                        input
                            .max_cost_micro_usd
                            .map(|v| parse_safe_u64(v, "maxCostMicroUsd"))
                            .transpose()?,
                        input.max_cost_usd,
                    )
                    .map_err(|err| Error::new(Status::InvalidArg, err))?;
                    let (selected_verifiers, inline_verifiers) = parse_verify_bundle(
                        input.verify_json.as_deref(),
                        input.verifiers.as_deref(),
                    )?;
                    let max_output_tokens = match input.max_tokens {
                        Some(v) => parse_u32(v, "maxTokens")?,
                        None => 1_024,
                    };
                    let task_group = input
                        .task_group
                        .as_deref()
                        .map(|g| parse_name(g, "taskGroup"))
                        .transpose()?;
                    let options = CompletionOptions {
                        temperature: input.temperature,
                        top_p: input.top_p,
                        ..CompletionOptions::default()
                    };
                    options
                        .validate()
                        .map_err(|err| Error::new(Status::InvalidArg, err))?;
                    let spoor_floor = parse_spoor_floor(input.spoor_floor)?;
                    let session = match input.session_id {
                        Some(v) => SessionId(parse_safe_u64(v, "sessionId")?),
                        None => pipeline.allocate_session_id(),
                    };
                    let (request_id, req_lease) = match input.request_id {
                        Some(v) => (RequestId(parse_safe_u64(v, "requestId")?), None),
                        None => {
                            let lease = pipeline
                                .allocate_single_lease(session)
                                .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
                            let id = lease.id();
                            (id, Some(lease))
                        }
                    };
                    let routing_seed = match input.routing_seed {
                        Some(v) => parse_safe_u64(v, "routingSeed")?,
                        None => pipeline.default_routing_seed(session, request_id),
                    };
                    let request = ChatRequest {
                        session,
                        request_id,
                        route_hint,
                        messages,
                        max_output_tokens,
                        max_cost_micro_usd,
                        routing_seed,
                        task_group,
                        prompt_tokens_upper_bound: None,
                    };
                    Ok((
                        request,
                        req_lease,
                        selected_verifiers,
                        inline_verifiers,
                        options,
                        spoor_floor,
                    ))
                })();
                let (
                    request,
                    req_lease,
                    selected_verifiers,
                    inline_verifiers,
                    options,
                    spoor_floor,
                ) = match prepared {
                    Ok(v) => v,
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline
                    .execute_message_with_options_leased_with_spoor(
                        request,
                        req_lease.as_ref(),
                        &selected_verifiers,
                        &inline_verifiers,
                        &options,
                        None,
                        spoor_floor,
                    )
                    .await
                {
                    Ok((outcome, _)) => TsPipelineOutcome::Ok(outcome),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_outcome,
        )
    }

    /// Drives a lease-fenced closed-loop autopilot session (auto-allocates IDs when omitted).
    #[napi]
    pub fn autopilot<'env>(
        &self,
        env: &'env Env,
        input: AutopilotInput,
    ) -> Result<PromiseRaw<'env, AutopilotRunReport>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let req = match (|| -> Result<AutopilotRunRequest> {
                    let def = AutopilotConfig::default();
                    let session = match input.session_id {
                        Some(v) => SessionId(parse_exact_u64(v, "sessionId")?),
                        None => pipeline.allocate_session_id(),
                    };
                    let first_request_id = input
                        .first_request_id
                        .map(|v| parse_exact_u64(v, "firstRequestId").map(RequestId))
                        .transpose()?;
                    let hint_raw = input.model.as_deref().or(input.route_hint.as_deref());
                    let route_hint = match hint_raw {
                        Some(hint) => ServicePipeline::normalize_route_hint(hint)
                            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?,
                        None => None,
                    };
                    let max_total_cost_micro_usd = resolve_cost_ceiling(
                        input
                            .max_total_cost_micro_usd
                            .map(|v| parse_safe_u64(v, "maxTotalCostMicroUsd"))
                            .transpose()?,
                        input.max_cost_usd,
                    )
                    .map_err(|err| Error::new(Status::InvalidArg, err))?
                    .unwrap_or(def.max_total_cost_micro_usd);
                    Ok(AutopilotRunRequest {
                        session,
                        first_request_id,
                        goal: input.goal,
                        route_hint,
                        task_group: input
                            .task_group
                            .as_deref()
                            .map(|g| parse_name(g, "taskGroup"))
                            .transpose()?,
                        selected_verifiers: parse_verifiers(input.verifiers.as_deref())?,
                        config: AutopilotConfig {
                            max_turns: match input.max_turns {
                                Some(v) => parse_u32(v, "maxTurns")?,
                                None => def.max_turns,
                            },
                            max_total_tokens: match input.max_total_tokens {
                                Some(v) => parse_safe_u64(v, "maxTotalTokens")?,
                                None => def.max_total_tokens,
                            },
                            max_total_cost_micro_usd,
                            max_consecutive_failures: match input.max_consecutive_failures {
                                Some(v) => parse_u32(v, "maxConsecutiveFailures")?,
                                None => def.max_consecutive_failures,
                            },
                            max_output_tokens_per_turn: match input.max_output_tokens_per_turn {
                                Some(v) => parse_u32(v, "maxOutputTokensPerTurn")?,
                                None => def.max_output_tokens_per_turn,
                            },
                            work_budget: def.work_budget,
                        },
                        spoor_floor: parse_spoor_floor(input.spoor_floor)?,
                    })
                })() {
                    Ok(req) => req,
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline.run_autopilot(req).await {
                    Ok(report) => TsPipelineOutcome::Ok(report),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_autopilot_report,
        )
    }

    /// Runs a concurrent multi-sample RLVR rollout cohort and returns the ranked report.
    #[napi]
    pub fn rollouts<'env>(
        &self,
        env: &'env Env,
        input: RolloutInput,
    ) -> Result<PromiseRaw<'env, RolloutCohortReport>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let req = match (|| -> Result<RolloutCohortRequest> {
                    let mut messages = Vec::new();
                    if let Some(sys) = input.system
                        && !sys.is_empty()
                    {
                        messages.push(ModelMessage::new(Role::System, sys));
                    }
                    if let Some(raw_msgs) = input.messages {
                        messages.extend(parse_messages(&raw_msgs)?);
                    }
                    if let Some(prompt) = input.prompt {
                        messages.push(ModelMessage::new(Role::User, prompt));
                    }
                    if messages.is_empty() {
                        return Err(Error::new(
                            Status::InvalidArg,
                            "rollouts requires a non-empty `prompt` or `messages`",
                        ));
                    }
                    let (selected_verifiers, inline_verifiers) = parse_verify_bundle(
                        input.verify_json.as_deref(),
                        input.verifiers.as_deref(),
                    )?;
                    let max_cost_micro_usd = resolve_cost_ceiling(
                        input
                            .max_cost_micro_usd
                            .map(|v| parse_safe_u64(v, "maxCostMicroUsd"))
                            .transpose()?,
                        input.max_cost_usd,
                    )
                    .map_err(|err| Error::new(Status::InvalidArg, err))?;
                    Ok(RolloutCohortRequest {
                        session: None,
                        messages,
                        samples: match input.samples {
                            Some(v) => parse_u32(v, "samples")?,
                            None => 4,
                        },
                        routes: input.routes.unwrap_or_default(),
                        task_group: input
                            .task_group
                            .as_deref()
                            .map(|g| parse_name(g, "taskGroup"))
                            .transpose()?,
                        selected_verifiers,
                        inline_verifiers,
                        max_output_tokens: match input.max_tokens {
                            Some(v) => parse_u32(v, "maxTokens")?,
                            None => 1_024,
                        },
                        max_cost_micro_usd,
                        base_seed: 0,
                        concurrency: match input.concurrency {
                            Some(v) => parse_usize(v, "concurrency")?,
                            None => 4,
                        },
                        auto_promote: input.auto_promote.unwrap_or(false),
                        expected_policy_version: input
                            .expected_policy_version
                            .map(|v| parse_exact_u64(v, "expectedPolicyVersion"))
                            .transpose()?,
                        spoor_floor: parse_spoor_floor(input.spoor_floor)?,
                    })
                })() {
                    Ok(req) => req,
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline.run_rollouts(req).await {
                    Ok(report) => TsPipelineOutcome::Ok(report),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_rollout_report,
        )
    }

    /// Returns the exact base-10 decimal string of the active 64-bit routing policy version.
    #[napi]
    pub fn policy_version_str(&self) -> String {
        self.pipeline
            .routing_policy_snapshot()
            .version
            .get()
            .to_string()
    }

    /// Atomically updates an existing route and returns the committed hash-chained policy
    /// history receipt (including exact decimal `versionStr` for versions above `2^53`).
    #[napi]
    pub fn update_route(
        &self,
        route_id: String,
        patch: RoutePatchInput,
    ) -> Result<PolicyHistoryEntry> {
        let core_patch = RoutePatch {
            weight: patch.weight.map(|v| parse_u32(v, "weight")).transpose()?,
            enabled: patch.enabled,
            max_context_tokens: patch
                .max_context_tokens
                .map(|v| parse_u32(v, "maxContextTokens"))
                .transpose()?,
            cost_in_micro_usd_per_1k: patch
                .cost_in_micro_usd_per_1k
                .map(|v| parse_safe_u64(v, "costInMicroUsdPer1k"))
                .transpose()?,
            cost_out_micro_usd_per_1k: patch
                .cost_out_micro_usd_per_1k
                .map(|v| parse_safe_u64(v, "costOutMicroUsdPer1k"))
                .transpose()?,
            reason: patch.reason,
            expected_policy_version: patch
                .expected_policy_version
                .map(|v| parse_exact_u64(v, "expectedPolicyVersion"))
                .transpose()?,
        };
        let rec = self
            .pipeline
            .update_route(&route_id, core_patch)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(map_policy_history_record(rec))
    }

    /// Rolls the active routing policy back to `targetVersion` and returns the committed
    /// hash-chained policy history receipt (including exact decimal `versionStr`).
    #[napi]
    pub fn rollback_policy(
        &self,
        target_version: Either<f64, String>,
        expected_policy_version: Option<Either<f64, String>>,
    ) -> Result<PolicyHistoryEntry> {
        let target = parse_exact_u64(target_version, "targetVersion")?;
        let expected = expected_policy_version
            .map(|v| parse_exact_u64(v, "expectedPolicyVersion"))
            .transpose()?;
        let rec = self
            .pipeline
            .rollback_policy_checked(target, expected)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(map_policy_history_record(rec))
    }

    /// Returns the hash-chained policy history entries in chronological order.
    #[napi]
    pub fn policy_history(&self) -> Vec<PolicyHistoryEntry> {
        self.pipeline
            .policy_history()
            .into_iter()
            .map(map_policy_history_record)
            .collect()
    }

    /// Cooperatively cancels an actively running autopilot session.
    #[napi]
    pub fn cancel_autopilot(&self, session_id: Either<f64, String>) -> Result<bool> {
        let sid = SessionId(parse_exact_u64(session_id, "sessionId")?);
        Ok(self.pipeline.cancel_autopilot(sid))
    }

    /// Lists retained autopilot sessions awaiting billing reconciliation or delayed resume.
    #[napi]
    pub fn list_pending_billing_sessions(&self) -> Vec<PendingBillingSessionInfo> {
        self.pipeline
            .list_pending_billing_sessions()
            .into_iter()
            .map(map_pending_billing_session)
            .collect()
    }

    /// Reconciles provider-measured spend for a retained autopilot attempt and optionally resumes.
    #[napi]
    pub fn reconcile_autopilot_spend<'env>(
        &self,
        env: &'env Env,
        input: AutopilotReconcileInput,
    ) -> Result<PromiseRaw<'env, AutopilotReconcileResult>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let prepared = (|| -> Result<_> {
                    let session = SessionId(parse_exact_u64(input.session_id, "sessionId")?);
                    let request_id = RequestId(parse_exact_u64(input.request_id, "requestId")?);
                    let measured_tokens =
                        parse_exact_u128(input.measured_tokens, "measuredTokens")?;
                    let measured_cost =
                        parse_exact_u64(input.measured_cost_micro_usd, "measuredCostMicroUsd")?;
                    Ok((
                        session,
                        request_id,
                        input.attempt_id,
                        measured_tokens,
                        measured_cost,
                        input.resume.unwrap_or(false),
                    ))
                })();
                let (session, request_id, attempt_id, measured_tokens, measured_cost, resume) =
                    match prepared {
                        Ok(v) => v,
                        Err(err) => return TsPipelineOutcome::Validation(err),
                    };
                match pipeline
                    .reconcile_autopilot_spend_with_resume(
                        session,
                        request_id,
                        &attempt_id,
                        measured_tokens,
                        measured_cost,
                        resume,
                    )
                    .await
                {
                    Ok(outcome) => TsPipelineOutcome::Ok(outcome),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_reconcile_outcome,
        )
    }

    /// Resumes a retained autopilot session whose pending billing has settled into `ready` state.
    #[napi]
    pub fn resume_autopilot<'env>(
        &self,
        env: &'env Env,
        session_id: Either<f64, String>,
    ) -> Result<PromiseRaw<'env, AutopilotRunReport>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let session = match parse_exact_u64(session_id, "sessionId") {
                    Ok(id) => SessionId(id),
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline.resume_autopilot(session).await {
                    Ok(report) => TsPipelineOutcome::Ok(report),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_autopilot_report,
        )
    }

    /// Lists all registered default and opt-in RLVR verifiers.
    #[napi]
    pub fn list_verifiers(&self) -> Vec<VerifierInfo> {
        self.pipeline
            .list_verifiers()
            .into_iter()
            .map(|d| VerifierInfo {
                id: d.id,
                default_enabled: d.default_enabled,
            })
            .collect()
    }

    /// Lists all built-in and custom registered agent tools.
    #[napi]
    pub fn tools(&self) -> Vec<ToolInfo> {
        self.pipeline
            .list_tools()
            .into_iter()
            .map(|d| ToolInfo {
                name: d.name,
                description: d.description,
                builtin: d.builtin,
            })
            .collect()
    }

    /// Lists all registered capability-gated `lupum-plugin` manifests and active host license policy.
    #[napi]
    pub fn plugins(&self) -> PluginListInfo {
        let (license_policy_mode, allowed_licenses) = match self.pipeline.plugin_license_policy() {
            LicensePolicy::AllowAll => ("allow_all".to_owned(), Vec::new()),
            LicensePolicy::AllowOnly(set) => (
                "allow_only".to_owned(),
                set.into_iter()
                    .map(|lic| plugin_license_str(lic).to_owned())
                    .collect(),
            ),
        };
        let plugins: Vec<PluginManifestInfo> = self
            .pipeline
            .list_plugins()
            .into_iter()
            .map(|m| PluginManifestInfo {
                abi_version: m.abi_version,
                plugin_id: m.plugin_id.as_str().to_owned(),
                version: m.version.as_str().to_owned(),
                license: plugin_license_str(m.license).to_owned(),
                operations: m
                    .operations
                    .into_iter()
                    .map(|op| op.as_str().to_owned())
                    .collect(),
                max_payload_bytes: u32::try_from(m.max_payload_bytes).unwrap_or(u32::MAX),
                max_data_classification: policy_classification_str(m.max_data_classification)
                    .to_owned(),
            })
            .collect();
        let count = u32::try_from(plugins.len()).unwrap_or(u32::MAX);
        PluginListInfo {
            license_policy_mode,
            allowed_licenses,
            count,
            plugins,
        }
    }

    /// Registers a JavaScript callback as a capability-gated `lupum-plugin`.
    ///
    /// Uses a gateway-wide bounded admission pool (`16` shared permits across all registered JS
    /// plugins) and a weak `ThreadsafeFunction` so registering a plugin never prevents Node.js
    /// from exiting cleanly, queued calls that expire before running skip invoking user
    /// JavaScript, running callbacks that exceed their timeout retain their shared permit until
    /// completion, and every invocation is admitted and sanitized by `wolves`/`beowulf`.
    #[napi(strict)]
    pub fn register_plugin(
        &self,
        env: Env,
        manifest: PluginManifestInput,
        handler: Function<'_, FnArgs<(String, String, bool)>, String>,
    ) -> Result<()> {
        let plugin_id = PluginId::new(&manifest.plugin_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let version = PluginVersion::new(&manifest.version)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let license = parse_plugin_license(&manifest.license)?;
        let mut operations = BTreeSet::new();
        for op in manifest.operations {
            let parsed = OperationName::new(&op)
                .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
            operations.insert(parsed);
        }
        let requested_capabilities = match manifest.requested_capabilities {
            Some(list) => {
                let mut caps = CapabilitySet::EMPTY;
                for raw in list {
                    caps = caps.with(parse_capability_atom(&raw)?);
                }
                caps
            }
            None => CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]),
        };
        let max_data_classification = match manifest.max_data_classification.as_deref() {
            Some(raw) => parse_policy_classification(raw)?,
            None => PolicyDataClassification::Internal,
        };
        let max_payload_bytes = match manifest.max_payload_bytes {
            Some(v) => {
                let n = parse_safe_u64(v, "maxPayloadBytes")?;
                usize::try_from(n).map_err(|_| {
                    Error::new(Status::InvalidArg, "maxPayloadBytes exceeds usize ceiling")
                })?
            }
            None => 65_536,
        };
        let max_tool_calls = manifest
            .max_tool_calls
            .map(|v| parse_safe_u16(v, "maxToolCalls"))
            .transpose()?;
        let callback_timeout_ms = match manifest.callback_timeout_ms {
            Some(v) => {
                let n = parse_safe_u64(v, "callbackTimeoutMs")?;
                if n == 0 || n > MAX_JS_PLUGIN_TIMEOUT_MS {
                    return Err(Error::new(
                        Status::InvalidArg,
                        format!("callbackTimeoutMs must be within 1..={MAX_JS_PLUGIN_TIMEOUT_MS}"),
                    ));
                }
                n
            }
            None => DEFAULT_JS_PLUGIN_TIMEOUT_MS,
        };
        let parsed_manifest = PluginManifest {
            abi_version: manifest
                .abi_version
                .unwrap_or_else(|| PLUGIN_ABI_VERSION.to_owned()),
            plugin_id,
            version,
            license,
            requested_capabilities,
            max_data_classification,
            operations,
            max_payload_bytes,
            budget: BudgetCeiling {
                max_cost_micro_usd: None,
                max_tokens: None,
                max_tool_calls,
            },
        };
        let noop: Function<'_, (), ()> =
            env.create_function_from_closure("__lupum_plugin_noop", |_| Ok(()))?;
        let handler_ref: Arc<Mutex<Option<JsHandlerRef>>> =
            Arc::new(Mutex::new(Some(handler.create_ref()?)));
        let cb_handler_ref = Arc::clone(&handler_ref);
        let callback: JsPluginCallback = noop
            .build_threadsafe_function::<JsPluginCall>()
            .weak::<true>()
            .max_queue_size::<JS_PLUGIN_MAX_INFLIGHT>()
            .build_callback(move |ctx| {
                let JsPluginCall {
                    op,
                    args,
                    egress,
                    state,
                    tx,
                    _slot,
                } = ctx.value;
                if state
                    .compare_exchange(
                        JS_CALL_QUEUED,
                        JS_CALL_RUNNING,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    )
                    .is_err()
                {
                    drop(_slot);
                    let _ = tx.send(Err(PluginExecutionError::ResourceExhausted));
                    return Ok(());
                }
                let borrowed = cb_handler_ref
                    .lock()
                    .ok()
                    .and_then(|guard| guard.as_ref().map(|r| r.borrow_back(&ctx.env)));
                let outcome = match borrowed {
                    Some(Ok(func)) => func
                        .call(FnArgs::from((op, args, egress)))
                        .map_err(|_| PluginExecutionError::ComputationFailed),
                    Some(Err(_)) | None => Err(PluginExecutionError::InternalError),
                };
                drop(_slot);
                let _ = tx.send(outcome);
                Ok(())
            })?;
        let inflight_slots = Arc::clone(&self.js_plugin_slots);
        let callback_timeout = Duration::from_millis(callback_timeout_ms);
        self.pipeline
            .register_plugin(parsed_manifest, move |registration| {
                Box::new(JsCapabilityPlugin {
                    registration,
                    callback,
                    handler_ref,
                    inflight_slots,
                    callback_timeout,
                })
            })
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))
    }

    /// Removes one registered plugin by identifier and deterministically releases its JS handler.
    #[napi]
    pub fn unregister_plugin(&self, plugin_id: String) -> Result<bool> {
        let parsed_id = PluginId::new(&plugin_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(self.pipeline.unregister_plugin(&parsed_id))
    }

    /// Removes all registered plugins from this gateway and releases their JS handler references.
    #[napi]
    pub fn clear_plugins(&self) -> u32 {
        u32::try_from(self.pipeline.clear_plugins()).unwrap_or(u32::MAX)
    }

    /// Deterministically releases all registered JS plugin handlers so cyclic closures can be freed.
    #[napi]
    pub fn close(&self) -> u32 {
        self.clear_plugins()
    }

    /// Invokes a registered capability-gated plugin through attenuated `wolves`/`beowulf`
    /// enforcement and returns the sanitized JSON payload and security reports.
    #[napi]
    pub async fn invoke_plugin(
        &self,
        plugin_id: String,
        operation: String,
        payload_json: Option<String>,
        options: Option<PluginInvokeOptions>,
    ) -> Result<PluginInvokeResult> {
        let parsed_id = PluginId::new(&plugin_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let parsed_op = OperationName::new(&operation)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        let opts = options.unwrap_or(PluginInvokeOptions {
            classification: None,
            is_external_egress: None,
            prior_calls: None,
        });
        let classification = match opts.classification.as_deref() {
            None => PolicyDataClassification::Internal,
            Some(raw) => parse_policy_classification(raw)?,
        };
        let prior_calls = match opts.prior_calls {
            Some(v) => parse_safe_u16(v, "priorCalls")?,
            None => 0,
        };
        let req = PluginInvokeRequest {
            plugin_id: parsed_id,
            operation: parsed_op,
            payload_json: payload_json.unwrap_or_else(|| "{}".to_owned()),
            classification,
            is_external_egress: opts.is_external_egress.unwrap_or(false),
            prior_calls,
        };
        let out = self
            .pipeline
            .invoke_plugin_async(req)
            .await
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(PluginInvokeResult {
            payload_json: out.payload_json,
            input_redactions: u32::try_from(out.input_redactions).unwrap_or(u32::MAX),
            output_redactions: u32::try_from(out.output_redactions).unwrap_or(u32::MAX),
            input_security: PluginSecuritySummary {
                blocked: out.input_security.blocked,
                total_findings: u32::try_from(out.input_security.total_findings)
                    .unwrap_or(u32::MAX),
                total_redactions: u32::try_from(out.input_security.total_redactions)
                    .unwrap_or(u32::MAX),
                scan_truncated: out.input_security.scan_truncated,
            },
            output_security: PluginSecuritySummary {
                blocked: out.output_security.blocked,
                total_findings: u32::try_from(out.output_security.total_findings)
                    .unwrap_or(u32::MAX),
                total_redactions: u32::try_from(out.output_security.total_redactions)
                    .unwrap_or(u32::MAX),
                scan_truncated: out.output_security.scan_truncated,
            },
            is_external_egress: out.is_external_egress,
        })
    }

    /// Lists active routes with live RLVR telemetry, circuit breaker states, and latency percentiles.
    #[napi]
    pub fn routes(&self) -> Vec<RouteTelemetryInfo> {
        self.pipeline
            .list_routes_with_telemetry()
            .into_iter()
            .map(map_route_telemetry)
            .collect()
    }

    /// Computes live cost, token, pass-rate, latency, and circuit-health analytics.
    #[napi]
    pub fn analytics(
        &self,
        task_group: Option<String>,
        session_id: Option<f64>,
    ) -> Result<AnalyticsSummary> {
        let sid = session_id
            .map(|v| parse_safe_u64(v, "sessionId"))
            .transpose()?;
        let snap = self.pipeline.analytics_snapshot(task_group.as_deref(), sid);
        Ok(AnalyticsSummary {
            policy_version: snap.policy_version as f64,
            policy_version_str: snap.policy_version.to_string(),
            total_episodes: snap.total_episodes as f64,
            verified_passes: snap.verified_passes as f64,
            pass_rate_bps: snap.pass_rate_bps,
            mean_score_bps: snap.mean_score_bps,
            prompt_tokens: snap.prompt_tokens as f64,
            completion_tokens: snap.completion_tokens as f64,
            total_tokens: snap.total_tokens as f64,
            total_cost_micro_usd: snap.total_cost_micro_usd as f64,
            total_cost_usd: snap.total_cost_usd,
            p50_latency_us: snap.p50_latency_us as f64,
            p95_latency_us: snap.p95_latency_us as f64,
            mean_latency_us: snap.mean_latency_us as f64,
            circuits: snap
                .circuit_health
                .routes
                .into_iter()
                .map(map_route_circuit)
                .collect(),
        })
    }

    /// Resets a route's adaptive circuit breaker back to `closed`.
    #[napi]
    pub fn reset_route_circuit(&self, route_id: String) -> Result<RouteCircuitInfo> {
        let status = self
            .pipeline
            .reset_route_circuit(&route_id)
            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?;
        Ok(map_route_circuit(status))
    }

    /// Executes a bounded, Wolfgang-guarded multi-step tool-using agent loop.
    #[napi]
    pub fn agent<'env>(
        &self,
        env: &'env Env,
        input: AgentRunInput,
    ) -> Result<PromiseRaw<'env, AgentRunResult>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let req = match (|| -> Result<AgentRunRequest> {
                    let route_hint = match input.route_hint.as_deref() {
                        Some(hint) => ServicePipeline::normalize_route_hint(hint)
                            .map_err(|err| Error::new(Status::InvalidArg, err.to_string()))?,
                        None => None,
                    };
                    Ok(AgentRunRequest {
                        session: None,
                        goal: input.goal,
                        system_prompt: input.system,
                        initial_messages: Vec::new(),
                        route_hint,
                        task_group: input
                            .task_group
                            .as_deref()
                            .map(|g| parse_name(g, "taskGroup"))
                            .transpose()?,
                        selected_verifiers: parse_verifiers(input.verifiers.as_deref())?,
                        inline_verifiers: Vec::new(),
                        allowed_tools: input.allowed_tools,
                        max_steps: match input.max_steps {
                            Some(v) => parse_u32(v, "maxSteps")?,
                            None => DEFAULT_AGENT_MAX_STEPS,
                        },
                        max_tool_calls: match input.max_tool_calls {
                            Some(v) => parse_u32(v, "maxToolCalls")?,
                            None => DEFAULT_AGENT_MAX_TOOL_CALLS,
                        },
                        max_output_tokens: match input.max_output_tokens {
                            Some(v) => parse_u32(v, "maxOutputTokens")?,
                            None => 1_024,
                        },
                        max_cost_micro_usd: input
                            .max_cost_micro_usd
                            .map(|v| parse_safe_u64(v, "maxCostMicroUsd"))
                            .transpose()?,
                        temperature: None,
                        top_p: None,
                        routing_seed: 1,
                        spoor_floor: parse_spoor_floor(input.spoor_floor)?,
                        tool_clearances: std::collections::BTreeMap::new(),
                        allow_external_egress: false,
                    })
                })() {
                    Ok(req) => req,
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline.run_agent(req).await {
                    Ok(report) => TsPipelineOutcome::Ok(report),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            |report| AgentRunResult {
                session_id: report.session_id as f64,
                task_group: report.task_group,
                status: report.status,
                halt_reason: map_agent_halt_reason(report.halt_reason).to_owned(),
                steps_executed: report.steps_executed,
                total_tool_calls: report.total_tool_calls,
                total_tokens: report.total_tokens as f64,
                total_cost_micro_usd: report.total_cost_micro_usd as f64,
                final_reply: report.final_reply,
                final_verified_pass: report.final_verified_pass,
                spoor_confidentiality: policy_classification_str(
                    report.spoor_trail.confidentiality,
                )
                .to_owned(),
                spoor_integrity: report.spoor_trail.integrity.as_str().to_owned(),
                spoor_sources: spoor_sources_to_u32(&report.spoor_trail.sources),
                spoor_rises: report.spoor_rises,
                trace_sha256: report.trace_sha256,
            },
        )
    }

    /// Runs a multi-route RLVR benchmark suite and returns the certified leaderboard.
    #[napi]
    pub fn eval<'env>(
        &self,
        env: &'env Env,
        input: EvalSuiteInput,
    ) -> Result<PromiseRaw<'env, EvalSuiteResult>> {
        let pipeline = self.pipeline.clone();
        spawn_pipeline_promise(
            env,
            async move {
                let req = match (|| -> Result<EvalSuiteRequest> {
                    let suite_verify = match input.verify_json.as_deref() {
                        Some(raw) => {
                            let (reg, inl) = parse_verify_rules_json(raw)
                                .map_err(|e| Error::new(Status::InvalidArg, e))?;
                            let mut rules = Vec::with_capacity(reg.len() + inl.len());
                            for id in reg {
                                rules.push(lupum::VerifyRule::Registered(id.as_str().to_owned()));
                            }
                            for spec in inl {
                                rules.push(lupum::VerifyRule::Inline(spec));
                            }
                            rules
                        }
                        None => Vec::new(),
                    };
                    let mut cases = Vec::with_capacity(input.cases.len());
                    for c in input.cases {
                        let verify = match c.verify_json.as_deref() {
                            Some(raw) => {
                                let (reg, inl) = parse_verify_rules_json(raw)
                                    .map_err(|e| Error::new(Status::InvalidArg, e))?;
                                let mut rules = Vec::with_capacity(reg.len() + inl.len());
                                for id in reg {
                                    rules.push(lupum::VerifyRule::Registered(
                                        id.as_str().to_owned(),
                                    ));
                                }
                                for spec in inl {
                                    rules.push(lupum::VerifyRule::Inline(spec));
                                }
                                rules
                            }
                            None => Vec::new(),
                        };
                        let messages = c
                            .messages
                            .unwrap_or_default()
                            .into_iter()
                            .map(|m| EvalMessage {
                                role: m.role,
                                content: m.content,
                            })
                            .collect();
                        cases.push(EvalCase {
                            id: c.id,
                            system: c.system,
                            prompt: c.prompt,
                            messages,
                            verify,
                            max_output_tokens: c
                                .max_tokens
                                .map(|v| parse_u32(v, "maxTokens"))
                                .transpose()?,
                            max_cost_micro_usd: None,
                            max_cost_usd: c.max_cost_usd,
                            spoor_floor: parse_spoor_floor(c.spoor_floor)?
                                .map(AgentSpoorSnapshot::from_spoor),
                        });
                    }
                    let suite_spoor =
                        parse_spoor_floor(input.spoor_floor)?.map(AgentSpoorSnapshot::from_spoor);
                    Ok(EvalSuiteRequest {
                        suite_name: input.suite_name,
                        routes: input.routes.unwrap_or_default(),
                        cases,
                        verify: suite_verify,
                        max_output_tokens: match input.max_tokens {
                            Some(v) => parse_u32(v, "maxTokens")?,
                            None => 1_024,
                        },
                        max_cost_micro_usd: None,
                        max_cost_usd: input.max_cost_usd,
                        concurrency: match input.concurrency {
                            Some(v) => parse_usize(v, "concurrency")?,
                            None => 4,
                        },
                        seed: 1,
                        auto_promote: input.auto_promote.unwrap_or(false),
                        expected_policy_version: input
                            .expected_policy_version
                            .map(|v| parse_exact_u64(v, "expectedPolicyVersion"))
                            .transpose()?,
                        spoor_floor: suite_spoor,
                    })
                })() {
                    Ok(req) => req,
                    Err(err) => return TsPipelineOutcome::Validation(err),
                };
                match pipeline.run_eval(req).await {
                    Ok(report) => TsPipelineOutcome::Ok(report),
                    Err(err) => TsPipelineOutcome::Pipeline(err),
                }
            },
            map_eval_report,
        )
    }

    /// Dispatches one Model Context Protocol (MCP) JSON-RPC 2.0 request string in-process.
    #[napi]
    pub async fn mcp(&self, request_json: String) -> String {
        let pipeline = self.pipeline.clone();
        handle_mcp_json(&pipeline, &request_json).await
    }

    /// Fetches one retained episode by exact `episodeId`, or `null` if not retained.
    #[napi]
    pub fn get_episode(&self, episode_id: f64) -> Result<Option<EpisodeRecord>> {
        let id = parse_safe_u64(episode_id, "episodeId")?;
        Ok(self
            .pipeline
            .get_episode_with_spoor(id)
            .map(|(ep, spoor)| map_episode(&ep, spoor.as_ref())))
    }

    /// Evaluates retained episodes and optionally promotes an approved routing policy update.
    ///
    /// Optionally enforces optimistic concurrency via `expectedPolicyVersion`.
    #[napi]
    pub fn evaluate_optimizer(
        &self,
        apply: Option<bool>,
        expected_policy_version: Option<Either<f64, String>>,
    ) -> Result<OptimizerEvaluation> {
        let expected = expected_policy_version
            .map(|v| parse_exact_u64(v, "expectedPolicyVersion"))
            .transpose()?;
        let eval = self
            .pipeline
            .evaluate_optimizer_checked(apply.unwrap_or(false), expected)
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(map_optimizer_eval(eval))
    }

    /// Returns up to `limit` most recent retained episodes (defaults to `100`).
    #[napi]
    pub fn list_episodes(&self, limit: Option<f64>) -> Result<Vec<EpisodeRecord>> {
        let limit = match limit {
            Some(v) => parse_usize(v, "limit")?,
            None => 100,
        };
        Ok(self
            .pipeline
            .list_episodes_with_spoor(limit)
            .into_iter()
            .map(|(ep, spoor)| map_episode(&ep, spoor.as_ref()))
            .collect())
    }

    /// Reclaims durable log records strictly below `upToOffset` after checkpoint validation.
    #[napi]
    pub async fn compact_storage_below(&self, up_to_offset: f64) -> Result<u32> {
        let offset = Offset(parse_safe_u64(up_to_offset, "upToOffset")?);
        let pipeline = self.pipeline.clone();
        let reclaimed = pipeline
            .compact_storage_below(offset)
            .await
            .map_err(|err| Error::new(Status::GenericFailure, err.to_string()))?;
        Ok(reclaimed as u32)
    }

    /// Captures a live monitoring snapshot of partition, routing, and episode metrics.
    #[napi]
    pub async fn metrics(&self) -> Result<GatewayMetrics> {
        let pipeline = self.pipeline.clone();
        let snap = pipeline.metrics_snapshot().await;
        Ok(map_metrics(snap))
    }

    /// Starts the live HTTP/SSE gateway server bound to `bind` (defaults to `"127.0.0.1:0"`).
    #[napi]
    pub async fn start_server(&self, bind: Option<String>) -> Result<GatewayServer> {
        let bind_str = bind.as_deref().unwrap_or("127.0.0.1:0");
        let bind_addr: SocketAddr = bind_str.parse().map_err(|err| {
            Error::new(
                Status::InvalidArg,
                format!("invalid bind address {bind_str:?}: {err}"),
            )
        })?;
        let listener = TcpListener::bind(bind_addr).await.map_err(|err| {
            Error::new(
                Status::GenericFailure,
                format!("failed to bind {bind_addr}: {err}"),
            )
        })?;
        let local_addr = listener.local_addr().map_err(|err| {
            Error::new(
                Status::GenericFailure,
                format!("failed to read local bind address: {err}"),
            )
        })?;
        let (tx, rx) = oneshot::channel::<()>();
        let pipeline = self.pipeline.clone();
        let router = build_router(pipeline.clone());
        let join_handle = tokio::spawn(async move {
            axum::serve(listener, router)
                .with_graceful_shutdown(async move {
                    let _ = rx.await;
                })
                .await?;
            pipeline.finish_r2_changes().await;
            Ok(())
        });
        Ok(GatewayServer {
            address: local_addr,
            handle: Arc::new(Mutex::new(ServerHandle {
                shutdown_tx: Some(tx),
                join_handle: Some(join_handle),
            })),
        })
    }
}
