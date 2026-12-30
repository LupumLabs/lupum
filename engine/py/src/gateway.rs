//! In-process `lupum` gateway pipeline and live Axum HTTP/SSE server (`lupum` top level).

use std::{
    collections::BTreeMap,
    net::SocketAddr,
    path::Path,
    sync::{Arc, Mutex},
    time::Duration,
};

use lupum::{
    AgentRunRequest, AutopilotReconcileWithResumeReport as CoreAutopilotReconcileOutcome,
    AutopilotRunReport as CoreAutopilotRunReport, AutopilotRunRequest, CapabilityPlugin,
    CompletionOptions, DEFAULT_AGENT_MAX_STEPS, DEFAULT_AGENT_MAX_TOOL_CALLS, EvalSuiteRequest,
    GatewayConfig, GatewayFileConfig, GatewayMetricsSnapshot, LicensePolicy, McpRequest,
    OperationName, OptimizerEvaluation as CoreOptimizerEvaluation, PLUGIN_ABI_VERSION,
    PendingBillingSessionView as CorePendingBillingSessionView, PipelineError,
    PluginExecutionError, PluginId, PluginInvocationPermit, PluginInvokeRequest, PluginManifest,
    PolicyDataClassification, RegistrationHandle, RolloutCohortReport as CoreRolloutCohortReport,
    RolloutCohortRequest, RoutePatch, RoutedOutcome as CoreRoutedOutcome, ServicePipeline,
    VerifyRule, build_router, handle_mcp_request,
    loopem::{AutopilotConfig, AutopilotState},
    loup::{ChatRequest, ModelMessage, Offset, RequestId, Role, SessionId, ValidatedName},
    lupo::PromotionGate,
    resolve_cost_ceiling, split_verify_rules,
    wolves::{Integrity, SourceId, SourceSet, Spoor},
};
use pyo3::{
    exceptions::{PyOSError, PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PySequence, PyString},
};
use tokio::{net::TcpListener, runtime::Runtime, sync::oneshot, task::JoinHandle};

use crate::{
    convert::{
        build_runtime, extract_bool, extract_f64, extract_or, extract_u32, extract_u64,
        extract_u128, extract_usize, halt_reason_name, json_to_py, parse_messages, parse_name_seq,
        parse_optional_name, py_to_json, rejection_reason_str, state_name, value_err,
    },
    types::{
        EpisodeRecord, RouteTarget, policy_classification_str, route_targets, spoor_sources_to_u32,
    },
};

/// Shared Tokio runtime whose last drop tears down worker threads off the Python GIL thread.
///
/// In-flight `spawn_blocking` plugin callbacks acquire the GIL via `Python::attach`. Dropping the
/// final `Arc<Runtime>` synchronously inside Python `tp_dealloc` would block the GIL holder while
/// waiting for those blocking workers to exit, deadlocking the interpreter.
#[derive(Clone)]
struct SharedPyRuntime {
    inner: Option<Arc<Runtime>>,
}

impl SharedPyRuntime {
    fn new(runtime: Arc<Runtime>) -> Self {
        Self {
            inner: Some(runtime),
        }
    }

    fn handle(&self) -> Arc<Runtime> {
        Arc::clone(
            self.inner
                .as_ref()
                .expect("SharedPyRuntime inner is populated until Drop"),
        )
    }
}

impl Drop for SharedPyRuntime {
    fn drop(&mut self) {
        let Some(arc) = self.inner.take() else {
            return;
        };
        let Ok(rt) = Arc::try_unwrap(arc) else {
            return;
        };
        let slot = Arc::new(Mutex::new(Some(rt)));
        let worker_slot = Arc::clone(&slot);
        if std::thread::Builder::new()
            .name("lupum-py-rt-drop".to_owned())
            .spawn(move || {
                if let Ok(mut guard) = worker_slot.lock()
                    && let Some(rt) = guard.take()
                {
                    rt.shutdown_timeout(Duration::from_secs(2));
                }
            })
            .is_err()
            && let Ok(mut guard) = slot.lock()
            && let Some(rt) = guard.take()
        {
            rt.shutdown_background();
        }
    }
}

struct PyCapabilityPlugin {
    registration: RegistrationHandle,
    callback: Py<PyAny>,
}

impl CapabilityPlugin for PyCapabilityPlugin {
    fn invoke(&self, permit: PluginInvocationPermit) -> Result<String, PluginExecutionError> {
        let call = permit.consume_for(&self.registration)?;
        let (op, args, egress) = call.into_parts();
        Python::attach(|py| {
            let result = self
                .callback
                .bind(py)
                .call1((op, args, egress))
                .map_err(|err| {
                    if err.is_instance_of::<PyValueError>(py) {
                        PluginExecutionError::InvalidInput
                    } else {
                        PluginExecutionError::ComputationFailed
                    }
                })?;
            result
                .extract::<String>()
                .map_err(|_| PluginExecutionError::EncodingFailed)
        })
    }
}

fn parse_policy_classification(raw: &str) -> PyResult<PolicyDataClassification> {
    match raw {
        "public" => Ok(PolicyDataClassification::Public),
        "internal" => Ok(PolicyDataClassification::Internal),
        "confidential" => Ok(PolicyDataClassification::Confidential),
        "restricted" => Ok(PolicyDataClassification::Restricted),
        _ => Err(PyValueError::new_err(
            "classification must be one of 'public', 'internal', 'confidential', or 'restricted'",
        )),
    }
}

pyo3::create_exception!(
    lupum,
    SpoorFlowDeniedError,
    PyValueError,
    "Raised when wolves::spoor information-flow policy denies routing or egress."
);

fn build_spoor_denied_py_err(
    py: Python<'_>,
    msg: String,
    trail: &lupum::tools::AgentSpoorSnapshot,
) -> PyResult<PyErr> {
    let py_err = SpoorFlowDeniedError::new_err(msg);
    let conf = policy_classification_str(trail.confidentiality);
    let integ = trail.integrity.as_str();
    let sources = spoor_sources_to_u32(&trail.sources);
    let val = py_err.value(py);
    let trail_dict = PyDict::new(py);
    trail_dict.set_item("confidentiality", conf)?;
    trail_dict.set_item("integrity", integ)?;
    trail_dict.set_item("sources", &sources)?;
    val.setattr("error_code", "spoor_flow_denied")?;
    val.setattr("spoor_confidentiality", conf)?;
    val.setattr("spoor_integrity", integ)?;
    val.setattr("spoor_sources", sources)?;
    val.setattr("spoor_trail", trail_dict)?;
    Ok(py_err)
}

fn pipeline_err(py: Python<'_>, err: PipelineError) -> PyErr {
    match err {
        PipelineError::SpoorFlowDenied { ref trail, .. } => {
            match build_spoor_denied_py_err(py, err.to_string(), trail) {
                Ok(py_err) | Err(py_err) => py_err,
            }
        }
        other => value_err(other),
    }
}

fn parse_spoor_integrity(raw: &str) -> PyResult<Integrity> {
    match raw {
        "trusted" => Ok(Integrity::Trusted),
        "untrusted" => Ok(Integrity::Untrusted),
        _ => Err(PyValueError::new_err(
            "spoor_floor.integrity must be 'trusted' or 'untrusted'",
        )),
    }
}

fn parse_spoor_floor(val: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Spoor>> {
    const MAX_SPOOR_SOURCE_ITEMS: usize = 1_024;
    let Some(obj) = val else {
        return Ok(None);
    };
    let dict = obj
        .cast::<PyDict>()
        .map_err(|_| PyTypeError::new_err("spoor_floor must be a dict"))?;
    for (k, _) in dict.iter() {
        let key = k
            .cast::<PyString>()
            .map_err(|_| PyTypeError::new_err("spoor_floor keys must be str"))?
            .to_str()?;
        if !matches!(key, "confidentiality" | "integrity" | "sources") {
            return Err(PyValueError::new_err(
                "unknown spoor_floor field; expected only 'confidentiality', 'integrity', and optional 'sources'",
            ));
        }
    }
    let conf_obj = dict
        .get_item("confidentiality")?
        .ok_or_else(|| PyValueError::new_err("spoor_floor requires 'confidentiality'"))?;
    let conf_raw = conf_obj
        .cast::<PyString>()
        .map_err(|_| PyTypeError::new_err("spoor_floor.confidentiality must be str"))?
        .to_str()?;
    let confidentiality = parse_policy_classification(conf_raw)?;

    let int_obj = dict
        .get_item("integrity")?
        .ok_or_else(|| PyValueError::new_err("spoor_floor requires 'integrity'"))?;
    let int_raw = int_obj
        .cast::<PyString>()
        .map_err(|_| PyTypeError::new_err("spoor_floor.integrity must be str"))?
        .to_str()?;
    let integrity = parse_spoor_integrity(int_raw)?;

    let mut sources = SourceSet::EMPTY;
    if let Some(src_obj) = dict.get_item("sources")?
        && !src_obj.is_none()
    {
        if src_obj.is_instance_of::<PyString>() {
            return Err(PyTypeError::new_err(
                "spoor_floor.sources must be a sequence of ints in 0..128, not str",
            ));
        }
        let seq = src_obj.cast::<PySequence>().map_err(|_| {
            PyTypeError::new_err("spoor_floor.sources must be a sequence of ints in 0..128")
        })?;
        // Iterate lazily without pre-allocating from `seq.len()` so compact lazy sequences
        // like `range(1 << 60)` fail fast without OOM.
        let mut seen = 0usize;
        for item in seq.try_iter()? {
            seen += 1;
            if seen > MAX_SPOOR_SOURCE_ITEMS {
                return Err(PyValueError::new_err(
                    "spoor_floor.sources exceeds maximum item limit (1024)",
                ));
            }
            let raw = extract_u32(&item?, "spoor_floor.sources")?;
            let idx = u8::try_from(raw)
                .ok()
                .and_then(SourceId::new)
                .ok_or_else(|| {
                    PyValueError::new_err("spoor_floor.sources entries must be in 0..128")
                })?;
            sources = sources.with(idx);
        }
    }
    Ok(Some(Spoor::new(confidentiality, integrity, sources)))
}

fn parse_verifier_names(verifiers: Option<&Bound<'_, PyAny>>) -> PyResult<Vec<ValidatedName>> {
    verifiers.map_or(Ok(Vec::new()), |obj| {
        parse_name_seq(obj, "verifiers", "verifier id strings")
    })
}

fn parse_verify_rules_arg(
    verify: Option<&Bound<'_, PyAny>>,
) -> PyResult<(Vec<ValidatedName>, Vec<lupum::InlineVerifierSpec>)> {
    let Some(obj) = verify else {
        return Ok((Vec::new(), Vec::new()));
    };
    let json_val = py_to_json(obj, "verify")?;
    let rules: Vec<VerifyRule> = serde_json::from_value(json_val).map_err(value_err)?;
    split_verify_rules(rules).map_err(value_err)
}

/// Result of executing one routed message through `Gateway.execute_message`.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct RoutedOutcome {
    inner: CoreRoutedOutcome,
}

#[pymethods]
impl RoutedOutcome {
    #[getter]
    fn deduplicated(&self) -> bool {
        self.inner.deduplicated
    }

    #[getter]
    fn episode(&self) -> EpisodeRecord {
        EpisodeRecord::from_with_spoor(
            self.inner.episode.clone(),
            self.inner.committed_spoor().cloned(),
        )
    }

    #[getter]
    fn spoor_confidentiality(&self) -> &'static str {
        policy_classification_str(self.inner.spoor_trail.confidentiality)
    }

    #[getter]
    fn spoor_integrity(&self) -> &'static str {
        self.inner.spoor_trail.integrity.as_str()
    }

    #[getter]
    fn spoor_sources(&self) -> Vec<u32> {
        spoor_sources_to_u32(&self.inner.spoor_trail.sources)
    }

    #[getter]
    fn spoor_rises(&self) -> u32 {
        self.inner.spoor_rises
    }

    fn __repr__(&self) -> String {
        format!(
            "RoutedOutcome(deduplicated={}, episode_id={})",
            self.inner.deduplicated,
            self.inner.episode.episode_id.get()
        )
    }
}

/// Complete report emitted when a `loopem` closed-loop autopilot session terminates.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct AutopilotRunReport {
    inner: CoreAutopilotRunReport,
}

#[pymethods]
impl AutopilotRunReport {
    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session.get()
    }

    #[getter]
    fn state(&self) -> &'static str {
        state_name(self.inner.state)
    }

    #[getter]
    fn halt_reason(&self) -> Option<String> {
        match self.inner.state {
            AutopilotState::Halted(reason) => Some(halt_reason_name(reason)),
            _ => None,
        }
    }

    #[getter]
    fn turns_executed(&self) -> u32 {
        self.inner.turns_executed
    }

    #[getter]
    fn total_tokens(&self) -> u128 {
        self.inner.total_tokens_exact
    }

    #[getter]
    fn measured_tokens(&self) -> u128 {
        self.inner.measured_tokens_exact
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u128 {
        self.inner.total_cost_micro_usd_exact
    }

    #[getter]
    fn measured_cost_micro_usd(&self) -> u128 {
        self.inner.measured_cost_micro_usd_exact
    }

    #[getter]
    fn billing_settled(&self) -> bool {
        self.inner.billing_settled
    }

    #[getter]
    fn unresolved_spend_request(&self) -> Option<u64> {
        self.inner.unresolved_spend_request.map(RequestId::get)
    }

    #[getter]
    fn pending_billing_request_ids(&self) -> Vec<u64> {
        self.inner
            .pending_billing_request_ids
            .iter()
            .map(|id| id.get())
            .collect()
    }

    #[getter]
    fn pending_billing_attempt_ids(&self) -> BTreeMap<u64, String> {
        self.inner.pending_billing_attempt_ids.clone()
    }

    #[getter]
    fn episode_ids(&self) -> Vec<u64> {
        self.inner.episode_ids.iter().map(|id| id.get()).collect()
    }

    #[getter]
    fn final_reply(&self) -> Option<&str> {
        self.inner.final_reply.as_deref()
    }

    #[getter]
    fn spoor_confidentiality(&self) -> &'static str {
        policy_classification_str(self.inner.spoor_trail.confidentiality)
    }

    #[getter]
    fn spoor_integrity(&self) -> &'static str {
        self.inner.spoor_trail.integrity.as_str()
    }

    #[getter]
    fn spoor_sources(&self) -> Vec<u32> {
        spoor_sources_to_u32(&self.inner.spoor_trail.sources)
    }

    #[getter]
    fn spoor_rises(&self) -> u32 {
        self.inner.spoor_rises
    }

    #[getter]
    fn spoor_flow_denied(&self) -> bool {
        self.inner.spoor_flow_denied
    }

    fn __repr__(&self) -> String {
        format!(
            "AutopilotRunReport(session_id={}, state={:?}, turns_executed={})",
            self.inner.session.get(),
            self.state(),
            self.inner.turns_executed
        )
    }
}

/// Summary of one retained autopilot session awaiting billing reconciliation or delayed resume.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct PendingBillingSession {
    inner: CorePendingBillingSessionView,
}

#[pymethods]
impl PendingBillingSession {
    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session_id
    }

    #[getter]
    fn state(&self) -> &'static str {
        self.inner.state
    }

    #[getter]
    fn status(&self) -> &str {
        &self.inner.status
    }

    #[getter]
    fn resumable(&self) -> bool {
        self.inner.resumable
    }

    #[getter]
    fn pending_billing_request_ids(&self) -> Vec<u64> {
        self.inner.pending_billing_request_ids.clone()
    }

    #[getter]
    fn pending_billing_attempt_ids(&self) -> BTreeMap<u64, String> {
        self.inner.pending_billing_attempt_ids.clone()
    }

    #[getter]
    fn turns_executed(&self) -> u32 {
        self.inner.turns_executed
    }

    #[getter]
    fn total_tokens(&self) -> u128 {
        self.inner.total_tokens_exact
    }

    #[getter]
    fn total_tokens_str(&self) -> &str {
        &self.inner.total_tokens_str
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u128 {
        self.inner.total_cost_micro_usd_exact
    }

    #[getter]
    fn total_cost_micro_usd_str(&self) -> &str {
        &self.inner.total_cost_micro_usd_str
    }

    #[getter]
    fn spoor_confidentiality(&self) -> &'static str {
        policy_classification_str(self.inner.spoor_trail.confidentiality)
    }

    #[getter]
    fn spoor_integrity(&self) -> &'static str {
        self.inner.spoor_trail.integrity.as_str()
    }

    #[getter]
    fn spoor_sources(&self) -> Vec<u32> {
        spoor_sources_to_u32(&self.inner.spoor_trail.sources)
    }

    #[getter]
    fn spoor_rises(&self) -> u32 {
        self.inner.spoor_rises
    }

    fn __repr__(&self) -> String {
        format!(
            "PendingBillingSession(session_id={}, state={:?}, pending={})",
            self.inner.session_id,
            self.inner.state,
            self.inner.pending_billing_request_ids.len()
        )
    }
}

/// Result returned by `Gateway.reconcile_autopilot_spend`.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct AutopilotReconcileReport {
    inner: CoreAutopilotReconcileOutcome,
}

#[pymethods]
impl AutopilotReconcileReport {
    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.settlement.session.get()
    }

    #[getter]
    fn request_id(&self) -> u64 {
        self.inner.settlement.request_id.get()
    }

    #[getter]
    fn state(&self) -> &'static str {
        self.inner.state
    }

    #[getter]
    fn billing_settled(&self) -> bool {
        self.inner.billing_settled
    }

    #[getter]
    fn session_released(&self) -> bool {
        self.inner.session_released
    }

    #[getter]
    fn resumable(&self) -> bool {
        self.inner.resumable
    }

    #[getter]
    fn total_tokens(&self) -> u128 {
        self.inner.total_tokens_exact
    }

    #[getter]
    fn total_tokens_str(&self) -> String {
        self.inner.total_tokens_exact.to_string()
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u128 {
        self.inner.total_cost_micro_usd_exact
    }

    #[getter]
    fn total_cost_micro_usd_str(&self) -> String {
        self.inner.total_cost_micro_usd_exact.to_string()
    }

    #[getter]
    fn reconciled_billing_settled(&self) -> bool {
        self.inner.settlement.billing_settled
    }

    #[getter]
    fn reconciled_total_tokens(&self) -> u128 {
        self.inner.settlement.total_tokens_exact
    }

    #[getter]
    fn reconciled_total_cost_micro_usd(&self) -> u128 {
        self.inner.settlement.total_cost_micro_usd_exact
    }

    #[getter]
    fn pending_billing_request_ids(&self) -> Vec<u64> {
        self.inner
            .pending_billing_request_ids
            .iter()
            .map(|r| r.get())
            .collect()
    }

    #[getter]
    fn pending_billing_attempt_ids(&self) -> BTreeMap<u64, String> {
        self.inner.pending_billing_attempt_ids.clone()
    }

    #[getter]
    fn unresolved_request_id(&self) -> Option<u64> {
        self.inner
            .unresolved_attempt
            .as_ref()
            .map(|(_, req_id, _)| req_id.get())
    }

    #[getter]
    fn unresolved_attempt_id(&self) -> Option<&str> {
        self.inner
            .unresolved_attempt
            .as_ref()
            .map(|(_, _, attempt_id)| attempt_id.as_str())
    }

    #[getter]
    fn billed_request_id(&self) -> Option<u64> {
        self.inner
            .billed_attempt
            .as_ref()
            .map(|b| b.request_id.get())
    }

    #[getter]
    fn billed_tokens(&self) -> Option<u64> {
        self.inner.billed_attempt.as_ref().map(|b| b.billed_tokens)
    }

    #[getter]
    fn billed_cost_micro_usd(&self) -> Option<u64> {
        self.inner
            .billed_attempt
            .as_ref()
            .map(|b| b.billed_cost_micro_usd)
    }

    #[getter]
    fn resumed_run(&self) -> Option<AutopilotRunReport> {
        self.inner
            .resumed_run
            .clone()
            .map(|inner| AutopilotRunReport { inner })
    }

    #[getter]
    fn resume_error(&self) -> Option<&str> {
        self.inner.resume_error.as_deref()
    }

    fn __repr__(&self) -> String {
        format!(
            "AutopilotReconcileReport(session_id={}, request_id={}, state={:?}, session_released={})",
            self.session_id(),
            self.request_id(),
            self.state(),
            self.session_released()
        )
    }
}

/// Live monitoring snapshot aggregating partition, routing, and episode counters.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct GatewayMetrics {
    inner: GatewayMetricsSnapshot,
}

#[pymethods]
impl GatewayMetrics {
    #[getter]
    fn partition(&self) -> u32 {
        self.inner.partition.partition.get()
    }

    #[getter]
    fn epoch(&self) -> u64 {
        self.inner.partition.epoch.get()
    }

    #[getter]
    fn committed_offset(&self) -> u64 {
        self.inner.partition.committed_offset.get()
    }

    #[getter]
    fn workspace_version(&self) -> u64 {
        self.inner.partition.workspace_version.get()
    }

    #[getter]
    fn policy_version(&self) -> u64 {
        self.inner.policy_version.get()
    }

    #[getter]
    fn current_tick(&self) -> u64 {
        self.inner.current_tick.get()
    }

    #[getter]
    fn total_episodes_recorded(&self) -> u64 {
        self.inner.total_episodes_recorded
    }

    #[getter]
    fn retained_episodes(&self) -> usize {
        self.inner.retained_episodes
    }

    #[getter]
    fn total_verified_passes(&self) -> u64 {
        self.inner.total_verified_passes
    }

    #[getter]
    fn total_spoor_flow_denials(&self) -> u64 {
        self.inner.total_spoor_flow_denials
    }

    #[getter]
    fn subscribers(&self) -> usize {
        self.inner.partition.subscriber_count
    }

    #[getter]
    fn routes(&self) -> Vec<RouteTarget> {
        route_targets(&self.inner.routes)
    }

    fn __repr__(&self) -> String {
        format!(
            "GatewayMetrics(epoch={}, committed_offset={}, policy_version={}, total_episodes_recorded={})",
            self.epoch(),
            self.committed_offset(),
            self.policy_version(),
            self.total_episodes_recorded()
        )
    }
}

/// Complete report emitted when a multi-sample RLVR rollout cohort finishes.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct RolloutCohortReport {
    inner: CoreRolloutCohortReport,
}

#[pymethods]
impl RolloutCohortReport {
    #[getter]
    fn task_group(&self) -> &str {
        &self.inner.task_group
    }

    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session.get()
    }

    #[getter]
    fn best_episode(&self) -> EpisodeRecord {
        EpisodeRecord::from_with_spoor(
            self.inner.best_episode.clone(),
            self.inner.best_episode_spoor().cloned(),
        )
    }

    #[getter]
    fn episodes(&self) -> Vec<EpisodeRecord> {
        let spoor = self.inner.episode_spoor();
        self.inner
            .episodes
            .iter()
            .enumerate()
            .map(|(idx, ep)| {
                EpisodeRecord::from_with_spoor(ep.clone(), spoor.get(idx).cloned().flatten())
            })
            .collect()
    }

    #[getter]
    fn optimizer_evaluation(&self) -> Option<OptimizerEvaluation> {
        self.inner
            .optimizer_evaluation
            .clone()
            .map(|inner| OptimizerEvaluation { inner })
    }

    #[getter]
    fn spoor_confidentiality(&self) -> &'static str {
        policy_classification_str(self.inner.spoor_trail.confidentiality)
    }

    #[getter]
    fn spoor_integrity(&self) -> &'static str {
        self.inner.spoor_trail.integrity.as_str()
    }

    #[getter]
    fn spoor_sources(&self) -> Vec<u32> {
        spoor_sources_to_u32(&self.inner.spoor_trail.sources)
    }

    #[getter]
    fn spoor_rises(&self) -> u32 {
        self.inner.spoor_rises
    }

    fn __repr__(&self) -> String {
        format!(
            "RolloutCohortReport(task_group={:?}, samples={}, best_episode_id={})",
            self.inner.task_group,
            self.inner.episodes.len(),
            self.inner.best_episode.episode_id.get()
        )
    }
}

/// Evaluation summary returned by `Gateway.evaluate_optimizer`.
#[pyclass(frozen, module = "lupum")]
pub(crate) struct OptimizerEvaluation {
    inner: CoreOptimizerEvaluation,
}

#[pymethods]
impl OptimizerEvaluation {
    #[getter]
    fn group_count(&self) -> usize {
        self.inner.groups.len()
    }

    #[getter]
    fn base_version(&self) -> u64 {
        self.inner.proposal.base_version.get()
    }

    #[getter]
    fn next_version(&self) -> u64 {
        self.inner.proposal.next_version.get()
    }

    #[getter]
    fn episodes_analyzed(&self) -> u64 {
        self.inner.proposal.episodes_analyzed
    }

    #[getter]
    fn verified_episodes_analyzed(&self) -> u64 {
        self.inner.proposal.verified_episodes_analyzed
    }

    #[getter]
    fn overall_pass_rate_bps(&self) -> u32 {
        self.inner.proposal.overall_pass_rate_bps
    }

    #[getter]
    fn approved(&self) -> bool {
        matches!(self.inner.proposal.gate, PromotionGate::Approved)
    }

    #[getter]
    fn rejection_reason(&self) -> Option<String> {
        match self.inner.proposal.gate {
            PromotionGate::Approved => None,
            PromotionGate::Rejected(reason) => Some(rejection_reason_str(reason)),
        }
    }

    #[getter]
    fn applied(&self) -> bool {
        self.inner.applied
    }

    #[getter]
    fn active_policy_version(&self) -> u64 {
        self.inner.active_policy_version.get()
    }

    fn __repr__(&self) -> String {
        format!(
            "OptimizerEvaluation(approved={}, applied={}, active_policy_version={})",
            self.approved(),
            self.applied(),
            self.active_policy_version()
        )
    }
}

/// Shutdown trigger and task handle; both are taken exactly once by `shutdown`.
struct ServerHandle {
    shutdown_tx: Option<oneshot::Sender<()>>,
    join_handle: Option<JoinHandle<std::io::Result<()>>>,
}

/// Running live Axum HTTP/SSE gateway server with deterministic graceful shutdown.
#[pyclass(module = "lupum")]
pub(crate) struct GatewayServer {
    runtime: SharedPyRuntime,
    address: SocketAddr,
    handle: Mutex<ServerHandle>,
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

#[pymethods]
impl GatewayServer {
    #[getter]
    fn address(&self) -> String {
        self.address.to_string()
    }

    #[getter]
    fn url(&self) -> String {
        format!("http://{}", self.address)
    }

    #[getter]
    fn is_running(&self) -> bool {
        self.handle
            .lock()
            .map(|guard| guard.shutdown_tx.is_some())
            .unwrap_or(false)
    }

    fn shutdown(&self, py: Python<'_>) -> PyResult<()> {
        let (tx, join) = {
            let mut guard = self
                .handle
                .lock()
                .map_err(|_| PyRuntimeError::new_err("server handle lock poisoned"))?;
            (guard.shutdown_tx.take(), guard.join_handle.take())
        };
        if let Some(tx) = tx {
            let _ = tx.send(());
        }
        if let Some(join) = join {
            let rt = self.runtime.handle();
            py.detach(move || {
                rt.block_on(async move {
                    match join.await {
                        Ok(Ok(())) => Ok(()),
                        Ok(Err(err)) => {
                            Err(PyOSError::new_err(format!("gateway server failed: {err}")))
                        }
                        Err(err) => Err(PyRuntimeError::new_err(format!(
                            "gateway server task aborted: {err}"
                        ))),
                    }
                })
            })?;
        }
        Ok(())
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __exit__(
        &self,
        py: Python<'_>,
        _exc_type: Option<&Bound<'_, PyAny>>,
        _exc_val: Option<&Bound<'_, PyAny>>,
        _exc_tb: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<bool> {
        self.shutdown(py)?;
        Ok(false)
    }

    fn __repr__(&self) -> String {
        format!(
            "GatewayServer(url={:?}, is_running={})",
            self.url(),
            self.is_running()
        )
    }
}

/// Embedded `lupum` service pipeline with optional live Axum HTTP/SSE server.
#[pyclass(module = "lupum")]
pub(crate) struct Gateway {
    runtime: SharedPyRuntime,
    pipeline: ServicePipeline,
}

impl Gateway {
    fn from_file_config(cfg: GatewayFileConfig) -> PyResult<Self> {
        let runtime = SharedPyRuntime::new(build_runtime()?);
        let pipeline = cfg.build_pipeline().map_err(value_err)?;
        Ok(Self { runtime, pipeline })
    }
}

#[pymethods]
impl Gateway {
    #[staticmethod]
    fn local_defaults() -> PyResult<Self> {
        let runtime = SharedPyRuntime::new(build_runtime()?);
        let pipeline =
            ServicePipeline::with_local_defaults(GatewayConfig::default()).map_err(value_err)?;
        Ok(Self { runtime, pipeline })
    }

    #[staticmethod]
    fn from_config_json(config_json: &str) -> PyResult<Self> {
        Self::from_file_config(
            GatewayFileConfig::from_json_slice(config_json.as_bytes()).map_err(value_err)?,
        )
    }

    #[staticmethod]
    fn from_config_file(path: &str) -> PyResult<Self> {
        Self::from_file_config(GatewayFileConfig::from_file(Path::new(path)).map_err(value_err)?)
    }

    /// Unified single-turn execution supporting `prompt` shorthand or explicit `messages`,
    /// composable `verify` rules, USD/micro-USD cost caps, and optional idempotency IDs.
    #[pyo3(signature = (
        prompt=None,
        *,
        messages=None,
        system=None,
        model=None,
        session_id=None,
        request_id=None,
        task_group=None,
        verify=None,
        max_tokens=None,
        max_cost_usd=None,
        max_cost_micro_usd=None,
        temperature=None,
        top_p=None,
        routing_seed=None,
        spoor_floor=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn chat(
        &self,
        py: Python<'_>,
        prompt: Option<&str>,
        messages: Option<&Bound<'_, PyAny>>,
        system: Option<&str>,
        model: Option<&str>,
        session_id: Option<&Bound<'_, PyAny>>,
        request_id: Option<&Bound<'_, PyAny>>,
        task_group: Option<&str>,
        verify: Option<&Bound<'_, PyAny>>,
        max_tokens: Option<&Bound<'_, PyAny>>,
        max_cost_usd: Option<&Bound<'_, PyAny>>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        temperature: Option<&Bound<'_, PyAny>>,
        top_p: Option<&Bound<'_, PyAny>>,
        routing_seed: Option<&Bound<'_, PyAny>>,
        spoor_floor: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<RoutedOutcome> {
        let mut assembled = Vec::new();
        if let Some(sys) = system
            && !sys.is_empty()
        {
            assembled.push(ModelMessage::new(Role::System, sys.to_owned()));
        }
        if let Some(raw_msgs) = messages {
            assembled.extend(parse_messages(raw_msgs)?);
        }
        if let Some(p) = prompt {
            if p.is_empty() {
                return Err(PyValueError::new_err("prompt must not be empty"));
            }
            assembled.push(ModelMessage::new(Role::User, p.to_owned()));
        }
        if assembled.is_empty() {
            return Err(PyValueError::new_err(
                "chat requires a non-empty `prompt` or `messages`",
            ));
        }
        let resolved_route = match model {
            Some(hint) => ServicePipeline::normalize_route_hint(hint).map_err(value_err)?,
            None => None,
        };
        let cost_cap = resolve_cost_ceiling(
            max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            max_cost_usd
                .map(|v| extract_f64(v, "max_cost_usd"))
                .transpose()?,
        )
        .map_err(value_err)?;
        let (selected_verifiers, inline_verifiers) = parse_verify_rules_arg(verify)?;
        let options = CompletionOptions {
            temperature: temperature
                .map(|v| extract_f64(v, "temperature"))
                .transpose()?,
            top_p: top_p.map(|v| extract_f64(v, "top_p")).transpose()?,
            ..CompletionOptions::default()
        };
        options.validate().map_err(value_err)?;
        let spoor_floor = parse_spoor_floor(spoor_floor)?;
        let max_output_tokens = extract_or(max_tokens, "max_tokens", 1_024, extract_u32)?;
        let task_group_name = parse_optional_name(task_group, "task_group")?;
        let session = match session_id {
            Some(v) => SessionId(extract_u64(v, "session_id")?),
            None => self.pipeline.allocate_session_id(),
        };
        let (req_id, req_lease) = match request_id {
            Some(v) => (RequestId(extract_u64(v, "request_id")?), None),
            None => {
                let lease = self
                    .pipeline
                    .allocate_single_lease(session)
                    .map_err(value_err)?;
                let id = lease.id();
                (id, Some(lease))
            }
        };
        let seed = match routing_seed {
            Some(v) => extract_u64(v, "routing_seed")?,
            None => self.pipeline.default_routing_seed(session, req_id),
        };
        let request = ChatRequest {
            session,
            request_id: req_id,
            route_hint: resolved_route,
            messages: assembled,
            max_output_tokens,
            max_cost_micro_usd: cost_cap,
            routing_seed: seed,
            task_group: task_group_name,
            prompt_tokens_upper_bound: None,
        };
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let (outcome, _) = py
            .detach(move || {
                let req_lease = req_lease;
                rt.block_on(async move {
                    pipeline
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
                })
            })
            .map_err(|err| pipeline_err(py, err))?;
        Ok(RoutedOutcome { inner: outcome })
    }

    /// Runs a concurrent multi-sample RLVR rollout cohort with composable `verify` rules.
    #[pyo3(signature = (
        prompt=None,
        *,
        messages=None,
        system=None,
        samples=None,
        routes=None,
        task_group=None,
        verify=None,
        max_tokens=None,
        max_cost_usd=None,
        max_cost_micro_usd=None,
        concurrency=None,
        auto_promote=None,
        expected_policy_version=None,
        spoor_floor=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn rollouts(
        &self,
        py: Python<'_>,
        prompt: Option<&str>,
        messages: Option<&Bound<'_, PyAny>>,
        system: Option<&str>,
        samples: Option<&Bound<'_, PyAny>>,
        routes: Option<Vec<String>>,
        task_group: Option<&str>,
        verify: Option<&Bound<'_, PyAny>>,
        max_tokens: Option<&Bound<'_, PyAny>>,
        max_cost_usd: Option<&Bound<'_, PyAny>>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        concurrency: Option<&Bound<'_, PyAny>>,
        auto_promote: Option<&Bound<'_, PyAny>>,
        expected_policy_version: Option<&Bound<'_, PyAny>>,
        spoor_floor: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<RolloutCohortReport> {
        let mut assembled = Vec::new();
        if let Some(sys) = system
            && !sys.is_empty()
        {
            assembled.push(ModelMessage::new(Role::System, sys.to_owned()));
        }
        if let Some(raw_msgs) = messages {
            assembled.extend(parse_messages(raw_msgs)?);
        }
        if let Some(p) = prompt {
            assembled.push(ModelMessage::new(Role::User, p.to_owned()));
        }
        if assembled.is_empty() {
            return Err(PyValueError::new_err(
                "rollouts requires a non-empty `prompt` or `messages`",
            ));
        }
        let (selected_verifiers, inline_verifiers) = parse_verify_rules_arg(verify)?;
        let cost_cap = resolve_cost_ceiling(
            max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            max_cost_usd
                .map(|v| extract_f64(v, "max_cost_usd"))
                .transpose()?,
        )
        .map_err(value_err)?;
        let req = RolloutCohortRequest {
            session: None,
            messages: assembled,
            samples: extract_or(samples, "samples", 4, extract_u32)?,
            routes: routes.unwrap_or_default(),
            task_group: parse_optional_name(task_group, "task_group")?,
            selected_verifiers,
            inline_verifiers,
            max_output_tokens: extract_or(max_tokens, "max_tokens", 1_024, extract_u32)?,
            max_cost_micro_usd: cost_cap,
            base_seed: 0,
            concurrency: extract_or(concurrency, "concurrency", 4, extract_usize)?,
            auto_promote: extract_or(auto_promote, "auto_promote", false, extract_bool)?,
            expected_policy_version: expected_policy_version
                .map(|v| extract_u64(v, "expected_policy_version"))
                .transpose()?,
            spoor_floor: parse_spoor_floor(spoor_floor)?,
        };
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let report = py
            .detach(move || rt.block_on(async move { pipeline.run_rollouts(req).await }))
            .map_err(|err| pipeline_err(py, err))?;
        Ok(RolloutCohortReport { inner: report })
    }

    /// Runs a lease-fenced closed-loop autopilot session (auto-allocates IDs when omitted).
    #[pyo3(signature = (
        goal,
        *,
        session_id=None,
        first_request_id=None,
        max_turns=None,
        max_total_tokens=None,
        max_cost_usd=None,
        max_total_cost_micro_usd=None,
        max_consecutive_failures=None,
        max_output_tokens_per_turn=None,
        model=None,
        task_group=None,
        verifiers=None,
        spoor_floor=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn autopilot(
        &self,
        py: Python<'_>,
        goal: &str,
        session_id: Option<&Bound<'_, PyAny>>,
        first_request_id: Option<&Bound<'_, PyAny>>,
        max_turns: Option<&Bound<'_, PyAny>>,
        max_total_tokens: Option<&Bound<'_, PyAny>>,
        max_cost_usd: Option<&Bound<'_, PyAny>>,
        max_total_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        max_consecutive_failures: Option<&Bound<'_, PyAny>>,
        max_output_tokens_per_turn: Option<&Bound<'_, PyAny>>,
        model: Option<&str>,
        task_group: Option<&str>,
        verifiers: Option<&Bound<'_, PyAny>>,
        spoor_floor: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<AutopilotRunReport> {
        let def = AutopilotConfig::default();
        let session = match session_id {
            Some(v) => SessionId(extract_u64(v, "session_id")?),
            None => self.pipeline.allocate_session_id(),
        };
        let first_req = first_request_id
            .map(|v| extract_u64(v, "first_request_id").map(RequestId))
            .transpose()?;
        let route_hint = match model {
            Some(hint) => ServicePipeline::normalize_route_hint(hint).map_err(value_err)?,
            None => None,
        };
        let total_cost_cap = resolve_cost_ceiling(
            max_total_cost_micro_usd
                .map(|v| extract_u64(v, "max_total_cost_micro_usd"))
                .transpose()?,
            max_cost_usd
                .map(|v| extract_f64(v, "max_cost_usd"))
                .transpose()?,
        )
        .map_err(value_err)?
        .unwrap_or(def.max_total_cost_micro_usd);
        let req = AutopilotRunRequest {
            session,
            first_request_id: first_req,
            goal: goal.to_owned(),
            route_hint,
            task_group: parse_optional_name(task_group, "task_group")?,
            selected_verifiers: parse_verifier_names(verifiers)?,
            config: AutopilotConfig {
                max_turns: extract_or(max_turns, "max_turns", def.max_turns, extract_u32)?,
                max_total_tokens: extract_or(
                    max_total_tokens,
                    "max_total_tokens",
                    def.max_total_tokens,
                    extract_u64,
                )?,
                max_total_cost_micro_usd: total_cost_cap,
                max_consecutive_failures: extract_or(
                    max_consecutive_failures,
                    "max_consecutive_failures",
                    def.max_consecutive_failures,
                    extract_u32,
                )?,
                max_output_tokens_per_turn: extract_or(
                    max_output_tokens_per_turn,
                    "max_output_tokens_per_turn",
                    def.max_output_tokens_per_turn,
                    extract_u32,
                )?,
                work_budget: def.work_budget,
            },
            spoor_floor: parse_spoor_floor(spoor_floor)?,
        };
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let report = py
            .detach(move || rt.block_on(async move { pipeline.run_autopilot(req).await }))
            .map_err(|err| pipeline_err(py, err))?;
        Ok(AutopilotRunReport { inner: report })
    }

    /// Lists retained autopilot sessions awaiting billing reconciliation or delayed resume.
    fn list_pending_billing_sessions(&self) -> Vec<PendingBillingSession> {
        self.pipeline
            .list_pending_billing_sessions()
            .into_iter()
            .map(|inner| PendingBillingSession { inner })
            .collect()
    }

    /// Reconciles provider-measured spend for a retained autopilot attempt and optionally resumes.
    #[pyo3(signature = (
        session_id,
        request_id,
        attempt_id,
        measured_tokens,
        measured_cost_micro_usd,
        *,
        resume=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn reconcile_autopilot_spend(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        attempt_id: String,
        measured_tokens: &Bound<'_, PyAny>,
        measured_cost_micro_usd: &Bound<'_, PyAny>,
        resume: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<AutopilotReconcileReport> {
        let session = SessionId(extract_u64(session_id, "session_id")?);
        let req_id = RequestId(extract_u64(request_id, "request_id")?);
        let tokens = extract_u128(measured_tokens, "measured_tokens")?;
        let cost = extract_u64(measured_cost_micro_usd, "measured_cost_micro_usd")?;
        let should_resume = extract_or(resume, "resume", false, extract_bool)?;
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let outcome = py
            .detach(move || {
                rt.block_on(async move {
                    pipeline
                        .reconcile_autopilot_spend_with_resume(
                            session,
                            req_id,
                            &attempt_id,
                            tokens,
                            cost,
                            should_resume,
                        )
                        .await
                })
            })
            .map_err(|err| pipeline_err(py, err))?;
        Ok(AutopilotReconcileReport { inner: outcome })
    }

    /// Resumes a retained autopilot session whose pending billing has settled into `ready` state.
    fn resume_autopilot(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
    ) -> PyResult<AutopilotRunReport> {
        let session = SessionId(extract_u64(session_id, "session_id")?);
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let report = py
            .detach(move || rt.block_on(async move { pipeline.resume_autopilot(session).await }))
            .map_err(|err| pipeline_err(py, err))?;
        Ok(AutopilotRunReport { inner: report })
    }

    #[pyo3(signature = (apply=None, *, expected_policy_version=None))]
    fn evaluate_optimizer(
        &self,
        apply: Option<&Bound<'_, PyAny>>,
        expected_policy_version: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<OptimizerEvaluation> {
        let apply = extract_or(apply, "apply", false, extract_bool)?;
        let expected = expected_policy_version
            .map(|v| extract_u64(v, "expected_policy_version"))
            .transpose()?;
        let eval = self
            .pipeline
            .evaluate_optimizer_checked(apply, expected)
            .map_err(value_err)?;
        Ok(OptimizerEvaluation { inner: eval })
    }

    /// Atomically updates an existing route's weight, availability, context cap, or cost rates
    /// and returns the new monotonic policy version.
    #[pyo3(signature = (
        route_id,
        *,
        weight=None,
        enabled=None,
        max_context_tokens=None,
        cost_in_micro_usd_per_1k=None,
        cost_out_micro_usd_per_1k=None,
        reason=None,
        expected_policy_version=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn update_route(
        &self,
        route_id: &str,
        weight: Option<&Bound<'_, PyAny>>,
        enabled: Option<&Bound<'_, PyAny>>,
        max_context_tokens: Option<&Bound<'_, PyAny>>,
        cost_in_micro_usd_per_1k: Option<&Bound<'_, PyAny>>,
        cost_out_micro_usd_per_1k: Option<&Bound<'_, PyAny>>,
        reason: Option<String>,
        expected_policy_version: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<u64> {
        let patch = RoutePatch {
            weight: weight.map(|v| extract_u32(v, "weight")).transpose()?,
            enabled: enabled.map(|v| extract_bool(v, "enabled")).transpose()?,
            max_context_tokens: max_context_tokens
                .map(|v| extract_u32(v, "max_context_tokens"))
                .transpose()?,
            cost_in_micro_usd_per_1k: cost_in_micro_usd_per_1k
                .map(|v| extract_u64(v, "cost_in_micro_usd_per_1k"))
                .transpose()?,
            cost_out_micro_usd_per_1k: cost_out_micro_usd_per_1k
                .map(|v| extract_u64(v, "cost_out_micro_usd_per_1k"))
                .transpose()?,
            reason,
            expected_policy_version: expected_policy_version
                .map(|v| extract_u64(v, "expected_policy_version"))
                .transpose()?,
        };
        let rec = self
            .pipeline
            .update_route(route_id, patch)
            .map_err(value_err)?;
        Ok(rec.version)
    }

    /// Rolls the active routing policy back to `target_version` and returns the new monotonic version.
    #[pyo3(signature = (target_version, *, expected_policy_version=None))]
    fn rollback_policy(
        &self,
        target_version: &Bound<'_, PyAny>,
        expected_policy_version: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<u64> {
        let target = extract_u64(target_version, "target_version")?;
        let expected = expected_policy_version
            .map(|v| extract_u64(v, "expected_policy_version"))
            .transpose()?;
        let rec = self
            .pipeline
            .rollback_policy_checked(target, expected)
            .map_err(value_err)?;
        Ok(rec.version)
    }

    /// Returns the hash-chained policy history as native Python dicts.
    fn policy_history(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let val = serde_json::to_value(self.pipeline.policy_history()).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Returns active routes with live RLVR telemetry, circuit breaker states, and latency percentiles.
    fn routes(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let val =
            serde_json::to_value(self.pipeline.list_routes_with_telemetry()).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Cooperatively cancels an actively running autopilot session.
    fn cancel_autopilot(&self, session_id: &Bound<'_, PyAny>) -> PyResult<bool> {
        let sid = SessionId(extract_u64(session_id, "session_id")?);
        Ok(self.pipeline.cancel_autopilot(sid))
    }

    /// Returns `(id, default_enabled)` pairs for every registered RLVR verifier.
    fn list_verifiers(&self) -> Vec<(String, bool)> {
        self.pipeline
            .list_verifiers()
            .into_iter()
            .map(|d| (d.id, d.default_enabled))
            .collect()
    }

    /// Returns all built-in and custom registered agent tools as native Python dicts.
    fn tools(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let val = serde_json::to_value(self.pipeline.list_tools()).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Returns registered capability-gated plugin manifests and active host license policy.
    fn plugins(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let manifests = self.pipeline.list_plugins();
        let license_policy = match self.pipeline.plugin_license_policy() {
            LicensePolicy::AllowAll => serde_json::json!({ "mode": "allow_all" }),
            LicensePolicy::AllowOnly(set) => serde_json::json!({
                "mode": "allow_only",
                "allowed": set.into_iter().collect::<Vec<_>>(),
            }),
        };
        let val = serde_json::json!({
            "license_policy": license_policy,
            "count": manifests.len(),
            "plugins": manifests,
        });
        json_to_py(py, &val)
    }

    /// Registers a Python callable as a capability-gated `lupum-plugin` under `manifest`.
    ///
    /// `manifest` is a dict matching `PluginManifest` (if `abi_version` is omitted, defaults to
    /// `lupum:capability/plugin@0.1.2`). `handler(operation, arguments_json, is_external_egress)`
    /// receives admitted, sanitized arguments and must return a UTF-8 JSON string.
    fn register_plugin(
        &self,
        py: Python<'_>,
        manifest: &Bound<'_, PyAny>,
        handler: &Bound<'_, PyAny>,
    ) -> PyResult<()> {
        if !handler.is_callable() {
            return Err(PyValueError::new_err("handler must be callable"));
        }
        let mut manifest_json = py_to_json(manifest, "manifest")?;
        let Some(obj) = manifest_json.as_object_mut() else {
            return Err(PyValueError::new_err("manifest must be a mapping"));
        };
        obj.entry("abi_version".to_owned())
            .or_insert_with(|| serde_json::Value::String(PLUGIN_ABI_VERSION.to_owned()));
        obj.entry("requested_capabilities".to_owned())
            .or_insert_with(|| serde_json::json!(["domain_plugin", "tool_invoke"]));
        obj.entry("max_data_classification".to_owned())
            .or_insert_with(|| serde_json::Value::String("internal".to_owned()));
        obj.entry("max_payload_bytes".to_owned())
            .or_insert_with(|| serde_json::json!(65_536));
        obj.entry("budget".to_owned())
            .or_insert_with(|| serde_json::json!({}));
        let parsed: PluginManifest = serde_json::from_value(manifest_json).map_err(|_| {
            PyValueError::new_err(
                "invalid plugin manifest: expected valid plugin_id, version, license, operations, requested_capabilities, max_data_classification, max_payload_bytes, and budget fields",
            )
        })?;
        let callback = handler.clone().unbind();
        let pipeline = self.pipeline.clone();
        py.detach(move || {
            pipeline.register_plugin(parsed, move |registration| {
                Box::new(PyCapabilityPlugin {
                    registration,
                    callback,
                })
            })
        })
        .map_err(|err| PyRuntimeError::new_err(err.to_string()))
    }

    /// Removes one registered plugin by identifier and releases its Python handler reference.
    fn unregister_plugin(&self, py: Python<'_>, plugin_id: &str) -> PyResult<bool> {
        let parsed_id = PluginId::new(plugin_id).map_err(value_err)?;
        let pipeline = self.pipeline.clone();
        Ok(py.detach(move || pipeline.unregister_plugin(&parsed_id)))
    }

    /// Removes all registered plugins from this gateway and releases their Python handler references.
    fn clear_plugins(&self, py: Python<'_>) -> usize {
        let pipeline = self.pipeline.clone();
        py.detach(move || pipeline.clear_plugins())
    }

    /// Releases all registered Python plugin handlers so cyclic closures can be garbage-collected.
    fn close(&self, py: Python<'_>) -> usize {
        self.clear_plugins(py)
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __exit__(
        &self,
        py: Python<'_>,
        _exc_type: Option<&Bound<'_, PyAny>>,
        _exc_val: Option<&Bound<'_, PyAny>>,
        _exc_tb: Option<&Bound<'_, PyAny>>,
    ) -> bool {
        let _ = self.close(py);
        false
    }

    /// Invokes a registered capability-gated plugin through the bounded async dispatcher and
    /// attenuated `wolves`/`beowulf` enforcement, releasing the Python GIL during execution.
    #[pyo3(signature = (
        plugin_id,
        operation,
        payload_json="{}",
        *,
        classification="internal",
        is_external_egress=false,
        prior_calls=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn invoke_plugin(
        &self,
        py: Python<'_>,
        plugin_id: &str,
        operation: &str,
        payload_json: &str,
        classification: &str,
        is_external_egress: bool,
        prior_calls: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let parsed_id = PluginId::new(plugin_id).map_err(value_err)?;
        let parsed_op = OperationName::new(operation).map_err(value_err)?;
        let parsed_class = parse_policy_classification(classification)?;
        let prior_u32 = prior_calls
            .map(|v| extract_u32(v, "prior_calls"))
            .transpose()?
            .unwrap_or(0);
        let prior_u16 = u16::try_from(prior_u32)
            .map_err(|_| PyValueError::new_err("prior_calls must fit in 0..=65535"))?;
        let req = PluginInvokeRequest {
            plugin_id: parsed_id,
            operation: parsed_op,
            payload_json: payload_json.to_owned(),
            classification: parsed_class,
            is_external_egress,
            prior_calls: prior_u16,
        };
        let pipeline = self.pipeline.clone();
        let runtime = self.runtime.handle();
        let output = py
            .detach(move || runtime.block_on(pipeline.invoke_plugin_async(req)))
            .map_err(|err| PyRuntimeError::new_err(err.to_string()))?;
        let val = serde_json::to_value(&output).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Returns real-time cost, token, pass-rate, latency, and circuit-health analytics as a Python dict.
    #[pyo3(signature = (*, task_group=None, session_id=None))]
    fn analytics(
        &self,
        py: Python<'_>,
        task_group: Option<&str>,
        session_id: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let sid = session_id
            .map(|v| extract_u64(v, "session_id"))
            .transpose()?;
        let snap = self.pipeline.analytics_snapshot(task_group, sid);
        let val = serde_json::to_value(snap).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Resets a route's adaptive circuit breaker back to `closed` and returns its status dict.
    fn reset_route_circuit(&self, py: Python<'_>, route_id: &str) -> PyResult<Py<PyAny>> {
        let status = self
            .pipeline
            .reset_route_circuit(route_id)
            .map_err(value_err)?;
        let val = serde_json::to_value(status).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Runs a bounded, Wolfgang-guarded tool-using agent loop and returns the full trace report dict.
    #[pyo3(signature = (
        goal,
        *,
        system=None,
        model=None,
        task_group=None,
        verify=None,
        allowed_tools=None,
        max_steps=None,
        max_tool_calls=None,
        max_tokens=None,
        max_cost_usd=None,
        max_cost_micro_usd=None,
        spoor_floor=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn agent(
        &self,
        py: Python<'_>,
        goal: &str,
        system: Option<String>,
        model: Option<&str>,
        task_group: Option<&str>,
        verify: Option<&Bound<'_, PyAny>>,
        allowed_tools: Option<Vec<String>>,
        max_steps: Option<&Bound<'_, PyAny>>,
        max_tool_calls: Option<&Bound<'_, PyAny>>,
        max_tokens: Option<&Bound<'_, PyAny>>,
        max_cost_usd: Option<&Bound<'_, PyAny>>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        spoor_floor: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let resolved_route = match model {
            Some(hint) => ServicePipeline::normalize_route_hint(hint).map_err(value_err)?,
            None => None,
        };
        let (selected_verifiers, inline_verifiers) = parse_verify_rules_arg(verify)?;
        let cost_cap = resolve_cost_ceiling(
            max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            max_cost_usd
                .map(|v| extract_f64(v, "max_cost_usd"))
                .transpose()?,
        )
        .map_err(value_err)?;
        let req = AgentRunRequest {
            session: None,
            goal: goal.to_owned(),
            system_prompt: system,
            initial_messages: Vec::new(),
            route_hint: resolved_route,
            task_group: parse_optional_name(task_group, "task_group")?,
            selected_verifiers,
            inline_verifiers,
            allowed_tools,
            max_steps: extract_or(max_steps, "max_steps", DEFAULT_AGENT_MAX_STEPS, extract_u32)?,
            max_tool_calls: extract_or(
                max_tool_calls,
                "max_tool_calls",
                DEFAULT_AGENT_MAX_TOOL_CALLS,
                extract_u32,
            )?,
            max_output_tokens: extract_or(max_tokens, "max_tokens", 1_024, extract_u32)?,
            max_cost_micro_usd: cost_cap,
            temperature: None,
            top_p: None,
            routing_seed: 1,
            spoor_floor: parse_spoor_floor(spoor_floor)?,
            tool_clearances: BTreeMap::new(),
            allow_external_egress: false,
        };
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let report = py
            .detach(move || rt.block_on(async move { pipeline.run_agent(req).await }))
            .map_err(|err| pipeline_err(py, err))?;
        let val = serde_json::to_value(report).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Runs a multi-route RLVR benchmark suite and returns the certified leaderboard dict.
    #[pyo3(signature = (
        suite_name,
        cases,
        *,
        routes=None,
        verify=None,
        max_tokens=None,
        max_cost_usd=None,
        concurrency=None,
        auto_promote=None,
        expected_policy_version=None,
        spoor_floor=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn eval(
        &self,
        py: Python<'_>,
        suite_name: &str,
        cases: &Bound<'_, PyAny>,
        routes: Option<Vec<String>>,
        verify: Option<&Bound<'_, PyAny>>,
        max_tokens: Option<&Bound<'_, PyAny>>,
        max_cost_usd: Option<&Bound<'_, PyAny>>,
        concurrency: Option<&Bound<'_, PyAny>>,
        auto_promote: Option<&Bound<'_, PyAny>>,
        expected_policy_version: Option<&Bound<'_, PyAny>>,
        spoor_floor: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let suite_spoor = parse_spoor_floor(spoor_floor)?;
        if cases.is_instance_of::<PyString>()
            || cases.is_instance_of::<pyo3::types::PyBytes>()
            || cases.is_instance_of::<pyo3::types::PyByteArray>()
            || cases.is_instance_of::<PyDict>()
        {
            return Err(PyTypeError::new_err(
                "cases must be a sequence of case dicts",
            ));
        }
        let case_iter = cases.try_iter()?;
        let mut json_cases = Vec::new();
        for item in case_iter {
            let item = item?;
            if json_cases.len() >= lupum::MAX_EVAL_CASES {
                return Err(PyValueError::new_err(format!(
                    "eval suite requires 1..={} cases",
                    lupum::MAX_EVAL_CASES
                )));
            }
            let dict = item
                .cast::<PyDict>()
                .map_err(|_| PyTypeError::new_err("each eval case must be a dict"))?;
            let mut case_obj = serde_json::Map::with_capacity(dict.len());
            for (k, v) in dict.iter() {
                let key = k
                    .cast::<PyString>()
                    .map_err(|_| PyTypeError::new_err("eval case keys must be str"))?
                    .to_str()?;
                if key == "spoor_floor" {
                    if !v.is_none() {
                        let parsed = parse_spoor_floor(Some(&v))?.expect("non-None spoor_floor");
                        case_obj.insert(
                            "spoor_floor".to_owned(),
                            serde_json::to_value(lupum::AgentSpoorSnapshot::from_spoor(parsed))
                                .map_err(value_err)?,
                        );
                    }
                } else {
                    case_obj.insert(key.to_owned(), py_to_json(&v, "cases")?);
                }
            }
            json_cases.push(serde_json::Value::Object(case_obj));
        }
        let mut payload = serde_json::Map::new();
        payload.insert(
            "suite_name".to_owned(),
            serde_json::Value::String(suite_name.to_owned()),
        );
        payload.insert("cases".to_owned(), serde_json::Value::Array(json_cases));
        if let Some(r) = routes {
            payload.insert(
                "routes".to_owned(),
                serde_json::to_value(r).map_err(value_err)?,
            );
        }
        if let Some(v) = verify {
            payload.insert("verify".to_owned(), py_to_json(v, "verify")?);
        }
        if let Some(mt) = max_tokens {
            payload.insert(
                "max_output_tokens".to_owned(),
                serde_json::Value::from(extract_u32(mt, "max_tokens")?),
            );
        }
        if let Some(mc) = max_cost_usd {
            payload.insert(
                "max_cost_usd".to_owned(),
                serde_json::Value::from(extract_f64(mc, "max_cost_usd")?),
            );
        }
        if let Some(conc) = concurrency {
            payload.insert(
                "concurrency".to_owned(),
                serde_json::Value::from(extract_usize(conc, "concurrency")?),
            );
        }
        if let Some(ap) = auto_promote {
            payload.insert(
                "auto_promote".to_owned(),
                serde_json::Value::from(extract_bool(ap, "auto_promote")?),
            );
        }
        if let Some(ver) = expected_policy_version {
            payload.insert(
                "expected_policy_version".to_owned(),
                serde_json::Value::from(extract_u64(ver, "expected_policy_version")?),
            );
        }
        if let Some(sp) = suite_spoor {
            payload.insert(
                "spoor_floor".to_owned(),
                serde_json::to_value(lupum::AgentSpoorSnapshot::from_spoor(sp))
                    .map_err(value_err)?,
            );
        }
        let req: EvalSuiteRequest =
            serde_json::from_value(serde_json::Value::Object(payload)).map_err(value_err)?;
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let report = py
            .detach(move || rt.block_on(async move { pipeline.run_eval(req).await }))
            .map_err(|err| pipeline_err(py, err))?;
        let val = serde_json::to_value(report).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Dispatches one Model Context Protocol (MCP) JSON-RPC 2.0 call in-process with Wolfgang guards.
    #[pyo3(signature = (method, *, params=None, id=None))]
    fn mcp(
        &self,
        py: Python<'_>,
        method: &str,
        params: Option<&Bound<'_, PyAny>>,
        id: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let params_val = params.map(|p| py_to_json(p, "params")).transpose()?;
        let id_val = match id {
            Some(v) => Some(py_to_json(v, "id")?),
            None => Some(serde_json::Value::from(1)),
        };
        let req = McpRequest {
            jsonrpc: "2.0".to_owned(),
            id: id_val,
            method: method.to_owned(),
            params: params_val,
        };
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let resp =
            py.detach(move || rt.block_on(async move { handle_mcp_request(&pipeline, req).await }));
        let val = serde_json::to_value(resp).map_err(value_err)?;
        json_to_py(py, &val)
    }

    /// Fetches one retained episode by exact `episode_id`, or `None` if not retained.
    fn get_episode(&self, episode_id: &Bound<'_, PyAny>) -> PyResult<Option<EpisodeRecord>> {
        let id = extract_u64(episode_id, "episode_id")?;
        Ok(self
            .pipeline
            .get_episode_with_spoor(id)
            .map(|(ep, spoor)| EpisodeRecord::from_with_spoor(ep, spoor)))
    }

    #[pyo3(signature = (limit=None))]
    fn list_episodes(&self, limit: Option<&Bound<'_, PyAny>>) -> PyResult<Vec<EpisodeRecord>> {
        let limit = extract_or(limit, "limit", 100, extract_usize)?;
        Ok(self
            .pipeline
            .list_episodes_with_spoor(limit)
            .into_iter()
            .map(|(ep, spoor)| EpisodeRecord::from_with_spoor(ep, spoor))
            .collect())
    }

    fn compact_storage_below(
        &self,
        py: Python<'_>,
        up_to_offset: &Bound<'_, PyAny>,
    ) -> PyResult<usize> {
        let up_to_offset = Offset(extract_u64(up_to_offset, "up_to_offset")?);
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        py.detach(move || {
            rt.block_on(async move { pipeline.compact_storage_below(up_to_offset).await })
        })
        .map_err(value_err)
    }

    fn metrics(&self, py: Python<'_>) -> GatewayMetrics {
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let snap = py.detach(move || rt.block_on(async move { pipeline.metrics_snapshot().await }));
        GatewayMetrics { inner: snap }
    }

    #[pyo3(signature = (bind="127.0.0.1:0"))]
    fn start_server(&self, py: Python<'_>, bind: &str) -> PyResult<GatewayServer> {
        let bind_addr: SocketAddr = bind.parse().map_err(|err| {
            PyValueError::new_err(format!("invalid bind address {bind:?}: {err}"))
        })?;
        let pipeline = self.pipeline.clone();
        let rt = self.runtime.handle();
        let (address, shutdown_tx, join_handle) = py.detach(move || {
            rt.block_on(async move {
                let listener = TcpListener::bind(bind_addr).await.map_err(|err| {
                    PyOSError::new_err(format!("failed to bind {bind_addr}: {err}"))
                })?;
                let local_addr = listener.local_addr().map_err(|err| {
                    PyOSError::new_err(format!("failed to read local bind address: {err}"))
                })?;
                let (tx, rx) = oneshot::channel::<()>();
                let router = build_router(pipeline.clone());
                let handle = tokio::spawn(async move {
                    axum::serve(listener, router)
                        .with_graceful_shutdown(async move {
                            let _ = rx.await;
                        })
                        .await?;
                    pipeline.finish_r2_changes().await;
                    Ok(())
                });
                Ok::<_, PyErr>((local_addr, tx, handle))
            })
        })?;
        Ok(GatewayServer {
            runtime: self.runtime.clone(),
            address,
            handle: Mutex::new(ServerHandle {
                shutdown_tx: Some(shutdown_tx),
                join_handle: Some(join_handle),
            }),
        })
    }

    fn __repr__(&self) -> &'static str {
        "Gateway()"
    }
}
