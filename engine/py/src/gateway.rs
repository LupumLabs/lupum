//! In-process `lupum` gateway pipeline and live Axum HTTP/SSE server (`lupum` top level).

use std::{
    net::SocketAddr,
    path::Path,
    sync::{Arc, Mutex},
};

use lupum::{
    AutopilotRunReport as CoreAutopilotRunReport, AutopilotRunRequest, GatewayConfig,
    GatewayFileConfig, GatewayMetricsSnapshot, OptimizerEvaluation as CoreOptimizerEvaluation,
    RoutedOutcome as CoreRoutedOutcome, ServicePipeline, build_router,
    loopem::{AutopilotConfig, AutopilotState},
    loup::{ChatRequest, Offset, RequestId, SessionId, ValidatedName},
    lupo::PromotionGate,
};
use pyo3::{
    exceptions::{PyOSError, PyRuntimeError, PyValueError},
    prelude::*,
};
use tokio::{net::TcpListener, runtime::Runtime, sync::oneshot, task::JoinHandle};

use crate::{
    convert::{
        build_runtime, extract_bool, extract_or, extract_u32, extract_u64, extract_usize,
        halt_reason_name, parse_messages, parse_name_seq, parse_optional_name,
        rejection_reason_str, state_name, value_err,
    },
    types::{EpisodeRecord, RouteTarget, route_targets},
};

fn parse_verifier_names(verifiers: Option<&Bound<'_, PyAny>>) -> PyResult<Vec<ValidatedName>> {
    verifiers.map_or(Ok(Vec::new()), |obj| {
        parse_name_seq(obj, "verifiers", "verifier id strings")
    })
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
        self.inner.episode.clone().into()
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
    fn total_tokens(&self) -> u64 {
        self.inner.total_tokens
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u64 {
        self.inner.total_cost_micro_usd
    }

    #[getter]
    fn unresolved_spend_request(&self) -> Option<u64> {
        self.inner.unresolved_spend_request.map(RequestId::get)
    }

    #[getter]
    fn episode_ids(&self) -> Vec<u64> {
        self.inner.episode_ids.iter().map(|id| id.get()).collect()
    }

    #[getter]
    fn final_reply(&self) -> Option<&str> {
        self.inner.final_reply.as_deref()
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
    runtime: Arc<Runtime>,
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
            let rt = Arc::clone(&self.runtime);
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
    runtime: Arc<Runtime>,
    pipeline: ServicePipeline,
}

impl Gateway {
    fn from_file_config(cfg: GatewayFileConfig) -> PyResult<Self> {
        let runtime = build_runtime()?;
        let pipeline = cfg.build_pipeline().map_err(value_err)?;
        Ok(Self { runtime, pipeline })
    }
}

#[pymethods]
impl Gateway {
    #[staticmethod]
    fn local_defaults() -> PyResult<Self> {
        let runtime = build_runtime()?;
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

    #[pyo3(signature = (
        session_id,
        request_id,
        messages,
        *,
        max_output_tokens=None,
        route_hint=None,
        max_cost_micro_usd=None,
        routing_seed=None,
        task_group=None,
        verifiers=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn execute_message(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        messages: &Bound<'_, PyAny>,
        max_output_tokens: Option<&Bound<'_, PyAny>>,
        route_hint: Option<&str>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        routing_seed: Option<&Bound<'_, PyAny>>,
        task_group: Option<&str>,
        verifiers: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<RoutedOutcome> {
        let request = ChatRequest {
            session: SessionId(extract_u64(session_id, "session_id")?),
            request_id: RequestId(extract_u64(request_id, "request_id")?),
            route_hint: parse_optional_name(route_hint, "route_hint")?,
            messages: parse_messages(messages)?,
            max_output_tokens: extract_or(
                max_output_tokens,
                "max_output_tokens",
                512,
                extract_u32,
            )?,
            max_cost_micro_usd: max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            routing_seed: extract_or(routing_seed, "routing_seed", 0, extract_u64)?,
            task_group: parse_optional_name(task_group, "task_group")?,
            prompt_tokens_upper_bound: None,
        };
        let selected_verifiers = parse_verifier_names(verifiers)?;
        let pipeline = self.pipeline.clone();
        let rt = Arc::clone(&self.runtime);
        let outcome = py
            .detach(move || {
                rt.block_on(
                    async move { pipeline.execute_message(request, &selected_verifiers).await },
                )
            })
            .map_err(value_err)?;
        Ok(RoutedOutcome { inner: outcome })
    }

    #[pyo3(signature = (
        session_id,
        first_request_id,
        goal,
        *,
        max_turns=None,
        max_total_tokens=None,
        max_total_cost_micro_usd=None,
        max_consecutive_failures=None,
        max_output_tokens_per_turn=None,
        route_hint=None,
        task_group=None,
        verifiers=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn run_autopilot(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
        first_request_id: &Bound<'_, PyAny>,
        goal: &str,
        max_turns: Option<&Bound<'_, PyAny>>,
        max_total_tokens: Option<&Bound<'_, PyAny>>,
        max_total_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        max_consecutive_failures: Option<&Bound<'_, PyAny>>,
        max_output_tokens_per_turn: Option<&Bound<'_, PyAny>>,
        route_hint: Option<&str>,
        task_group: Option<&str>,
        verifiers: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<AutopilotRunReport> {
        let def = AutopilotConfig::default();
        let req = AutopilotRunRequest {
            session: SessionId(extract_u64(session_id, "session_id")?),
            first_request_id: RequestId(extract_u64(first_request_id, "first_request_id")?),
            goal: goal.to_owned(),
            route_hint: parse_optional_name(route_hint, "route_hint")?,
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
                max_total_cost_micro_usd: extract_or(
                    max_total_cost_micro_usd,
                    "max_total_cost_micro_usd",
                    def.max_total_cost_micro_usd,
                    extract_u64,
                )?,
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
        };
        let pipeline = self.pipeline.clone();
        let rt = Arc::clone(&self.runtime);
        let report = py
            .detach(move || rt.block_on(async move { pipeline.run_autopilot(req).await }))
            .map_err(value_err)?;
        Ok(AutopilotRunReport { inner: report })
    }

    #[pyo3(signature = (apply=None))]
    fn evaluate_optimizer(
        &self,
        apply: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<OptimizerEvaluation> {
        let apply = extract_or(apply, "apply", false, extract_bool)?;
        let eval = self.pipeline.evaluate_optimizer(apply).map_err(value_err)?;
        Ok(OptimizerEvaluation { inner: eval })
    }

    #[pyo3(signature = (limit=None))]
    fn list_episodes(&self, limit: Option<&Bound<'_, PyAny>>) -> PyResult<Vec<EpisodeRecord>> {
        let limit = extract_or(limit, "limit", 100, extract_usize)?;
        Ok(self
            .pipeline
            .list_episodes(limit)
            .into_iter()
            .map(EpisodeRecord::from)
            .collect())
    }

    fn compact_storage_below(
        &self,
        py: Python<'_>,
        up_to_offset: &Bound<'_, PyAny>,
    ) -> PyResult<usize> {
        let up_to_offset = Offset(extract_u64(up_to_offset, "up_to_offset")?);
        let pipeline = self.pipeline.clone();
        let rt = Arc::clone(&self.runtime);
        py.detach(move || {
            rt.block_on(async move { pipeline.compact_storage_below(up_to_offset).await })
        })
        .map_err(value_err)
    }

    fn metrics(&self, py: Python<'_>) -> GatewayMetrics {
        let pipeline = self.pipeline.clone();
        let rt = Arc::clone(&self.runtime);
        let snap = py.detach(move || rt.block_on(async move { pipeline.metrics_snapshot().await }));
        GatewayMetrics { inner: snap }
    }

    #[pyo3(signature = (bind="127.0.0.1:0"))]
    fn start_server(&self, py: Python<'_>, bind: &str) -> PyResult<GatewayServer> {
        let bind_addr: SocketAddr = bind.parse().map_err(|err| {
            PyValueError::new_err(format!("invalid bind address {bind:?}: {err}"))
        })?;
        let pipeline = self.pipeline.clone();
        let rt = Arc::clone(&self.runtime);
        let (address, shutdown_tx, join_handle) = py.detach(move || {
            rt.block_on(async move {
                let listener = TcpListener::bind(bind_addr).await.map_err(|err| {
                    PyOSError::new_err(format!("failed to bind {bind_addr}: {err}"))
                })?;
                let local_addr = listener.local_addr().map_err(|err| {
                    PyOSError::new_err(format!("failed to read local bind address: {err}"))
                })?;
                let (tx, rx) = oneshot::channel::<()>();
                let router = build_router(pipeline);
                let handle = tokio::spawn(async move {
                    axum::serve(listener, router)
                        .with_graceful_shutdown(async move {
                            let _ = rx.await;
                        })
                        .await
                });
                Ok::<_, PyErr>((local_addr, tx, handle))
            })
        })?;
        Ok(GatewayServer {
            runtime: Arc::clone(&self.runtime),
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
