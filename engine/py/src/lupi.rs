//! `lupum.lupi`: HTTP client for a live gateway and the deterministic terminal dashboard.

use std::{sync::Arc, time::Duration};

use lupi::{
    DashboardEvent, DashboardState, DashboardTab, EpisodeRow as CoreEpisodeRow,
    LuposClient as CoreLuposClient, MetricsView as CoreMetricsView, RouteView as CoreRouteView,
    StreamLine as CoreStreamLine, render_dashboard,
    summarize_sse_payload as core_summarize_sse_payload,
};
use pyo3::{
    IntoPyObjectExt,
    exceptions::{PyOSError, PyValueError},
    prelude::*,
    types::{PyDict, PyList},
};
use serde_json::Value;
use tokio::runtime::Runtime;

use crate::convert::{
    build_runtime, extract_bool, extract_class_seq, extract_or, extract_u32, extract_u64,
    extract_usize, value_err,
};

fn json_to_py(py: Python<'_>, value: &Value) -> PyResult<Py<PyAny>> {
    match value {
        Value::Null => Ok(py.None()),
        Value::Bool(b) => b.into_py_any(py),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                i.into_py_any(py)
            } else if let Some(u) = n.as_u64() {
                u.into_py_any(py)
            } else if let Some(f) = n.as_f64() {
                f.into_py_any(py)
            } else {
                Err(PyValueError::new_err("unsupported JSON number"))
            }
        }
        Value::String(s) => s.as_str().into_py_any(py),
        Value::Array(items) => {
            let list = PyList::empty(py);
            for item in items {
                list.append(json_to_py(py, item)?)?;
            }
            Ok(list.into_any().unbind())
        }
        Value::Object(map) => {
            let dict = PyDict::new(py);
            for (k, v) in map {
                dict.set_item(k, json_to_py(py, v)?)?;
            }
            Ok(dict.into_any().unbind())
        }
    }
}

fn tab_name(tab: DashboardTab) -> &'static str {
    match tab {
        DashboardTab::Overview => "overview",
        DashboardTab::Routes => "routes",
        DashboardTab::Episodes => "episodes",
        DashboardTab::Stream => "stream",
    }
}

fn parse_tab(raw: &str) -> PyResult<DashboardTab> {
    match raw {
        "overview" => Ok(DashboardTab::Overview),
        "routes" => Ok(DashboardTab::Routes),
        "episodes" => Ok(DashboardTab::Episodes),
        "stream" => Ok(DashboardTab::Stream),
        _ => Err(PyValueError::new_err(format!(
            "unknown tab {raw:?}; expected 'overview', 'routes', 'episodes', or 'stream'"
        ))),
    }
}

/// Maps transport or protocol failures reaching the gateway to `OSError`.
fn os_err(err: impl std::fmt::Display) -> PyErr {
    PyOSError::new_err(err.to_string())
}

/// Route arm snapshot decoded from `GET /v1/metrics` via `LuposClient`.
#[pyclass(frozen, module = "lupum.lupi")]
struct RouteView {
    inner: CoreRouteView,
}

#[pymethods]
impl RouteView {
    #[getter]
    fn route_id(&self) -> &str {
        &self.inner.route_id
    }

    #[getter]
    fn provider(&self) -> &str {
        &self.inner.provider
    }

    #[getter]
    fn model(&self) -> &str {
        &self.inner.model
    }

    #[getter]
    fn weight(&self) -> u32 {
        self.inner.weight
    }

    #[getter]
    fn enabled(&self) -> bool {
        self.inner.enabled
    }

    fn __repr__(&self) -> String {
        format!(
            "RouteView(route_id={:?}, weight={}, enabled={})",
            self.inner.route_id, self.inner.weight, self.inner.enabled
        )
    }
}

/// Gateway telemetry snapshot decoded from `GET /v1/metrics` via `LuposClient`.
#[pyclass(frozen, module = "lupum.lupi")]
struct MetricsView {
    inner: CoreMetricsView,
}

#[pymethods]
impl MetricsView {
    #[getter]
    fn epoch(&self) -> u64 {
        self.inner.epoch
    }

    #[getter]
    fn committed_offset(&self) -> u64 {
        self.inner.committed_offset
    }

    #[getter]
    fn workspace_version(&self) -> u64 {
        self.inner.workspace_version
    }

    #[getter]
    fn policy_version(&self) -> u64 {
        self.inner.policy_version
    }

    #[getter]
    fn current_tick(&self) -> u64 {
        self.inner.current_tick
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
        self.inner.subscribers
    }

    #[getter]
    fn pass_rate_pct(&self) -> u64 {
        self.inner.pass_rate_pct()
    }

    #[getter]
    fn routes(&self) -> Vec<RouteView> {
        self.inner
            .routes
            .iter()
            .cloned()
            .map(|inner| RouteView { inner })
            .collect()
    }

    fn __repr__(&self) -> String {
        format!(
            "MetricsView(epoch={}, committed_offset={}, policy_version={})",
            self.inner.epoch, self.inner.committed_offset, self.inner.policy_version
        )
    }
}

/// Single RLVR episode row decoded from `GET /v1/episodes` via `LuposClient`.
#[pyclass(frozen, module = "lupum.lupi")]
struct EpisodeRow {
    inner: CoreEpisodeRow,
}

#[pymethods]
impl EpisodeRow {
    #[getter]
    fn episode_id(&self) -> u64 {
        self.inner.episode_id
    }

    #[getter]
    fn log_offset(&self) -> u64 {
        self.inner.log_offset
    }

    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session_id
    }

    #[getter]
    fn route_id(&self) -> &str {
        &self.inner.route_id
    }

    #[getter]
    fn model(&self) -> &str {
        &self.inner.model
    }

    #[getter]
    fn verified_pass(&self) -> bool {
        self.inner.verified_pass
    }

    #[getter]
    fn mean_score_bps(&self) -> i32 {
        self.inner.mean_score_bps
    }

    #[getter]
    fn prompt_tokens(&self) -> u64 {
        self.inner.prompt_tokens
    }

    #[getter]
    fn completion_tokens(&self) -> u64 {
        self.inner.completion_tokens
    }

    #[getter]
    fn cost_micro_usd(&self) -> u64 {
        self.inner.cost_micro_usd
    }

    #[getter]
    fn task_group(&self) -> Option<&str> {
        self.inner.task_group.as_deref()
    }

    #[getter]
    fn spoor_confidentiality(&self) -> Option<&'static str> {
        self.inner
            .spoor_trail
            .as_ref()
            .map(|t| t.confidentiality.as_str())
    }

    #[getter]
    fn spoor_integrity(&self) -> Option<&'static str> {
        self.inner
            .spoor_trail
            .as_ref()
            .map(|t| t.integrity.as_str())
    }

    #[getter]
    fn spoor_sources(&self) -> Option<Vec<u32>> {
        self.inner
            .spoor_trail
            .as_ref()
            .map(|t| t.sources.iter().map(|&s| u32::from(s)).collect())
    }

    #[getter]
    fn spoor_rises(&self) -> Option<u32> {
        self.inner.spoor_rises
    }

    fn __repr__(&self) -> String {
        format!(
            "EpisodeRow(episode_id={}, route_id={:?}, verified_pass={})",
            self.inner.episode_id, self.inner.route_id, self.inner.verified_pass
        )
    }
}

/// Compact live SSE event line displayed in `Dashboard`.
#[pyclass(frozen, module = "lupum.lupi")]
struct StreamLine {
    inner: CoreStreamLine,
}

#[pymethods]
impl StreamLine {
    #[new]
    fn new(event: &str, summary: &str) -> Self {
        Self {
            inner: CoreStreamLine {
                event: event.to_owned(),
                summary: summary.to_owned(),
            },
        }
    }

    #[getter]
    fn event(&self) -> &str {
        &self.inner.event
    }

    #[getter]
    fn summary(&self) -> &str {
        &self.inner.summary
    }

    fn __repr__(&self) -> String {
        format!(
            "StreamLine(event={:?}, summary={:?})",
            self.inner.event, self.inner.summary
        )
    }
}

/// Format a raw gateway JSON SSE payload into a concise `StreamLine`.
#[pyfunction]
fn summarize_sse_payload(event_name: &str, data: &str) -> StreamLine {
    StreamLine {
        inner: core_summarize_sse_payload(event_name, data),
    }
}

/// Bounded HTTP/1.1 client connecting to a live `lupum` gateway (`lupi::LuposClient`).
#[pyclass(module = "lupum.lupi")]
struct LuposClient {
    runtime: Arc<Runtime>,
    inner: CoreLuposClient,
}

impl LuposClient {
    /// Runs one client request on the owned runtime with the GIL released.
    fn call<T, F>(
        &self,
        py: Python<'_>,
        request: impl FnOnce(CoreLuposClient) -> F + Send,
    ) -> PyResult<T>
    where
        T: Send,
        F: Future<Output = Result<T, lupi::ClientError>>,
    {
        let client = self.inner.clone();
        let rt = Arc::clone(&self.runtime);
        py.detach(move || rt.block_on(request(client)))
            .map_err(os_err)
    }

    fn fetch_episode_rows(&self, py: Python<'_>, limit: usize) -> PyResult<Vec<CoreEpisodeRow>> {
        let envelope = self.call(py, move |client| async move {
            client.fetch_episodes(limit).await
        })?;
        Ok(envelope.episodes)
    }
}

#[pymethods]
impl LuposClient {
    #[new]
    #[pyo3(signature = (base_url, timeout_ms=None))]
    fn new(base_url: &str, timeout_ms: Option<&Bound<'_, PyAny>>) -> PyResult<Self> {
        let timeout_ms = extract_or(timeout_ms, "timeout_ms", 5_000, extract_u64)?;
        let runtime = build_runtime()?;
        let inner =
            CoreLuposClient::new(base_url, Duration::from_millis(timeout_ms)).map_err(value_err)?;
        Ok(Self { runtime, inner })
    }

    #[getter]
    fn base_url(&self) -> &str {
        self.inner.base_url()
    }

    fn fetch_metrics(&self, py: Python<'_>) -> PyResult<MetricsView> {
        let view = self.call(py, |client| async move { client.fetch_metrics().await })?;
        Ok(MetricsView { inner: view })
    }

    #[pyo3(signature = (limit=None))]
    fn fetch_episodes(
        &self,
        py: Python<'_>,
        limit: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Vec<EpisodeRow>> {
        let limit = extract_or(limit, "limit", 50, extract_usize)?;
        Ok(self
            .fetch_episode_rows(py, limit)?
            .into_iter()
            .map(|inner| EpisodeRow { inner })
            .collect())
    }

    #[pyo3(signature = (session_id, request_id, prompt, *, route_hint=None, task_group=None))]
    fn send_message(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
    ) -> PyResult<Py<PyAny>> {
        let session_id = extract_u64(session_id, "session_id")?;
        let request_id = extract_u64(request_id, "request_id")?;
        let value = self.call(py, |client| async move {
            client
                .send_message(session_id, request_id, prompt, route_hint, task_group)
                .await
        })?;
        json_to_py(py, &value)
    }

    #[pyo3(signature = (session_id, first_request_id, goal, *, max_turns=None))]
    fn run_autopilot(
        &self,
        py: Python<'_>,
        session_id: &Bound<'_, PyAny>,
        first_request_id: &Bound<'_, PyAny>,
        goal: &str,
        max_turns: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let session_id = extract_u64(session_id, "session_id")?;
        let first_request_id = extract_u64(first_request_id, "first_request_id")?;
        let max_turns = extract_or(max_turns, "max_turns", 8, extract_u32)?;
        let value = self.call(py, |client| async move {
            client
                .run_autopilot(session_id, first_request_id, goal, max_turns)
                .await
        })?;
        json_to_py(py, &value)
    }

    #[pyo3(signature = (apply=None))]
    fn evaluate_optimizer(
        &self,
        py: Python<'_>,
        apply: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let apply = extract_or(apply, "apply", false, extract_bool)?;
        let value = self.call(py, |client| async move {
            client.evaluate_optimizer(apply).await
        })?;
        json_to_py(py, &value)
    }

    #[pyo3(signature = (from_offset=None, limit=None))]
    fn fetch_log_range(
        &self,
        py: Python<'_>,
        from_offset: Option<&Bound<'_, PyAny>>,
        limit: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let from_offset = extract_or(from_offset, "from_offset", 0, extract_u64)?;
        let limit = extract_or(limit, "limit", 50, extract_usize)?;
        let value = self.call(py, |client| async move {
            client.fetch_log_range(from_offset, limit).await
        })?;
        json_to_py(py, &value)
    }

    fn compact_storage(
        &self,
        py: Python<'_>,
        up_to_offset: &Bound<'_, PyAny>,
    ) -> PyResult<Py<PyAny>> {
        let up_to_offset = extract_u64(up_to_offset, "up_to_offset")?;
        let value = self.call(py, |client| async move {
            client.compact_storage(up_to_offset).await
        })?;
        json_to_py(py, &value)
    }

    fn __repr__(&self) -> String {
        format!("LuposClient(base_url={:?})", self.inner.base_url())
    }
}

/// Deterministic `lupi` live monitor state and terminal dashboard frame renderer.
#[pyclass(module = "lupum.lupi")]
struct Dashboard {
    inner: DashboardState,
}

#[pymethods]
impl Dashboard {
    #[new]
    #[pyo3(signature = (gateway_url, max_rows=None, max_stream_lines=None))]
    fn new(
        gateway_url: &str,
        max_rows: Option<&Bound<'_, PyAny>>,
        max_stream_lines: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let max_rows = extract_or(max_rows, "max_rows", 32, extract_usize)?;
        let max_stream_lines = extract_or(max_stream_lines, "max_stream_lines", 32, extract_usize)?;
        Ok(Self {
            inner: DashboardState::new(gateway_url, max_rows, max_stream_lines),
        })
    }

    #[getter]
    fn active_tab(&self) -> &'static str {
        tab_name(self.inner.active_tab)
    }

    #[getter]
    fn status_line(&self) -> &str {
        &self.inner.status_line
    }

    /// Fetches metrics and the default episode page, keeping the newest `episode_limit` rows.
    #[pyo3(signature = (client, episode_limit=None))]
    fn refresh(
        &mut self,
        py: Python<'_>,
        client: &LuposClient,
        episode_limit: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<()> {
        let limit = extract_or(episode_limit, "episode_limit", 32, extract_usize)?;
        let metrics = client.fetch_metrics(py)?;
        let mut rows = client.fetch_episode_rows(py, 50)?;
        rows.drain(..rows.len().saturating_sub(limit));
        self.inner
            .apply(DashboardEvent::MetricsUpdated(metrics.inner));
        self.inner.apply(DashboardEvent::EpisodesUpdated(rows));
        Ok(())
    }

    fn apply_metrics(&mut self, metrics: &MetricsView) {
        self.inner
            .apply(DashboardEvent::MetricsUpdated(metrics.inner.clone()));
    }

    fn apply_episodes(&mut self, episodes: &Bound<'_, PyAny>) -> PyResult<()> {
        let rows = extract_class_seq(episodes, "episodes", "EpisodeRow", |r: &EpisodeRow| {
            r.inner.clone()
        })?;
        self.inner.apply(DashboardEvent::EpisodesUpdated(rows));
        Ok(())
    }

    fn apply_stream_event(&mut self, event: &str, summary: &str) {
        self.inner
            .apply(DashboardEvent::StreamEvent(CoreStreamLine {
                event: event.to_owned(),
                summary: summary.to_owned(),
            }));
    }

    fn next_tab(&mut self) -> &'static str {
        self.inner.apply(DashboardEvent::NextTab);
        tab_name(self.inner.active_tab)
    }

    fn select_tab(&mut self, tab: &str) -> PyResult<()> {
        self.inner.apply(DashboardEvent::SelectTab(parse_tab(tab)?));
        Ok(())
    }

    #[pyo3(signature = (width=None, color=None))]
    fn render(
        &self,
        width: Option<&Bound<'_, PyAny>>,
        color: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<String> {
        let width = extract_or(width, "width", 100, extract_usize)?;
        let color = extract_or(color, "color", false, extract_bool)?;
        Ok(render_dashboard(&self.inner, width, color))
    }

    fn __repr__(&self) -> String {
        format!(
            "Dashboard(active_tab={:?}, status_line={:?})",
            self.active_tab(),
            self.inner.status_line
        )
    }
}

/// Populates `lupum._native.lupi`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<RouteView>()?;
    module.add_class::<MetricsView>()?;
    module.add_class::<EpisodeRow>()?;
    module.add_class::<StreamLine>()?;
    module.add_function(wrap_pyfunction!(summarize_sse_payload, module)?)?;
    module.add_class::<LuposClient>()?;
    module.add_class::<Dashboard>()?;
    Ok(())
}
