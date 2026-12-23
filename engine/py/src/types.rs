//! Domain classes shared across submodules.
//!
//! Each class is defined once with canonical module `lupum.loup` (the kernel that owns the
//! type) and the same type object is attached to every submodule that accepts or returns it,
//! so values flow between `lupum`, `lupum.loup`, `lupum.lupo`, and `lupum.loopem` unchanged.

use lupum::{
    EpisodeSpoorProvenance, PolicyDataClassification,
    loup::{
        ChatRequest, ChatResponse, EpisodeId, EpisodeRecord as CoreEpisodeRecord, Epoch,
        LeaseGeneration, LeaseToken as CoreLeaseToken, Offset, PartitionId, PolicyVersion,
        RequestId, RouteDecision as CoreRouteDecision, RouteTarget as CoreRouteTarget,
        RoutingPolicy as CoreRoutingPolicy, SessionId, Tick, TokenUsage,
        VerifierSignal as CoreVerifierSignal,
    },
};
use pyo3::{exceptions::PyValueError, prelude::*};

use crate::convert::{
    extract_bool, extract_class_seq, extract_i32, extract_or, extract_u32, extract_u64,
    parse_messages, parse_name, parse_optional_name, value_err,
};

pub(crate) fn policy_classification_str(c: PolicyDataClassification) -> &'static str {
    match c {
        PolicyDataClassification::Public => "public",
        PolicyDataClassification::Internal => "internal",
        PolicyDataClassification::Confidential => "confidential",
        PolicyDataClassification::Restricted => "restricted",
    }
}

pub(crate) fn spoor_sources_to_u32(sources: &[u8]) -> Vec<u32> {
    sources.iter().copied().map(u32::from).collect()
}

/// Monotonic-tick fenced lease token authorizing exclusive partition mutations.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct LeaseToken {
    pub(crate) inner: CoreLeaseToken,
}

#[pymethods]
impl LeaseToken {
    #[new]
    fn new(
        epoch: &Bound<'_, PyAny>,
        generation: &Bound<'_, PyAny>,
        holder: &Bound<'_, PyAny>,
        expires_at: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreLeaseToken {
                epoch: Epoch(extract_u64(epoch, "epoch")?),
                generation: LeaseGeneration(extract_u64(generation, "generation")?),
                holder: SessionId(extract_u64(holder, "holder")?),
                expires_at: Tick(extract_u64(expires_at, "expires_at")?),
            },
        })
    }

    #[getter]
    fn epoch(&self) -> u64 {
        self.inner.epoch.get()
    }

    #[getter]
    fn generation(&self) -> u64 {
        self.inner.generation.get()
    }

    #[getter]
    fn holder(&self) -> u64 {
        self.inner.holder.get()
    }

    #[getter]
    fn expires_at(&self) -> u64 {
        self.inner.expires_at.get()
    }

    fn is_valid_at(
        &self,
        current_epoch: &Bound<'_, PyAny>,
        now_tick: &Bound<'_, PyAny>,
    ) -> PyResult<bool> {
        let current_epoch = Epoch(extract_u64(current_epoch, "current_epoch")?);
        let now_tick = Tick(extract_u64(now_tick, "now_tick")?);
        Ok(self.inner.is_valid_at(current_epoch, now_tick))
    }

    fn __repr__(&self) -> String {
        format!(
            "LeaseToken(epoch={}, generation={}, holder={}, expires_at={})",
            self.inner.epoch.get(),
            self.inner.generation.get(),
            self.inner.holder.get(),
            self.inner.expires_at.get()
        )
    }
}

/// Configured model route candidate within a `RoutingPolicy`.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct RouteTarget {
    pub(crate) inner: CoreRouteTarget,
}

impl From<CoreRouteTarget> for RouteTarget {
    fn from(inner: CoreRouteTarget) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl RouteTarget {
    #[new]
    #[pyo3(signature = (
        route_id,
        provider,
        model,
        max_context_tokens,
        cost_in_micro_usd_per_1k=None,
        cost_out_micro_usd_per_1k=None,
        weight=None,
        enabled=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn new(
        route_id: &str,
        provider: &str,
        model: &str,
        max_context_tokens: &Bound<'_, PyAny>,
        cost_in_micro_usd_per_1k: Option<&Bound<'_, PyAny>>,
        cost_out_micro_usd_per_1k: Option<&Bound<'_, PyAny>>,
        weight: Option<&Bound<'_, PyAny>>,
        enabled: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreRouteTarget {
                route_id: parse_name(route_id, "route_id")?,
                provider: parse_name(provider, "provider")?,
                model: parse_name(model, "model")?,
                max_context_tokens: extract_u32(max_context_tokens, "max_context_tokens")?,
                cost_in_micro_usd_per_1k: extract_or(
                    cost_in_micro_usd_per_1k,
                    "cost_in_micro_usd_per_1k",
                    0,
                    extract_u64,
                )?,
                cost_out_micro_usd_per_1k: extract_or(
                    cost_out_micro_usd_per_1k,
                    "cost_out_micro_usd_per_1k",
                    0,
                    extract_u64,
                )?,
                weight: extract_or(weight, "weight", 1, extract_u32)?,
                enabled: extract_or(enabled, "enabled", true, extract_bool)?,
            },
        })
    }

    #[getter]
    fn route_id(&self) -> &str {
        self.inner.route_id.as_str()
    }

    #[getter]
    fn provider(&self) -> &str {
        self.inner.provider.as_str()
    }

    #[getter]
    fn model(&self) -> &str {
        self.inner.model.as_str()
    }

    #[getter]
    fn max_context_tokens(&self) -> u32 {
        self.inner.max_context_tokens
    }

    #[getter]
    fn cost_in_micro_usd_per_1k(&self) -> u64 {
        self.inner.cost_in_micro_usd_per_1k
    }

    #[getter]
    fn cost_out_micro_usd_per_1k(&self) -> u64 {
        self.inner.cost_out_micro_usd_per_1k
    }

    #[getter]
    fn weight(&self) -> u32 {
        self.inner.weight
    }

    #[getter]
    fn enabled(&self) -> bool {
        self.inner.enabled
    }

    fn estimate_cost_micro_usd(
        &self,
        prompt_tokens: &Bound<'_, PyAny>,
        max_output_tokens: &Bound<'_, PyAny>,
    ) -> PyResult<Option<u64>> {
        let prompt_tokens = extract_u64(prompt_tokens, "prompt_tokens")?;
        let max_output_tokens = extract_u64(max_output_tokens, "max_output_tokens")?;
        Ok(self
            .inner
            .estimate_cost_micro_usd(prompt_tokens, max_output_tokens))
    }

    fn __repr__(&self) -> String {
        format!(
            "RouteTarget(route_id={:?}, provider={:?}, model={:?}, weight={}, enabled={})",
            self.inner.route_id.as_str(),
            self.inner.provider.as_str(),
            self.inner.model.as_str(),
            self.inner.weight,
            self.inner.enabled
        )
    }
}

/// Converts kernel route targets into their Python wrappers.
pub(crate) fn route_targets<'a>(
    targets: impl IntoIterator<Item = &'a CoreRouteTarget>,
) -> Vec<RouteTarget> {
    targets
        .into_iter()
        .cloned()
        .map(RouteTarget::from)
        .collect()
}

/// Deterministic routing choice emitted by `RoutingPolicy.select`.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct RouteDecision {
    inner: CoreRouteDecision,
}

#[pymethods]
impl RouteDecision {
    #[getter]
    fn policy_version(&self) -> u64 {
        self.inner.policy_version.get()
    }

    #[getter]
    fn primary(&self) -> RouteTarget {
        self.inner.primary.clone().into()
    }

    #[getter]
    fn fallbacks(&self) -> Vec<RouteTarget> {
        route_targets(&self.inner.fallbacks)
    }

    #[getter]
    fn estimated_cost_micro_usd(&self) -> u64 {
        self.inner.estimated_cost_micro_usd
    }

    fn __repr__(&self) -> String {
        format!(
            "RouteDecision(policy_version={}, primary={:?}, fallbacks={}, estimated_cost_micro_usd={})",
            self.inner.policy_version.get(),
            self.inner.primary.route_id.as_str(),
            self.inner.fallbacks.len(),
            self.inner.estimated_cost_micro_usd
        )
    }
}

/// Immutable versioned routing table evaluated deterministically per request.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct RoutingPolicy {
    pub(crate) inner: CoreRoutingPolicy,
}

#[pymethods]
impl RoutingPolicy {
    #[new]
    fn new(version: &Bound<'_, PyAny>, targets: &Bound<'_, PyAny>) -> PyResult<Self> {
        let version = PolicyVersion(extract_u64(version, "version")?);
        let targets = extract_class_seq(targets, "targets", "RouteTarget", |t: &RouteTarget| {
            t.inner.clone()
        })?;
        Ok(Self {
            inner: CoreRoutingPolicy { version, targets },
        })
    }

    #[getter]
    fn version(&self) -> u64 {
        self.inner.version.get()
    }

    #[getter]
    fn targets(&self) -> Vec<RouteTarget> {
        route_targets(&self.inner.targets)
    }

    #[staticmethod]
    #[pyo3(signature = (messages, framing_per_message=None, conversation_overhead=None))]
    fn byte_level_token_upper_bound(
        messages: &Bound<'_, PyAny>,
        framing_per_message: Option<&Bound<'_, PyAny>>,
        conversation_overhead: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<u64> {
        let messages = parse_messages(messages)?;
        let framing = extract_or(framing_per_message, "framing_per_message", 16, extract_u64)?;
        let overhead = extract_or(
            conversation_overhead,
            "conversation_overhead",
            16,
            extract_u64,
        )?;
        CoreRoutingPolicy::byte_level_token_upper_bound(&messages, framing, overhead)
            .ok_or_else(|| PyValueError::new_err("byte-level token upper bound overflowed u64"))
    }

    #[pyo3(signature = (
        session_id,
        request_id,
        messages,
        max_output_tokens,
        prompt_tokens_upper_bound,
        *,
        route_hint=None,
        max_cost_micro_usd=None,
        routing_seed=None,
        task_group=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn select(
        &self,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        messages: &Bound<'_, PyAny>,
        max_output_tokens: &Bound<'_, PyAny>,
        prompt_tokens_upper_bound: &Bound<'_, PyAny>,
        route_hint: Option<&str>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        routing_seed: Option<&Bound<'_, PyAny>>,
        task_group: Option<&str>,
    ) -> PyResult<RouteDecision> {
        let request = ChatRequest {
            session: SessionId(extract_u64(session_id, "session_id")?),
            request_id: RequestId(extract_u64(request_id, "request_id")?),
            messages: parse_messages(messages)?,
            max_output_tokens: extract_u32(max_output_tokens, "max_output_tokens")?,
            prompt_tokens_upper_bound: Some(extract_u64(
                prompt_tokens_upper_bound,
                "prompt_tokens_upper_bound",
            )?),
            route_hint: parse_optional_name(route_hint, "route_hint")?,
            max_cost_micro_usd: max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            routing_seed: extract_or(routing_seed, "routing_seed", 0, extract_u64)?,
            task_group: parse_optional_name(task_group, "task_group")?,
        };
        let decision = self.inner.select(&request).map_err(value_err)?;
        Ok(RouteDecision { inner: decision })
    }

    fn __repr__(&self) -> String {
        format!(
            "RoutingPolicy(version={}, targets={})",
            self.inner.version.get(),
            self.inner.targets.len()
        )
    }
}

/// Outcome emitted by a single RLVR verifier hook on a completed model turn.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct VerifierSignal {
    pub(crate) inner: CoreVerifierSignal,
}

#[pymethods]
impl VerifierSignal {
    #[new]
    #[pyo3(signature = (verifier_id, passed, score_bps, cost_work=None, detail=""))]
    fn new(
        verifier_id: &str,
        passed: &Bound<'_, PyAny>,
        score_bps: &Bound<'_, PyAny>,
        cost_work: Option<&Bound<'_, PyAny>>,
        detail: &str,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreVerifierSignal::new(
                parse_name(verifier_id, "verifier_id")?,
                extract_bool(passed, "passed")?,
                extract_i32(score_bps, "score_bps")?,
                extract_or(cost_work, "cost_work", 1, extract_u64)?,
                detail,
            ),
        })
    }

    #[getter]
    fn verifier_id(&self) -> &str {
        self.inner.verifier_id.as_str()
    }

    #[getter]
    fn passed(&self) -> bool {
        self.inner.passed
    }

    #[getter]
    fn score_bps(&self) -> i32 {
        self.inner.score_bps()
    }

    #[getter]
    fn cost_work(&self) -> u64 {
        self.inner.cost_work
    }

    #[getter]
    fn detail(&self) -> &str {
        &self.inner.detail
    }

    fn __repr__(&self) -> String {
        format!(
            "VerifierSignal(verifier_id={:?}, passed={}, score_bps={})",
            self.inner.verifier_id.as_str(),
            self.inner.passed,
            self.inner.score_bps()
        )
    }
}

/// Immutable RLVR episode record: one routed, verified, and metered gateway turn.
#[pyclass(frozen, module = "lupum.loup")]
pub(crate) struct EpisodeRecord {
    pub(crate) inner: CoreEpisodeRecord,
    pub(crate) spoor: Option<EpisodeSpoorProvenance>,
}

impl From<CoreEpisodeRecord> for EpisodeRecord {
    fn from(inner: CoreEpisodeRecord) -> Self {
        Self { inner, spoor: None }
    }
}

impl EpisodeRecord {
    pub(crate) fn from_with_spoor(
        inner: CoreEpisodeRecord,
        spoor: Option<EpisodeSpoorProvenance>,
    ) -> Self {
        Self { inner, spoor }
    }
}

#[pymethods]
impl EpisodeRecord {
    #[new]
    #[pyo3(signature = (
        episode_id,
        partition,
        log_offset,
        session_id,
        request_id,
        policy_version,
        route_id,
        provider,
        model,
        content,
        prompt_tokens,
        completion_tokens,
        cost_micro_usd,
        verifiers,
        *,
        cached_tokens=None,
        latency_us=None,
        task_group=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn new(
        episode_id: &Bound<'_, PyAny>,
        partition: &Bound<'_, PyAny>,
        log_offset: &Bound<'_, PyAny>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        policy_version: &Bound<'_, PyAny>,
        route_id: &str,
        provider: &str,
        model: &str,
        content: &str,
        prompt_tokens: &Bound<'_, PyAny>,
        completion_tokens: &Bound<'_, PyAny>,
        cost_micro_usd: &Bound<'_, PyAny>,
        verifiers: &Bound<'_, PyAny>,
        cached_tokens: Option<&Bound<'_, PyAny>>,
        latency_us: Option<&Bound<'_, PyAny>>,
        task_group: Option<&str>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreEpisodeRecord {
                episode_id: EpisodeId(extract_u64(episode_id, "episode_id")?),
                partition: PartitionId(extract_u32(partition, "partition")?),
                log_offset: Offset(extract_u64(log_offset, "log_offset")?),
                session: SessionId(extract_u64(session_id, "session_id")?),
                request_id: RequestId(extract_u64(request_id, "request_id")?),
                task_group: parse_optional_name(task_group, "task_group")?,
                policy_version: PolicyVersion(extract_u64(policy_version, "policy_version")?),
                route_id: parse_name(route_id, "route_id")?,
                response: ChatResponse {
                    provider: parse_name(provider, "provider")?,
                    model: parse_name(model, "model")?,
                    content: content.to_owned(),
                    usage: TokenUsage {
                        prompt_tokens: extract_u64(prompt_tokens, "prompt_tokens")?,
                        completion_tokens: extract_u64(completion_tokens, "completion_tokens")?,
                        cached_tokens: extract_or(cached_tokens, "cached_tokens", 0, extract_u64)?,
                    },
                    latency_us: extract_or(latency_us, "latency_us", 0, extract_u64)?,
                },
                cost_micro_usd: extract_u64(cost_micro_usd, "cost_micro_usd")?,
                verifiers: extract_class_seq(
                    verifiers,
                    "verifiers",
                    "VerifierSignal",
                    |v: &VerifierSignal| v.inner.clone(),
                )?,
                stages: Vec::new(),
            },
            spoor: None,
        })
    }

    #[getter]
    fn episode_id(&self) -> u64 {
        self.inner.episode_id.get()
    }

    #[getter]
    fn partition(&self) -> u32 {
        self.inner.partition.get()
    }

    #[getter]
    fn log_offset(&self) -> u64 {
        self.inner.log_offset.get()
    }

    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session.get()
    }

    #[getter]
    fn request_id(&self) -> u64 {
        self.inner.request_id.get()
    }

    #[getter]
    fn policy_version(&self) -> u64 {
        self.inner.policy_version.get()
    }

    #[getter]
    fn route_id(&self) -> &str {
        self.inner.route_id.as_str()
    }

    #[getter]
    fn provider(&self) -> &str {
        self.inner.response.provider.as_str()
    }

    #[getter]
    fn model(&self) -> &str {
        self.inner.response.model.as_str()
    }

    #[getter]
    fn content(&self) -> &str {
        &self.inner.response.content
    }

    #[getter]
    fn prompt_tokens(&self) -> u64 {
        self.inner.response.usage.prompt_tokens
    }

    #[getter]
    fn completion_tokens(&self) -> u64 {
        self.inner.response.usage.completion_tokens
    }

    #[getter]
    fn cost_micro_usd(&self) -> u64 {
        self.inner.cost_micro_usd
    }

    #[getter]
    fn all_verifiers_passed(&self) -> bool {
        self.inner.all_verifiers_passed()
    }

    #[getter]
    fn mean_score_bps(&self) -> i32 {
        self.inner.mean_score_bps()
    }

    #[getter]
    fn total_tokens(&self) -> u64 {
        self.inner.total_tokens()
    }

    #[getter]
    fn verifiers(&self) -> Vec<VerifierSignal> {
        self.inner
            .verifiers
            .iter()
            .cloned()
            .map(|inner| VerifierSignal { inner })
            .collect()
    }

    #[getter]
    fn spoor_confidentiality(&self) -> Option<&'static str> {
        self.spoor
            .as_ref()
            .map(|s| policy_classification_str(s.trail.confidentiality))
    }

    #[getter]
    fn spoor_integrity(&self) -> Option<&'static str> {
        self.spoor.as_ref().map(|s| s.trail.integrity.as_str())
    }

    #[getter]
    fn spoor_sources(&self) -> Option<Vec<u32>> {
        self.spoor
            .as_ref()
            .map(|s| spoor_sources_to_u32(&s.trail.sources))
    }

    #[getter]
    fn spoor_rises(&self) -> Option<u32> {
        self.spoor.as_ref().map(|s| s.rises)
    }

    fn __repr__(&self) -> String {
        format!(
            "EpisodeRecord(episode_id={}, route_id={:?}, passed={}, total_tokens={})",
            self.inner.episode_id.get(),
            self.inner.route_id.as_str(),
            self.inner.all_verifiers_passed(),
            self.inner.total_tokens()
        )
    }
}
