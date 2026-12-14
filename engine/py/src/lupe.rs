//! `lupum.lupe`: pre-commit metered step executor.

use std::sync::atomic::AtomicBool;

use lupum::{
    hce::{
        BlockSignature as CoreBlockSignature, FlagCancellation, WorkBudget as CoreWorkBudget,
        WorkResource, WorkUsage as CoreWorkUsage,
    },
    loup::{ChatRequest, RequestId, SessionId, ValidatedName},
    lupe::{
        AdmitOutcome as CoreAdmitOutcome, ExecutionReceipt as CoreExecutionReceipt,
        ExecutionStep as CoreExecutionStep, LupeExecutor as CoreLupeExecutor, StepVerdict,
    },
};
use pyo3::{exceptions::PyValueError, prelude::*};

use crate::convert::{
    extract_bool, extract_class_seq, extract_or, extract_u32, extract_u64, extract_usize,
    parse_messages, parse_name, parse_optional_name, value_err,
};

fn resource_name(resource: WorkResource) -> &'static str {
    match resource {
        WorkResource::ReadWords => "read_words",
        WorkResource::Rounds => "rounds",
        WorkResource::Actions => "actions",
    }
}

/// Resource ceilings enforced by `LupeExecutor`.
#[pyclass(frozen, module = "lupum.lupe")]
struct WorkBudget {
    inner: CoreWorkBudget,
}

#[pymethods]
impl WorkBudget {
    #[new]
    fn new(
        max_read_words: &Bound<'_, PyAny>,
        max_rounds: &Bound<'_, PyAny>,
        max_actions: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreWorkBudget::new(
                extract_u64(max_read_words, "max_read_words")?,
                extract_u64(max_rounds, "max_rounds")?,
                extract_u64(max_actions, "max_actions")?,
            ),
        })
    }

    #[staticmethod]
    fn unbounded() -> Self {
        Self {
            inner: CoreWorkBudget::UNBOUNDED,
        }
    }

    #[getter]
    fn max_read_words(&self) -> u64 {
        self.inner.max_read_words
    }

    #[getter]
    fn max_rounds(&self) -> u64 {
        self.inner.max_rounds
    }

    #[getter]
    fn max_actions(&self) -> u64 {
        self.inner.max_actions
    }

    fn __repr__(&self) -> String {
        format!(
            "WorkBudget(max_read_words={}, max_rounds={}, max_actions={})",
            self.inner.max_read_words, self.inner.max_rounds, self.inner.max_actions
        )
    }
}

/// Cumulative logical work billed across admitted steps.
#[pyclass(frozen, module = "lupum.lupe")]
struct WorkUsage {
    inner: CoreWorkUsage,
}

#[pymethods]
impl WorkUsage {
    #[getter]
    fn read_words(&self) -> u64 {
        self.inner.read_words
    }

    #[getter]
    fn rounds(&self) -> u64 {
        self.inner.rounds
    }

    #[getter]
    fn actions(&self) -> u64 {
        self.inner.actions
    }

    fn __repr__(&self) -> String {
        format!(
            "WorkUsage(read_words={}, rounds={}, actions={})",
            self.inner.read_words, self.inner.rounds, self.inner.actions
        )
    }
}

/// Checked `(delta, peak)` block signature enforcing `delta <= peak`.
#[pyclass(frozen, module = "lupum.lupe")]
struct BlockSignature {
    inner: CoreBlockSignature,
}

#[pymethods]
impl BlockSignature {
    #[getter]
    fn delta(&self) -> u64 {
        self.inner.delta()
    }

    #[getter]
    fn peak(&self) -> u64 {
        self.inner.peak()
    }

    fn __repr__(&self) -> String {
        format!(
            "BlockSignature(delta={}, peak={})",
            self.inner.delta(),
            self.inner.peak()
        )
    }
}

/// Single discrete step admitted into a `LupeExecutor` plan.
///
/// Invariant: every instance has a valid block signature (checked at construction).
#[pyclass(frozen, module = "lupum.lupe")]
struct ExecutionStep {
    inner: CoreExecutionStep,
}

impl ExecutionStep {
    fn checked(step: CoreExecutionStep) -> PyResult<Self> {
        step.block_signature().map_err(value_err)?;
        Ok(Self { inner: step })
    }
}

#[pymethods]
impl ExecutionStep {
    #[staticmethod]
    #[pyo3(signature = (
        session_id,
        request_id,
        messages,
        max_output_tokens,
        read_words,
        *,
        prompt_tokens_upper_bound=None,
        route_hint=None,
        max_cost_micro_usd=None,
        routing_seed=None,
        task_group=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn model_turn(
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        messages: &Bound<'_, PyAny>,
        max_output_tokens: &Bound<'_, PyAny>,
        read_words: &Bound<'_, PyAny>,
        prompt_tokens_upper_bound: Option<&Bound<'_, PyAny>>,
        route_hint: Option<&str>,
        max_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        routing_seed: Option<&Bound<'_, PyAny>>,
        task_group: Option<&str>,
    ) -> PyResult<Self> {
        let request = ChatRequest {
            session: SessionId(extract_u64(session_id, "session_id")?),
            request_id: RequestId(extract_u64(request_id, "request_id")?),
            messages: parse_messages(messages)?,
            max_output_tokens: extract_u32(max_output_tokens, "max_output_tokens")?,
            prompt_tokens_upper_bound: prompt_tokens_upper_bound
                .map(|v| extract_u64(v, "prompt_tokens_upper_bound"))
                .transpose()?,
            route_hint: parse_optional_name(route_hint, "route_hint")?,
            max_cost_micro_usd: max_cost_micro_usd
                .map(|v| extract_u64(v, "max_cost_micro_usd"))
                .transpose()?,
            routing_seed: extract_or(routing_seed, "routing_seed", 0, extract_u64)?,
            task_group: parse_optional_name(task_group, "task_group")?,
        };
        Self::checked(CoreExecutionStep::ModelTurn {
            request,
            read_words: extract_u64(read_words, "read_words")?,
        })
    }

    #[staticmethod]
    #[pyo3(signature = (tool, input, read_words, peak_work=None))]
    fn tool_call(
        tool: &str,
        input: &str,
        read_words: &Bound<'_, PyAny>,
        peak_work: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        Self::checked(CoreExecutionStep::ToolCall {
            tool: parse_name(tool, "tool")?,
            input: input.to_owned(),
            read_words: extract_u64(read_words, "read_words")?,
            peak_work: extract_or(peak_work, "peak_work", 0, extract_u64)?,
        })
    }

    #[staticmethod]
    fn verify_check(verifier_id: &str, read_words: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::checked(CoreExecutionStep::VerifyCheck {
            verifier_id: parse_name(verifier_id, "verifier_id")?,
            read_words: extract_u64(read_words, "read_words")?,
        })
    }

    #[getter]
    fn kind(&self) -> &'static str {
        match self.inner {
            CoreExecutionStep::ModelTurn { .. } => "model_turn",
            CoreExecutionStep::ToolCall { .. } => "tool_call",
            CoreExecutionStep::VerifyCheck { .. } => "verify_check",
        }
    }

    #[getter]
    fn read_words(&self) -> u64 {
        match self.inner {
            CoreExecutionStep::ModelTurn { read_words, .. }
            | CoreExecutionStep::ToolCall { read_words, .. }
            | CoreExecutionStep::VerifyCheck { read_words, .. } => read_words,
        }
    }

    #[getter]
    fn name(&self) -> Option<&str> {
        match &self.inner {
            CoreExecutionStep::ModelTurn { request, .. } => {
                request.route_hint.as_ref().map(ValidatedName::as_str)
            }
            CoreExecutionStep::ToolCall { tool, .. } => Some(tool.as_str()),
            CoreExecutionStep::VerifyCheck { verifier_id, .. } => Some(verifier_id.as_str()),
        }
    }

    fn work_charge(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.work_charge(),
        }
    }

    fn block_signature(&self) -> PyResult<BlockSignature> {
        let sig = self.inner.block_signature().map_err(value_err)?;
        Ok(BlockSignature { inner: sig })
    }

    fn __repr__(&self) -> String {
        format!(
            "ExecutionStep(kind={:?}, read_words={})",
            self.kind(),
            self.read_words()
        )
    }
}

/// Receipt recorded after a single admitted step completes.
#[pyclass(frozen, module = "lupum.lupe")]
struct ExecutionReceipt {
    inner: CoreExecutionReceipt,
}

#[pymethods]
impl ExecutionReceipt {
    #[getter]
    fn step_index(&self) -> usize {
        self.inner.step_index
    }

    #[getter]
    fn verdict_kind(&self) -> &'static str {
        match self.inner.verdict {
            StepVerdict::Certified(()) => "certified",
            StepVerdict::Refuted(_) => "refuted",
            StepVerdict::Inconclusive(_) => "inconclusive",
            StepVerdict::Refused(_) => "refused",
        }
    }

    #[getter]
    fn verdict_detail(&self) -> Option<&str> {
        match &self.inner.verdict {
            StepVerdict::Certified(()) => None,
            StepVerdict::Refuted(detail)
            | StepVerdict::Inconclusive(detail)
            | StepVerdict::Refused(detail) => Some(detail.as_str()),
        }
    }

    #[getter]
    fn cumulative_usage(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.cumulative_usage,
        }
    }

    #[getter]
    fn summary(&self) -> &str {
        &self.inner.summary
    }

    fn __repr__(&self) -> String {
        format!(
            "ExecutionReceipt(step_index={}, verdict_kind={:?})",
            self.inner.step_index,
            self.verdict_kind()
        )
    }
}

/// Typed outcome returned by `LupeExecutor.admit_next`.
#[pyclass(frozen, module = "lupum.lupe")]
struct AdmitOutcome {
    inner: CoreAdmitOutcome,
}

#[pymethods]
impl AdmitOutcome {
    #[getter]
    fn kind(&self) -> &'static str {
        match self.inner {
            CoreAdmitOutcome::Ready { .. } => "ready",
            CoreAdmitOutcome::Finished { .. } => "finished",
            CoreAdmitOutcome::Cancelled { .. } => "cancelled",
            CoreAdmitOutcome::BudgetRefused { .. } => "budget_refused",
            CoreAdmitOutcome::PeakWorkRefused { .. } => "peak_work_refused",
        }
    }

    #[getter]
    fn step_index(&self) -> Option<usize> {
        match self.inner {
            CoreAdmitOutcome::Ready { step_index, .. } => Some(step_index),
            _ => None,
        }
    }

    #[getter]
    fn step(&self) -> Option<ExecutionStep> {
        match &self.inner {
            CoreAdmitOutcome::Ready { step, .. } => Some(ExecutionStep {
                inner: step.clone(),
            }),
            _ => None,
        }
    }

    #[getter]
    fn signature(&self) -> Option<BlockSignature> {
        match self.inner {
            CoreAdmitOutcome::Ready { signature, .. } => Some(BlockSignature { inner: signature }),
            _ => None,
        }
    }

    #[getter]
    fn usage(&self) -> WorkUsage {
        let usage = match self.inner {
            CoreAdmitOutcome::Ready { usage, .. }
            | CoreAdmitOutcome::Finished { usage }
            | CoreAdmitOutcome::Cancelled { usage }
            | CoreAdmitOutcome::BudgetRefused { usage, .. }
            | CoreAdmitOutcome::PeakWorkRefused { usage, .. } => usage,
        };
        WorkUsage { inner: usage }
    }

    #[getter]
    fn exceeded_resource(&self) -> Option<&'static str> {
        match self.inner {
            CoreAdmitOutcome::BudgetRefused { exceeded, .. } => {
                Some(resource_name(exceeded.resource))
            }
            _ => None,
        }
    }

    #[getter]
    fn exceeded_requested(&self) -> Option<u64> {
        match self.inner {
            CoreAdmitOutcome::BudgetRefused { exceeded, .. } => Some(exceeded.requested),
            _ => None,
        }
    }

    #[getter]
    fn exceeded_remaining(&self) -> Option<u64> {
        match self.inner {
            CoreAdmitOutcome::BudgetRefused { exceeded, .. } => Some(exceeded.remaining),
            _ => None,
        }
    }

    #[getter]
    fn required_peak(&self) -> Option<u64> {
        match self.inner {
            CoreAdmitOutcome::PeakWorkRefused { required_peak, .. } => Some(required_peak),
            _ => None,
        }
    }

    #[getter]
    fn remaining_total_work(&self) -> Option<u64> {
        match self.inner {
            CoreAdmitOutcome::PeakWorkRefused {
                remaining_total_work,
                ..
            } => Some(remaining_total_work),
            _ => None,
        }
    }

    fn __repr__(&self) -> String {
        format!("AdmitOutcome(kind={:?})", self.kind())
    }
}

/// Sans-I/O metered executor kernel advancing an admitted step sequence.
#[pyclass(module = "lupum.lupe")]
struct LupeExecutor {
    inner: CoreLupeExecutor,
}

#[pymethods]
impl LupeExecutor {
    #[new]
    #[pyo3(signature = (steps, budget, max_steps=None))]
    fn new(
        steps: &Bound<'_, PyAny>,
        budget: &WorkBudget,
        max_steps: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let steps = extract_class_seq(steps, "steps", "ExecutionStep", |s: &ExecutionStep| {
            s.inner.clone()
        })?;
        let max_steps = extract_or(
            max_steps,
            "max_steps",
            CoreLupeExecutor::DEFAULT_MAX_STEPS,
            extract_usize,
        )?;
        let inner = CoreLupeExecutor::new(steps, budget.inner, max_steps).map_err(value_err)?;
        Ok(Self { inner })
    }

    #[getter]
    fn plan_signature(&self) -> BlockSignature {
        BlockSignature {
            inner: self.inner.plan_signature(),
        }
    }

    #[getter]
    fn usage(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.usage(),
        }
    }

    #[getter]
    fn remaining_steps(&self) -> usize {
        self.inner.remaining_steps()
    }

    #[getter]
    fn receipts(&self) -> Vec<ExecutionReceipt> {
        self.inner
            .receipts()
            .iter()
            .cloned()
            .map(|inner| ExecutionReceipt { inner })
            .collect()
    }

    #[pyo3(signature = (cancelled=None))]
    fn admit_next(&mut self, cancelled: Option<&Bound<'_, PyAny>>) -> PyResult<AdmitOutcome> {
        let flag = AtomicBool::new(extract_or(cancelled, "cancelled", false, extract_bool)?);
        let outcome = self
            .inner
            .admit_next(&FlagCancellation::new(&flag))
            .map_err(value_err)?;
        Ok(AdmitOutcome { inner: outcome })
    }

    #[pyo3(signature = (step_index, verdict, detail="", summary=""))]
    fn complete_step(
        &mut self,
        step_index: &Bound<'_, PyAny>,
        verdict: &str,
        detail: &str,
        summary: &str,
    ) -> PyResult<ExecutionReceipt> {
        let step_index = extract_usize(step_index, "step_index")?;
        let verdict = match verdict {
            "certified" => StepVerdict::Certified(()),
            "refuted" => StepVerdict::Refuted(detail.to_owned()),
            "inconclusive" => StepVerdict::Inconclusive(detail.to_owned()),
            "refused" => StepVerdict::Refused(detail.to_owned()),
            _ => {
                return Err(PyValueError::new_err(format!(
                    "unknown verdict {verdict:?}; expected 'certified', 'refuted', 'inconclusive', or 'refused'"
                )));
            }
        };
        let receipt = self
            .inner
            .complete_step(step_index, verdict, summary)
            .map_err(value_err)?
            .clone();
        Ok(ExecutionReceipt { inner: receipt })
    }

    fn __repr__(&self) -> String {
        format!(
            "LupeExecutor(remaining_steps={}, receipts={})",
            self.inner.remaining_steps(),
            self.inner.receipts().len()
        )
    }
}

/// Populates `lupum._native.lupe`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<WorkBudget>()?;
    module.add_class::<WorkUsage>()?;
    module.add_class::<BlockSignature>()?;
    module.add_class::<ExecutionStep>()?;
    module.add_class::<ExecutionReceipt>()?;
    module.add_class::<AdmitOutcome>()?;
    module.add_class::<LupeExecutor>()?;
    Ok(())
}
