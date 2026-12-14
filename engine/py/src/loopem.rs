//! `lupum.loopem`: deterministic closed-loop autopilot kernel with lease fencing and billing.

use lupum::{
    hce::WorkBudget,
    loopem::{
        AutopilotCommand as CoreAutopilotCommand, AutopilotConfig as CoreAutopilotConfig,
        AutopilotKernel as CoreAutopilotKernel, DispatchFailure,
        SessionRequestAllocator as CoreSessionRequestAllocator, SpendBasis,
        SpendStatus as CoreSpendStatus, TurnRouteSelection as CoreTurnRouteSelection,
    },
    loup::{
        EpisodeId, Epoch, Offset, PartitionId, RequestId, RoutingPolicy as CoreRoutingPolicy,
        SessionId, Tick, ValidatedName,
    },
};
use pyo3::{exceptions::PyValueError, prelude::*};

use crate::{
    convert::{
        extract_bool, extract_or, extract_u32, extract_u64, extract_u128, halt_reason_name,
        parse_optional_name, role_name, state_name, value_err,
    },
    types::{EpisodeRecord, LeaseToken, RouteTarget, RoutingPolicy, VerifierSignal},
};

fn parse_spend_basis(raw: &str) -> PyResult<SpendBasis> {
    match raw {
        "measured" => Ok(SpendBasis::Measured),
        "estimated" => Ok(SpendBasis::Estimated),
        _ => Err(PyValueError::new_err(format!(
            "unknown spend_basis {raw:?}; expected 'measured' or 'estimated'"
        ))),
    }
}

/// Identifies one dispatched attempt: `(partition, session, request)`.
fn attempt_key(
    partition: &Bound<'_, PyAny>,
    session_id: &Bound<'_, PyAny>,
    request_id: &Bound<'_, PyAny>,
) -> PyResult<(PartitionId, SessionId, RequestId)> {
    Ok((
        PartitionId(extract_u32(partition, "partition")?),
        SessionId(extract_u64(session_id, "session_id")?),
        RequestId(extract_u64(request_id, "request_id")?),
    ))
}

/// Hard resource and safety ceilings governing one `AutopilotKernel` run.
#[pyclass(frozen, module = "lupum.loopem")]
struct AutopilotConfig {
    inner: CoreAutopilotConfig,
}

#[pymethods]
impl AutopilotConfig {
    #[new]
    #[pyo3(signature = (
        *,
        max_turns=None,
        max_total_tokens=None,
        max_total_cost_micro_usd=None,
        max_consecutive_failures=None,
        max_output_tokens_per_turn=None,
        max_read_words=None,
        max_rounds=None,
        max_actions=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn new(
        max_turns: Option<&Bound<'_, PyAny>>,
        max_total_tokens: Option<&Bound<'_, PyAny>>,
        max_total_cost_micro_usd: Option<&Bound<'_, PyAny>>,
        max_consecutive_failures: Option<&Bound<'_, PyAny>>,
        max_output_tokens_per_turn: Option<&Bound<'_, PyAny>>,
        max_read_words: Option<&Bound<'_, PyAny>>,
        max_rounds: Option<&Bound<'_, PyAny>>,
        max_actions: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let def = CoreAutopilotConfig::default();
        Ok(Self {
            inner: CoreAutopilotConfig {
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
                work_budget: WorkBudget::new(
                    extract_or(
                        max_read_words,
                        "max_read_words",
                        def.work_budget.max_read_words,
                        extract_u64,
                    )?,
                    extract_or(
                        max_rounds,
                        "max_rounds",
                        def.work_budget.max_rounds,
                        extract_u64,
                    )?,
                    extract_or(
                        max_actions,
                        "max_actions",
                        def.work_budget.max_actions,
                        extract_u64,
                    )?,
                ),
            },
        })
    }

    #[getter]
    fn max_turns(&self) -> u32 {
        self.inner.max_turns
    }

    #[getter]
    fn max_total_tokens(&self) -> u64 {
        self.inner.max_total_tokens
    }

    #[getter]
    fn max_total_cost_micro_usd(&self) -> u64 {
        self.inner.max_total_cost_micro_usd
    }

    #[getter]
    fn max_consecutive_failures(&self) -> u32 {
        self.inner.max_consecutive_failures
    }

    #[getter]
    fn max_output_tokens_per_turn(&self) -> u32 {
        self.inner.max_output_tokens_per_turn
    }

    fn __repr__(&self) -> String {
        format!(
            "AutopilotConfig(max_turns={}, max_total_tokens={}, max_total_cost_micro_usd={})",
            self.inner.max_turns, self.inner.max_total_tokens, self.inner.max_total_cost_micro_usd
        )
    }
}

/// Single-attempt route and verified token/cost reservation chosen for one autopilot turn.
#[pyclass(frozen, module = "lupum.loopem")]
struct TurnRouteSelection {
    inner: CoreTurnRouteSelection,
}

#[pymethods]
impl TurnRouteSelection {
    #[getter]
    fn policy_version(&self) -> u64 {
        self.inner.policy_version.get()
    }

    #[getter]
    fn route_id(&self) -> &str {
        self.inner.target.route_id.as_str()
    }

    #[getter]
    fn provider(&self) -> &str {
        self.inner.target.provider.as_str()
    }

    #[getter]
    fn model(&self) -> &str {
        self.inner.target.model.as_str()
    }

    #[getter]
    fn verified_prompt_bound(&self) -> u64 {
        self.inner.verified_prompt_bound
    }

    #[getter]
    fn max_output_tokens(&self) -> u32 {
        self.inner.max_output_tokens
    }

    #[getter]
    fn estimated_cost_micro_usd(&self) -> u64 {
        self.inner.estimated_cost_micro_usd
    }

    #[getter]
    fn eligible_routes(&self) -> Vec<&str> {
        self.inner
            .eligible_routes
            .iter()
            .map(ValidatedName::as_str)
            .collect()
    }

    #[getter]
    fn routing_seed(&self) -> u64 {
        self.inner.request.routing_seed
    }

    fn __repr__(&self) -> String {
        format!(
            "TurnRouteSelection(route_id={:?}, max_output_tokens={}, estimated_cost_micro_usd={})",
            self.inner.target.route_id.as_str(),
            self.inner.max_output_tokens,
            self.inner.estimated_cost_micro_usd
        )
    }
}

/// Pure command emitted by `AutopilotKernel`.
#[pyclass(frozen, module = "lupum.loopem")]
struct AutopilotCommand {
    inner: CoreAutopilotCommand,
}

impl From<CoreAutopilotCommand> for AutopilotCommand {
    fn from(inner: CoreAutopilotCommand) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl AutopilotCommand {
    #[getter]
    fn kind(&self) -> &'static str {
        match self.inner {
            CoreAutopilotCommand::DispatchTurn { .. } => "dispatch_turn",
            CoreAutopilotCommand::CancelPending { .. } => "cancel_pending",
            CoreAutopilotCommand::BillingSettlementPending { .. } => "billing_settlement_pending",
            CoreAutopilotCommand::BillingCancelPending { .. } => "billing_cancel_pending",
            CoreAutopilotCommand::Finish { .. } => "finish",
            CoreAutopilotCommand::Halt { .. } => "halt",
        }
    }

    #[getter]
    fn partition(&self) -> Option<u32> {
        match self.inner {
            CoreAutopilotCommand::DispatchTurn { partition, .. }
            | CoreAutopilotCommand::CancelPending { partition, .. }
            | CoreAutopilotCommand::BillingCancelPending { partition, .. } => Some(partition.get()),
            _ => None,
        }
    }

    #[getter]
    fn turn(&self) -> Option<u64> {
        match self.inner {
            CoreAutopilotCommand::DispatchTurn { turn, .. } => Some(turn.get()),
            _ => None,
        }
    }

    #[getter]
    fn session_id(&self) -> Option<u64> {
        match &self.inner {
            CoreAutopilotCommand::DispatchTurn { request, .. } => Some(request.session.get()),
            CoreAutopilotCommand::CancelPending { session, .. }
            | CoreAutopilotCommand::BillingCancelPending { session, .. } => Some(session.get()),
            _ => None,
        }
    }

    #[getter]
    fn request_id(&self) -> Option<u64> {
        match &self.inner {
            CoreAutopilotCommand::DispatchTurn { request, .. } => Some(request.request_id.get()),
            CoreAutopilotCommand::CancelPending { request_id, .. } => Some(request_id.get()),
            _ => None,
        }
    }

    #[getter]
    fn remaining_token_budget(&self) -> Option<u64> {
        match self.inner {
            CoreAutopilotCommand::DispatchTurn {
                remaining_token_budget,
                ..
            } => Some(remaining_token_budget),
            _ => None,
        }
    }

    #[getter]
    fn max_output_tokens(&self) -> Option<u32> {
        match &self.inner {
            CoreAutopilotCommand::DispatchTurn { request, .. } => Some(request.max_output_tokens),
            _ => None,
        }
    }

    #[getter]
    fn routing_seed(&self) -> Option<u64> {
        match &self.inner {
            CoreAutopilotCommand::DispatchTurn { request, .. } => Some(request.routing_seed),
            _ => None,
        }
    }

    #[getter]
    fn messages(&self) -> Option<Vec<(&'static str, &str)>> {
        match &self.inner {
            CoreAutopilotCommand::DispatchTurn { request, .. } => Some(
                request
                    .messages
                    .iter()
                    .map(|m| (role_name(m.role), m.content.as_str()))
                    .collect(),
            ),
            _ => None,
        }
    }

    #[getter]
    fn episode_id(&self) -> Option<u64> {
        match self.inner {
            CoreAutopilotCommand::Finish { episode_id, .. } => Some(episode_id.get()),
            CoreAutopilotCommand::BillingSettlementPending {
                candidate_episode, ..
            } => candidate_episode.map(EpisodeId::get),
            _ => None,
        }
    }

    #[getter]
    fn turns_executed(&self) -> Option<u32> {
        match self.inner {
            CoreAutopilotCommand::Finish { turns_executed, .. }
            | CoreAutopilotCommand::Halt { turns_executed, .. }
            | CoreAutopilotCommand::BillingSettlementPending { turns_executed, .. } => {
                Some(turns_executed)
            }
            _ => None,
        }
    }

    #[getter]
    fn pending_attempts(&self) -> Option<usize> {
        match self.inner {
            CoreAutopilotCommand::BillingSettlementPending {
                pending_attempts, ..
            }
            | CoreAutopilotCommand::BillingCancelPending {
                pending_attempts, ..
            } => Some(pending_attempts),
            _ => None,
        }
    }

    #[getter]
    fn halt_reason(&self) -> Option<String> {
        match self.inner {
            CoreAutopilotCommand::Halt { reason, .. } => Some(halt_reason_name(reason)),
            _ => None,
        }
    }

    fn __repr__(&self) -> String {
        format!("AutopilotCommand(kind={:?})", self.kind())
    }
}

/// Accounting certainty for cumulative token and cost totals.
#[pyclass(frozen, module = "lupum.loopem")]
struct SpendStatus {
    inner: CoreSpendStatus,
}

#[pymethods]
impl SpendStatus {
    #[getter]
    fn kind(&self) -> &'static str {
        match self.inner {
            CoreSpendStatus::Measured { .. } => "measured",
            CoreSpendStatus::Estimated { .. } => "estimated",
            CoreSpendStatus::Unresolved { .. } => "unresolved",
            CoreSpendStatus::Overflowed => "overflowed",
        }
    }

    #[getter]
    fn tokens(&self) -> Option<u128> {
        match self.inner {
            CoreSpendStatus::Measured { tokens, .. }
            | CoreSpendStatus::Estimated { tokens, .. }
            | CoreSpendStatus::Unresolved {
                accounted_tokens: tokens,
                ..
            } => Some(tokens),
            CoreSpendStatus::Overflowed => None,
        }
    }

    #[getter]
    fn cost_micro_usd(&self) -> Option<u128> {
        match self.inner {
            CoreSpendStatus::Measured { cost_micro_usd, .. }
            | CoreSpendStatus::Estimated { cost_micro_usd, .. }
            | CoreSpendStatus::Unresolved {
                accounted_cost_micro_usd: cost_micro_usd,
                ..
            } => Some(cost_micro_usd),
            CoreSpendStatus::Overflowed => None,
        }
    }

    #[getter]
    fn estimated_attempts(&self) -> Option<usize> {
        match self.inner {
            CoreSpendStatus::Estimated {
                estimated_attempts, ..
            } => Some(estimated_attempts),
            _ => None,
        }
    }

    #[getter]
    fn unresolved_request_id(&self) -> Option<u64> {
        match self.inner {
            CoreSpendStatus::Unresolved {
                unresolved_request_id,
                ..
            } => Some(unresolved_request_id.get()),
            _ => None,
        }
    }

    fn __repr__(&self) -> String {
        format!("SpendStatus(kind={:?})", self.kind())
    }
}

/// Per-partition, per-session monotonic request-ID allocator serializing autopilot runs.
#[pyclass(module = "lupum.loopem")]
struct SessionRequestAllocator {
    inner: CoreSessionRequestAllocator,
}

#[pymethods]
impl SessionRequestAllocator {
    #[new]
    fn new(partition: &Bound<'_, PyAny>) -> PyResult<Self> {
        let partition = PartitionId(extract_u32(partition, "partition")?);
        Ok(Self {
            inner: CoreSessionRequestAllocator::new(partition),
        })
    }

    #[getter]
    fn partition(&self) -> u32 {
        self.inner.partition().get()
    }

    fn has_active_reservation(&self, session_id: &Bound<'_, PyAny>) -> PyResult<bool> {
        let session = SessionId(extract_u64(session_id, "session_id")?);
        Ok(self.inner.has_active_reservation(session))
    }

    fn seed_floor(
        &mut self,
        session_id: &Bound<'_, PyAny>,
        min_next: &Bound<'_, PyAny>,
    ) -> PyResult<()> {
        let session = SessionId(extract_u64(session_id, "session_id")?);
        let min_next = RequestId(extract_u64(min_next, "min_next")?);
        self.inner.seed_floor(session, min_next).map_err(value_err)
    }

    fn mark_used(
        &mut self,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
    ) -> PyResult<()> {
        let session = SessionId(extract_u64(session_id, "session_id")?);
        let request_id = RequestId(extract_u64(request_id, "request_id")?);
        self.inner.mark_used(session, request_id).map_err(value_err)
    }

    #[pyo3(signature = (
        config,
        session_id,
        first_request_id,
        run_start_offset,
        lease,
        goal,
        *,
        route_hint=None,
        task_group=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn start_kernel(
        &mut self,
        config: &AutopilotConfig,
        session_id: &Bound<'_, PyAny>,
        first_request_id: &Bound<'_, PyAny>,
        run_start_offset: &Bound<'_, PyAny>,
        lease: &LeaseToken,
        goal: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
    ) -> PyResult<AutopilotKernel> {
        let kernel = self
            .inner
            .start_kernel(
                config.inner,
                SessionId(extract_u64(session_id, "session_id")?),
                RequestId(extract_u64(first_request_id, "first_request_id")?),
                Offset(extract_u64(run_start_offset, "run_start_offset")?),
                lease.inner,
                goal,
                parse_optional_name(route_hint, "route_hint")?,
                parse_optional_name(task_group, "task_group")?,
            )
            .map_err(value_err)?;
        Ok(AutopilotKernel { inner: kernel })
    }

    fn release_kernel(&mut self, kernel: &AutopilotKernel) -> PyResult<()> {
        self.inner.release_kernel(&kernel.inner).map_err(value_err)
    }

    fn __repr__(&self) -> String {
        format!(
            "SessionRequestAllocator(partition={})",
            self.inner.partition().get()
        )
    }
}

/// Deterministic closed-loop autopilot controller minted by `SessionRequestAllocator.start_kernel`.
#[pyclass(module = "lupum.loopem")]
struct AutopilotKernel {
    inner: CoreAutopilotKernel,
}

#[pymethods]
impl AutopilotKernel {
    #[getter]
    fn partition(&self) -> u32 {
        self.inner.partition().get()
    }

    #[getter]
    fn session_id(&self) -> u64 {
        self.inner.session().get()
    }

    #[getter]
    fn state(&self) -> &'static str {
        state_name(self.inner.state())
    }

    #[getter]
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }

    #[getter]
    fn is_billing_settled(&self) -> bool {
        self.inner.is_billing_settled()
    }

    #[getter]
    fn turns_executed(&self) -> u32 {
        self.inner.turns_executed()
    }

    #[getter]
    fn total_tokens(&self) -> u64 {
        self.inner.total_tokens()
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u64 {
        self.inner.total_cost_micro_usd()
    }

    #[getter]
    fn episode_ids(&self) -> Vec<u64> {
        self.inner.episode_ids().iter().map(|id| id.get()).collect()
    }

    #[getter]
    fn spend_status(&self) -> SpendStatus {
        SpendStatus {
            inner: self.inner.spend_status(),
        }
    }

    fn update_lease(&mut self, lease: &LeaseToken) -> PyResult<()> {
        self.inner.update_lease(lease.inner).map_err(value_err)
    }

    fn cancel(&mut self) -> PyResult<AutopilotCommand> {
        Ok(self.inner.cancel().map_err(value_err)?.into())
    }

    fn next_command(
        &mut self,
        current_epoch: &Bound<'_, PyAny>,
        active_lease: Option<&LeaseToken>,
        now_tick: &Bound<'_, PyAny>,
    ) -> PyResult<AutopilotCommand> {
        let current_epoch = Epoch(extract_u64(current_epoch, "current_epoch")?);
        let now_tick = Tick(extract_u64(now_tick, "now_tick")?);
        let cmd = self
            .inner
            .next_command(current_epoch, active_lease.map(|l| l.inner), now_tick)
            .map_err(value_err)?;
        Ok(cmd.into())
    }

    #[pyo3(signature = (
        policy,
        *,
        prompt_tokens_upper_bound=None,
        framing_per_message=None,
        conversation_overhead=None,
    ))]
    fn reserve_turn_route(
        &mut self,
        policy: &RoutingPolicy,
        prompt_tokens_upper_bound: Option<&Bound<'_, PyAny>>,
        framing_per_message: Option<&Bound<'_, PyAny>>,
        conversation_overhead: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<TurnRouteSelection> {
        let explicit_bound = prompt_tokens_upper_bound
            .map(|v| extract_u64(v, "prompt_tokens_upper_bound"))
            .transpose()?;
        let framing = extract_or(framing_per_message, "framing_per_message", 16, extract_u64)?;
        let overhead = extract_or(
            conversation_overhead,
            "conversation_overhead",
            16,
            extract_u64,
        )?;
        let selection = self
            .inner
            .reserve_turn_route(&policy.inner, |_target, messages| {
                explicit_bound.or_else(|| {
                    CoreRoutingPolicy::byte_level_token_upper_bound(messages, framing, overhead)
                })
            })
            .map_err(value_err)?;
        Ok(TurnRouteSelection { inner: selection })
    }

    #[pyo3(signature = (episode, spend_basis="measured"))]
    fn observe_episode(
        &mut self,
        episode: &EpisodeRecord,
        spend_basis: &str,
    ) -> PyResult<Option<AutopilotCommand>> {
        let basis = parse_spend_basis(spend_basis)?;
        let cmd = self
            .inner
            .observe_episode(&episode.inner, basis)
            .map_err(value_err)?;
        Ok(cmd.map(AutopilotCommand::from))
    }

    #[pyo3(signature = (
        partition,
        session_id,
        request_id,
        kind,
        *,
        tokens=None,
        cost_micro_usd=None,
        spend_basis="measured",
        retryable=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn observe_dispatch_failure(
        &mut self,
        partition: &Bound<'_, PyAny>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        kind: &str,
        tokens: Option<&Bound<'_, PyAny>>,
        cost_micro_usd: Option<&Bound<'_, PyAny>>,
        spend_basis: &str,
        retryable: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Option<AutopilotCommand>> {
        let (partition, session, request_id) = attempt_key(partition, session_id, request_id)?;
        let retryable = extract_or(retryable, "retryable", true, extract_bool)?;
        let failure = match kind {
            "no_spend" => DispatchFailure::NoSpend { retryable },
            "token_budget_exhausted" => DispatchFailure::TokenBudgetExhausted,
            "accounted_spend" => DispatchFailure::AccountedSpend {
                tokens: extract_or(tokens, "tokens", 0, extract_u64)?,
                cost_micro_usd: extract_or(cost_micro_usd, "cost_micro_usd", 0, extract_u64)?,
                basis: parse_spend_basis(spend_basis)?,
                retryable,
            },
            "indeterminate_spend" => DispatchFailure::IndeterminateSpend,
            _ => {
                return Err(PyValueError::new_err(format!(
                    "unknown failure kind {kind:?}; expected 'no_spend', 'token_budget_exhausted', 'accounted_spend', or 'indeterminate_spend'"
                )));
            }
        };
        let cmd = self
            .inner
            .observe_dispatch_failure(partition, session, request_id, failure)
            .map_err(value_err)?;
        Ok(cmd.map(AutopilotCommand::from))
    }

    fn reconcile_spend(
        &mut self,
        partition: &Bound<'_, PyAny>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
        measured_tokens: &Bound<'_, PyAny>,
        measured_cost_micro_usd: &Bound<'_, PyAny>,
    ) -> PyResult<&'static str> {
        let (partition, session, request_id) = attempt_key(partition, session_id, request_id)?;
        let measured_tokens = extract_u128(measured_tokens, "measured_tokens")?;
        let measured_cost_micro_usd =
            extract_u64(measured_cost_micro_usd, "measured_cost_micro_usd")?;
        let state = self
            .inner
            .reconcile_spend(
                partition,
                session,
                request_id,
                measured_tokens,
                measured_cost_micro_usd,
            )
            .map_err(value_err)?;
        Ok(state_name(state))
    }

    fn mark_billing_indeterminate(
        &mut self,
        partition: &Bound<'_, PyAny>,
        session_id: &Bound<'_, PyAny>,
        request_id: &Bound<'_, PyAny>,
    ) -> PyResult<AutopilotCommand> {
        let (partition, session, request_id) = attempt_key(partition, session_id, request_id)?;
        let cmd = self
            .inner
            .mark_billing_indeterminate(partition, session, request_id)
            .map_err(value_err)?;
        Ok(cmd.into())
    }

    fn __repr__(&self) -> String {
        format!(
            "AutopilotKernel(partition={}, session_id={}, state={:?})",
            self.inner.partition().get(),
            self.inner.session().get(),
            self.state()
        )
    }
}

/// Populates `lupum._native.loopem`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<AutopilotConfig>()?;
    module.add_class::<LeaseToken>()?;
    module.add_class::<RouteTarget>()?;
    module.add_class::<RoutingPolicy>()?;
    module.add_class::<VerifierSignal>()?;
    module.add_class::<EpisodeRecord>()?;
    module.add_class::<TurnRouteSelection>()?;
    module.add_class::<AutopilotCommand>()?;
    module.add_class::<SpendStatus>()?;
    module.add_class::<SessionRequestAllocator>()?;
    module.add_class::<AutopilotKernel>()?;
    Ok(())
}
