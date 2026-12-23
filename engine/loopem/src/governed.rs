//! Campaign-governed auto mode: an [`AutopilotKernel`] whose every turn is a write that
//! `loup::campaign` authorises first and hears about afterwards.
//!
//! [`GovernedAutoKernel`] owns its [`AutopilotKernel`] and never lends it out, not even by shared
//! reference: `SessionRequestAllocator::release_kernel` would accept one and release the session
//! around an unrecorded write. The ungoverned kernel and its types stay as they are without it.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use hce::WorkUsage;
use loup::campaign::{
    ArtifactClass, CampaignLimits, CampaignRefusal, CampaignState, EscalationKind, GovernanceRole,
    OwnerDecision, step_authorize_write, step_owner_transition, step_record_adjudicator_review,
    step_record_producer_turn, step_record_red_team, step_record_signal,
};
use loup::extract::step_lease_verify;
use loup::{
    EpisodeId, EpisodeRecord, Epoch, LeaseToken, ModelMessage, Offset, PartitionId, RequestId,
    RouteTarget, RoutingPolicy, SessionId, Tick, ValidatedName,
};

use crate::{
    AutopilotCommand, AutopilotConfig, AutopilotError, AutopilotKernel, AutopilotState,
    DispatchFailure, HaltReason, RequestIdReservation, SessionRequestAllocator, SpendBasis,
    SpendStatus, TurnRouteSelection, TurnSpendReservation,
};

/// Phase of a [`GovernedAutoKernel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GovernedAutoState {
    /// The owned kernel's own state.
    ///
    /// `Ready` and `Completed` mean that every write is recorded and no refusal is held. A write may
    /// still be open in the other states, `Halted` included.
    Auto(AutopilotState),
    /// The turn is over and its write has no recorded outcome. Record one with
    /// [`GovernedAutoKernel::record_campaign_producer_turn`] or
    /// [`GovernedAutoKernel::record_campaign_no_write`] to go on.
    AwaitingCampaignOutcome {
        /// Request whose write is unrecorded.
        request_id: RequestId,
        /// Passing episode withheld until then, or `None` when a retry waits instead.
        candidate_episode: Option<EpisodeId>,
    },
    /// The campaign refused a write or latched an escalation. Terminal.
    CampaignHalted(CampaignRefusal),
}

/// Why a governed run halted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GovernedHaltReason {
    /// The owned kernel halted for a reason of its own.
    Auto(HaltReason),
    /// The campaign refused a write or latched an escalation.
    Campaign(CampaignRefusal),
}

/// Command emitted by a [`GovernedAutoKernel`] for the outer gateway to execute.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GovernedAutoCommand {
    /// A command from the owned kernel. `DispatchTurn` carries an authorised write, and `Finish`
    /// appears only once every write is recorded.
    Auto(AutopilotCommand),
    /// A passing episode is withheld until the write of `request_id` is recorded.
    CampaignOutcomePending {
        /// Request whose write is unrecorded.
        request_id: RequestId,
        /// Passing episode withheld until then.
        candidate_episode: EpisodeId,
        /// Total turns executed.
        turns_executed: u32,
    },
    /// The campaign halted the run.
    CampaignHalt {
        /// First refusal raised in this run.
        refusal: CampaignRefusal,
        /// Total turns executed.
        turns_executed: u32,
    },
}

/// Error returned when a caller violates the [`GovernedAutoKernel`] protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GovernedAutoError {
    /// The owned kernel refused the call.
    Auto(AutopilotError),
    /// The initial campaign state does not satisfy the campaign limits.
    InvalidCampaign(CampaignRefusal),
    /// A turn was requested while the kernel could not start one.
    NotReady(GovernedAutoState),
    /// A settlement arrived while no turn was in flight.
    NotAwaitingTurn(GovernedAutoState),
    /// The run already ended.
    AlreadyTerminal(GovernedAutoState),
    /// A turn was requested before the write of `request_id` was recorded.
    PendingCampaignOutcome {
        /// Request whose write is unrecorded.
        request_id: RequestId,
    },
    /// An outcome was recorded for a request that holds no authorised write.
    UnexpectedCampaignOutcome {
        /// Request that does hold one, if any.
        expected_request_id: Option<RequestId>,
        /// Request the caller named.
        observed_request_id: RequestId,
    },
}

impl fmt::Display for GovernedAutoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Auto(err) => err.fmt(f),
            Self::InvalidCampaign(refusal) => {
                write!(f, "campaign state does not satisfy its limits: {refusal}")
            }
            Self::NotReady(state) => {
                write!(f, "governed auto mode is not ready for a turn: {state:?}")
            }
            Self::NotAwaitingTurn(state) => {
                write!(f, "governed auto mode has no turn in flight: {state:?}")
            }
            Self::AlreadyTerminal(state) => {
                write!(f, "governed auto mode already ended: {state:?}")
            }
            Self::PendingCampaignOutcome { request_id } => write!(
                f,
                "governed turn {request_id} must record its campaign outcome before another turn"
            ),
            Self::UnexpectedCampaignOutcome {
                expected_request_id,
                observed_request_id,
            } => write!(
                f,
                "unexpected campaign outcome for request {observed_request_id} (expected {expected_request_id:?})"
            ),
        }
    }
}

impl core::error::Error for GovernedAutoError {}

/// Write budget the campaign authorised for one dispatched turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AuthorisedWrite {
    request_id: RequestId,
    max_entries: u32,
    max_loc: u64,
}

/// How this type ended a run that its owned kernel would have let continue or complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ending {
    /// The held refusal stopped an idle run.
    Refused,
    /// The caller cancelled a withheld passing episode.
    CandidateCancelled,
}

/// Closed-loop auto mode in which every turn is a campaign-authorised write.
///
/// A turn runs `next_write_command` (authorise and dispatch), `observe_episode` or
/// `observe_dispatch_failure` (settle the turn), and `record_campaign_producer_turn` or
/// `record_campaign_no_write` (settle the write). The last two may come in either order. No other
/// turn, completion, or release is possible until both are done.
///
/// The first write halts the run unless the campaign is in `Formalize`; owner and reviewer calls can
/// take it there first. When the run ends, start the next one from [`Self::campaign_state`]: an older
/// copy forgets the debt and stall since then.
///
/// ```
/// use loopem::{
///     ArtifactClass, AutopilotCommand, AutopilotConfig, CampaignLimits, CampaignState,
///     DispatchFailure, GovernanceRole, GovernedAutoCommand, OwnerDecision, SessionRequestAllocator,
/// };
/// use loup::{Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId, RequestId, SessionId, Tick};
///
/// let (partition, session) = (PartitionId(0), SessionId(7));
/// let lease = LeaseToken {
///     holder: session,
///     epoch: Epoch(1),
///     generation: LeaseGeneration(1),
///     expires_at: Tick(1_000),
/// };
/// let mut sessions = SessionRequestAllocator::new(partition);
/// let mut run = sessions
///     .start_governed_kernel(
///         AutopilotConfig::default(),
///         CampaignLimits::strict_research(0),
///         CampaignState::new(0),
///         session,
///         RequestId(1),
///         Offset(0),
///         lease,
///         "prove the lemma",
///         None,
///         None,
///     )
///     .unwrap();
///
/// // Authenticate the owner and the reviewer before these calls.
/// run.apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::BeginPaperPhase).unwrap();
/// run.record_campaign_red_team(GovernanceRole::Adjudicator, true, 0).unwrap();
/// run.apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::UnlockFormalize).unwrap();
///
/// let command = run.next_write_command(Epoch(1), Some(lease), Tick(1), 1, 200).unwrap();
/// let GovernedAutoCommand::Auto(AutopilotCommand::DispatchTurn { request, .. }) = command else {
///     panic!("not dispatched: {command:?}");
/// };
/// // Settle the turn, here as a failed one, then record what it wrote.
/// let failure = DispatchFailure::NoSpend { retryable: true };
/// run.observe_dispatch_failure(partition, session, request.request_id, failure).unwrap();
/// run.record_campaign_producer_turn(request.request_id, ArtifactClass::Scaffolding, 0, 1, 180)
///     .unwrap();
/// assert_eq!(run.campaign_state().stalled_turns, 1);
///
/// run.cancel().unwrap();
/// sessions.release_governed_kernel(&run).unwrap();
/// ```
///
/// Intentionally non-`Clone`, like the kernel it owns.
#[derive(Debug)]
pub struct GovernedAutoKernel {
    kernel: AutopilotKernel,
    limits: CampaignLimits,
    campaign: CampaignState,
    write: Option<AuthorisedWrite>,
    /// First refusal raised before the run ended.
    refusal: Option<CampaignRefusal>,
    ending: Option<Ending>,
    /// Whether any request id was handed to the gateway with a write attached.
    dispatched: bool,
}

impl GovernedAutoKernel {
    /// Binds a validated campaign to a new auto run.
    ///
    /// Like [`AutopilotKernel::try_new`], returns the unused `reservation` with the error. The
    /// caller vouches for `campaign`: only its consistency with `limits` can be checked here.
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        config: AutopilotConfig,
        limits: CampaignLimits,
        campaign: CampaignState,
        reservation: RequestIdReservation,
        lease: LeaseToken,
        goal: impl Into<String>,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<Self, (GovernedAutoError, RequestIdReservation)> {
        if let Err(refusal) = campaign.validate(limits) {
            return Err((GovernedAutoError::InvalidCampaign(refusal), reservation));
        }
        match AutopilotKernel::try_new(config, reservation, lease, goal, route_hint, task_group) {
            Ok(kernel) => Ok(Self {
                kernel,
                limits,
                campaign,
                write: None,
                refusal: None,
                ending: None,
                dispatched: false,
            }),
            Err((err, unused)) => Err((GovernedAutoError::Auto(err), unused)),
        }
    }

    /// Campaign ceilings this run is held to.
    #[must_use]
    pub const fn campaign_limits(&self) -> CampaignLimits {
        self.limits
    }

    /// Campaign phase, latch, and counters as of the last recorded event.
    #[must_use]
    pub const fn campaign_state(&self) -> CampaignState {
        self.campaign
    }

    /// Request whose authorised write has no recorded outcome, if any.
    #[must_use]
    pub const fn pending_campaign_write_request(&self) -> Option<RequestId> {
        match self.write {
            Some(write) => Some(write.request_id),
            None => None,
        }
    }

    /// Returns `true` iff every authorised write has a recorded outcome.
    #[must_use]
    pub const fn is_campaign_settled(&self) -> bool {
        self.write.is_none()
    }

    /// Current phase of the governed run.
    #[must_use]
    pub const fn state(&self) -> GovernedAutoState {
        if let Some(Ending::CandidateCancelled) = self.ending {
            return GovernedAutoState::Auto(AutopilotState::Halted(HaltReason::Cancelled));
        }
        if let Some(refusal) = self.refusal
            && self.refusal_decides()
        {
            return GovernedAutoState::CampaignHalted(refusal);
        }
        match (self.kernel.state(), self.write) {
            (AutopilotState::Ready, Some(write)) => GovernedAutoState::AwaitingCampaignOutcome {
                request_id: write.request_id,
                candidate_episode: None,
            },
            (AutopilotState::Completed { final_episode }, Some(write)) => {
                GovernedAutoState::AwaitingCampaignOutcome {
                    request_id: write.request_id,
                    candidate_episode: Some(final_episode),
                }
            }
            // A refused run can no longer complete, so its bill has no candidate behind it.
            (
                AutopilotState::AwaitingBillingSettlement {
                    pending_attempts,
                    cancelled,
                    ..
                },
                _,
            ) if self.refusal.is_some() => {
                GovernedAutoState::Auto(AutopilotState::AwaitingBillingSettlement {
                    candidate_episode: None,
                    pending_attempts,
                    cancelled,
                })
            }
            (state, _) => GovernedAutoState::Auto(state),
        }
    }

    /// Why the run halted, or `None` while it runs or once it completed.
    ///
    /// As in the ungoverned kernel, a bill settled after the halt can still turn the reason into a
    /// breached spend ceiling.
    #[must_use]
    pub const fn halt_reason(&self) -> Option<GovernedHaltReason> {
        match self.state() {
            GovernedAutoState::CampaignHalted(refusal) => {
                Some(GovernedHaltReason::Campaign(refusal))
            }
            GovernedAutoState::Auto(AutopilotState::Halted(reason)) => {
                Some(GovernedHaltReason::Auto(reason))
            }
            _ => None,
        }
    }

    /// Returns `true` iff the run completed or halted. Releasing it also needs
    /// [`Self::is_billing_settled`] and [`Self::is_campaign_settled`].
    #[must_use]
    pub const fn is_terminal(&self) -> bool {
        matches!(
            self.state(),
            GovernedAutoState::CampaignHalted(_)
                | GovernedAutoState::Auto(
                    AutopilotState::Completed { .. } | AutopilotState::Halted(_)
                )
        )
    }

    /// Authorises a write of up to `(requested_entries, requested_loc)`, then dispatches the turn
    /// that performs it; see [`AutopilotKernel::next_command`].
    ///
    /// A refused write halts the run and dispatches nothing. Only a `DispatchTurn` command opens a
    /// write that must be recorded.
    pub fn next_write_command(
        &mut self,
        current_epoch: Epoch,
        active_lease: Option<LeaseToken>,
        now_tick: Tick,
        requested_entries: u32,
        requested_loc: u64,
    ) -> Result<GovernedAutoCommand, GovernedAutoError> {
        match self.state() {
            GovernedAutoState::Auto(AutopilotState::Ready) => {}
            GovernedAutoState::AwaitingCampaignOutcome { request_id, .. } => {
                return Err(GovernedAutoError::PendingCampaignOutcome { request_id });
            }
            other => return Err(GovernedAutoError::NotReady(other)),
        }
        // A caller without the lease must hear so from the owned kernel below, and must not be able
        // to end the run with a refused write.
        let (_, lease_verdict) = step_lease_verify(
            active_lease,
            self.kernel.high_water_tick,
            current_epoch,
            self.kernel.session,
            self.kernel.lease,
            now_tick,
        );
        if lease_verdict.is_ok()
            && let Err(refusal) =
                step_authorize_write(self.limits, self.campaign, requested_entries, requested_loc)
        {
            self.refuse(refusal);
            return Ok(GovernedAutoCommand::CampaignHalt {
                refusal,
                turns_executed: self.kernel.turns_executed(),
            });
        }
        let command = self
            .kernel
            .next_command(current_epoch, active_lease, now_tick)
            .map_err(|err| self.lift(err))?;
        if let AutopilotCommand::DispatchTurn { request, .. } = &command {
            self.dispatched = true;
            self.write = Some(AuthorisedWrite {
                request_id: request.request_id,
                max_entries: requested_entries,
                max_loc: requested_loc,
            });
        }
        Ok(GovernedAutoCommand::Auto(command))
    }

    /// Records what the authorised write of `request_id` produced.
    ///
    /// A write beyond its authorised budget is recorded in full and refused. Any refusal ends the
    /// run: at once when no turn or bill is open, otherwise as soon as they settle.
    ///
    /// `class` and `new_headline_score` are taken at their word: grade the turn yourself, since a
    /// producer that may claim an advance to a higher score every turn escapes the stall ceilings.
    pub fn record_campaign_producer_turn(
        &mut self,
        request_id: RequestId,
        class: ArtifactClass,
        new_headline_score: u64,
        delta_entries: u32,
        delta_loc: u64,
    ) -> Result<Option<CampaignRefusal>, GovernedAutoError> {
        let write = self.authorised_write(request_id)?;
        let (next, refusal) = step_record_producer_turn(
            self.limits,
            self.campaign,
            class,
            new_headline_score,
            delta_entries,
            delta_loc,
        );
        self.campaign = next;
        let oversized = delta_entries > write.max_entries || delta_loc > write.max_loc;
        let refusal = refusal.or(oversized.then_some(CampaignRefusal::TurnDeltaTooLarge));
        // Refuse while the write is still open: closing it first could complete the run.
        if let Some(refusal) = refusal {
            self.refuse(refusal);
        }
        self.write = None;
        Ok(refusal)
    }

    /// Records that the authorised turn `request_id` wrote nothing, for example because routing or
    /// the provider failed first. Leaves every campaign counter unchanged.
    pub fn record_campaign_no_write(
        &mut self,
        request_id: RequestId,
    ) -> Result<(), GovernedAutoError> {
        self.authorised_write(request_id)?;
        self.write = None;
        Ok(())
    }

    /// Records a red-team verdict. Requires [`GovernanceRole::Adjudicator`]. A failure that uses up
    /// the revision budget latches the campaign and ends the run.
    ///
    /// `role` is taken at its word: authenticate the reviewer before calling.
    pub fn record_campaign_red_team(
        &mut self,
        role: GovernanceRole,
        passed: bool,
        discharged_mask: u64,
    ) -> Result<CampaignState, CampaignRefusal> {
        let next = step_record_red_team(self.limits, self.campaign, role, passed, discharged_mask)?;
        Ok(self.adopt(next))
    }

    /// Records a review that clears review debt. Requires [`GovernanceRole::Adjudicator`].
    ///
    /// `role` is taken at its word: authenticate the reviewer before calling.
    pub fn record_campaign_adjudicator_review(
        &mut self,
        role: GovernanceRole,
        reviewed_entries: u32,
        reviewed_loc: u64,
    ) -> Result<CampaignState, CampaignRefusal> {
        let next =
            step_record_adjudicator_review(self.campaign, role, reviewed_entries, reviewed_loc)?;
        Ok(self.adopt(next))
    }

    /// Latches a negative signal in the campaign and ends the run: at once when no turn or bill is
    /// open, otherwise as soon as they settle. A run that already ended keeps its verdict.
    pub fn record_campaign_signal(&mut self, kind: EscalationKind) -> CampaignRefusal {
        self.campaign = step_record_signal(self.campaign, kind);
        let refusal =
            CampaignRefusal::EscalationRequired(self.campaign.escalation_latch.unwrap_or(kind));
        self.refuse(refusal);
        refusal
    }

    /// Applies an owner transition. Requires [`GovernanceRole::Owner`].
    ///
    /// Never revives a run: one that was refused stays halted. A decision that latches the campaign
    /// ends the run. `role` is taken at its word: authenticate the owner before calling.
    ///
    /// Retiring stops later writes, not an open turn, which may still complete the run. Call
    /// [`Self::cancel`] as well to stop it.
    pub fn apply_campaign_owner_decision(
        &mut self,
        role: GovernanceRole,
        decision: OwnerDecision,
    ) -> Result<CampaignState, CampaignRefusal> {
        let next = step_owner_transition(self.limits, self.campaign, role, decision)?;
        Ok(self.adopt(next))
    }

    /// Settles the in-flight turn with its episode; see [`AutopilotKernel::observe_episode`].
    ///
    /// Returns `None` when the loop may go on, once the turn's write is recorded.
    pub fn observe_episode(
        &mut self,
        episode: &EpisodeRecord,
        spend_basis: SpendBasis,
    ) -> Result<Option<GovernedAutoCommand>, GovernedAutoError> {
        let command = self
            .kernel
            .observe_episode(episode, spend_basis)
            .map_err(|err| self.lift(err))?;
        Ok(self.after_settlement(command))
    }

    /// Settles the in-flight turn as failed; see [`AutopilotKernel::observe_dispatch_failure`].
    ///
    /// The write stays open: a failed turn may still have written, so the caller must say.
    pub fn observe_dispatch_failure(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        failure: DispatchFailure,
    ) -> Result<Option<GovernedAutoCommand>, GovernedAutoError> {
        let command = self
            .kernel
            .observe_dispatch_failure(partition, session, request_id, failure)
            .map_err(|err| self.lift(err))?;
        Ok(self.after_settlement(command))
    }

    /// Reconciles measured spend; see [`AutopilotKernel::reconcile_spend`].
    pub fn reconcile_spend(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
    ) -> Result<GovernedAutoState, GovernedAutoError> {
        self.kernel
            .reconcile_spend(
                partition,
                session,
                request_id,
                measured_tokens,
                measured_cost_micro_usd,
            )
            .map_err(|err| self.lift(err))?;
        self.stop_if_refused();
        Ok(self.state())
    }

    /// Gives up on measuring an estimated attempt; see
    /// [`AutopilotKernel::mark_billing_indeterminate`].
    pub fn mark_billing_indeterminate(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
    ) -> Result<GovernedAutoCommand, GovernedAutoError> {
        self.kernel
            .mark_billing_indeterminate(partition, session, request_id)
            .map(GovernedAutoCommand::Auto)
            .map_err(|err| self.lift(err))
    }

    /// Cancels the run; see [`AutopilotKernel::cancel`].
    ///
    /// A withheld passing episode is dropped. An open write still has to be recorded.
    pub fn cancel(&mut self) -> Result<GovernedAutoCommand, GovernedAutoError> {
        if let GovernedAutoState::AwaitingCampaignOutcome {
            candidate_episode: Some(_),
            ..
        } = self.state()
        {
            self.ending = Some(Ending::CandidateCancelled);
            return Ok(GovernedAutoCommand::Auto(AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: self.kernel.turns_executed(),
            }));
        }
        self.kernel
            .cancel()
            .map(GovernedAutoCommand::Auto)
            .map_err(|err| self.lift(err))
    }

    /// Renews the bound lease; see [`AutopilotKernel::update_lease`].
    pub fn update_lease(&mut self, token: LeaseToken) -> Result<(), GovernedAutoError> {
        self.kernel
            .update_lease(token)
            .map_err(|err| self.lift(err))
    }

    /// Selects and binds one route for the in-flight turn; see
    /// [`AutopilotKernel::reserve_turn_route`].
    pub fn reserve_turn_route<F>(
        &mut self,
        policy: &RoutingPolicy,
        prompt_bound_for: F,
    ) -> Result<TurnRouteSelection, GovernedAutoError>
    where
        F: Fn(&RouteTarget, &[ModelMessage]) -> Option<u64>,
    {
        self.kernel
            .reserve_turn_route(policy, prompt_bound_for)
            .map_err(|err| self.lift(err))
    }

    /// Binds a spend reservation to the in-flight turn; see
    /// [`AutopilotKernel::bind_turn_reservation`].
    pub fn bind_turn_reservation(
        &mut self,
        reservation: TurnSpendReservation,
    ) -> Result<(), GovernedAutoError> {
        self.kernel
            .bind_turn_reservation(reservation)
            .map_err(|err| self.lift(err))
    }

    /// Drops history that no later turn can use; see
    /// [`AutopilotKernel::shrink_for_billing_retention`].
    pub fn shrink_for_billing_retention(&mut self) {
        self.kernel.shrink_for_billing_retention();
    }

    fn authorised_write(
        &self,
        request_id: RequestId,
    ) -> Result<AuthorisedWrite, GovernedAutoError> {
        match self.write {
            Some(write) if write.request_id == request_id => Ok(write),
            other => Err(GovernedAutoError::UnexpectedCampaignOutcome {
                expected_request_id: other.map(|write| write.request_id),
                observed_request_id: request_id,
            }),
        }
    }

    /// Takes a reviewer's or owner's transition, refusing the run if it latched the campaign.
    fn adopt(&mut self, next: CampaignState) -> CampaignState {
        let latched = next
            .escalation_latch
            .filter(|_| next.escalation_latch != self.campaign.escalation_latch);
        self.campaign = next;
        if let Some(kind) = latched {
            self.refuse(CampaignRefusal::EscalationRequired(kind));
        }
        next
    }

    /// Holds the first refusal of a run that has not ended.
    fn refuse(&mut self, refusal: CampaignRefusal) {
        if !self.is_terminal() {
            self.refusal.get_or_insert(refusal);
            self.stop_if_refused();
        }
    }

    /// Ends an idle run that holds a refusal. The owned kernel ends too, so that it never dispatches
    /// again and the allocator will release it.
    fn stop_if_refused(&mut self) {
        if self.refusal.is_some() && self.kernel.state() == AutopilotState::Ready {
            let _ = self.kernel.cancel();
            self.ending = Some(Ending::Refused);
        }
    }

    /// Whether a held refusal is the verdict, given how the owned kernel stands now.
    ///
    /// It outranks the kernel's judgement of the work (completion, oscillation, failure streak, turn
    /// limit), but not a halt over spend, lease, dispatch, or cancellation. Derived on every read,
    /// never stored: settling a bill can still move the kernel from the first group to the second.
    const fn refusal_decides(&self) -> bool {
        match self.kernel.state() {
            AutopilotState::Completed { .. }
            | AutopilotState::Halted(
                HaltReason::OscillationDetected { .. }
                | HaltReason::ConsecutiveFailuresTripped
                | HaltReason::MaxTurnsReached,
            ) => true,
            AutopilotState::Halted(HaltReason::Cancelled) => {
                matches!(self.ending, Some(Ending::Refused))
            }
            _ => false,
        }
    }

    fn after_settlement(
        &mut self,
        command: Option<AutopilotCommand>,
    ) -> Option<GovernedAutoCommand> {
        self.stop_if_refused();
        let turns_executed = self.kernel.turns_executed();
        match self.state() {
            GovernedAutoState::CampaignHalted(refusal) => Some(GovernedAutoCommand::CampaignHalt {
                refusal,
                turns_executed,
            }),
            GovernedAutoState::AwaitingCampaignOutcome {
                request_id,
                candidate_episode: Some(candidate_episode),
            } => Some(GovernedAutoCommand::CampaignOutcomePending {
                request_id,
                candidate_episode,
                turns_executed,
            }),
            GovernedAutoState::Auto(AutopilotState::AwaitingBillingSettlement {
                candidate_episode,
                pending_attempts,
                cancelled: false,
            }) => Some(GovernedAutoCommand::Auto(
                AutopilotCommand::BillingSettlementPending {
                    candidate_episode,
                    turns_executed,
                    pending_attempts,
                },
            )),
            _ => command.map(GovernedAutoCommand::Auto),
        }
    }

    /// Reports the governed state where the owned kernel would report its own.
    fn lift(&self, err: AutopilotError) -> GovernedAutoError {
        match err {
            AutopilotError::NotReady(_) => GovernedAutoError::NotReady(self.state()),
            AutopilotError::NotAwaitingTurn(_) => GovernedAutoError::NotAwaitingTurn(self.state()),
            AutopilotError::AlreadyTerminal(_) => GovernedAutoError::AlreadyTerminal(self.state()),
            other => GovernedAutoError::Auto(other),
        }
    }
}

/// Forwards read-only accessors, since the owned kernel itself is never lent out.
macro_rules! forward_read_only {
    ($($name:ident -> $ty:ty;)*) => {
        impl GovernedAutoKernel {
            $(
                #[doc = concat!("See [`AutopilotKernel::", stringify!($name), "`].")]
                #[must_use]
                pub fn $name(&self) -> $ty {
                    self.kernel.$name()
                }
            )*
        }
    };
}

forward_read_only! {
    partition -> PartitionId;
    session -> SessionId;
    turns_executed -> u32;
    remaining_turns -> u32;
    episode_ids -> &[EpisodeId];
    had_dispatch_or_append -> bool;
    work_usage -> WorkUsage;
    is_billing_settled -> bool;
    pending_billing_request_ids -> Vec<RequestId>;
    spend_status -> SpendStatus;
    has_unresolved_spend -> bool;
    unresolved_spend_attempt -> Option<(PartitionId, SessionId, RequestId)>;
    measured_tokens -> u64;
    measured_tokens_exact -> u128;
    measured_cost_micro_usd -> u64;
    measured_cost_micro_usd_exact -> u128;
    total_tokens -> u64;
    total_tokens_exact -> u128;
    total_cost_micro_usd -> u64;
    total_cost_micro_usd_exact -> u128;
}

impl SessionRequestAllocator {
    /// Reserves a request range and starts a governed run on it.
    ///
    /// Unlike [`Self::start_kernel`], a refused start uses up no request ids, so the same range can
    /// be used again.
    #[allow(clippy::too_many_arguments)]
    pub fn start_governed_kernel(
        &mut self,
        config: AutopilotConfig,
        limits: CampaignLimits,
        campaign: CampaignState,
        session: SessionId,
        first_request_id: RequestId,
        run_start_offset: Offset,
        lease: LeaseToken,
        goal: impl Into<String>,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<GovernedAutoKernel, GovernedAutoError> {
        let prior = self.next_available.get(&session).copied();
        let reservation = self
            .reserve_at(
                session,
                first_request_id,
                config.max_turns,
                run_start_offset,
            )
            .map_err(GovernedAutoError::Auto)?;
        GovernedAutoKernel::try_new(
            config,
            limits,
            campaign,
            reservation,
            lease,
            goal,
            route_hint,
            task_group,
        )
        .map_err(|(err, unused)| {
            let _ = self.release_unused(unused);
            // Releasing keeps the high-water mark, but no id of this range was ever handed out.
            match prior {
                Some(next) => self.next_available.insert(session, next),
                None => self.next_available.remove(&session),
            };
            err
        })
    }

    /// Releases the session of a governed run; see [`Self::release_kernel`].
    ///
    /// Refuses until the run is terminal, its billing is settled, and its last write is recorded.
    /// A run that dispatched never gives its request ids back, not even when nothing was spent: a
    /// late outcome for one of them must not settle a write of the next run.
    pub fn release_governed_kernel(
        &mut self,
        kernel: &GovernedAutoKernel,
    ) -> Result<(), GovernedAutoError> {
        if !kernel.is_campaign_settled() {
            return Err(GovernedAutoError::Auto(
                AutopilotError::SessionReservationActive {
                    partition: self.partition,
                    session: kernel.session(),
                },
            ));
        }
        let keep_request_ids = kernel.dispatched || kernel.had_dispatch_or_append();
        self.release_settled(&kernel.kernel, keep_request_ids)
            .map_err(GovernedAutoError::Auto)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::HaltReason;
    use loup::campaign::CampaignPhase;
    use loup::{
        ChatRequest, ChatResponse, LeaseGeneration, PolicyVersion, TokenUsage, VerifierSignal,
    };
    use proptest::prelude::*;

    const SESSION: SessionId = SessionId(7);
    const LEASE: LeaseToken = LeaseToken {
        holder: SESSION,
        epoch: Epoch(1),
        generation: LeaseGeneration(1),
        expires_at: Tick(1_000),
    };

    fn reserve_for(first_request_id: RequestId, max_turns: u32) -> RequestIdReservation {
        SessionRequestAllocator::new(PartitionId(0))
            .reserve_at(SESSION, first_request_id, max_turns, Offset(0))
            .unwrap()
    }

    fn turns(max_turns: u32) -> AutopilotConfig {
        AutopilotConfig {
            max_turns,
            ..AutopilotConfig::default()
        }
    }

    /// State an owner reaches by unlocking `Formalize` after a full red-team pass.
    fn formalize(discharged_obstructions_mask: u64) -> CampaignState {
        let mut state = CampaignState::new(0);
        state.phase = CampaignPhase::Formalize;
        state.red_team_passed = true;
        state.discharged_obstructions_mask = discharged_obstructions_mask;
        state
    }

    fn governed(cfg: AutopilotConfig, first_request_id: u64) -> GovernedAutoKernel {
        GovernedAutoKernel::try_new(
            cfg,
            CampaignLimits::strict_research(0),
            formalize(0),
            reserve_for(RequestId(first_request_id), cfg.max_turns),
            LEASE,
            "governed run",
            None,
            None,
        )
        .unwrap()
    }

    fn start(alloc: &mut SessionRequestAllocator, first_request_id: u64) -> GovernedAutoKernel {
        alloc
            .start_governed_kernel(
                turns(8),
                CampaignLimits::strict_research(0),
                formalize(0),
                SESSION,
                RequestId(first_request_id),
                Offset(0),
                LEASE,
                "governed run",
                None,
                None,
            )
            .unwrap()
    }

    fn write(
        kernel: &mut GovernedAutoKernel,
        tick: u64,
        entries: u32,
        loc: u64,
    ) -> Result<GovernedAutoCommand, GovernedAutoError> {
        kernel.next_write_command(Epoch(1), Some(LEASE), Tick(tick), entries, loc)
    }

    fn dispatched(command: Result<GovernedAutoCommand, GovernedAutoError>) -> (u64, ChatRequest) {
        match command.unwrap() {
            GovernedAutoCommand::Auto(AutopilotCommand::DispatchTurn {
                remaining_token_budget,
                request,
                ..
            }) => (remaining_token_budget, request),
            other => panic!("expected DispatchTurn, got {other:?}"),
        }
    }

    fn fake_episode(
        request_id: RequestId,
        content: &str,
        passed: bool,
        score_bps: i32,
    ) -> EpisodeRecord {
        EpisodeRecord {
            episode_id: EpisodeId(request_id.0),
            partition: PartitionId(0),
            log_offset: Offset(request_id.0),
            session: SESSION,
            request_id,
            task_group: None,
            policy_version: PolicyVersion(1),
            route_id: ValidatedName::new("mock-fast").unwrap(),
            response: ChatResponse {
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("mock-fast").unwrap(),
                content: String::from(content),
                usage: TokenUsage {
                    prompt_tokens: 16,
                    completion_tokens: 16,
                    cached_tokens: 0,
                },
                latency_us: 200,
            },
            cost_micro_usd: 100,
            verifiers: alloc::vec![VerifierSignal::new(
                ValidatedName::new("check").unwrap(),
                passed,
                score_bps,
                1,
                if passed { "ok" } else { "failed" },
            )],
            stages: Vec::new(),
        }
    }

    fn mock_policy() -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("mock-fast").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("mock-fast").unwrap(),
                weight: 1,
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 100,
                cost_out_micro_usd_per_1k: 100,
                enabled: true,
            }],
        }
    }

    const FALLBACK_REFUTED: EscalationKind = EscalationKind::FallbackRefuted { fallback_id: 275 };

    #[test]
    fn campaign_governance_blocks_lean_locked_write_and_enforces_ceilings() {
        let limits = CampaignLimits::strict_research(0b11);
        let cfg = AutopilotConfig {
            max_turns: 16,
            max_consecutive_failures: 16,
            ..AutopilotConfig::default()
        };
        let fresh = |first_request_id| {
            GovernedAutoKernel::try_new(
                cfg,
                limits,
                CampaignState::new(0),
                reserve_for(RequestId(first_request_id), cfg.max_turns),
                LEASE,
                "prove milestone",
                None,
                None,
            )
            .unwrap()
        };

        // 1. Fresh campaign starts in Triage (Lean locked) and immediately halts on write attempt.
        let mut locked = fresh(0);
        assert_eq!(
            write(&mut locked, 1, 1, 200).unwrap(),
            GovernedAutoCommand::CampaignHalt {
                refusal: CampaignRefusal::WritesLocked {
                    phase: CampaignPhase::Triage,
                },
                turns_executed: 0,
            }
        );

        // 2. Role separation & full unlock workflow.
        let mut kernel = fresh(100);
        assert!(matches!(
            kernel.apply_campaign_owner_decision(
                GovernanceRole::Producer,
                OwnerDecision::BeginPaperPhase
            ),
            Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Owner,
                actual: GovernanceRole::Producer,
            })
        ));
        kernel
            .apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::BeginPaperPhase)
            .unwrap();
        assert!(matches!(
            kernel.record_campaign_red_team(GovernanceRole::Producer, true, 0b11),
            Err(CampaignRefusal::UnauthorizedRole {
                required: GovernanceRole::Adjudicator,
                actual: GovernanceRole::Producer,
            })
        ));
        kernel
            .record_campaign_red_team(GovernanceRole::Adjudicator, true, 0b01)
            .unwrap();
        assert_eq!(
            kernel.apply_campaign_owner_decision(
                GovernanceRole::Owner,
                OwnerDecision::UnlockFormalize
            ),
            Err(CampaignRefusal::UndischargedObstructions { missing_mask: 0b10 })
        );
        kernel
            .record_campaign_red_team(GovernanceRole::Adjudicator, true, 0b10)
            .unwrap();
        kernel
            .apply_campaign_owner_decision(GovernanceRole::Owner, OwnerDecision::UnlockFormalize)
            .unwrap();
        assert_eq!(kernel.campaign_state().phase, CampaignPhase::Formalize);

        // 3. Authorized write command succeeds once Formalize is unlocked and binds its write budget.
        let first_req = dispatched(write(&mut kernel, 10, 1, 250)).1.request_id;
        assert_eq!(kernel.pending_campaign_write_request(), Some(first_req));

        // 4. Forged Formalize state without red-team pass or discharged obstructions is rejected
        //    WITHOUT mutating allocator state: tracked_session_count stays 0, identical range
        //    retry at RequestId(150) succeeds, and final-ID range failure does not exhaust session.
        let mut forged_state = CampaignState::new(0);
        forged_state.phase = CampaignPhase::Formalize;
        let start = |alloc: &mut SessionRequestAllocator, state, session, first_request_id| {
            alloc.start_governed_kernel(
                cfg,
                limits,
                state,
                session,
                first_request_id,
                Offset(0),
                LeaseToken {
                    holder: session,
                    ..LEASE
                },
                "prove milestone",
                None,
                None,
            )
        };
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));
        // Final representable range on a fresh session.
        let final_start = RequestId(u64::MAX - u64::from(cfg.max_turns - 1));
        for (session, first) in [(SESSION, RequestId(150)), (SessionId(8), final_start)] {
            assert_eq!(alloc.tracked_session_count(), 0);
            assert_eq!(
                start(&mut alloc, forged_state, session, first).unwrap_err(),
                GovernedAutoError::InvalidCampaign(CampaignRefusal::MissingRedTeamPass)
            );
            assert_eq!(alloc.tracked_session_count(), 0);
        }

        // Corrected retry at the exact final representable range succeeds cleanly.
        let final_kernel = start(&mut alloc, formalize(0b11), SessionId(8), final_start).unwrap();
        assert_eq!(final_kernel.session(), SessionId(8));

        // Corrected retry at the IDENTICAL RequestId(150) range on SessionId(7) succeeds cleanly.
        let mut spiral = start(&mut alloc, formalize(0b11), SESSION, RequestId(150)).unwrap();
        for i in 0u64..7 {
            let req_id = dispatched(write(&mut spiral, 20 + i, 1, 300)).1.request_id;
            let ep = fake_episode(req_id, &alloc::format!("wrong-{i}"), false, -1_000);
            assert!(
                spiral
                    .observe_episode(&ep, SpendBasis::Measured)
                    .unwrap()
                    .is_none()
            );
            let refusal = spiral
                .record_campaign_producer_turn(
                    req_id,
                    ArtifactClass::ConditionalReduction,
                    999,
                    1,
                    300,
                )
                .unwrap();
            assert!(
                refusal.is_none(),
                "unexpected refusal at turn {i}: {refusal:?}"
            );
            assert_eq!(
                spiral.state(),
                GovernedAutoState::Auto(AutopilotState::Ready)
            );
        }
        // 8th non-advancing turn hits max_stalled_turns (8) and halts automatically.
        let req_id = dispatched(write(&mut spiral, 30, 1, 300)).1.request_id;
        let ep = fake_episode(req_id, "wrong-7", false, -1_000);
        assert!(
            spiral
                .observe_episode(&ep, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let refusal = spiral
            .record_campaign_producer_turn(req_id, ArtifactClass::ConditionalReduction, 999, 1, 300)
            .unwrap();
        let stalled = CampaignRefusal::StallTurnsExceeded {
            stalled_turns: 8,
            max: 8,
        };
        assert_eq!(refusal, Some(stalled));
        assert_eq!(spiral.state(), GovernedAutoState::CampaignHalted(stalled));
        assert_eq!(
            write(&mut spiral, 31, 1, 300),
            Err(GovernedAutoError::NotReady(
                GovernedAutoState::CampaignHalted(stalled)
            ))
        );
        alloc.release_governed_kernel(&spiral).unwrap();
    }

    #[test]
    fn campaign_write_budget_rejects_omitted_duplicate_and_oversized_outcomes() {
        let mut kernel = governed(turns(8), 500);
        let req0 = dispatched(write(&mut kernel, 1, 1, 100)).1.request_id;
        // Settle the turn as a retryable zero-spend failure without settling the campaign outcome.
        assert!(
            kernel
                .observe_dispatch_failure(
                    PartitionId(0),
                    SESSION,
                    req0,
                    DispatchFailure::NoSpend { retryable: true },
                )
                .unwrap()
                .is_none()
        );
        // Dispatching another turn without settling req0's outcome is refused.
        assert_eq!(
            write(&mut kernel, 2, 1, 100),
            Err(GovernedAutoError::PendingCampaignOutcome { request_id: req0 })
        );
        // Wrong request ID is refused.
        assert_eq!(
            kernel.record_campaign_no_write(RequestId(999)),
            Err(GovernedAutoError::UnexpectedCampaignOutcome {
                expected_request_id: Some(req0),
                observed_request_id: RequestId(999),
            })
        );
        // Explicit no-write settlement unlocks the next turn; duplicate settlement is refused.
        kernel.record_campaign_no_write(req0).unwrap();
        assert_eq!(
            kernel.record_campaign_no_write(req0),
            Err(GovernedAutoError::UnexpectedCampaignOutcome {
                expected_request_id: None,
                observed_request_id: req0,
            })
        );

        // Authorize (1, 100), then report an oversized outcome (6, 1600): debt is recorded and
        // TurnDeltaTooLarge halts the kernel.
        let req1 = dispatched(write(&mut kernel, 3, 1, 100)).1.request_id;
        let ep = fake_episode(req1, "oversized write", false, -1_000);
        assert!(
            kernel
                .observe_episode(&ep, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let refusal = kernel
            .record_campaign_producer_turn(req1, ArtifactClass::Scaffolding, 0, 6, 1_600)
            .unwrap();
        assert_eq!(refusal, Some(CampaignRefusal::TurnDeltaTooLarge));
        assert_eq!(kernel.campaign_state().pending_entries, 6);
        assert_eq!(kernel.campaign_state().unreviewed_loc, 1_600);
        assert_eq!(
            kernel.state(),
            GovernedAutoState::CampaignHalted(CampaignRefusal::TurnDeltaTooLarge)
        );
        // Duplicate outcome submission for req1 is refused.
        assert_eq!(
            kernel.record_campaign_producer_turn(req1, ArtifactClass::Scaffolding, 0, 1, 100),
            Err(GovernedAutoError::UnexpectedCampaignOutcome {
                expected_request_id: None,
                observed_request_id: req1,
            })
        );
    }

    /// The write fits every campaign ceiling, so only the authorised budget can refuse it.
    #[test]
    fn write_beyond_its_authorised_budget_is_refused_within_campaign_ceilings() {
        for (entries, loc) in [(2, 100), (1, 101)] {
            let mut kernel = governed(turns(8), 0);
            let req = dispatched(write(&mut kernel, 1, 1, 100)).1.request_id;
            assert_eq!(
                kernel
                    .record_campaign_producer_turn(
                        req,
                        ArtifactClass::UnconditionalAdvance,
                        1,
                        entries,
                        loc,
                    )
                    .unwrap(),
                Some(CampaignRefusal::TurnDeltaTooLarge)
            );
        }
    }

    #[test]
    fn campaign_inflight_and_billing_refusals_prevent_completion() {
        // 1. Measured path: equivalence collapse arrives while AwaitingTurn; passing episode MUST halt.
        let collapsed = CampaignRefusal::EscalationRequired(EscalationKind::EquivalenceCollapse);
        let mut measured_k = governed(turns(8), 600);
        let req_m = dispatched(write(&mut measured_k, 1, 1, 100)).1.request_id;
        let ref_eq = measured_k
            .record_campaign_producer_turn(req_m, ArtifactClass::Equivalence, 10, 1, 100)
            .unwrap();
        assert_eq!(ref_eq, Some(collapsed));
        let passing_ep = fake_episode(req_m, "looks green", true, 10_000);
        let stop = measured_k
            .observe_episode(&passing_ep, SpendBasis::Measured)
            .unwrap()
            .unwrap();
        assert_eq!(
            stop,
            GovernedAutoCommand::CampaignHalt {
                refusal: collapsed,
                turns_executed: 1,
            }
        );
        assert_eq!(
            measured_k.state(),
            GovernedAutoState::CampaignHalted(collapsed)
        );

        // 2. Estimated path: signal arrives during AwaitingBillingSettlement; reconcile_spend MUST halt.
        let refuted = CampaignRefusal::EscalationRequired(FALLBACK_REFUTED);
        let mut est_k = governed(turns(8), 700);
        let (est_rem, est_req) = dispatched(write(&mut est_k, 1, 1, 100));
        let sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &mock_policy(),
            est_rem,
            &est_req,
            |_, _| Some(16),
        )
        .unwrap();
        est_k
            .bind_turn_reservation(sel.spend_reservation())
            .unwrap();
        let passing_est = fake_episode(est_req.request_id, "estimated green", true, 10_000);
        assert!(matches!(
            est_k
                .observe_episode(&passing_est, SpendBasis::Estimated)
                .unwrap(),
            Some(GovernedAutoCommand::Auto(
                AutopilotCommand::BillingSettlementPending {
                    candidate_episode: Some(_),
                    pending_attempts: 1,
                    ..
                }
            ))
        ));
        assert_eq!(est_k.record_campaign_signal(FALLBACK_REFUTED), refuted);
        // The refused run no longer advertises an episode it could finish with.
        assert_eq!(
            est_k.state(),
            GovernedAutoState::Auto(AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts: 1,
                cancelled: false,
            })
        );
        let settled = est_k
            .reconcile_spend(PartitionId(0), SESSION, est_req.request_id, 30, 10)
            .unwrap();
        assert_eq!(settled, GovernedAutoState::CampaignHalted(refuted));
    }

    #[test]
    fn campaign_equivalence_and_signal_halt_immediately() {
        let collapsed = CampaignRefusal::EscalationRequired(EscalationKind::EquivalenceCollapse);
        let mut eq_kernel = governed(turns(8), 300);
        let req_id = dispatched(write(&mut eq_kernel, 1, 1, 100)).1.request_id;
        let ep = fake_episode(req_id, "equiv", false, -1_000);
        assert!(
            eq_kernel
                .observe_episode(&ep, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let ref_eq = eq_kernel
            .record_campaign_producer_turn(req_id, ArtifactClass::Equivalence, 10, 1, 100)
            .unwrap();
        assert_eq!(ref_eq, Some(collapsed));
        assert_eq!(
            eq_kernel.state(),
            GovernedAutoState::CampaignHalted(collapsed)
        );

        let refuted = CampaignRefusal::EscalationRequired(FALLBACK_REFUTED);
        let mut sig_kernel = governed(turns(8), 400);
        assert_eq!(sig_kernel.record_campaign_signal(FALLBACK_REFUTED), refuted);
        assert_eq!(
            sig_kernel.state(),
            GovernedAutoState::CampaignHalted(refuted)
        );
        assert_eq!(
            sig_kernel.halt_reason(),
            Some(GovernedHaltReason::Campaign(refuted))
        );
    }

    #[test]
    fn passing_episode_requires_campaign_settlement_in_both_orders_before_completion_or_release() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));

        // Order A (episode BEFORE campaign outcome, measured): oversized outcome MUST halt, not Complete.
        let mut k_oversized = start(&mut alloc, 800);
        let req_a = dispatched(write(&mut k_oversized, 1, 1, 100)).1.request_id;
        let ep_a = fake_episode(req_a, "passing episode", true, 10_000);
        assert_eq!(
            k_oversized
                .observe_episode(&ep_a, SpendBasis::Measured)
                .unwrap(),
            Some(GovernedAutoCommand::CampaignOutcomePending {
                request_id: req_a,
                candidate_episode: ep_a.episode_id,
                turns_executed: 1,
            })
        );
        assert!(!k_oversized.is_terminal());
        assert!(!k_oversized.is_campaign_settled());
        assert!(matches!(
            alloc.release_governed_kernel(&k_oversized),
            Err(GovernedAutoError::Auto(
                AutopilotError::SessionReservationActive { .. }
            ))
        ));
        let ref_over = k_oversized
            .record_campaign_producer_turn(req_a, ArtifactClass::UnconditionalAdvance, 1, 6, 1_600)
            .unwrap();
        assert_eq!(ref_over, Some(CampaignRefusal::TurnDeltaTooLarge));
        assert_eq!(
            k_oversized.state(),
            GovernedAutoState::CampaignHalted(CampaignRefusal::TurnDeltaTooLarge)
        );
        assert!(k_oversized.is_campaign_settled());
        alloc.release_governed_kernel(&k_oversized).unwrap();

        // Order B (estimated billing BEFORE campaign outcome): clean outcome completes and unlocks release.
        let mut k_est = start(&mut alloc, 820);
        let est_req = dispatched(write(&mut k_est, 1, 1, 100)).1.request_id;
        k_est
            .reserve_turn_route(&mock_policy(), |_, _| Some(16))
            .unwrap();
        let ep_b = fake_episode(est_req, "estimated pass", true, 10_000);
        assert!(matches!(
            k_est.observe_episode(&ep_b, SpendBasis::Estimated).unwrap(),
            Some(GovernedAutoCommand::Auto(
                AutopilotCommand::BillingSettlementPending {
                    candidate_episode: Some(_),
                    ..
                }
            ))
        ));
        let after_bill = k_est
            .reconcile_spend(PartitionId(0), SESSION, est_req, 25, 10)
            .unwrap();
        assert_eq!(
            after_bill,
            GovernedAutoState::AwaitingCampaignOutcome {
                request_id: est_req,
                candidate_episode: Some(ep_b.episode_id),
            }
        );
        assert!(matches!(
            alloc.release_governed_kernel(&k_est),
            Err(GovernedAutoError::Auto(
                AutopilotError::SessionReservationActive { .. }
            ))
        ));
        assert_eq!(
            k_est
                .record_campaign_producer_turn(
                    est_req,
                    ArtifactClass::UnconditionalAdvance,
                    1,
                    1,
                    80,
                )
                .unwrap(),
            None
        );
        assert_eq!(
            k_est.state(),
            GovernedAutoState::Auto(AutopilotState::Completed {
                final_episode: ep_b.episode_id
            })
        );
        alloc.release_governed_kernel(&k_est).unwrap();

        // Order C (campaign outcome BEFORE passing measured episode): immediately returns Finish + Completed.
        let mut k_before = start(&mut alloc, 840);
        let req_c = dispatched(write(&mut k_before, 1, 1, 100)).1.request_id;
        assert_eq!(
            k_before
                .record_campaign_producer_turn(
                    req_c,
                    ArtifactClass::UnconditionalAdvance,
                    1,
                    1,
                    80,
                )
                .unwrap(),
            None
        );
        let ep_c = fake_episode(req_c, "clean pass", true, 10_000);
        assert_eq!(
            k_before
                .observe_episode(&ep_c, SpendBasis::Measured)
                .unwrap(),
            Some(GovernedAutoCommand::Auto(AutopilotCommand::Finish {
                episode_id: ep_c.episode_id,
                turns_executed: 1,
            }))
        );
        let completed = GovernedAutoState::Auto(AutopilotState::Completed {
            final_episode: ep_c.episode_id,
        });
        assert_eq!(k_before.state(), completed);
        // A later signal latches the campaign but cannot rewrite a finished run.
        k_before.record_campaign_signal(FALLBACK_REFUTED);
        assert_eq!(k_before.state(), completed);
        assert_eq!(
            k_before.campaign_state().escalation_latch,
            Some(FALLBACK_REFUTED)
        );
        alloc.release_governed_kernel(&k_before).unwrap();
    }

    #[test]
    fn caller_without_the_lease_cannot_end_the_run_with_a_refused_write() {
        let mut kernel = governed(turns(8), 0);
        let req = dispatched(write(&mut kernel, 5, 1, 100)).1.request_id;
        kernel
            .observe_dispatch_failure(
                PartitionId(0),
                SESSION,
                req,
                DispatchFailure::NoSpend { retryable: true },
            )
            .unwrap();
        kernel.record_campaign_no_write(req).unwrap();

        // Both writes exceed every ceiling. The lease fault is what gets reported.
        assert!(matches!(
            write(&mut kernel, 4, u32::MAX, u64::MAX),
            Err(GovernedAutoError::Auto(
                AutopilotError::TickRegression { .. }
            ))
        ));
        assert_eq!(
            kernel.state(),
            GovernedAutoState::Auto(AutopilotState::Ready)
        );
        assert!(matches!(
            kernel
                .next_write_command(Epoch(2), Some(LEASE), Tick(6), u32::MAX, u64::MAX)
                .unwrap(),
            GovernedAutoCommand::Auto(AutopilotCommand::Halt {
                reason: HaltReason::EpochFenced { .. },
                ..
            })
        ));
    }

    #[test]
    fn cancelled_candidate_never_completes_and_still_owes_its_outcome() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));
        let mut kernel = start(&mut alloc, 0);
        let req = dispatched(write(&mut kernel, 1, 1, 100)).1.request_id;
        kernel
            .observe_episode(
                &fake_episode(req, "pass", true, 10_000),
                SpendBasis::Measured,
            )
            .unwrap();
        assert_eq!(
            kernel.cancel().unwrap(),
            GovernedAutoCommand::Auto(AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: 1,
            })
        );
        let cancelled = GovernedAutoState::Auto(AutopilotState::Halted(HaltReason::Cancelled));
        assert_eq!(kernel.state(), cancelled);
        assert_eq!(
            kernel.cancel(),
            Err(GovernedAutoError::AlreadyTerminal(cancelled))
        );
        assert!(alloc.release_governed_kernel(&kernel).is_err());
        kernel
            .record_campaign_producer_turn(req, ArtifactClass::UnconditionalAdvance, 1, 1, 80)
            .unwrap();
        assert_eq!(kernel.state(), cancelled);
        alloc.release_governed_kernel(&kernel).unwrap();
    }

    /// The owned kernel stops these runs too, but the refusal is what an operator must act on.
    #[test]
    fn refusal_outranks_a_failure_streak_but_not_an_overspend() {
        for (max_total_tokens, expected) in [
            (
                1_000,
                GovernedHaltReason::Campaign(CampaignRefusal::EscalationRequired(FALLBACK_REFUTED)),
            ),
            (
                31,
                GovernedHaltReason::Auto(HaltReason::TokenBudgetExhausted),
            ),
        ] {
            let mut kernel = governed(
                AutopilotConfig {
                    max_consecutive_failures: 1,
                    max_total_tokens,
                    ..turns(8)
                },
                0,
            );
            let req = dispatched(write(&mut kernel, 1, 1, 100)).1.request_id;
            kernel.record_campaign_signal(FALLBACK_REFUTED);
            assert!(!kernel.is_terminal());
            kernel
                .observe_episode(
                    &fake_episode(req, "wrong", false, -1_000),
                    SpendBasis::Measured,
                )
                .unwrap();
            assert_eq!(kernel.halt_reason(), Some(expected));
        }
    }

    /// The verdict follows the bill: a refusal must not hide a breach that settles after the halt.
    #[test]
    fn refusal_never_hides_spend_that_settles_after_the_halt() {
        let refused =
            GovernedHaltReason::Campaign(CampaignRefusal::EscalationRequired(FALLBACK_REFUTED));
        let halted_unbilled = || {
            let mut kernel = governed(
                AutopilotConfig {
                    max_consecutive_failures: 1,
                    max_total_tokens: 1_000,
                    ..turns(8)
                },
                0,
            );
            let req = dispatched(write(&mut kernel, 1, 1, 100)).1.request_id;
            // An estimate needs a reserved route to be bounded by.
            kernel
                .reserve_turn_route(&mock_policy(), |_, _| Some(16))
                .unwrap();
            kernel.record_campaign_signal(FALLBACK_REFUTED);
            kernel
                .observe_episode(
                    &fake_episode(req, "wrong", false, -1_000),
                    SpendBasis::Estimated,
                )
                .unwrap();
            kernel.record_campaign_no_write(req).unwrap();
            assert!(!kernel.is_billing_settled());
            assert_eq!(kernel.halt_reason(), Some(refused));
            (kernel, req)
        };

        for (measured_tokens, expected) in [
            (20, refused),
            (
                1_001,
                GovernedHaltReason::Auto(HaltReason::TokenBudgetExhausted),
            ),
        ] {
            let (mut kernel, req) = halted_unbilled();
            kernel
                .reconcile_spend(PartitionId(0), SESSION, req, measured_tokens, 5)
                .unwrap();
            assert_eq!(kernel.halt_reason(), Some(expected));
        }

        let (mut kernel, req) = halted_unbilled();
        kernel
            .mark_billing_indeterminate(PartitionId(0), SESSION, req)
            .unwrap();
        assert!(matches!(
            kernel.halt_reason(),
            Some(GovernedHaltReason::Auto(
                HaltReason::IndeterminateSpend { .. }
            ))
        ));
    }

    /// An ungoverned zero-spend run gives its request ids back. A governed one must not, or a late
    /// duplicate of its outcome would settle the next run's write.
    #[test]
    fn late_outcome_of_a_released_run_cannot_settle_the_next_runs_write() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));

        // Refused before any dispatch: nothing was handed out, so the ids come back.
        let mut idle = start(&mut alloc, 0);
        idle.record_campaign_signal(FALLBACK_REFUTED);
        alloc.release_governed_kernel(&idle).unwrap();

        let mut first = start(&mut alloc, 0);
        let stale = dispatched(write(&mut first, 1, 1, 100)).1.request_id;
        first
            .observe_dispatch_failure(
                PartitionId(0),
                SESSION,
                stale,
                DispatchFailure::NoSpend { retryable: true },
            )
            .unwrap();
        first.record_campaign_no_write(stale).unwrap();
        first.cancel().unwrap();
        assert!(!first.had_dispatch_or_append());
        alloc.release_governed_kernel(&first).unwrap();

        let next_id = alloc.next_available(SESSION).unwrap();
        assert!(next_id > stale);
        let mut second = start(&mut alloc, next_id.0);
        let open = dispatched(write(&mut second, 2, 1, 100)).1.request_id;
        assert_eq!(
            second.record_campaign_no_write(stale),
            Err(GovernedAutoError::UnexpectedCampaignOutcome {
                expected_request_id: Some(open),
                observed_request_id: stale,
            })
        );
        assert_eq!(second.pending_campaign_write_request(), Some(open));
    }

    #[test]
    fn reviewer_or_owner_transition_that_latches_ends_the_run() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));
        let limits = CampaignLimits::strict_research(0);
        let revision = limits.max_paper_revisions - 1;
        let mut last_revision = CampaignState::new(0);
        last_revision.phase = CampaignPhase::PaperRedTeam { revision };
        last_revision.paper_revisions_used = revision;
        let mut kernel = alloc
            .start_governed_kernel(
                turns(8),
                limits,
                last_revision,
                SESSION,
                RequestId(0),
                Offset(0),
                LEASE,
                "governed run",
                None,
                None,
            )
            .unwrap();
        let after = kernel
            .record_campaign_red_team(GovernanceRole::Adjudicator, false, 0)
            .unwrap();
        assert_eq!(after.phase, CampaignPhase::Retired);
        assert_eq!(
            kernel.state(),
            GovernedAutoState::CampaignHalted(CampaignRefusal::EscalationRequired(
                EscalationKind::PaperRevisionsExhausted
            ))
        );
        alloc.release_governed_kernel(&kernel).unwrap();

        // An owner may move a latched campaign to another escalation. That is a new latch, but the
        // run keeps the refusal that ended it.
        let mut kernel = start(&mut alloc, 0);
        kernel.record_campaign_signal(FALLBACK_REFUTED);
        let first_refusal = kernel.halt_reason();
        kernel
            .apply_campaign_owner_decision(
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Escalated(
                    EscalationKind::ReviewDebtLimit,
                )),
            )
            .unwrap();
        assert_eq!(kernel.halt_reason(), first_refusal);
        // Clearing the latch reopens the campaign, not the run.
        kernel
            .apply_campaign_owner_decision(
                GovernanceRole::Owner,
                OwnerDecision::ResumeToPhase(CampaignPhase::Triage),
            )
            .unwrap();
        assert_eq!(kernel.halt_reason(), first_refusal);
        assert!(write(&mut kernel, 1, 1, 100).is_err());
    }

    #[derive(Clone, Copy, Debug)]
    enum Op {
        Write { entries: u32, loc: u64 },
        Episode { passed: bool, basis: SpendBasis },
        Failure(DispatchFailure),
        Produce { class: ArtifactClass, loc: u64 },
        NoWrite,
        Signal,
        Review,
        Cancel,
        Reconcile { tokens: u128 },
        GiveUpOnBill,
    }

    /// More tokens than any run in the property test may spend.
    const OVERSPEND: u128 = 1_000_000;

    fn any_op() -> impl Strategy<Value = Op> {
        let basis = prop_oneof![
            3 => Just(SpendBasis::Measured),
            1 => Just(SpendBasis::Estimated),
        ];
        let failure = prop_oneof![
            4 => Just(DispatchFailure::NoSpend { retryable: true }),
            1 => Just(DispatchFailure::NoSpend { retryable: false }),
            1 => Just(DispatchFailure::TokenBudgetExhausted),
            2 => Just(DispatchFailure::AccountedSpend {
                tokens: 10,
                cost_micro_usd: 1,
                basis: SpendBasis::Measured,
                retryable: true,
            }),
            1 => Just(DispatchFailure::IndeterminateSpend),
        ];
        let class = prop_oneof![
            6 => Just(ArtifactClass::Scaffolding),
            6 => Just(ArtifactClass::UnconditionalAdvance),
            1 => Just(ArtifactClass::Equivalence),
        ];
        prop_oneof![
            16 => (1u32..3, 0u64..400).prop_map(|(entries, loc)| Op::Write { entries, loc }),
            10 => (proptest::bool::weighted(0.2), basis)
                .prop_map(|(passed, basis)| Op::Episode { passed, basis }),
            4 => failure.prop_map(Op::Failure),
            10 => (class, 0u64..400).prop_map(|(class, loc)| Op::Produce { class, loc }),
            4 => Just(Op::NoWrite),
            1 => Just(Op::Signal),
            4 => Just(Op::Review),
            1 => Just(Op::Cancel),
            6 => prop_oneof![4 => Just(20), 1 => Just(OVERSPEND)]
                .prop_map(|tokens| Op::Reconcile { tokens }),
            1 => Just(Op::GiveUpOnBill),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(512))]

        /// Tracks debts from commands and results alone, so that the kernel's own accessors are
        /// under test rather than trusted.
        #[test]
        fn no_dispatch_past_an_open_write_or_latch_and_no_release_while_unsettled(
            ops in proptest::collection::vec(any_op(), 1..80),
        ) {
            let mut alloc = SessionRequestAllocator::new(PartitionId(0));
            let mut kernel = start(&mut alloc, 0);
            let (mut in_flight, mut open_write) = (None::<RequestId>, None::<RequestId>);
            let mut unbilled = alloc::collections::BTreeSet::<RequestId>::new();
            // Refused, latched, or cancelled before the run ended.
            let mut refused = false;
            let (mut cancelled, mut overspent) = (false, false);
            let mut last_dispatched = None::<RequestId>;
            let mut tick = 0u64;

            for op in ops {
                let was_terminal = kernel.is_terminal();
                match op {
                    Op::Write { entries, loc } => {
                        tick += 1;
                        match write(&mut kernel, tick, entries, loc) {
                            Ok(GovernedAutoCommand::Auto(
                                AutopilotCommand::DispatchTurn { request, .. },
                            )) => {
                                prop_assert_eq!(in_flight, None);
                                prop_assert_eq!(open_write, None);
                                prop_assert!(!was_terminal && !refused);
                                prop_assert!(kernel.campaign_state().escalation_latch.is_none());
                                in_flight = Some(request.request_id);
                                open_write = Some(request.request_id);
                                last_dispatched = Some(request.request_id);
                                kernel
                                    .reserve_turn_route(&mock_policy(), |_, _| Some(16))
                                    .unwrap();
                            }
                            Ok(GovernedAutoCommand::CampaignHalt { .. }) => refused = true,
                            _ => {}
                        }
                    }
                    Op::Episode { passed, basis } => {
                        let request_id = in_flight.unwrap_or(RequestId(0));
                        let content = alloc::format!("reply-{tick}");
                        let score = if passed { 10_000 } else { -1_000 };
                        let episode = fake_episode(request_id, &content, passed, score);
                        let settled = kernel.observe_episode(&episode, basis);
                        prop_assert_eq!(settled.is_ok(), in_flight.is_some());
                        if settled.is_ok() {
                            in_flight = None;
                            if basis == SpendBasis::Estimated {
                                unbilled.insert(request_id);
                            }
                        }
                        let finished = matches!(
                            settled,
                            Ok(Some(GovernedAutoCommand::Auto(
                                AutopilotCommand::Finish { .. }
                            )))
                        );
                        prop_assert!(!finished || (open_write.is_none() && !refused));
                    }
                    Op::Failure(failure) => {
                        let request_id = in_flight.unwrap_or(RequestId(0));
                        let settled = kernel.observe_dispatch_failure(
                            PartitionId(0), SESSION, request_id, failure,
                        );
                        prop_assert_eq!(settled.is_ok(), in_flight.is_some());
                        if settled.is_ok() {
                            in_flight = None;
                            if failure == DispatchFailure::IndeterminateSpend {
                                unbilled.insert(request_id);
                            }
                        }
                    }
                    Op::Produce { class, loc } => {
                        let request_id = open_write.unwrap_or(RequestId(0));
                        let score = kernel.campaign_state().headline_score + 1;
                        let recorded = kernel.record_campaign_producer_turn(
                            request_id, class, score, 1, loc,
                        );
                        prop_assert_eq!(recorded.is_ok(), open_write.is_some());
                        open_write = None;
                        refused |= !was_terminal && matches!(recorded, Ok(Some(_)));
                    }
                    Op::NoWrite => {
                        let request_id = open_write.unwrap_or(RequestId(0));
                        let recorded = kernel.record_campaign_no_write(request_id);
                        prop_assert_eq!(recorded.is_ok(), open_write.is_some());
                        open_write = None;
                    }
                    Op::Signal => {
                        kernel.record_campaign_signal(FALLBACK_REFUTED);
                        refused |= !was_terminal;
                    }
                    Op::Review => {
                        let debt = kernel.campaign_state();
                        let _ = kernel.record_campaign_adjudicator_review(
                            GovernanceRole::Adjudicator, debt.pending_entries, debt.unreviewed_loc,
                        );
                    }
                    Op::Cancel => {
                        cancelled |= kernel.cancel().is_ok();
                        refused |= cancelled;
                    }
                    Op::Reconcile { tokens } => {
                        if let Some(&request_id) = unbilled.first() {
                            kernel
                                .reconcile_spend(PartitionId(0), SESSION, request_id, tokens, 5)
                                .unwrap();
                            unbilled.remove(&request_id);
                            overspent |= tokens == OVERSPEND;
                        }
                    }
                    Op::GiveUpOnBill => {
                        // Still unbilled afterwards, now as an indeterminate attempt.
                        if let Some(&request_id) = unbilled.first() {
                            let _ = kernel.mark_billing_indeterminate(
                                PartitionId(0), SESSION, request_id,
                            );
                        }
                    }
                }

                prop_assert_eq!(kernel.pending_campaign_write_request(), open_write);
                prop_assert_eq!(kernel.is_campaign_settled(), open_write.is_none());
                prop_assert_eq!(kernel.is_billing_settled(), unbilled.is_empty());
                prop_assert!(!was_terminal || kernel.is_terminal());
                if let GovernedAutoState::Auto(
                    AutopilotState::Ready | AutopilotState::Completed { .. },
                ) = kernel.state()
                {
                    prop_assert!(open_write.is_none() && !refused);
                }

                if overspent && !cancelled && unbilled.is_empty() && kernel.is_terminal() {
                    prop_assert_eq!(
                        kernel.halt_reason(),
                        Some(GovernedHaltReason::Auto(HaltReason::TokenBudgetExhausted))
                    );
                }

                let may_release = kernel.is_terminal()
                    && in_flight.is_none()
                    && open_write.is_none()
                    && unbilled.is_empty();
                prop_assert_eq!(alloc.release_governed_kernel(&kernel).is_ok(), may_release);
                if may_release {
                    // Released for good: the session takes a new run on ids the old one never
                    // dispatched, and the old one cannot free it.
                    let first_free = alloc.next_available(SESSION).unwrap();
                    prop_assert!(last_dispatched.is_none_or(|last| last < first_free));
                    let _next = start(&mut alloc, first_free.0);
                    prop_assert!(alloc.release_governed_kernel(&kernel).is_err());
                    return Ok(());
                }
            }
        }
    }
}
