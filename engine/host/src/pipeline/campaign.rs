//! Operator-opened campaigns and the auto mode runs they govern.
//!
//! Trust is decided here. Only the program that embeds the gateway can open a campaign, with
//! [`ServicePipeline::open_campaign`]; no HTTP route or MCP tool reaches it. From then on every
//! auto mode run of that session is governed, whether or not the request mentions a campaign. A
//! request can tighten the limits of its own run and nothing else: it cannot supply campaign state
//! or a role, and there is no request path for red-team, adjudicator, or owner transitions. A
//! campaign that needs one stays locked until the embedding program opens it again.
//!
//! The host credits a turn only with what it can measure. Every reply counts as one entry of
//! non-advancing scaffolding, because a reply, or a verifier the caller selected, is a claim of
//! progress and not evidence of it.
//!
//! Campaigns live in memory and are lost on restart. Until the embedding program opens them again,
//! their sessions are ungoverned.

use std::collections::BTreeMap;
use std::fmt;
use std::mem::discriminant;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use loopem::{
    ArtifactClass, AutopilotCommand, AutopilotConfig, AutopilotError, AutopilotKernel,
    AutopilotState, CampaignLimits, CampaignRefusal, CampaignState, DispatchFailure,
    EscalationKind, GovernedAutoCommand, GovernedAutoError, GovernedAutoKernel, GovernedAutoState,
    GovernedHaltReason, HaltReason, RequestIdReservation, SessionRequestAllocator, SpendBasis,
    TurnSpendReservation,
};
use loup::campaign::{step_record_producer_turn, step_record_signal};
use loup::{
    EpisodeId, EpisodeRecord, Epoch, LeaseToken, PartitionId, RequestId, SessionId, Tick,
    ValidatedName,
};

use super::autopilot::describe_terminal;
use super::core::TurnDispatchProgress;
use super::{
    AutopilotRunReport, AutopilotRunRequest, PipelineError, RoutedOutcome, ServicePipeline,
};

/// Why a campaign could not be opened, signalled, or run under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CampaignError {
    /// The operator has not opened a campaign for this session.
    NotOpen {
        /// Session named by the caller.
        session: SessionId,
    },
    /// An auto mode run still holds the session, possibly while it waits for billing.
    RunActive {
        /// Session named by the caller.
        session: SessionId,
    },
    /// A ceiling of zero would refuse every write.
    ZeroCeiling {
        /// Field of [`CampaignLimits`].
        ceiling: &'static str,
    },
    /// A request asked for more than the operator allows.
    LoosensLimit {
        /// Field of [`CampaignLimits`].
        ceiling: &'static str,
        /// Value the request asked for.
        requested: u64,
        /// Value the operator set.
        operator: u64,
    },
    /// The campaign state does not satisfy the limits.
    InvalidState(CampaignRefusal),
}

impl fmt::Display for CampaignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotOpen { session } => {
                write!(f, "no campaign is open for session {}", session.get())
            }
            Self::RunActive { session } => write!(
                f,
                "session {} is held by an auto mode run; settle or cancel it first",
                session.get()
            ),
            Self::ZeroCeiling { ceiling } => {
                write!(f, "campaign limit `{ceiling}` must be >= 1")
            }
            Self::LoosensLimit {
                ceiling,
                requested,
                operator,
            } => write!(
                f,
                "campaign limit `{ceiling}` = {requested} loosens the operator's {operator}"
            ),
            Self::InvalidState(refusal) => {
                write!(f, "campaign state does not satisfy its limits: {refusal}")
            }
        }
    }
}

impl std::error::Error for CampaignError {}

impl From<CampaignError> for PipelineError {
    fn from(err: CampaignError) -> Self {
        Self::InvalidInput(err.to_string())
    }
}

/// Error returned by [`ServicePipeline::run_governed_auto`].
#[derive(Debug)]
#[non_exhaustive]
pub enum GovernedRunError {
    /// The run was refused before it took a lease or a request id.
    Campaign(CampaignError),
    /// The run failed. Turns it dispatched are recorded in the campaign all the same.
    Pipeline(PipelineError),
}

impl fmt::Display for GovernedRunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Campaign(err) => err.fmt(f),
            Self::Pipeline(err) => err.fmt(f),
        }
    }
}

impl std::error::Error for GovernedRunError {}

/// A campaign's limits and progress, as one run or the operator sees them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CampaignStatus {
    /// Ceilings in force.
    pub limits: CampaignLimits,
    /// Phase, latch, and counters.
    pub state: CampaignState,
    /// Refusal that halted the run. Always `None` from [`ServicePipeline::campaign`].
    pub refusal: Option<CampaignRefusal>,
}

/// Status string of a run that `refusal` halted.
pub(crate) fn halted_status(refusal: CampaignRefusal) -> String {
    format!("halted:campaign:{}", refusal.tag())
}

impl CampaignStatus {
    /// One line for a halted run, or `None` when the campaign did not halt it.
    pub(crate) fn halt_detail(&self) -> Option<String> {
        let state = self.state;
        self.refusal.map(|refusal| {
            let latch = state
                .escalation_latch
                .map_or_else(|| "none".to_owned(), |kind| kind.to_string());
            format!(
                "campaign_halted: {refusal} (phase {}, latch {latch}, {} entries and {} lines unreviewed, {} turns and {} lines stalled)",
                state.phase,
                state.pending_entries,
                state.unreviewed_loc,
                state.stalled_turns,
                state.stalled_loc,
            )
        })
    }
}

/// Result of [`ServicePipeline::run_governed_auto`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct GovernedAutoReport {
    /// The run's own report. A campaign halt appears there as `Halted(Cancelled)`.
    pub run: AutopilotRunReport,
    /// The campaign as this run left it, under the limits this run was held to.
    ///
    /// While a bill is open the verdict is not final: settling it can still show that the run broke
    /// its spend ceiling.
    pub campaign: CampaignStatus,
}

/// What a caller asks of the session's campaign.
#[derive(Clone, Copy, Debug)]
pub(crate) enum CampaignAsk {
    /// Be governed if a campaign is open.
    IfOpen,
    /// Refuse to run without one, and optionally tighten it.
    Required(Option<CampaignLimits>),
}

#[derive(Clone, Copy)]
pub(super) struct Campaign {
    limits: CampaignLimits,
    state: CampaignState,
}

struct Entry {
    campaign: Campaign,
    /// Signals already in `campaign` that the run in progress has not taken yet.
    undelivered: Vec<EscalationKind>,
}

/// Appends `kind`, dropping an earlier signal that it repeats. Bounds the list, and stepping
/// through it leaves the same campaign state as stepping through every signal. The first always
/// stays, because it is the one that a halted run reports.
fn push_signal(signals: &mut Vec<EscalationKind>, kind: EscalationKind) {
    let mut first = true;
    signals.retain(|earlier| {
        std::mem::take(&mut first)
            || match (*earlier, kind) {
                (
                    EscalationKind::NewObstruction { bit: earlier },
                    EscalationKind::NewObstruction { bit },
                ) => earlier != bit,
                (earlier, kind) => discriminant(&earlier) != discriminant(&kind),
            }
    });
    signals.push(kind);
}

/// Campaigns by session. Only the operator adds one, so requests cannot grow this.
#[derive(Clone, Default)]
pub(super) struct CampaignBook(Arc<Mutex<BTreeMap<SessionId, Entry>>>);

impl CampaignBook {
    /// Innermost lock but for `request_allocator`, which only [`ServicePipeline::open_campaign`]
    /// takes under it.
    fn lock(&self) -> MutexGuard<'_, BTreeMap<SessionId, Entry>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Checks that a run could start. Changes nothing, since another run may hold the session.
    pub(super) fn admit(&self, session: SessionId, ask: CampaignAsk) -> Result<(), CampaignError> {
        let open = self.lock().get(&session).map(|entry| entry.campaign);
        resolve(session, open, ask).map(drop)
    }

    /// Resolves the campaign that a run now holding the session answers to, or `None` for an
    /// ungoverned run. Signals up to here are in its state, and later ones are kept for it.
    fn begin(
        &self,
        session: SessionId,
        ask: CampaignAsk,
    ) -> Result<Option<Campaign>, CampaignError> {
        let mut book = self.lock();
        let entry = book.get_mut(&session);
        let campaign = resolve(session, entry.as_ref().map(|entry| entry.campaign), ask)?;
        if let Some(entry) = entry {
            entry.undelivered.clear();
        }
        Ok(campaign)
    }

    /// Takes the signals raised since the last call and, if the run wrote, records its turn after
    /// them. One lock, so that the run can repeat both in the order the campaign saw them.
    ///
    /// Steps under the operator's limits, so that a run with tighter ones cannot latch the campaign
    /// for later runs.
    fn settle(&self, session: SessionId, wrote: Option<u64>) -> Vec<EscalationKind> {
        let mut book = self.lock();
        let Some(Entry {
            campaign,
            undelivered,
        }) = book.get_mut(&session)
        else {
            return Vec::new();
        };
        if let Some(loc) = wrote {
            let score = campaign.state.headline_score;
            (campaign.state, _) = step_record_producer_turn(
                campaign.limits,
                campaign.state,
                ArtifactClass::Scaffolding,
                score,
                1,
                loc,
            );
        }
        std::mem::take(undelivered)
    }
}

fn resolve(
    session: SessionId,
    open: Option<Campaign>,
    ask: CampaignAsk,
) -> Result<Option<Campaign>, CampaignError> {
    match (open, ask) {
        (Some(campaign), CampaignAsk::Required(Some(limits))) => {
            check_no_looser(limits, campaign.limits)?;
            check_state(limits, campaign.state)?;
            Ok(Some(Campaign { limits, ..campaign }))
        }
        (None, CampaignAsk::Required(_)) => Err(CampaignError::NotOpen { session }),
        (open, _) => Ok(open),
    }
}

const fn ceilings(limits: CampaignLimits) -> [(&'static str, u64); 7] {
    [
        ("max_pending_entries", limits.max_pending_entries as u64),
        ("max_unreviewed_loc", limits.max_unreviewed_loc),
        ("max_stalled_turns", limits.max_stalled_turns as u64),
        ("max_stalled_loc", limits.max_stalled_loc),
        ("max_turn_entries", limits.max_turn_entries as u64),
        ("max_turn_loc", limits.max_turn_loc),
        ("max_paper_revisions", limits.max_paper_revisions as u64),
    ]
}

fn check_state(limits: CampaignLimits, state: CampaignState) -> Result<(), CampaignError> {
    for (ceiling, value) in ceilings(limits) {
        if value == 0 {
            return Err(CampaignError::ZeroCeiling { ceiling });
        }
    }
    state.validate(limits).map_err(CampaignError::InvalidState)
}

fn check_no_looser(
    requested: CampaignLimits,
    operator: CampaignLimits,
) -> Result<(), CampaignError> {
    for ((ceiling, requested), (_, operator)) in
        ceilings(requested).into_iter().zip(ceilings(operator))
    {
        if requested > operator {
            return Err(CampaignError::LoosensLimit {
                ceiling,
                requested,
                operator,
            });
        }
    }
    let (requested, operator) = (
        requested.required_obstructions_mask,
        operator.required_obstructions_mask,
    );
    if requested & operator != operator {
        return Err(CampaignError::LoosensLimit {
            ceiling: "required_obstructions_mask",
            requested,
            operator,
        });
    }
    Ok(())
}

impl ServicePipeline {
    /// Opens a campaign for `session`, or replaces the one it has.
    ///
    /// This is the operator's control, and it vouches for `state`. Replacing a campaign is also how
    /// an operator applies a review or an owner decision that it has authenticated itself. Refused
    /// while an auto mode run holds the session.
    ///
    /// A run can take turns only in [`CampaignPhase::Formalize`](loopem::CampaignPhase::Formalize)
    /// with `red_team_passed` set. [`CampaignState::new`] is accepted, but it starts in `Triage`,
    /// where every run halts before its first turn.
    ///
    /// Reading a campaign with [`Self::campaign`], stepping its state, and opening it again is not
    /// atomic: a [`Self::signal_campaign`] in between is overwritten, so the operator must serialise
    /// them. A campaign governs one session id, and an HTTP caller chooses its own: a run under any
    /// other id is not held to it.
    ///
    /// Lowers the reply cap of each run to `limits.max_turn_loc` tokens, so that a reply within its
    /// cap cannot write more than its turn was authorised for. Governs auto mode runs only. Other
    /// requests on the session are not affected. Lost on restart, so open campaigns before serving
    /// requests.
    pub fn open_campaign(
        &self,
        session: SessionId,
        limits: CampaignLimits,
        state: CampaignState,
    ) -> Result<(), CampaignError> {
        check_state(limits, state)?;
        let mut campaigns = self.campaigns.lock();
        let held = self
            .request_allocator
            .read()
            .expect("request allocator lock")
            .has_active_reservation(session);
        if held {
            return Err(CampaignError::RunActive { session });
        }
        let entry = Entry {
            campaign: Campaign { limits, state },
            undelivered: Vec::new(),
        };
        campaigns.insert(session, entry);
        Ok(())
    }

    /// Returns the campaign open for `session`, under the operator's limits.
    #[must_use]
    pub fn campaign(&self, session: SessionId) -> Option<CampaignStatus> {
        self.campaigns
            .lock()
            .get(&session)
            .map(|entry| CampaignStatus {
                limits: entry.campaign.limits,
                state: entry.campaign.state,
                refusal: None,
            })
    }

    /// Latches a negative signal, such as a refuted fallback, in the campaign of `session`.
    ///
    /// A run in progress halts once its turn settles and cannot complete. Needs no role, because a
    /// signal can only stop work.
    pub fn signal_campaign(
        &self,
        session: SessionId,
        kind: EscalationKind,
    ) -> Result<CampaignState, CampaignError> {
        let mut campaigns = self.campaigns.lock();
        let entry = campaigns
            .get_mut(&session)
            .ok_or(CampaignError::NotOpen { session })?;
        entry.campaign.state = step_record_signal(entry.campaign.state, kind);
        push_signal(&mut entry.undelivered, kind);
        Ok(entry.campaign.state)
    }

    /// Runs auto mode under the campaign open for the session, and reports on both.
    ///
    /// `tighter` replaces the operator's limits for this run and must not loosen any of them.
    /// [`Self::run_autopilot`] is governed by the same campaign but reports only the run.
    pub async fn run_governed_auto(
        &self,
        req: AutopilotRunRequest,
        tighter: Option<CampaignLimits>,
    ) -> Result<GovernedAutoReport, GovernedRunError> {
        let (session, ask) = (req.session, CampaignAsk::Required(tighter));
        self.campaigns
            .admit(session, ask)
            .map_err(GovernedRunError::Campaign)?;
        let (run, campaign) = self
            .run_auto_under(req, ask)
            .await
            .map_err(GovernedRunError::Pipeline)?;
        let campaign = campaign.ok_or(GovernedRunError::Campaign(CampaignError::NotOpen {
            session,
        }))?;
        Ok(GovernedAutoReport { run, campaign })
    }
}

/// Characters of reply text charged as one line, so that long lines cannot hide volume.
const LINE_CHARS: usize = 160;

fn count_lines(text: &str) -> u64 {
    text.lines()
        .map(|line| line.trim().chars().count().div_ceil(LINE_CHARS) as u64)
        .sum()
}

/// What the host knows an authorised turn wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TurnWrite {
    /// No reply reached the host.
    Nothing,
    /// The reply was measured.
    Lines(u64),
    /// A reply may exist, for example behind a failed append. Charged at the authorised budget.
    Unknown,
}

impl TurnWrite {
    fn of(
        turn: &Result<(RoutedOutcome, Option<TurnSpendReservation>), PipelineError>,
        progress: TurnDispatchProgress,
    ) -> Self {
        match turn {
            Ok((outcome, Some(_))) if !outcome.deduplicated => {
                let mut lines = count_lines(&outcome.episode.response.content);
                if !outcome.assistant_text_is_synthetic_tool_envelope {
                    for call in &outcome.tool_calls {
                        lines = lines.saturating_add(count_lines(&call.raw_arguments));
                    }
                }
                Self::Lines(lines)
            }
            // A provider error comes in place of a reply.
            Err(PipelineError::Provider(_)) => Self::Nothing,
            _ if progress == TurnDispatchProgress::PreDispatch => Self::Nothing,
            _ => Self::Unknown,
        }
    }
}

/// A governed kernel and the campaign it answers to.
pub(super) struct GovernedRun {
    kernel: GovernedAutoKernel,
    book: CampaignBook,
    /// Most lines one turn may write. A turn is dispatched only if this still fits the campaign.
    turn_loc: u64,
}

impl GovernedRun {
    fn refusal(&self) -> Option<CampaignRefusal> {
        match self.kernel.halt_reason() {
            Some(GovernedHaltReason::Campaign(refusal)) => Some(refusal),
            _ => None,
        }
    }

    /// Records the open write, if any, in the campaign and in the kernel.
    fn settle_write(&mut self, write: TurnWrite) {
        let Some(request_id) = self.kernel.pending_campaign_write_request() else {
            return;
        };
        let wrote = match write {
            TurnWrite::Nothing => None,
            TurnWrite::Lines(loc) => Some(loc),
            TurnWrite::Unknown => Some(self.turn_loc),
        };
        self.deliver_signals(wrote);
        let Some(loc) = wrote else {
            let _ = self.kernel.record_campaign_no_write(request_id);
            return;
        };
        let score = self.kernel.campaign_state().headline_score;
        let _ = self.kernel.record_campaign_producer_turn(
            request_id,
            ArtifactClass::Scaffolding,
            score,
            1,
            loc,
        );
    }

    /// Delivers what the operator signalled since the last call. Lines that the run wrote are
    /// recorded in the campaign, and are the caller's to record in the kernel next.
    fn deliver_signals(&mut self, wrote: Option<u64>) {
        for kind in self.book.settle(self.kernel.session(), wrote) {
            let _ = self.kernel.record_campaign_signal(kind);
        }
    }

    fn flatten(&self, command: GovernedAutoCommand) -> AutopilotCommand {
        match command {
            GovernedAutoCommand::Auto(command) => command,
            _ => AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: self.kernel.turns_executed(),
            },
        }
    }

    fn flatten_state(&self) -> AutopilotState {
        match self.kernel.state() {
            GovernedAutoState::Auto(state) => state,
            GovernedAutoState::CampaignHalted(_) => AutopilotState::Halted(HaltReason::Cancelled),
            // Unfinished, so whoever holds the run cancels it.
            _ => AutopilotState::Ready,
        }
    }

    fn flatten_error(&self, err: GovernedAutoError) -> AutopilotError {
        let state = self.flatten_state();
        match err {
            GovernedAutoError::Auto(err) => err,
            GovernedAutoError::NotAwaitingTurn(_) => AutopilotError::NotAwaitingTurn(state),
            GovernedAutoError::AlreadyTerminal(_) => AutopilotError::AlreadyTerminal(state),
            _ => AutopilotError::NotReady(state),
        }
    }
}

/// Kernel behind one auto mode run, governed or not.
///
/// Speaks the published `loopem` vocabulary either way, in which a campaign halt reads as
/// `Halted(Cancelled)`; [`Self::campaign`] has the refusal. No turn of a governed run can settle
/// before its write: [`Self::observe_episode`] and [`Self::observe_dispatch_failure`] record one
/// that [`Self::settle_turn`] missed.
pub(super) enum HostKernel {
    Ungoverned(Box<AutopilotKernel>),
    Governed(Box<GovernedRun>),
}

impl HostKernel {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn start(
        book: &CampaignBook,
        ask: CampaignAsk,
        mut config: AutopilotConfig,
        reservation: RequestIdReservation,
        lease: LeaseToken,
        goal: String,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<Self, Box<(PipelineError, RequestIdReservation)>> {
        // The reservation is held by now, so the operator can no longer replace the campaign.
        let campaign = match book.begin(lease.holder, ask) {
            Ok(campaign) => campaign,
            Err(err) => return Err(Box::new((err.into(), reservation))),
        };
        let Some(Campaign { limits, state }) = campaign else {
            return AutopilotKernel::try_new(
                config,
                reservation,
                lease,
                goal,
                route_hint,
                task_group,
            )
            .map(|kernel| Self::Ungoverned(Box::new(kernel)))
            .map_err(|(err, unused)| Box::new((err.into(), unused)));
        };
        // Lower the cap itself: requests, their spend reservations, and the charge for an unknown
        // reply must all agree on the most that a turn can write.
        if let Ok(max_turn_loc) = u32::try_from(limits.max_turn_loc) {
            config.max_output_tokens_per_turn = config.max_output_tokens_per_turn.min(max_turn_loc);
        }
        match GovernedAutoKernel::try_new(
            config,
            limits,
            state,
            reservation,
            lease,
            goal,
            route_hint,
            task_group,
        ) {
            Ok(kernel) => Ok(Self::Governed(Box::new(GovernedRun {
                kernel,
                book: book.clone(),
                turn_loc: u64::from(config.max_output_tokens_per_turn),
            }))),
            Err((err, unused)) => {
                let err = match err {
                    GovernedAutoError::InvalidCampaign(refusal) => {
                        CampaignError::InvalidState(refusal).into()
                    }
                    GovernedAutoError::Auto(err) => err.into(),
                    err => PipelineError::Internal(err.to_string()),
                };
                Err(Box::new((err, unused)))
            }
        }
    }

    /// Campaign as this run sees it, or `None` when the run is ungoverned. Take it before the
    /// session is released, after which the operator may replace the campaign.
    ///
    /// Delivers signals first, which can end a run that is ready: read [`Self::state`] after this.
    pub(super) fn campaign(&mut self) -> Option<CampaignStatus> {
        match self {
            Self::Ungoverned(_) => None,
            Self::Governed(run) => {
                run.deliver_signals(None);
                Some(CampaignStatus {
                    limits: run.kernel.campaign_limits(),
                    state: run.kernel.campaign_state(),
                    refusal: run.refusal(),
                })
            }
        }
    }

    /// Refusal that halted this run, if a campaign did.
    pub(super) fn refusal(&self) -> Option<CampaignRefusal> {
        match self {
            Self::Ungoverned(_) => None,
            Self::Governed(run) => run.refusal(),
        }
    }

    /// Records what the dispatched turn wrote. Call as soon as the turn returns.
    pub(super) fn settle_turn(
        &mut self,
        turn: &Result<(RoutedOutcome, Option<TurnSpendReservation>), PipelineError>,
        progress: TurnDispatchProgress,
    ) {
        if let Self::Governed(run) = self {
            run.settle_write(TurnWrite::of(turn, progress));
        }
    }

    pub(super) fn next_command(
        &mut self,
        current_epoch: Epoch,
        active_lease: Option<LeaseToken>,
        now_tick: Tick,
    ) -> Result<AutopilotCommand, AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.next_command(current_epoch, active_lease, now_tick),
            Self::Governed(run) => {
                run.deliver_signals(None);
                if let AutopilotState::Halted(reason) = run.flatten_state() {
                    return Ok(AutopilotCommand::Halt {
                        reason,
                        turns_executed: run.kernel.turns_executed(),
                    });
                }
                run.kernel
                    .next_write_command(current_epoch, active_lease, now_tick, 1, run.turn_loc)
                    .map(|command| run.flatten(command))
                    .map_err(|err| run.flatten_error(err))
            }
        }
    }

    pub(super) fn observe_episode(
        &mut self,
        episode: &EpisodeRecord,
        spend_basis: SpendBasis,
    ) -> Result<Option<AutopilotCommand>, AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.observe_episode(episode, spend_basis),
            Self::Governed(run) => {
                run.settle_write(TurnWrite::Unknown);
                run.deliver_signals(None);
                run.kernel
                    .observe_episode(episode, spend_basis)
                    .map(|command| command.map(|command| run.flatten(command)))
                    .map_err(|err| run.flatten_error(err))
            }
        }
    }

    pub(super) fn observe_dispatch_failure(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        failure: DispatchFailure,
    ) -> Result<Option<AutopilotCommand>, AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => {
                kernel.observe_dispatch_failure(partition, session, request_id, failure)
            }
            Self::Governed(run) => {
                run.settle_write(match failure {
                    DispatchFailure::NoSpend { .. } | DispatchFailure::TokenBudgetExhausted => {
                        TurnWrite::Nothing
                    }
                    DispatchFailure::AccountedSpend { .. }
                    | DispatchFailure::IndeterminateSpend => TurnWrite::Unknown,
                });
                run.deliver_signals(None);
                run.kernel
                    .observe_dispatch_failure(partition, session, request_id, failure)
                    .map(|command| command.map(|command| run.flatten(command)))
                    .map_err(|err| run.flatten_error(err))
            }
        }
    }

    pub(super) fn reconcile_spend(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
    ) -> Result<AutopilotState, AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.reconcile_spend(
                partition,
                session,
                request_id,
                measured_tokens,
                measured_cost_micro_usd,
            ),
            Self::Governed(run) => {
                run.deliver_signals(None);
                run.kernel
                    .reconcile_spend(
                        partition,
                        session,
                        request_id,
                        measured_tokens,
                        measured_cost_micro_usd,
                    )
                    .map(|_| run.flatten_state())
                    .map_err(|err| run.flatten_error(err))
            }
        }
    }

    pub(super) fn bind_turn_reservation(
        &mut self,
        reservation: TurnSpendReservation,
    ) -> Result<(), AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.bind_turn_reservation(reservation),
            Self::Governed(run) => run
                .kernel
                .bind_turn_reservation(reservation)
                .map_err(|err| run.flatten_error(err)),
        }
    }

    pub(super) fn cancel(&mut self) -> Result<AutopilotCommand, AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.cancel(),
            Self::Governed(run) => run
                .kernel
                .cancel()
                .map(|command| run.flatten(command))
                .map_err(|err| run.flatten_error(err)),
        }
    }

    pub(super) fn update_lease(&mut self, token: LeaseToken) -> Result<(), AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => kernel.update_lease(token),
            Self::Governed(run) => run
                .kernel
                .update_lease(token)
                .map_err(|err| run.flatten_error(err)),
        }
    }

    pub(super) fn shrink_for_billing_retention(&mut self) {
        match self {
            Self::Ungoverned(kernel) => kernel.shrink_for_billing_retention(),
            Self::Governed(run) => run.kernel.shrink_for_billing_retention(),
        }
    }

    pub(super) fn state(&self) -> AutopilotState {
        match self {
            Self::Ungoverned(kernel) => kernel.state(),
            Self::Governed(run) => run.flatten_state(),
        }
    }

    /// Returns `true` iff the run ended and, when governed, its last write is recorded.
    pub(super) fn is_terminal(&self) -> bool {
        match self {
            Self::Ungoverned(kernel) => kernel.is_terminal(),
            Self::Governed(run) => run.kernel.is_terminal() && run.kernel.is_campaign_settled(),
        }
    }

    pub(super) fn release_from(
        &self,
        allocator: &mut SessionRequestAllocator,
    ) -> Result<(), AutopilotError> {
        match self {
            Self::Ungoverned(kernel) => allocator.release_kernel(kernel),
            Self::Governed(run) => allocator
                .release_governed_kernel(&run.kernel)
                .map_err(|err| run.flatten_error(err)),
        }
    }

    /// Telemetry status for `command`, naming the refusal behind a campaign halt.
    pub(super) fn describe(&self, command: &AutopilotCommand) -> String {
        self.refusal()
            .map_or_else(|| describe_terminal(command), halted_status)
    }
}

macro_rules! forward_read_only {
    ($($name:ident -> $ty:ty;)*) => {
        impl HostKernel {
            $(
                pub(super) fn $name(&self) -> $ty {
                    match self {
                        Self::Ungoverned(kernel) => kernel.$name(),
                        Self::Governed(run) => run.kernel.$name(),
                    }
                }
            )*
        }
    };
}

forward_read_only! {
    turns_executed -> u32;
    remaining_turns -> u32;
    episode_ids -> &[EpisodeId];
    had_dispatch_or_append -> bool;
    is_billing_settled -> bool;
    pending_billing_request_ids -> Vec<RequestId>;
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

#[cfg(test)]
mod tests {
    use loup::campaign::CampaignPhase;
    use loup::{LeaseGeneration, Offset};
    use proptest::prelude::*;

    use super::*;

    fn any_signal() -> impl Strategy<Value = EscalationKind> {
        prop_oneof![
            (0..3u32).prop_map(|fallback_id| EscalationKind::FallbackRefuted { fallback_id }),
            Just(EscalationKind::EquivalenceCollapse),
            // Bits 64 and up name no obstruction.
            (60..68u8).prop_map(|bit| EscalationKind::NewObstruction { bit }),
            Just(EscalationKind::PaperRevisionsExhausted),
            Just(EscalationKind::ReviewDebtLimit),
            Just(EscalationKind::StallLimit),
        ]
    }

    proptest! {
        #[test]
        fn compacted_signals_step_to_the_same_state_as_all_of_them(
            signals in proptest::collection::vec(any_signal(), 0..40),
            discharged_obstructions_mask: u64,
            red_team_passed: bool,
            retired: bool,
        ) {
            let mut state = CampaignState::new(7);
            state.phase = if retired { CampaignPhase::Retired } else { CampaignPhase::Formalize };
            state.discharged_obstructions_mask = discharged_obstructions_mask;
            state.red_team_passed = red_team_passed;
            let mut kept = Vec::new();
            for &signal in &signals {
                push_signal(&mut kept, signal);
            }
            prop_assert_eq!(
                kept.iter().copied().fold(state, step_record_signal),
                signals.iter().copied().fold(state, step_record_signal)
            );
            prop_assert_eq!(kept.first(), signals.first());
            // The first, five kinds without a bit, and one entry for each of the eight bits drawn.
            prop_assert!(kept.len() <= 1 + 5 + 8);
        }
    }

    #[test]
    fn a_signal_after_the_run_ended_reaches_its_report_but_not_its_verdict() {
        let (session, max_turns) = (SessionId(41), 8);
        let book = CampaignBook::default();
        let campaign = Campaign {
            limits: CampaignLimits::strict_research(0),
            state: CampaignState::new(7),
        };
        let undelivered = Vec::new();
        book.lock().insert(
            session,
            Entry {
                campaign,
                undelivered,
            },
        );
        let mut kernel = HostKernel::start(
            &book,
            CampaignAsk::IfOpen,
            AutopilotConfig {
                max_turns,
                ..AutopilotConfig::default()
            },
            SessionRequestAllocator::new(PartitionId(0))
                .reserve_fresh(session, max_turns, Offset(0))
                .unwrap(),
            LeaseToken {
                holder: session,
                epoch: Epoch(1),
                generation: LeaseGeneration(1),
                expires_at: Tick(100),
            },
            "goal".to_owned(),
            None,
            None,
        )
        .unwrap_or_else(|refused| panic!("{}", refused.0));
        kernel.cancel().unwrap();
        let mut entries = book.lock();
        let entry = entries.get_mut(&session).unwrap();
        let kind = EscalationKind::EquivalenceCollapse;
        entry.campaign.state = step_record_signal(entry.campaign.state, kind);
        push_signal(&mut entry.undelivered, kind);
        let signalled = entry.campaign.state;
        drop(entries);
        let report = kernel.campaign().unwrap();
        assert_eq!((report.state, report.refusal), (signalled, None));
    }

    #[test]
    fn lines_are_charged_by_volume_and_blank_lines_are_free() {
        assert_eq!(count_lines(""), 0);
        assert_eq!(count_lines("\n \n\t\n"), 0);
        assert_eq!(count_lines("one\n\ntwo\r\nthree"), 3);
        assert_eq!(count_lines(&"x".repeat(160)), 1);
        assert_eq!(count_lines(&"x".repeat(1_601)), 11);
    }
}
