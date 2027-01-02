//! Atomic transitions for trusted deterministic environments.

use core::fmt;

use crate::{Shared, Work, kernel::step_fsm};

mod schedule;
#[cfg(all(any(feature = "host", feature = "rlvr"), feature = "viewport"))]
pub(crate) use schedule::charge_request;
pub use schedule::{Candidate, EnvAppBuilder, EnvPlugin, EnvSchedule, ScheduleError, VerifyAction};
#[cfg(feature = "viewport")]
pub use schedule::{MAX_VIEWS, Presentation, ViewExtractor, ViewId, ViewRequest};

/// A solver or tool with a single publication point.
///
/// The committed state must be immutable through shared references. Scratch
/// may be dirty after any attempt. Overwrite it before reading it again.
/// Bound all work, including allocations, before starting expensive operations.
pub trait Environment: Sized {
    /// Semantic state, either a concrete value or a world of typed resources.
    type State;
    /// Reusable buffers and other non-semantic execution resources.
    type Scratch;
    /// An input in the environment's own vocabulary.
    type Action;
    /// What commit needs in addition to the prepared scratch.
    type Delta;
    /// Measurement for the policy, independent of any display.
    type Observation;
    /// Evidence for an accepted transition.
    type Certificate;
    /// Scorable domain rejection, such as a stability limit.
    type Refusal;
    /// Infrastructure or contract failure. Never a reward signal.
    type Error;

    /// Compute a candidate without changing semantic state.
    fn step(
        current: &Self::State,
        action: &Self::Action,
        scratch: &mut Self::Scratch,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error>;

    /// Publish a checked delta in place. This must not fail or panic.
    fn commit(state: &mut Self::State, scratch: &mut Self::Scratch, delta: Self::Delta);
}

/// A seeded environment that can observe its state before the first action.
pub trait Reset: Environment {
    /// Prepare a new initial state and observation without touching the old state.
    fn reset(
        seed: u64,
        scratch: &mut Self::Scratch,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Self::State, Self::Observation), Self::Error>;
}

/// Explicit branching. Forks may share immutable data, never mutable state.
pub trait Forkable: Sized {
    /// Reason the new branch could not be constructed.
    type Error;

    /// Construct an independent copy at this exact state.
    fn try_fork(&self) -> Result<Self, Self::Error>;
}

/// Only an accepted candidate has a delta that can be committed.
pub enum Proposal<E: Environment> {
    /// One candidate state change.
    Accepted {
        /// An in-place update, such as a buffer swap instruction.
        delta: E::Delta,
        /// Measurement after applying the delta.
        observation: E::Observation,
        /// Evidence for this step.
        certificate: E::Certificate,
        /// No further actions until reset if true.
        terminal: bool,
    },
    /// Record the refusal without installing scratch.
    Refused {
        /// Domain-specific reason.
        reason: E::Refusal,
        /// Measurement at the refusal boundary.
        observation: E::Observation,
    },
}

impl<E: Environment> Proposal<E> {
    /// A nonterminal success.
    pub fn accept(
        delta: E::Delta,
        observation: E::Observation,
        certificate: E::Certificate,
    ) -> Self {
        Self::Accepted {
            delta,
            observation,
            certificate,
            terminal: false,
        }
    }
}

/// The measured evidence for an action. Verification sees a provisional
/// outcome. An accepted outcome returned by a successful step is committed.
/// Infrastructure failures publish no outcome.
#[derive(Debug, PartialEq, Eq)]
pub enum StepOutcome<O, C, R> {
    /// An admissible candidate. A verifier cannot infer publication from this variant.
    Accepted {
        /// Measurement after the step.
        observation: O,
        /// Evidence for the accepted step.
        certificate: C,
        /// Whether the episode ended.
        terminal: bool,
        /// Actual work, excluding the one-unit attempt fee.
        spent_work: u64,
    },
    /// State was preserved. A policy may learn from this result.
    Refused {
        /// Domain-specific reason.
        reason: R,
        /// Measurement at the refusal boundary.
        observation: O,
        /// Actual work, excluding the one-unit attempt fee.
        spent_work: u64,
    },
}

impl<O, C, R> StepOutcome<O, C, R> {
    /// Work billed to the environment for this attempt.
    pub fn spent_work(&self) -> u64 {
        match self {
            Self::Accepted { spent_work, .. } | Self::Refused { spent_work, .. } => *spent_work,
        }
    }
}

/// Result types selected by an environment.
pub type Outcome<E> = StepOutcome<
    <E as Environment>::Observation,
    <E as Environment>::Certificate,
    <E as Environment>::Refusal,
>;

/// A borrowed host cancellation probe. No atomics or runtime are required.
#[derive(Clone, Copy)]
pub struct CancelSignal<'a>(&'a (dyn Fn() -> bool + Sync));

impl<'a> CancelSignal<'a> {
    /// No cancellation source.
    pub const NEVER: Self = Self(&|| false);

    /// Poll a host-owned flag or deadline.
    pub fn new(probe: &'a (dyn Fn() -> bool + Sync)) -> Self {
        Self(probe)
    }

    /// Poll the shared probe. Worker pools should use a persistent stop flag.
    pub fn requested(self) -> bool {
        (self.0)()
    }
}

/// The current attempt was cancelled.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cancelled;

impl fmt::Display for Cancelled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("step cancelled")
    }
}

impl core::error::Error for Cancelled {}

/// Attempt-local accounting and cooperative cancellation.
pub struct StepContext<'a> {
    work: Work<'a>,
    initial: u64,
    signal: CancelSignal<'a>,
    cancelled: bool,
}

impl<'a> StepContext<'a> {
    /// Charge before starting work.
    pub fn work(&mut self) -> &mut Work<'a> {
        &mut self.work
    }

    /// Actual charges plus any outstanding reservations.
    pub fn spent_work(&self) -> u64 {
        self.initial - self.work.remaining()
    }

    /// Borrow the same host probe for scoped workers. Use `checkpoint` on
    /// the calling thread to make a cancellation sticky for this attempt.
    pub fn cancel(&self) -> CancelSignal<'a> {
        self.signal
    }

    /// Observe cancellation. Ignoring a cancellation cannot restore commit authority.
    pub fn checkpoint(&mut self) -> Result<(), Cancelled> {
        let (_, mut check) = self.split();
        check()
    }

    /// Poll even while a reservation borrows the meter exclusively.
    pub fn split(&mut self) -> (&mut Work<'a>, impl FnMut() -> Result<(), Cancelled> + '_) {
        let cancelled = &mut self.cancelled;
        let signal = self.signal;
        (&mut self.work, move || {
            *cancelled = *cancelled || signal.requested();
            if *cancelled { Err(Cancelled) } else { Ok(()) }
        })
    }

    fn check<F>(&mut self) -> Result<(), StepError<F>> {
        if self.work.exhausted {
            return Err(StepError::Budget);
        }
        self.checkpoint().map_err(|_| StepError::Cancelled)
    }

    pub(crate) fn run<T, F>(
        remaining: &'a mut u64,
        signal: CancelSignal<'a>,
        f: impl FnOnce(&mut Self) -> Result<T, StepError<F>>,
    ) -> Result<(T, u64), StepError<F>> {
        let mut ctx = Self {
            initial: *remaining,
            work: Work {
                remaining,
                exhausted: false,
            },
            signal,
            cancelled: false,
        };
        ctx.check()?;
        let result = f(&mut ctx);
        ctx.check()?;
        Ok((result?, ctx.spent_work()))
    }
}

/// No state change was published. Work already spent stays charged.
///
/// This trusted API forwards the supplied error, including its source chain.
/// Use bounded, non-sensitive error types. The JSON host translates this error
/// before it reaches the policy boundary.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StepError<F> {
    /// Attempt limit, insufficient work or invalid reservation settlement.
    Budget,
    /// A host checkpoint requested cancellation.
    Cancelled,
    /// This episode is already terminal.
    Terminal,
    /// No extractor or no accepted candidate.
    #[cfg(feature = "viewport")]
    NoFrame,
    /// A trusted environment failed to prepare a candidate.
    Environment(F),
}

impl<F: fmt::Display> fmt::Display for StepError<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Budget => "step budget exhausted",
            Self::Cancelled => "step cancelled",
            Self::Terminal => "episode is terminal",
            #[cfg(feature = "viewport")]
            Self::NoFrame => "frame unavailable",
            Self::Environment(error) => return error.fmt(f),
        })
    }
}

impl<F: core::error::Error + 'static> core::error::Error for StepError<F> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Environment(error) => Some(error),
            _ => None,
        }
    }
}

/// An owned environment with reusable scratch and non-renewable limits.
pub struct EnvApp<E: Environment> {
    pub(crate) lane: EnvLane<E>,
    pub(crate) scratch: E::Scratch,
}

/// Committed state, limits and sealed schedule. Advancing a lane also
/// requires exclusive access to a compatible, possibly dirty workspace.
pub struct EnvLane<E: Environment> {
    state: E::State,
    schedule: Shared<EnvSchedule<E>>,
    steps_left: u64,
    work_left: u64,
    max_bytes: usize,
    terminal: bool,
}

impl<E: Environment> EnvLane<E> {
    /// Last committed state.
    pub fn state(&self) -> &E::State {
        &self.state
    }

    /// Whether the last accepted action ended this episode.
    pub fn is_terminal(&self) -> bool {
        self.terminal
    }

    /// Attempts remaining, including resets.
    pub fn steps_left(&self) -> u64 {
        self.steps_left
    }

    /// Unspent credits.
    pub fn work_left(&self) -> u64 {
        self.work_left
    }

    /// Hard ceiling for each message at a host boundary.
    pub fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    #[cfg(feature = "host")]
    pub(crate) fn bind(&mut self, limits: &mut crate::Limits) -> Result<(), StepError<E::Error>> {
        self.preflight::<E::Error>(self.terminal)?;
        *limits = limits.intersect(crate::Limits {
            steps: self.steps_left,
            work: self.work_left,
            bytes: self.max_bytes,
        });
        self.max_bytes = limits.bytes;
        self.steps_left = limits.steps;
        self.work_left = limits.work;
        Ok(())
    }

    fn preflight<F>(&self, terminal: bool) -> Result<(u64, u64), StepError<F>> {
        step_fsm::begin(terminal, self.steps_left, self.work_left).ok_or(if terminal {
            StepError::Terminal
        } else {
            StepError::Budget
        })
    }

    pub(crate) fn begin_action<'a>(
        &'a mut self,
        scratch: &'a mut E::Scratch,
    ) -> Result<Attempt<'a, E>, StepError<E::Error>> {
        (self.steps_left, self.work_left) = self.preflight(self.terminal)?;
        Ok(Attempt {
            lane: self,
            scratch,
        })
    }
}

impl<E: Environment> EnvApp<E> {
    /// Last committed state.
    pub fn state(&self) -> &E::State {
        &self.lane.state
    }

    /// Whether the last accepted action ended this episode.
    pub fn is_terminal(&self) -> bool {
        self.lane.terminal
    }

    /// Attempts remaining, including resets.
    pub fn steps_left(&self) -> u64 {
        self.lane.steps_left
    }

    /// Unspent credits.
    pub fn work_left(&self) -> u64 {
        self.lane.work_left
    }

    /// Hard ceiling for each message at a host boundary.
    pub fn max_bytes(&self) -> usize {
        self.lane.max_bytes
    }

    #[cfg(feature = "host")]
    pub(crate) fn bind(&mut self, limits: &mut crate::Limits) -> Result<(), StepError<E::Error>> {
        self.lane.bind(limits)
    }

    /// Prepare and commit one action, or return an unchanged state on failure.
    pub fn step(
        &mut self,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<Outcome<E>, StepError<E::Error>> {
        self.prepare(action, cancel).map(PendingStep::commit)
    }

    /// Reserve the owner until settlement. A dropped proposal consumes the
    /// attempt and its charges without advancing state.
    pub fn prepare(
        &mut self,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<PendingStep<'_, E>, StepError<E::Error>> {
        self.begin_action()?.prepare(action, cancel)
    }

    pub(crate) fn begin_action(&mut self) -> Result<Attempt<'_, E>, StepError<E::Error>> {
        self.lane.begin_action(&mut self.scratch)
    }
}

/// The host must consume one attempt even when admission fails.
pub(crate) struct Attempt<'a, E: Environment> {
    lane: &'a mut EnvLane<E>,
    scratch: &'a mut E::Scratch,
}

impl<'a, E: Environment> Attempt<'a, E> {
    pub(crate) fn prepare(
        self,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<PendingStep<'a, E>, StepError<E::Error>> {
        let Self { lane, scratch } = self;
        let (proposal, spent_work) = StepContext::run(&mut lane.work_left, cancel, |ctx| {
            lane.schedule.execute(&lane.state, action, scratch, ctx)
        })?;
        Ok(PendingStep {
            lane,
            scratch,
            proposal,
            spent_work,
        })
    }
}

impl<E: Environment> EnvLane<E>
where
    E::State: Forkable,
{
    /// Start a solver from this exact committed prefix with independent scratch.
    /// Forking preserves the remaining allowances and shares the sealed schedule.
    pub fn branch(
        &self,
        scratch: E::Scratch,
    ) -> Result<EnvApp<E>, StepError<<E::State as Forkable>::Error>> {
        Ok(EnvApp {
            lane: self.fork()?,
            scratch,
        })
    }

    pub(crate) fn can_branch(&self) -> Result<(), StepError<<E::State as Forkable>::Error>> {
        self.preflight(self.terminal).map(|_| ())
    }

    pub(crate) fn fork(&self) -> Result<Self, StepError<<E::State as Forkable>::Error>> {
        self.can_branch()?;
        Ok(Self {
            state: self.state.try_fork().map_err(StepError::Environment)?,
            schedule: Shared::clone(&self.schedule),
            steps_left: self.steps_left,
            work_left: self.work_left,
            max_bytes: self.max_bytes,
            terminal: false,
        })
    }
}

impl<E: Environment> EnvApp<E>
where
    E::State: Forkable,
{
    /// Fork the committed state and allowance, sharing the sealed schedule.
    pub fn branch(
        &self,
        scratch: E::Scratch,
    ) -> Result<Self, StepError<<E::State as Forkable>::Error>> {
        self.lane.branch(scratch)
    }
}

impl<E: Reset> EnvApp<E> {
    /// Start a new episode without renewing the budget. Failed resets leave
    /// the state and terminal flag unchanged.
    pub fn reset(
        &mut self,
        seed: u64,
        cancel: CancelSignal<'_>,
    ) -> Result<E::Observation, StepError<E::Error>> {
        (self.lane.steps_left, self.lane.work_left) = self.lane.preflight(false)?;
        let ((state, observation), _) =
            StepContext::run(&mut self.lane.work_left, cancel, |ctx| {
                E::reset(seed, &mut self.scratch, ctx).map_err(StepError::Environment)
            })?;
        // Retire the old state only after both publications, even on unwind.
        let retired = core::mem::replace(&mut self.lane.state, state);
        self.lane.terminal = false;
        drop(retired);
        Ok(observation)
    }
}

/// One exclusively borrowed proposal. Only commit can advance the owner.
#[must_use = "commit after verification or drop to abort"]
pub struct PendingStep<'a, E: Environment> {
    lane: &'a mut EnvLane<E>,
    scratch: &'a mut E::Scratch,
    proposal: Proposal<E>,
    spent_work: u64,
}

impl<E: Environment> PendingStep<'_, E> {
    /// Inspect the candidate before authorizing publication.
    pub fn proposal(&self) -> &Proposal<E> {
        &self.proposal
    }

    /// Publish once, after the caller's final cancellation check.
    pub fn commit(self) -> Outcome<E> {
        let Ok((outcome, ())) = self.authorize(|_, _| Ok::<_, core::convert::Infallible>(()));
        outcome
    }

    pub(crate) fn authorize<T, F>(
        self,
        check: impl FnOnce(&Outcome<E>, &mut u64) -> Result<T, F>,
    ) -> Result<(Outcome<E>, T), F> {
        let spent_work = self.spent_work;
        let (delta, outcome) = match self.proposal {
            Proposal::Accepted {
                delta,
                observation,
                certificate,
                terminal,
            } => (
                Some(delta),
                StepOutcome::Accepted {
                    observation,
                    certificate,
                    terminal,
                    spent_work,
                },
            ),
            Proposal::Refused {
                reason,
                observation,
            } => (
                None,
                StepOutcome::Refused {
                    reason,
                    observation,
                    spent_work,
                },
            ),
        };
        let checked = check(&outcome, &mut self.lane.work_left);
        let terminal = matches!(outcome, StepOutcome::Accepted { terminal: true, .. });
        let (publish, terminal) = step_fsm::publish(delta.is_some(), checked.is_ok(), terminal);
        let checked = checked?;
        if publish && let Some(delta) = delta {
            E::commit(&mut self.lane.state, self.scratch, delta);
            self.lane.terminal = terminal;
        }
        Ok((outcome, checked))
    }
}
