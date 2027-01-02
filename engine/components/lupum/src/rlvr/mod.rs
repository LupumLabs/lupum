//! Verify typed evidence before publishing an environment transition.
//!
//! [`Episode`] needs no JSON host. A verifier error cancels publication.
//! A valid verdict with `passed == false` records a decision and permits an
//! accepted proposal to commit. Use a refusal to score an unchanged state.
//! The optional host adds independent receipt verification through `Group`.
//!
//! # Score a typed action
//!
//! ```
//! use core::num::NonZeroU32;
//! use lupum::prelude::*;
//! use lupum::rlvr::{Episode, Transcript, ValidatedName, Verdict, Verifier, VerifierSession};
//!
//! struct Valve;
//! impl Environment for Valve {
//!     type State = bool;
//!     type Scratch = ();
//!     type Action = bool;
//!     type Delta = bool;
//!     type Observation = bool;
//!     type Certificate = bool;
//!     type Refusal = ();
//!     type Error = lupum::Exhausted;
//!
//!     fn step(old: &bool, next: &bool, _: &mut (), ctx: &mut StepContext<'_>)
//!         -> Result<Proposal<Self>, Self::Error> {
//!         ctx.work().charge(4)?;
//!         Ok(Proposal::accept(*next, *next, *old))
//!     }
//!     fn commit(state: &mut bool, _: &mut (), next: bool) { *state = next; }
//! }
//!
//! struct Opened;
//! #[derive(Debug)]
//! enum Check { Meter, Reward }
//! impl Verifier<Valve> for Opened {
//!     type Error = Check;
//!     type Memory = ();
//!     fn verify(&self, action: &bool, result: &Outcome<Valve>, _: &Transcript,
//!               _: &(), _: &mut lupum::rlvr::Rubric<'_>,
//!               ctx: &mut StepContext<'_>) -> Result<(Verdict, ()), Check> {
//!         ctx.work().charge(1).map_err(|_| Check::Meter)?;
//!         let passed = matches!(result,
//!             StepOutcome::Accepted { observation, certificate: old, .. }
//!             if observation == action && !*old && *observation);
//!         let cost = result.spent_work().checked_add(ctx.spent_work()).ok_or(Check::Meter)?;
//!         Verdict::new(passed, if passed { 10_000 } else { 0 }, cost)
//!             .map(|verdict| (verdict, ())).map_err(|_| Check::Reward)
//!     }
//! }
//!
//! let limits = Limits::new(4, 28, 512).unwrap();
//! let app = EnvAppBuilder::<Valve>::new(false, (), limits, 0).build().unwrap();
//! let task = ValidatedName::new("valve.v1").unwrap();
//! let bytes = NonZeroU32::new(512).unwrap();
//! let mut judge = VerifierSession::new(&task, 0, &Opened, bytes);
//! let fixture = StepOutcome::Accepted {
//!     observation: true, certificate: false, terminal: false, spent_work: 4,
//! };
//! let mut credits = 2;
//! let verdict = judge.verify(&true, &fixture, &mut credits, CancelSignal::NEVER).unwrap();
//! assert!(verdict.passed);
//! assert_eq!(credits, 0);
//!
//! let mut episode = Episode::new(app, &task, 0, &Opened, bytes);
//! episode.step(&true, CancelSignal::NEVER).unwrap();
//! assert!(episode.latest().unwrap().passed);
//! assert_eq!(episode.cost_work(), 5);
//! assert_eq!(episode.app().work_left(), 21); // includes attempt and recording fees
//! assert_eq!(episode.transcript().steps(), 1);
//! assert_eq!(episode.transcript(), judge.transcript());
//!
//! // Closing is legal, but the goal was to open the valve.
//! episode.step(&false, CancelSignal::NEVER).unwrap();
//! assert!(!episode.latest().unwrap().passed);
//! assert_eq!(episode.latest().unwrap().score_bps(), 0);
//! assert!(!*episode.app().state());
//! assert_eq!(episode.transcript().steps(), 2);
//! ```
//!
//! Keep action logs outside the digest when replay is required.
//! [`ForkGroup::finish`] checks them against independent replays and
//! returns an [`EpisodeBatch`] only if every lane agrees.

mod advantages;
mod batch;
mod rubric;
mod transcript;
mod verification;

pub use advantages::AdvantageError;
pub(crate) use advantages::advantages;
pub use batch::{BatchError, EpisodeBatch, ForkGroup, ForkSpec, GateMode, LaneScore};

#[cfg(feature = "host")]
pub use crate::host::rlvr::{Group, ScoreError};
pub use crate::telemetry::TelemetryValue;
use crate::{CancelSignal, EnvApp, EnvLane, Environment, Outcome, StepContext, StepError};
use crate::{StepOutcome, kernel::step_fsm};
use core::{fmt, num::NonZeroU32};
pub use lupo::hce::ExactSum64;
pub use lupo::loup::{EpisodeId, ValidatedName, VerifierSignal};
pub use lupo::{GroupAdvantageReport, OptimizerError, RolloutAdvantage};
pub use rubric::{GateCheck, GateError, GateOp, MAX_GATES, Rubric};
pub use transcript::{Canonical, Encoder, Transcript};
pub use verification::VerifierSession;

/// A task's hard decision, graded reward and measured work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Whether the hard check passed.
    pub passed: bool,
    score_bps: i32,
    /// Solver and verifier work excluding attempt and recording fees. Receipt-only
    /// verifiers report their own cost because no solver meter is available.
    pub cost_work: u64,
}

impl Verdict {
    /// Refuse a score outside the inclusive signed basis-point interval.
    pub fn new(passed: bool, score_bps: i32, cost_work: u64) -> Result<Self, InvalidScore> {
        if !crate::kernel::score_gate::valid(score_bps) {
            return Err(InvalidScore);
        }
        Ok(Self {
            passed,
            score_bps,
            cost_work,
        })
    }

    /// Reward before gating or cost shaping.
    pub fn score_bps(&self) -> i32 {
        self.score_bps
    }
}

/// A verifier proposed a reward outside -10,000 through 10,000.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct InvalidScore;

impl fmt::Display for InvalidScore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("score outside the signed basis-point range")
    }
}

impl core::error::Error for InvalidScore {}

/// A deterministic judge shared across comparable episodes. Test it with
/// [`VerifierSession`] and caller-supplied evidence. Charge checks
/// before doing work. Include both `outcome.spent_work()` and
/// `ctx.spent_work()` in the verdict. Verification may run again on replay.
pub trait Verifier<E: Environment> {
    /// Indeterminate checks are infrastructure failures, never negative rewards.
    type Error;
    /// Private, deterministic state, initialized independently for each replay.
    type Memory: Default;

    /// Inspect provisional evidence. Even an accepted proposal can still be
    /// discarded on cancellation, a failed check or inconsistent accounting.
    /// Return replacement memory without mutating the old value through aliases.
    fn verify(
        &self,
        action: &E::Action,
        outcome: &Outcome<E>,
        transcript: &Transcript,
        memory: &Self::Memory,
        rubric: &mut Rubric<'_>,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Verdict, Self::Memory), Self::Error>;
}

/// Counts of published, scored attempts. Step numbers start at one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EpisodeSummary {
    steps: u64,
    accepted: u64,
    failed: u64,
    first_failure: Option<u64>,
}

impl EpisodeSummary {
    /// Accepted and refused decisions.
    pub fn steps(self) -> u64 {
        self.steps
    }
    /// Published updates.
    pub fn accepted(self) -> u64 {
        self.accepted
    }
    /// Scored domain refusals.
    pub fn refused(self) -> u64 {
        self.steps - self.accepted
    }
    /// Passed verdicts, independent of whether state changed.
    pub fn passed_steps(self) -> u64 {
        self.steps - self.failed
    }
    /// Failed verdicts.
    pub fn failed_steps(self) -> u64 {
        self.failed
    }
    /// True only for nonempty trajectories with no failures.
    pub fn all_passed(self) -> bool {
        step_fsm::all_passed(self.steps, self.failed)
    }
    /// The first failed decision, if any.
    pub fn first_failure_step(self) -> Option<u64> {
        self.first_failure
    }

    fn record(self, accepted: bool, passed: bool) -> Option<Self> {
        let (steps, failed) = step_fsm::record(self.steps, self.failed, passed)?;
        Some(Self {
            steps,
            failed,
            accepted: self.accepted + u64::from(accepted),
            first_failure: self.first_failure.or((!passed).then_some(steps)),
        })
    }
}

/// One metered solver, one judge and a constant-space action history.
/// The owner supplies a starting state corresponding to the task and seed.
pub struct Episode<'v, E: Environment, V: Verifier<E>> {
    lane: EpisodeLane<'v, E, V>,
    scratch: E::Scratch,
}

impl<'v, E: Environment, V: Verifier<E>> Episode<'v, E, V> {
    /// Bind the task version, seed and verifier for the episode. The byte
    /// ceiling applies to the canonical action and outcome including framing.
    pub fn new(
        app: EnvApp<E>,
        task: &ValidatedName,
        seed: u64,
        verifier: &'v V,
        max_record_bytes: NonZeroU32,
    ) -> Self {
        Self {
            lane: EpisodeLane::new(app.lane, task, seed, verifier, max_record_bytes),
            scratch: app.scratch,
        }
    }

    /// Inspect committed state, terminal status and remaining credits.
    pub fn app(&self) -> &EnvLane<E> {
        self.lane.app()
    }

    /// Committed per-episode memory.
    pub fn memory(&self) -> &V::Memory {
        self.lane.memory()
    }

    /// Cumulative outcomes and hard decisions.
    pub fn summary(&self) -> EpisodeSummary {
        self.lane.summary()
    }

    /// Latest committed rubric.
    pub fn checks(&self) -> &[GateCheck] {
        self.lane.checks()
    }

    /// Latest committed transcript.
    pub fn transcript(&self) -> &Transcript {
        self.lane.transcript()
    }

    /// Latest committed verdict.
    pub fn latest(&self) -> Option<Verdict> {
        self.lane.latest()
    }

    /// Work of the recorded transitions.
    pub fn cost_work(&self) -> u64 {
        self.lane.cost_work()
    }

    /// Extract a committed frame under a separate display budget. The host
    /// must admit it before rendering. No viewer work enters the transcript.
    #[cfg(feature = "viewport")]
    pub fn present(
        &self,
        request: &crate::viewport::ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        self.lane.present(request, credits, cancel)
    }

    /// Record an action only if its entire typed evidence fits and the
    /// verifier returns a decision consistent with the meter. Recording costs
    /// one additional credit per started KiB of framed evidence. All charges
    /// survive a failed check.
    pub fn step(
        &mut self,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<Outcome<E>, EpisodeError<E::Error, V::Error>>
    where
        E::Action: Canonical,
        E::Observation: Canonical,
        E::Certificate: Canonical,
        E::Refusal: Canonical,
    {
        self.lane.step(&mut self.scratch, action, cancel)
    }
}

/// A trajectory independent of its reusable execution workspace.
pub struct EpisodeLane<'v, E: Environment, V: Verifier<E>> {
    app: EnvLane<E>,
    verification: VerifierSession<'v, E, V>,
    summary: EpisodeSummary,
    latest: Option<Verdict>,
    cost_work: u64,
}

impl<'v, E: Environment, V: Verifier<E>> EpisodeLane<'v, E, V> {
    /// Bind the task version, seed and verifier for the episode. The byte
    /// ceiling applies to the canonical action and outcome including framing.
    fn new(
        app: EnvLane<E>,
        task: &ValidatedName,
        seed: u64,
        verifier: &'v V,
        max_record_bytes: NonZeroU32,
    ) -> Self {
        Self {
            app,
            verification: VerifierSession::new(task, seed, verifier, max_record_bytes),
            summary: EpisodeSummary::default(),
            latest: None,
            cost_work: 0,
        }
    }

    /// Inspect committed state, terminal status and remaining credits.
    pub fn app(&self) -> &EnvLane<E> {
        &self.app
    }

    /// Memory from the last committed verification, or its initial value.
    pub fn memory(&self) -> &V::Memory {
        self.verification.memory()
    }

    /// Cumulative outcomes and hard decisions.
    pub fn summary(&self) -> EpisodeSummary {
        self.summary
    }

    /// Ordered checks of the most recent recorded decision.
    pub fn checks(&self) -> &[GateCheck] {
        self.verification.checks()
    }

    /// Prefix including the latest recorded verdict.
    pub fn transcript(&self) -> &Transcript {
        self.verification.transcript()
    }

    /// Most recent decision, including a scored refusal.
    pub fn latest(&self) -> Option<Verdict> {
        self.latest
    }

    /// Cost of the recorded transitions. Failed attempts also consume the
    /// app's budget but do not become training examples.
    pub fn cost_work(&self) -> u64 {
        self.cost_work
    }

    /// Extract a committed frame under a separate display budget. The host
    /// must admit it before rendering. No viewer work enters the transcript.
    #[cfg(feature = "viewport")]
    pub fn present(
        &self,
        request: &crate::viewport::ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        self.app.present(request, credits, cancel)
    }

    /// Record an action only if its entire typed evidence fits and the
    /// verifier returns a decision consistent with the meter. Recording costs
    /// one additional credit per started KiB of framed evidence. All charges
    /// survive a failed check.
    fn step(
        &mut self,
        scratch: &mut E::Scratch,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<Outcome<E>, EpisodeError<E::Error, V::Error>>
    where
        E::Action: Canonical,
        E::Observation: Canonical,
        E::Certificate: Canonical,
        E::Refusal: Canonical,
    {
        let step = self
            .app
            .begin_action(scratch)
            .and_then(|attempt| attempt.prepare(action, cancel))
            .map_err(EpisodeError::Step)?;
        let (outcome, (decision, cost, summary)) = step.authorize(|outcome, credits| {
            let decision = self
                .verification
                .prepare(action, outcome, credits, cancel)?;
            let verdict = decision.verdict;
            let summary = self
                .summary
                .record(
                    matches!(outcome, StepOutcome::Accepted { .. }),
                    verdict.passed,
                )
                .ok_or(EpisodeError::Record)?;
            let cost = self
                .cost_work
                .checked_add(verdict.cost_work)
                .ok_or(EpisodeError::Cost)?;
            Ok((decision, cost, summary))
        })?;
        self.latest = Some(decision.verdict);
        self.cost_work = cost;
        self.summary = summary;
        self.verification.publish(decision);
        Ok(outcome)
    }
}

/// Failure to record a complete verified transition. Typed verifier and
/// environment causes are transparent. Never forward them to an untrusted sink.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EpisodeError<F, V> {
    /// Invalid rubric or incompatible hard decision.
    Gate(GateError),
    /// Solver, cancellation or budget error.
    Step(StepError<F>),
    /// Refused verification or exhausted verification budget.
    Verification(StepError<V>),
    /// Action or evidence exceeds the recording ceiling.
    Record,
    /// Reported work disagrees with metering or overflows.
    Cost,
}

impl<F: fmt::Display, V: fmt::Display> fmt::Display for EpisodeError<F, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Gate(err) => return err.fmt(f),
            Self::Step(err) => return err.fmt(f),
            Self::Verification(err) => return err.fmt(f),
            Self::Record => "transcript record too large",
            Self::Cost => "inconsistent verification cost",
        })
    }
}

impl<F, V> core::error::Error for EpisodeError<F, V>
where
    F: core::error::Error + 'static,
    V: core::error::Error + 'static,
{
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Gate(error) => Some(error),
            Self::Step(error) => Some(error),
            Self::Verification(error) => Some(error),
            _ => None,
        }
    }
}
