//! Independent lanes at one decision point, with checked replay before scoring.

use super::{
    Canonical, EpisodeError, EpisodeId, EpisodeLane, EpisodeSummary, GateCheck, Transcript,
    ValidatedName, Verdict, Verifier,
};
use crate::rlvr::{AdvantageError, GroupAdvantageReport};
use crate::{CancelSignal, EnvApp, Environment, Forkable, Outcome, StepError};
use alloc::vec::Vec;
use core::{
    fmt,
    num::{NonZeroU16, NonZeroU32, NonZeroU64},
};

/// Which verdicts determine whether a lane is eligible for a passing score.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum GateMode {
    /// Any recorded failure disqualifies the lane.
    #[default]
    AllSteps,
    /// Only the decision at the selected horizon determines eligibility.
    LatestStep,
}

/// Comparable lanes start at the same trusted state, task version and seed.
pub struct ForkSpec {
    /// Task and version defining the encoding and verification contract.
    pub task: ValidatedName,
    /// Seed identifying this decision point.
    pub seed: u64,
    /// Exact size of the group. Each lane and each replay independently
    /// receives the remaining step and work allowance of the base.
    pub lanes: NonZeroU16,
    /// Per-action canonical evidence ceiling, including framing.
    pub max_record_bytes: NonZeroU32,
    /// Pass policy for each complete, replayed trajectory.
    pub gate_mode: GateMode,
}

type Factory<E> = fn(
    &<E as Environment>::State,
) -> Result<<E as Environment>::Scratch, <E as Environment>::Error>;
type Fault<E, V> = BatchError<
    <<E as Environment>::State as Forkable>::Error,
    <E as Environment>::Error,
    <V as Verifier<E>>::Error,
>;

enum Workspaces<E: Environment, F> {
    Shared(E::Scratch),
    PerLane {
        factory: F,
        buffers: Vec<E::Scratch>,
    },
}

/// A bounded set of counterfactual trajectories. Only the group may lend
/// scratch to a lane. State, verifier memory and budgets are always independent.
pub struct ForkGroup<'a, E: Environment, V: Verifier<E>, F = Factory<E>> {
    base: &'a EnvApp<E>,
    verifier: &'a V,
    workspaces: Workspaces<E, F>,
    spec: ForkSpec,
    lanes: Vec<EpisodeLane<'a, E, V>>,
}

impl<'a, E, V> ForkGroup<'a, E, V>
where
    E: Environment,
    E::State: Forkable,
    V: Verifier<E>,
{
    /// Reuse one workspace sequentially across every lane and replay.
    /// Each step must overwrite dirty scratch before reading it.
    pub fn new(
        base: &'a EnvApp<E>,
        spec: ForkSpec,
        verifier: &'a V,
        scratch: E::Scratch,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, Fault<E, V>> {
        Self::build(base, spec, verifier, Workspaces::Shared(scratch), cancel)
    }
}

impl<'a, E, V, F> ForkGroup<'a, E, V, F>
where
    E: Environment,
    E::State: Forkable,
    V: Verifier<E>,
    F: FnMut(&E::State) -> Result<E::Scratch, E::Error>,
{
    /// Allocate a workspace per lane through a capturing factory. Training
    /// buffers retire before the first of the sequential replay allocations.
    pub fn new_with_factory(
        base: &'a EnvApp<E>,
        spec: ForkSpec,
        verifier: &'a V,
        factory: F,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, Fault<E, V>> {
        Self::build(
            base,
            spec,
            verifier,
            Workspaces::PerLane {
                factory,
                buffers: Vec::new(),
            },
            cancel,
        )
    }

    fn build(
        base: &'a EnvApp<E>,
        spec: ForkSpec,
        verifier: &'a V,
        mut workspaces: Workspaces<E, F>,
        cancel: CancelSignal<'_>,
    ) -> Result<Self, Fault<E, V>> {
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        base.lane
            .can_branch()
            .map_err(|cause| BatchError::Fork { lane: 0, cause })?;
        let count = usize::from(spec.lanes.get());
        let mut lanes = Vec::new();
        lanes
            .try_reserve_exact(count)
            .map_err(|_| BatchError::Storage)?;
        if let Workspaces::PerLane { buffers, .. } = &mut workspaces {
            buffers
                .try_reserve_exact(count)
                .map_err(|_| BatchError::Storage)?;
        }
        for lane in 0..spec.lanes.get() {
            if cancel.requested() {
                return Err(BatchError::Cancelled);
            }
            if let Workspaces::PerLane { factory, buffers } = &mut workspaces {
                let scratch =
                    factory(base.state()).map_err(|cause| BatchError::Scratch { lane, cause })?;
                buffers.push(scratch);
            }
            lanes.push(Self::fork(base, &spec, verifier, lane, cancel)?);
        }
        Ok(Self {
            base,
            spec,
            verifier,
            lanes,
            workspaces,
        })
    }

    fn fork(
        base: &EnvApp<E>,
        spec: &ForkSpec,
        verifier: &'a V,
        lane: u16,
        cancel: CancelSignal<'_>,
    ) -> Result<EpisodeLane<'a, E, V>, Fault<E, V>> {
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        let state = base
            .lane
            .fork()
            .map_err(|cause| BatchError::Fork { lane, cause })?;
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        let episode = EpisodeLane::new(
            state,
            &spec.task,
            spec.seed,
            verifier,
            spec.max_record_bytes,
        );
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        Ok(episode)
    }

    /// Inspect a lane without granting permission to substitute an episode.
    pub fn lane(&self, lane: u16) -> Option<&EpisodeLane<'a, E, V>> {
        self.lanes.get(usize::from(lane))
    }

    /// Request one lane's committed frame for independent display admission.
    /// An unknown lane still consumes the viewer request fee.
    #[cfg(feature = "viewport")]
    pub fn present(
        &self,
        lane: u16,
        request: &crate::viewport::ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, Fault<E, V>> {
        let failed = |cause| BatchError::Episode {
            lane,
            cause: EpisodeError::Step(cause),
        };
        let Some(episode) = self.lanes.get(usize::from(lane)) else {
            crate::environment::charge_request(credits).map_err(failed)?;
            return Err(BatchError::Index(lane));
        };
        episode.present(request, credits, cancel).map_err(failed)
    }
}

impl<E, V, F> ForkGroup<'_, E, V, F>
where
    E: Environment,
    E::State: Forkable,
    E::Action: Canonical,
    E::Observation: Canonical,
    E::Certificate: Canonical,
    E::Refusal: Canonical,
    V: Verifier<E>,
    F: FnMut(&E::State) -> Result<E::Scratch, E::Error>,
{
    /// Advance one lane. A terminal neighbor cannot stop another lane.
    pub fn step(
        &mut self,
        lane: u16,
        action: &E::Action,
        cancel: CancelSignal<'_>,
    ) -> Result<Outcome<E>, Fault<E, V>> {
        let index = usize::from(lane);
        let episode = self.lanes.get_mut(index).ok_or(BatchError::Index(lane))?;
        let scratch = match &mut self.workspaces {
            Workspaces::Shared(buffer) => buffer,
            Workspaces::PerLane { buffers, .. } => &mut buffers[index],
        };
        episode
            .step(scratch, action, cancel)
            .map_err(|cause| BatchError::Episode { lane, cause })
    }

    /// Replay the complete action logs in lane order, including refusals.
    /// A partial, divergent or cancelled replay publishes no batch. Either
    /// a terminal episode or a caller-selected nonempty horizon is legal.
    /// Each final reward uses the selected pass policy and optional cost shaping over
    /// the whole recorded trajectory. Replay starts with fresh verifier memory.
    pub fn finish(
        mut self,
        logs: &[&[E::Action]],
        cancel: CancelSignal<'_>,
    ) -> Result<EpisodeBatch, Fault<E, V>> {
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        if logs.len() != self.lanes.len() {
            return Err(BatchError::Count);
        }
        let mut scores = Vec::new();
        scores
            .try_reserve_exact(logs.len())
            .map_err(|_| BatchError::Storage)?;
        // Only retain the final rubric. Gate-free batches need no extra storage.
        let retain_checks = self.lanes.iter().any(|lane| !lane.checks().is_empty());
        let mut check_ends = Vec::new();
        let mut check_count = 0usize;
        if retain_checks {
            check_ends
                .try_reserve_exact(logs.len())
                .map_err(|_| BatchError::Storage)?;
        }
        for (lane, (episode, log)) in self.lanes.iter().zip(logs).enumerate() {
            if log.is_empty() || episode.transcript().steps() != log.len() as u64 {
                return Err(BatchError::Length(lane as u16));
            }
            if retain_checks {
                check_count = check_count
                    .checked_add(episode.checks().len())
                    .ok_or(BatchError::Storage)?;
                check_ends.push(check_count);
            }
            scores.push(LaneScore {
                summary: episode.summary(),
                transcript: *episode.transcript(),
                verdict: episode.latest().ok_or(BatchError::Length(lane as u16))?,
                cost_work: episode.cost_work(),
            });
        }
        self.lanes = Vec::new();
        if let Workspaces::PerLane { buffers, .. } = &mut self.workspaces {
            *buffers = Vec::new();
        }
        let mut checks = Vec::new();
        checks
            .try_reserve_exact(check_count)
            .map_err(|_| BatchError::Storage)?;
        for (lane, (score, &log)) in scores.iter_mut().zip(logs).enumerate() {
            let lane = lane as u16;
            if cancel.requested() {
                return Err(BatchError::Cancelled);
            }
            let mut owned;
            let scratch = match &mut self.workspaces {
                Workspaces::Shared(buffer) => buffer,
                Workspaces::PerLane { factory, .. } => {
                    owned = factory(self.base.state())
                        .map_err(|cause| BatchError::Scratch { lane, cause })?;
                    &mut owned
                }
            };
            let mut replay = Self::fork(self.base, &self.spec, self.verifier, lane, cancel)?;
            for action in log {
                replay
                    .step(scratch, action, cancel)
                    .map_err(|cause| BatchError::Episode { lane, cause })?;
            }
            let end = check_ends.get(usize::from(lane)).copied().unwrap_or(0);
            if end.checked_sub(checks.len()) != Some(replay.checks().len())
                || replay.transcript() != &score.transcript
                || replay.summary() != score.summary
                || replay.latest() != Some(score.verdict)
                || replay.cost_work() != score.cost_work
            {
                return Err(BatchError::Diverged(lane));
            }
            checks.extend_from_slice(replay.checks());
            if self.spec.gate_mode == GateMode::AllSteps {
                score.verdict.passed = score.summary.all_passed();
            }
        }
        if cancel.requested() {
            return Err(BatchError::Cancelled);
        }
        Ok(EpisodeBatch {
            task: self.spec.task,
            scores,
            checks,
            check_ends,
        })
    }
}

/// Evidence for one independently replayed lane.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LaneScore {
    /// Complete digest, including all verifier decisions.
    pub transcript: Transcript,
    /// Counts from the independently replayed trajectory.
    pub summary: EpisodeSummary,
    /// Final reward with the pass decision selected by the group policy.
    pub verdict: Verdict,
    /// Sum of recorded solver and verifier costs.
    pub cost_work: u64,
}

/// Only a successful replay can produce a batch. Episode IDs are the
/// zero-based lane indices used for stepping.
pub struct EpisodeBatch {
    task: ValidatedName,
    scores: Vec<LaneScore>,
    checks: Vec<GateCheck>,
    // Cumulative ends in lane order, omitted when every rubric is empty.
    check_ends: Vec<usize>,
}

impl EpisodeBatch {
    /// Unshaped results in lane order.
    pub fn lanes(&self) -> &[LaneScore] {
        &self.scores
    }

    /// Final replayed checks in registration order. An empty rubric is
    /// distinct from an unknown lane. Earlier decisions enter the transcript
    /// and summary only, even under the all-steps gate policy.
    pub fn lane_checks(&self, lane: u16) -> Option<&[GateCheck]> {
        let index = usize::from(lane);
        self.scores.get(index)?;
        if self.check_ends.is_empty() {
            return Some(&[]);
        }
        let start = if index == 0 {
            0
        } else {
            self.check_ends[index - 1]
        };
        self.checks.get(start..self.check_ends[index])
    }

    /// GRPO and RLOO advantages with passes strictly above failures.
    pub fn advantages(&self) -> Result<GroupAdvantageReport, AdvantageError> {
        self.report(None)
    }

    /// Deduct one basis point per complete unit of recorded work before
    /// gating. The original observations and verdicts stay unchanged.
    pub fn advantages_with_cost(
        &self,
        work_per_bp: NonZeroU64,
    ) -> Result<GroupAdvantageReport, AdvantageError> {
        self.report(Some(work_per_bp))
    }

    fn report(&self, rate: Option<NonZeroU64>) -> Result<GroupAdvantageReport, AdvantageError> {
        super::advantages(
            &self.task,
            self.scores.iter().enumerate().map(|(index, score)| {
                (
                    EpisodeId(index as u64),
                    Verdict {
                        cost_work: score.cost_work,
                        ..score.verdict
                    },
                )
            }),
            rate,
        )
    }
}

/// No batch was published. Causes are transparent inside the trusted runtime.
/// Keep private inputs out of fork, scratch and verifier diagnostics.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BatchError<F, E, V> {
    /// Unable to reserve lane or score storage.
    Storage,
    /// Cancellation during setup or replay.
    Cancelled,
    /// No such lane.
    Index(u16),
    /// Number of supplied logs differs from the number of lanes.
    Count,
    /// Log is empty or its length disagrees with the trajectory.
    Length(u16),
    /// A lane could not acquire independent semantic state.
    Fork {
        /// Zero-based lane index.
        lane: u16,
        /// Inactive base or explicit fork failure.
        cause: StepError<F>,
    },
    /// A scratch factory failed.
    Scratch {
        /// Zero-based lane index.
        lane: u16,
        /// Workspace allocation or initialization error.
        cause: E,
    },
    /// An attempt failed during training or replay.
    Episode {
        /// Zero-based lane index.
        lane: u16,
        /// Solver, verification, budget or recording error.
        cause: EpisodeError<E, V>,
    },
    /// Replay did not reproduce this lane's transcript.
    Diverged(u16),
}

impl<F: fmt::Display, E: fmt::Display, V: fmt::Display> fmt::Display for BatchError<F, E, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Storage => f.write_str("batch storage unavailable"),
            Self::Cancelled => f.write_str("batch cancelled"),
            Self::Index(i) => write!(f, "unknown lane {i}"),
            Self::Count => f.write_str("wrong number of lane logs"),
            Self::Length(i) => write!(f, "incomplete log for lane {i}"),
            Self::Fork { lane, cause } => write!(f, "lane {lane} fork failed: {cause}"),
            Self::Scratch { lane, cause } => write!(f, "lane {lane} scratch unavailable: {cause}"),
            Self::Episode { lane, cause } => write!(f, "lane {lane} failed: {cause}"),
            Self::Diverged(i) => write!(f, "lane {i} diverged"),
        }
    }
}

impl<F, E, V> core::error::Error for BatchError<F, E, V>
where
    F: core::error::Error + 'static,
    E: core::error::Error + 'static,
    V: core::error::Error + 'static,
{
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Fork { cause, .. } => Some(cause),
            Self::Scratch { cause, .. } => Some(cause),
            Self::Episode { cause, .. } => Some(cause),
            _ => None,
        }
    }
}
