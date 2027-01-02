//! Insertion order within each stage is part of the environment definition.

use super::CancelSignal;
use super::{EnvApp, EnvLane, Environment, Proposal, Reset, StepContext, StepError};
use crate::{Limits, kernel::step_fsm};
use alloc::vec::Vec;
use core::fmt;

/// Install reusable systems before the first action. A failed registration
/// poisons the schedule even if the plugin ignores the failure.
pub trait EnvPlugin<E: Environment> {
    /// Declare systems without running the environment.
    fn build(&self, app: &mut EnvAppBuilder<E>);
}

/// A candidate at the verification and observation boundary.
pub struct Candidate<'a, E: Environment> {
    /// Unchanged committed state.
    pub current: &'a E::State,
    /// Action responsible for this candidate.
    pub action: &'a E::Action,
    scratch: &'a E::Scratch,
    /// Delta and evidence, or scorable refusal.
    pub proposal: &'a Proposal<E>,
}

impl<E: Environment> Candidate<'_, E> {
    /// Only accepted candidates have prepared buffers. A refusal may have
    /// left arbitrary data from earlier attempts in scratch.
    pub fn scratch(&self) -> Option<&E::Scratch> {
        matches!(self.proposal, Proposal::Accepted { .. }).then_some(self.scratch)
    }
}

/// Stable extractor key within one environment.
#[cfg(feature = "viewport")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ViewId(pub u16);

#[cfg(feature = "viewport")]
impl ViewId {
    /// Conventional primary view.
    pub const DEFAULT: Self = Self(0);
}

/// Maximum number of named extractors in a schedule.
#[cfg(feature = "viewport")]
pub const MAX_VIEWS: usize = 16;

/// Read-only display choices. Extractors validate domain-specific ranges.
#[cfg(feature = "viewport")]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[non_exhaustive]
pub struct ViewRequest {
    /// Registered extractor.
    pub view: ViewId,
    /// Requested comparison style.
    pub compare: Option<crate::viewport::CompareMode>,
    /// Axis and zero-based plane.
    pub slice: Option<(crate::viewport::SliceAxis, u32)>,
    /// Nonempty half-open frame interval.
    pub frame_range: Option<[u32; 2]>,
}

#[cfg(feature = "viewport")]
impl ViewRequest {
    /// Select a view with its default framing.
    pub fn new(view: ViewId) -> Self {
        Self {
            view,
            ..Self::default()
        }
    }

    /// Request a comparison style for this view.
    #[must_use]
    pub fn with_compare(mut self, compare: crate::viewport::CompareMode) -> Self {
        self.compare = Some(compare);
        self
    }

    /// Select a lattice slice by axis and zero-based plane index.
    #[must_use]
    pub fn with_slice(mut self, axis: crate::viewport::SliceAxis, plane: u32) -> Self {
        self.slice = Some((axis, plane));
        self
    }

    /// Restrict the request to a nonempty half-open frame interval `[start, end)`.
    #[must_use]
    pub fn with_frame_range(mut self, start: u32, end: u32) -> Self {
        self.frame_range = Some([start, end]);
        self
    }
}

/// Frame extraction reads either committed state or a checked, unpublished delta.
#[cfg(feature = "viewport")]
pub enum Presentation<'a, E: Environment> {
    /// The last committed state, including time zero.
    Committed(&'a E::State),
    /// Preview inside an exclusive settlement.
    Pending {
        /// State before the step.
        current: &'a E::State,
        /// Prepared solver buffers.
        scratch: &'a E::Scratch,
        /// The accepted update.
        delta: &'a E::Delta,
        /// Measurements for this update.
        observation: &'a E::Observation,
        /// Evidence for the same update.
        certificate: &'a E::Certificate,
    },
    /// A checked refusal has neither a delta nor readable scratch.
    Refused {
        /// Unchanged solver state.
        current: &'a E::State,
        /// Domain decision.
        reason: &'a E::Refusal,
        /// Measurements accompanying that decision.
        observation: &'a E::Observation,
    },
}

type Admit<E> = fn(
    &<E as Environment>::State,
    &<E as Environment>::Action,
    &mut StepContext<'_>,
) -> Result<(), <E as Environment>::Error>;
type Verify<E> = fn(
    &Candidate<'_, E>,
    &mut StepContext<'_>,
) -> Result<VerifyAction<E>, <E as Environment>::Error>;
type Inspect<E> =
    fn(&Candidate<'_, E>, &mut StepContext<'_>) -> Result<(), <E as Environment>::Error>;
#[cfg(feature = "viewport")]
/// Read one immutable view under the presentation budget.
pub type ViewExtractor<E> = fn(
    Presentation<'_, E>,
    &ViewRequest,
    &mut StepContext<'_>,
) -> Result<crate::viewport::SceneFrame, <E as Environment>::Error>;

/// A verifier may downgrade an acceptance. The first refusal is final.
#[non_exhaustive]
pub enum VerifyAction<E: Environment> {
    /// The candidate passed this check. A prior refusal remains a refusal.
    Accept,
    /// This check does not apply.
    Keep,
    /// Discard the delta and certificate and report a scorable refusal.
    Refuse {
        /// Why the update cannot be installed.
        reason: E::Refusal,
        /// Measurement at the refusal boundary.
        observation: E::Observation,
    },
}

/// Ordered stages shared by a sealed app and its branches.
pub struct EnvSchedule<E: Environment> {
    admit: Vec<Admit<E>>,
    verify: Vec<Verify<E>>,
    observe: Vec<Inspect<E>>,
    #[cfg(feature = "viewport")]
    views: Vec<(ViewId, ViewExtractor<E>)>,
}

/// Setup owns the state and scratch but cannot run actions. A failed
/// registration permanently prevents publication of a partial schedule.
pub struct EnvAppBuilder<E: Environment> {
    state: E::State,
    scratch: E::Scratch,
    steps_left: u64,
    work_left: u64,
    max_bytes: usize,
    stages: EnvSchedule<E>,
    remaining: u16,
    depth: u16,
    fault: Option<ScheduleError>,
}

impl<E: Environment> EnvAppBuilder<E> {
    /// Bound the total number of registrations, including views.
    pub fn new(state: E::State, scratch: E::Scratch, limits: Limits, capacity: u16) -> Self {
        Self {
            state,
            scratch,
            steps_left: limits.steps(),
            work_left: limits.work(),
            max_bytes: limits.bytes(),
            stages: EnvSchedule::empty(),
            remaining: capacity,
            depth: 0,
            fault: None,
        }
    }

    /// Check an action before invoking the environment.
    pub fn on_admit(&mut self, admit: Admit<E>) -> Result<&mut Self, ScheduleError> {
        self.register(|stages| push(&mut stages.admit, admit))
    }

    /// Verify a candidate before observers see it.
    pub fn on_verify(&mut self, verify: Verify<E>) -> Result<&mut Self, ScheduleError> {
        self.register(|stages| push(&mut stages.verify, verify))
    }

    /// Inspect the final candidate before publication.
    pub fn on_observe(&mut self, observe: Inspect<E>) -> Result<&mut Self, ScheduleError> {
        self.register(|stages| push(&mut stages.observe, observe))
    }

    /// Install a distinct, lazily invoked view.
    #[cfg(feature = "viewport")]
    pub fn add_view(
        &mut self,
        id: ViewId,
        extract: ViewExtractor<E>,
    ) -> Result<&mut Self, ScheduleError> {
        self.register(|stages| stages.add_view(id, extract))
    }

    fn register(
        &mut self,
        add: impl FnOnce(&mut EnvSchedule<E>) -> Result<(), ScheduleError>,
    ) -> Result<&mut Self, ScheduleError> {
        if let Some(error) = self.fault {
            return Err(error);
        }
        if self.remaining == 0 {
            return Err(*self.fault.insert(ScheduleError::Full));
        }
        if let Err(error) = add(&mut self.stages) {
            return Err(*self.fault.insert(error));
        }
        self.remaining -= 1;
        Ok(self)
    }

    /// Install a reusable set of systems. Ignored errors still poison setup.
    pub fn add_plugin(&mut self, plugin: impl EnvPlugin<E>) -> Result<&mut Self, ScheduleError> {
        if let Some(error) = self.fault {
            return Err(error);
        }
        let Some(depth) = self.depth.checked_add(1) else {
            return Err(*self.fault.insert(ScheduleError::Full));
        };
        self.depth = depth;
        plugin.build(self);
        drop(plugin);
        // A parent may catch an unwinding child, including its destructor.
        if self.depth != depth {
            return Err(*self.fault.get_or_insert(ScheduleError::Building));
        }
        self.depth -= 1;
        self.fault.map_or(Ok(self), Err)
    }

    /// Seal exactly once. Branches share the resulting schedule.
    pub fn build(self) -> Result<EnvApp<E>, ScheduleError> {
        if !step_fsm::can_seal(self.fault.is_some(), self.depth) {
            return Err(self.fault.unwrap_or(ScheduleError::Building));
        }
        Ok(EnvApp {
            scratch: self.scratch,
            lane: EnvLane {
                state: self.state,
                schedule: super::Shared::new(self.stages),
                steps_left: self.steps_left,
                work_left: self.work_left,
                max_bytes: self.max_bytes,
                terminal: false,
            },
        })
    }
}

impl<E: Reset> EnvAppBuilder<E> {
    /// Seed under the same budget as a reset, before registering systems.
    pub fn from_seed(
        seed: u64,
        scratch: E::Scratch,
        limits: Limits,
        capacity: u16,
        cancel: CancelSignal<'_>,
    ) -> Result<(Self, E::Observation), StepError<E::Error>> {
        Self::seed_with_schedule(
            EnvSchedule::empty(),
            seed,
            scratch,
            limits,
            capacity,
            cancel,
        )
    }

    pub(crate) fn seed_with_schedule(
        schedule: EnvSchedule<E>,
        seed: u64,
        mut scratch: E::Scratch,
        limits: Limits,
        capacity: u16,
        cancel: CancelSignal<'_>,
    ) -> Result<(Self, E::Observation), StepError<E::Error>> {
        let (steps, mut work) =
            step_fsm::begin(false, limits.steps(), limits.work()).ok_or(StepError::Budget)?;
        let ((state, observation), _) = StepContext::run(&mut work, cancel, |ctx| {
            E::reset(seed, &mut scratch, ctx).map_err(StepError::Environment)
        })?;
        let mut builder = Self::new(state, scratch, limits, capacity);
        builder.stages = schedule;
        builder.steps_left = steps;
        builder.work_left = work;
        Ok((builder, observation))
    }
}

impl<E: Environment> EnvSchedule<E> {
    pub(crate) fn empty() -> Self {
        Self {
            admit: Vec::new(),
            verify: Vec::new(),
            observe: Vec::new(),
            #[cfg(feature = "viewport")]
            views: Vec::new(),
        }
    }

    #[cfg(feature = "viewport")]
    fn add_view(&mut self, id: ViewId, extract: ViewExtractor<E>) -> Result<(), ScheduleError> {
        if self.views.iter().any(|(key, _)| *key == id) {
            return Err(ScheduleError::DuplicateView);
        }
        if self.views.len() == MAX_VIEWS {
            return Err(ScheduleError::Full);
        }
        push(&mut self.views, (id, extract))
    }

    // Finish fallible setup before the host spends the reset attempt.
    #[cfg(all(feature = "host", feature = "viewport"))]
    pub(crate) fn with_views(
        mut self,
        views: &[(ViewId, ViewExtractor<E>)],
    ) -> Result<Self, ScheduleError> {
        if views.len() > MAX_VIEWS {
            return Err(ScheduleError::Full);
        }
        self.views
            .try_reserve_exact(views.len())
            .map_err(|_| ScheduleError::Storage)?;
        for &(id, extract) in views {
            self.add_view(id, extract)?;
        }
        Ok(self)
    }

    pub(super) fn execute(
        &self,
        state: &E::State,
        action: &E::Action,
        scratch: &mut E::Scratch,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<E>, StepError<E::Error>> {
        for admit in &self.admit {
            admit(state, action, ctx).map_err(StepError::Environment)?;
            ctx.check()?;
        }
        let mut proposal = E::step(state, action, scratch, ctx).map_err(StepError::Environment)?;
        for verify in &self.verify {
            ctx.check()?;
            let candidate = Candidate {
                current: state,
                scratch,
                action,
                proposal: &proposal,
            };
            let decision = verify(&candidate, ctx).map_err(StepError::Environment)?;
            if let VerifyAction::Refuse {
                reason,
                observation,
            } = decision
                && matches!(proposal, Proposal::Accepted { .. })
            {
                proposal = Proposal::Refused {
                    reason,
                    observation,
                };
            }
        }
        let candidate = Candidate {
            current: state,
            scratch,
            action,
            proposal: &proposal,
        };
        for observe in &self.observe {
            ctx.check()?;
            observe(&candidate, ctx).map_err(StepError::Environment)?;
        }
        Ok(proposal)
    }

    #[cfg(feature = "viewport")]
    fn extract(
        &self,
        source: Presentation<'_, E>,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        if let Some([start, end]) = request.frame_range
            && start >= end
        {
            return Err(StepError::NoFrame);
        }
        let (_, present) = self
            .views
            .iter()
            .find(|(id, _)| *id == request.view)
            .ok_or(StepError::NoFrame)?;
        let (frame, _) = StepContext::run(credits, cancel, |ctx| {
            present(source, request, ctx).map_err(StepError::Environment)
        })?;
        Ok(frame)
    }
}

#[cfg(feature = "viewport")]
pub(crate) fn charge_request<F>(credits: &mut u64) -> Result<(), StepError<F>> {
    *credits = credits.checked_sub(1).ok_or(StepError::Budget)?;
    Ok(())
}

fn push<T>(systems: &mut Vec<T>, system: T) -> Result<(), ScheduleError> {
    systems.try_reserve(1).map_err(|_| ScheduleError::Storage)?;
    systems.push(system);
    Ok(())
}

#[cfg(feature = "viewport")]
impl<E: Environment> EnvApp<E> {
    /// Extract from committed state. Only the viewer pays the request fee and work.
    pub fn present(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        self.lane.present(request, credits, cancel)
    }
}

#[cfg(feature = "viewport")]
impl<E: Environment> EnvLane<E> {
    /// Extract committed state independently of any scratch workspace.
    pub fn present(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        charge_request(credits)?;
        self.schedule.extract(
            Presentation::Committed(&self.state),
            request,
            credits,
            cancel,
        )
    }
}

#[cfg(feature = "viewport")]
impl<E: Environment> super::PendingStep<'_, E> {
    /// Preview a checked decision before publication. Even a missing
    /// view consumes the viewer request fee.
    pub fn present(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        charge_request(credits)?;
        self.extract_paid(request, credits, cancel)
    }

    pub(crate) fn extract_paid(
        &self,
        request: &ViewRequest,
        credits: &mut u64,
        cancel: CancelSignal<'_>,
    ) -> Result<crate::viewport::SceneFrame, StepError<E::Error>> {
        let current = &self.lane.state;
        let source = match &self.proposal {
            Proposal::Accepted {
                delta,
                observation,
                certificate,
                ..
            } => Presentation::Pending {
                current,
                scratch: self.scratch,
                delta,
                observation,
                certificate,
            },
            Proposal::Refused {
                reason,
                observation,
            } => Presentation::Refused {
                current,
                reason,
                observation,
            },
        };
        self.lane.schedule.extract(source, request, credits, cancel)
    }
}

#[cfg(feature = "host")]
impl<E: Environment> super::PendingStep<'_, E> {
    pub(crate) fn candidate<'s>(&'s self, action: &'s E::Action) -> Candidate<'s, E> {
        Candidate {
            current: &self.lane.state,
            action,
            scratch: self.scratch,
            proposal: &self.proposal,
        }
    }
}

/// A configuration failure. No partial schedule can run.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
#[non_exhaustive]
pub enum ScheduleError {
    /// No more systems permitted.
    Full,
    /// Could not reserve system storage.
    Storage,
    /// A plugin did not finish installing its systems.
    Building,
    /// Another extractor has this key.
    #[cfg(feature = "viewport")]
    DuplicateView,
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Full => "system limit reached",
            Self::Storage => "system storage unavailable",
            Self::Building => "incomplete plugin",
            #[cfg(feature = "viewport")]
            Self::DuplicateView => "duplicate view identifier",
        })
    }
}

impl core::error::Error for ScheduleError {}
