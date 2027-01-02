//! Build a deterministic LUPUM environment with `no_std` and `alloc`.
//!
//! The default feature set is empty. Enable `lupum` for both typed RLVR
//! and scientific viewports, or select `rlvr` and `viewport` individually.
//! Only `host` adds the JSON and Beowulf integration. The SDK never opens
//! a window, starts a task or registers global state.
//!
//! [`Environment::step`] prepares a proposal. [`EnvApp`] meters the attempt
//! and calls [`Environment::commit`] only after every scheduled check passes.
//! Put reusable buffers in [`Environment::Scratch`]. Use a concrete state
//! or an [`EnvWorld`] of resources. [`Operation`] adds a named input schema
//! and declares the authority and limits a host must approve.
//!
//! # Run an atomic transition
//!
//! ```
//! use lupum::prelude::*;
//!
//! struct Gauge;
//! impl Environment for Gauge {
//!     type State = u32;
//!     type Scratch = ();
//!     type Action = u32;
//!     type Delta = u32;
//!     type Observation = u32;
//!     type Certificate = ();
//!     type Refusal = ();
//!     type Error = lupum::Exhausted;
//!
//!     fn step(current: &u32, amount: &u32, _: &mut (), ctx: &mut StepContext<'_>)
//!         -> Result<Proposal<Self>, Self::Error> {
//!         ctx.work().charge(1)?;
//!         Ok(match current.checked_add(*amount) {
//!             Some(next) => Proposal::accept(next, next, ()),
//!             None => Proposal::Refused { reason: (), observation: *current },
//!         })
//!     }
//!     fn commit(state: &mut u32, _: &mut (), next: u32) { *state = next; }
//! }
//!
//! impl Operation for Gauge {
//!     type Input = u32;
//!     fn manifest() -> Result<Manifest, DefinitionError> {
//!         Manifest::new("demo.gauge", CapabilitySet::EMPTY, Limits::new(8, 16, 64)?)
//!     }
//! }
//!
//! let limits = Gauge::manifest().unwrap().limits();
//! let mut app = EnvAppBuilder::<Gauge>::new(0, (), limits, 0).build().unwrap();
//! let accepted = app.step(&3, CancelSignal::NEVER).unwrap();
//! assert_eq!(accepted.spent_work(), 1);
//! let refused = app.step(&u32::MAX, CancelSignal::NEVER).unwrap();
//! assert!(matches!(refused, StepOutcome::Refused { observation: 3, .. }));
//! assert_eq!(*app.state(), 3);
//! assert_eq!((app.steps_left(), app.work_left()), (6, 12));
//! ```
//!
//! # Add capabilities
//!
//! * [`Reset`] builds a seeded initial observation. [`Forkable`] opts
//!   into independent branches. Neither capability is required to step.
//! * [`EnvPlugin`] registers bounded systems before the first action. Admit,
//!   Step, Verify and Observe finish before publication. A visible change
//!   must wait for commit, even when observation has already run.
//! * With `rlvr`, `Episode` records typed actions, outcomes and verdicts.
//!   `ForkGroup` replays independent action logs before group scoring.
//! * With `viewport`, `EnvApp::present` runs only on request. Use separate
//!   viewer credits and admit the returned scene before rendering.
//!
//! # Trust boundary
//!
//! Native code must bound its allocations (including serialization), charge
//! work before expensive loops, and leave borrowed state unchanged. Cooperative
//! accounting cannot sandbox native code. Untrusted Wasm requires a separate
//! host enforcing memory, fuel, isolation and cancellation.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(not(target_has_atomic = "ptr"))]
use alloc::rc::Rc as Shared;
#[cfg(target_has_atomic = "ptr")]
use alloc::sync::Arc as Shared;

mod environment;
pub(crate) mod kernel;
#[cfg(test)]
mod kernel_tests;
#[cfg(any(feature = "rlvr", feature = "viewport"))]
mod telemetry;
mod world;
#[cfg(feature = "viewport")]
pub use environment::Presentation;
pub use environment::{
    CancelSignal, Cancelled, Candidate, EnvApp, EnvAppBuilder, EnvLane, EnvPlugin, EnvSchedule,
    Environment, Forkable, Outcome, PendingStep, Proposal, Reset, ScheduleError, StepContext,
    StepError, StepOutcome, VerifyAction,
};
pub use world::{EnvResource, EnvWorld, WorldError};

#[cfg(feature = "host")]
mod host;
#[cfg(feature = "viewport")]
pub mod viewport;
#[cfg(test)]
mod work_tests;

#[cfg(feature = "host")]
pub use beowulf::{EnforcerConfigError as HostPolicyError, PolicyEnforcer as HostPolicy};
#[cfg(feature = "rlvr")]
pub mod rlvr;
#[cfg(feature = "host")]
pub use host::{
    BindError, HostEvidence, PendingSettlement, Receipt, ReceiptOutcome, Revision, Rollout,
    RolloutError,
};
pub use wolves::{Capability, CapabilitySet};
#[cfg(feature = "host")]
pub use wolves::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};

/// Common environment and typed rollout vocabulary.
pub mod prelude {
    #[cfg(feature = "rlvr")]
    pub use crate::rlvr::{
        Canonical, Encoder, Episode, EpisodeBatch, EpisodeSummary, ExactSum64, ForkGroup, ForkSpec,
        GateMode, GateOp, LaneScore, Rubric, Transcript, Verdict, Verifier, VerifierSession,
    };
    #[cfg(feature = "viewport")]
    pub use crate::viewport::{
        OrthoScaling, Presentation, SceneBuilder, ViewId, ViewRequest, ViewportCamera,
        ViewportPolicy,
    };
    pub use crate::{
        CancelSignal, Cancelled, Candidate, Capability, CapabilitySet, DefinitionError, EnvApp,
        EnvAppBuilder, EnvPlugin, EnvResource, EnvSchedule, EnvWorld, Environment, Exhausted,
        Forkable, Limits, Manifest, NoRefusal, Operation, Outcome, PendingStep, Proposal,
        Reservation, Reset, ScheduleError, StepContext, StepError, StepOutcome, VerifyAction, Work,
        WorldError,
    };
}

use core::fmt;
use kernel::work_meter;

/// Uninhabited refusal type for environments with no domain refusal path.
/// Also usable with a JSON host and canonical replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "host", derive(serde::Serialize))]
pub enum NoRefusal {}

/// Projection of an environment onto a named host operation.
///
/// The host checks the requested operation and admits input before conversion.
/// Rendering is an independent capability of a configured environment.
/// Validate observations and refusal reasons before returning them. JSON
/// hosts do not decode outputs back into native types and reject non-finite
/// `f32`/`f64` values with `RolloutError::Output` instead of emitting `null`
/// (validate measurements before converting to `serde_json::Value`, which maps
/// non-finite floats to `null` prior to serialization).
pub trait Operation: Environment {
    /// Request schema. Renderer actions need no representation in this type.
    type Input: Into<Self::Action>;

    /// Fixed identity, required authority and upper bounds.
    fn manifest() -> Result<Manifest, DefinitionError>;
}

/// Access to one attempt's share of a non-renewable work budget.
pub struct Work<'a> {
    remaining: &'a mut u64,
    exhausted: bool,
}

impl Work<'_> {
    /// Debit a fixed cost before doing work. Failure poisons this attempt.
    pub fn charge(&mut self, units: u64) -> Result<(), Exhausted> {
        (*self.remaining, self.exhausted) =
            work_meter::charge(*self.remaining, self.exhausted, units);
        if self.exhausted {
            Err(Exhausted)
        } else {
            Ok(())
        }
    }

    /// Debit an upper bound. Only successful settlement returns unused units.
    pub fn reserve(&mut self, max_units: u64) -> Result<Reservation<'_>, Exhausted> {
        self.charge(max_units)?;
        Ok(Reservation {
            max_units,
            remaining: self.remaining,
            exhausted: &mut self.exhausted,
        })
    }

    /// Unspent credits. A poisoned attempt cannot use them.
    pub fn remaining(&self) -> u64 {
        *self.remaining
    }
}

/// An exclusive reservation. Dropping or forgetting it forfeits the whole debit.
#[must_use = "settle to return unused work, or drop to forfeit the reservation"]
pub struct Reservation<'a> {
    max_units: u64,
    remaining: &'a mut u64,
    exhausted: &'a mut bool,
}

impl Reservation<'_> {
    /// Settle once. An overrun poisons this attempt and forfeits the reservation.
    pub fn settle(self, actual_units: u64) -> Result<(), Exhausted> {
        (*self.remaining, *self.exhausted) = work_meter::settle(
            *self.remaining,
            *self.exhausted,
            self.max_units,
            actual_units,
        );
        if *self.exhausted {
            Err(Exhausted)
        } else {
            Ok(())
        }
    }
}

/// A requested amount of work did not fit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Exhausted;

impl fmt::Display for Exhausted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("component work budget exhausted")
    }
}

impl core::error::Error for Exhausted {}

/// Hard bounds for one rollout. Each attempted step also costs one unit of work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    steps: u64,
    work: u64,
    bytes: usize,
}

impl Limits {
    /// Bound attempts, cumulative work and each JSON message, up to one MiB.
    pub fn new(steps: u64, work: u64, bytes: usize) -> Result<Self, DefinitionError> {
        if steps == 0 || work == 0 || !(1..=wolves::MAX_TOOL_ARG_BYTES).contains(&bytes) {
            return Err(DefinitionError::Limits);
        }
        Ok(Self { steps, work, bytes })
    }

    /// Maximum attempts including rejected and abandoned steps.
    pub fn steps(self) -> u64 {
        self.steps
    }

    /// Total cooperative work units.
    pub fn work(self) -> u64 {
        self.work
    }

    /// Maximum UTF-8 bytes in each request and response.
    pub fn bytes(self) -> usize {
        self.bytes
    }

    /// Take the stricter ceiling on every axis.
    #[must_use]
    pub fn intersect(self, other: Self) -> Self {
        let (steps, work, bytes) = work_meter::intersect(
            (self.steps, self.work, self.bytes),
            (other.steps, other.work, other.bytes),
        );
        Self { steps, work, bytes }
    }
}

/// One qualified tool name fixes both the component and the operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Manifest {
    name: &'static str,
    required: CapabilitySet,
    limits: Limits,
    redactions: Redactions,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Redactions {
    Refuse,
    Accept,
    Text(&'static [(&'static str, usize)]),
}

impl Manifest {
    /// Declare a dotted name such as `lupum.tabular.analyze`. Invocation and
    /// domain authority are mandatory, even when `additional` is empty.
    pub fn new(
        name: &'static str,
        additional: CapabilitySet,
        limits: Limits,
    ) -> Result<Self, DefinitionError> {
        if name.len() > wolves::MAX_TOOL_NAME_BYTES
            || !name.contains('.')
            || !name.split('.').all(valid_segment)
        {
            return Err(DefinitionError::Name);
        }
        Ok(Self {
            name,
            required: additional
                .with(Capability::ToolInvoke)
                .with(Capability::DomainPlugin),
            limits,
            redactions: Redactions::Refuse,
        })
    }

    /// Opt into computing over sanitized input. By default a redacted
    /// request fails closed because masking can change embedded data formats.
    /// Neither mode exposes the original sensitive spans.
    #[must_use]
    pub fn accept_redacted_input(mut self) -> Self {
        self.redactions = Redactions::Accept;
        self
    }

    /// Require email masking alongside sensitive data in the first pass.
    /// Only strings under the listed JSON field names (including array
    /// elements) may change. Both versions of each replacement must fit
    /// the field's decoded UTF-8 byte limit. The host checks this without
    /// exposing the original request to the component decoder.
    #[must_use]
    pub fn accept_masked_text(mut self, fields: &'static [(&'static str, usize)]) -> Self {
        self.redactions = Redactions::Text(fields);
        self
    }

    /// Whether the operation accepts inputs changed by mandatory masking.
    pub fn accepts_redacted_input(self) -> bool {
        !matches!(self.redactions, Redactions::Refuse)
    }

    /// Canonical, case-sensitive tool identity.
    pub fn name(self) -> &'static str {
        self.name
    }

    /// Minimum authority for admission.
    pub fn required(self) -> CapabilitySet {
        self.required
    }

    /// Declared resource ceilings.
    pub fn limits(self) -> Limits {
        self.limits
    }
}

fn valid_segment(segment: &str) -> bool {
    segment
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_lowercase)
        && segment
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// A static component declaration failed validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum DefinitionError {
    /// Empty segment, invalid character or excessive length.
    Name,
    /// A zero or oversized resource ceiling.
    Limits,
}

impl fmt::Display for DefinitionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Name => "invalid component operation name",
            Self::Limits => "invalid component limits",
        })
    }
}

impl core::error::Error for DefinitionError {}
