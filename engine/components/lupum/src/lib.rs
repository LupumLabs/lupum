//! One component computes a candidate and describes its visible result.
//!
//! Authors implement [`Component`] against `no_std` and `alloc`. The optional
//! `host` feature adds JSON admission and single-owner settlement for explicitly
//! trusted native implementations. There is no ambient registration or runtime.
//! The `rlvr` feature lets the host verify a committed revision once and
//! compute group advantages directly from the resulting integer scores.
//!
//! ```
//! use lupum::prelude::*;
//!
//! struct Gauge;
//! impl Component for Gauge {
//!     type State = ();
//!     type Input = u32;
//!     type Output = u32;
//!     type Error = ();
//!     fn manifest() -> Result<Manifest, DefinitionError> {
//!         Manifest::new("demo.gauge", CapabilitySet::EMPTY, Limits::new(8, 8, 64)?)
//!     }
//!     fn compute(_: &(), event: Event<'_, u32>, _: &mut Work<'_>) -> Result<Step<(), u32>, ()> {
//!         let Event::Run(&value) = event else { return Err(()) };
//!         Ok(Step::new((), value))
//!     }
//!     fn view(value: &u32, frame: &mut Frame<'_>) -> Result<(), ViewError> {
//!         frame.metric("Samples", (*value).into())
//!     }
//! }
//! ```
//!
//! Native code must bound its allocations (including serialization), charge
//! work before expensive loops, and leave borrowed state unchanged. Cooperative
//! accounting cannot sandbox native code. Untrusted Wasm requires a separate
//! host enforcing memory, fuel, isolation and cancellation.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(feature = "host")]
mod host;
pub mod view;
#[cfg(feature = "viewport")]
pub mod viewport;

#[cfg(feature = "host")]
pub use beowulf;
#[cfg(feature = "rlvr")]
pub use host::rlvr;
#[cfg(feature = "host")]
pub use host::{BindError, PendingSettlement, Receipt, Revision, Rollout, RolloutError};
pub use wolves;
pub use wolves::{Capability, CapabilitySet};

/// Imports for authoring a component and its declarative presentation.
pub mod prelude {
    pub use crate::view::{Control, Frame, Layer, Plot, ViewError};
    #[cfg(feature = "viewport")]
    pub use crate::viewport::{Action, Interaction, ViewportControl};
    #[cfg(feature = "viewport")]
    pub use crate::viewport::{
        Camera3d, Color, Indices, Mesh, OrthographicProjection, PerspectiveProjection,
        PrimitiveTopology, Projection, Quat, SceneFrame, Spatial, Transform, Vec2, Vec3,
        ViewportPolicy, ViewportScene, Visibility,
    };
    pub use crate::{
        Capability, CapabilitySet, Component, DefinitionError, Event, Limits, Manifest, Step, Work,
    };
}

use core::fmt;
use view::{Frame, ViewError};

/// A deterministic operation and its presentation, with no ambient host access.
pub trait Component {
    /// Private committed data. Interior mutation during a step violates the contract.
    type State;
    /// Admitted request.
    type Input;
    /// Result schema, also used to decode the checked result before presentation.
    type Output;
    /// Domain refusal. Keep raw inputs and private state out of diagnostics.
    type Error;

    /// The fixed identity and ceilings for this operation.
    fn manifest() -> Result<Manifest, DefinitionError>;

    /// Propose a new state and result. All external effects belong to the host.
    fn compute(
        current: &Self::State,
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<Self::State, Self::Output>, Self::Error>;

    /// Describe only the policy-approved result. Retention requires an empty
    /// ordinary frame and no attached viewport.
    fn view(visible: &Self::Output, frame: &mut Frame<'_>) -> Result<(), ViewError>;
}

/// A new input or a selection within a previously committed control.
#[derive(Debug, PartialEq, Eq)]
pub enum Event<'a, I> {
    /// Borrowed for this invocation only.
    Run(&'a I),
    /// Zero-based indices validated by the host.
    Select {
        /// Control position in the scene.
        control: u8,
        /// Selected option.
        option: u32,
    },
}

/// An unpublished transition. The host checks the output before rendering it.
#[non_exhaustive]
pub struct Step<S, O> {
    /// Private replacement state.
    pub state: S,
    /// Candidate result.
    pub output: O,
    #[cfg(feature = "viewport")]
    viewport: Option<viewport::SceneFrame>,
}

impl<S, O> Step<S, O> {
    /// Propose a state and a summary for the ordinary view.
    pub fn new(state: S, output: O) -> Self {
        Self {
            state,
            output,
            #[cfg(feature = "viewport")]
            viewport: None,
        }
    }

    /// Attach one owned binary scene computed under the work budget.
    /// Only the summary enters JSON processing and [`Component::view`].
    #[cfg(feature = "viewport")]
    pub fn with_viewport(state: S, output: O, frame: viewport::SceneFrame) -> Self {
        Self {
            state,
            output,
            viewport: Some(frame),
        }
    }

    /// Transfer the unverified proposal to a host for policy checks.
    #[cfg(feature = "viewport")]
    pub fn into_parts(self) -> (S, O, Option<viewport::SceneFrame>) {
        (self.state, self.output, self.viewport)
    }
}

/// A non-renewable share of the rollout's work budget.
pub struct Work<'a> {
    remaining: &'a mut u32,
    exhausted: bool,
}

impl Work<'_> {
    /// Reserve units before doing work. A failed reservation poisons this attempt.
    pub fn charge(&mut self, units: u32) -> Result<(), Exhausted> {
        if !self.exhausted
            && let Some(left) = self.remaining.checked_sub(units)
        {
            *self.remaining = left;
            return Ok(());
        }
        self.exhausted = true;
        Err(Exhausted)
    }

    /// Units available for another reservation.
    pub fn remaining(&self) -> u32 {
        *self.remaining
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
    steps: u16,
    work: u32,
    bytes: usize,
}

impl Limits {
    /// Bound attempts, cumulative work and each JSON message, up to one MiB.
    pub fn new(steps: u16, work: u32, bytes: usize) -> Result<Self, DefinitionError> {
        if steps == 0 || work == 0 || !(1..=wolves::MAX_TOOL_ARG_BYTES).contains(&bytes) {
            return Err(DefinitionError::Limits);
        }
        Ok(Self { steps, work, bytes })
    }

    /// Maximum attempts including rejected and abandoned steps.
    pub fn steps(self) -> u16 {
        self.steps
    }

    /// Total cooperative work units.
    pub fn work(self) -> u32 {
        self.work
    }

    /// Maximum UTF-8 bytes in each request and response.
    pub fn bytes(self) -> usize {
        self.bytes
    }

    /// Take the stricter ceiling on every axis.
    #[must_use]
    pub fn intersect(self, other: Self) -> Self {
        Self {
            steps: self.steps.min(other.steps),
            work: self.work.min(other.work),
            bytes: self.bytes.min(other.bytes),
        }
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
