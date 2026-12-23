use alloc::vec::Vec;
use core::fmt;

use minerva::metis::Dot;

/// Caller-assigned routing coordinates for one independently replicated object.
///
/// The tuple must distinguish objects, causal domains, and generations whose
/// traffic must not mix. It grants no authenticity or writer authority. Each
/// collection in this crate owns an independent causal context per object.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Identity {
    object: u128,
    domain: u128,
    generation: u64,
}

impl Identity {
    /// Binds caller-assigned object, causal-domain, and generation coordinates.
    #[must_use]
    pub const fn new(object: u128, domain: u128, generation: u64) -> Self {
        Self {
            object,
            domain,
            generation,
        }
    }

    /// The caller-assigned object coordinate.
    #[must_use]
    pub const fn object(self) -> u128 {
        self.object
    }

    /// The caller-assigned causal-domain coordinate.
    #[must_use]
    pub const fn domain(self) -> u128 {
        self.domain
    }

    /// The caller-assigned generation coordinate.
    #[must_use]
    pub const fn generation(self) -> u64 {
        self.generation
    }
}

/// One operation identity scoped to its object, domain, and generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ElementId {
    identity: Identity,
    dot: Dot,
}

impl ElementId {
    pub(crate) const fn new(identity: Identity, dot: Dot) -> Self {
        Self { identity, dot }
    }

    /// The scope that must accompany the underlying dot.
    #[must_use]
    pub const fn identity(self) -> Identity {
        self.identity
    }

    /// The station that recorded the operation.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.dot.station()
    }

    /// The operation's place among its station's operations, counted from one.
    #[must_use]
    pub const fn counter(self) -> u64 {
        self.dot.counter()
    }

    /// The expert kernel coordinate, which is not globally unique without its scope.
    #[must_use]
    pub const fn dot(self) -> Dot {
        self.dot
    }
}

/// An explicit caller assertion of exclusive use of a station in one object.
///
/// Not `Clone`. This prevents ordinary in-process copying, not duplicate claims
/// in other processes. The caller must prevent concurrent writers and allocator
/// rollback, and persist the correct state before publishing durable progress.
///
/// ```compile_fail
/// use rhapsody::Writer;
/// let writer = Writer::assume_exclusive(1);
/// let duplicate = writer.clone();
/// ```
#[derive(Debug)]
pub struct Writer {
    station: u32,
}

impl Writer {
    /// Asserts that this station may be used exclusively for the adopted object.
    ///
    /// This is a trust boundary, not a lease service. Station zero is valid.
    #[must_use]
    pub const fn assume_exclusive(station: u32) -> Self {
        Self { station }
    }

    /// The station covered by the caller's assertion.
    #[must_use]
    pub const fn station(&self) -> u32 {
        self.station
    }
}

/// Structural limits on retained state and admitted changes.
///
/// Dense causal prefixes consume one station row regardless of their logical
/// length. Exceptions are individual counters outside those prefixes. Limits
/// bound entry counts and associated kernel traversals, not allocator overhead,
/// bytes in arbitrary payloads/keys, or the cost of their `Clone`/`Ord`/`Eq`.
/// Mutation may temporarily retain the old state, candidate state, and outgoing
/// change together; these ceilings do not bound total peak allocation.
///
/// Incoming changes are checked in their received representation before merge.
/// The change of a register edit is its writer's whole state, so it fits any
/// ceilings that this state fits. The change of a set edit names only the events
/// that it adds or removes, so it can have more exceptions than the compact state
/// it leads to. A zero-exception incoming cap refuses the change of a second
/// insertion by one writer, for example, although a compact full-state
/// synchronization response can fit the same cap and converge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Limits {
    /// Maximum surviving dot bindings, summed over set keys where applicable.
    pub live_bindings: usize,
    /// Maximum nonempty station rows in the causal context.
    pub context_stations: usize,
    /// Maximum individual exceptions above context station prefixes.
    pub context_exceptions: usize,
}

impl Limits {
    /// Sets the three structural entry-count ceilings.
    #[must_use]
    pub const fn new(
        live_bindings: usize,
        context_stations: usize,
        context_exceptions: usize,
    ) -> Self {
        Self {
            live_bindings,
            context_stations,
            context_exceptions,
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self::new(16_384, 1_024, 65_536)
    }
}

/// Work and output limits for a synchronization response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SyncLimits {
    /// Conservative dot-visit allowance for Minerva's dot-granularity delta read.
    ///
    /// Eligibility is computed from compact context summaries. A response uses
    /// a compact full-state clone when this allowance is insufficient.
    /// Minerva's current delta read visits removed historical dots even within
    /// a compressed prefix, so compact retained history may select this fallback.
    pub delta_dot_visits: usize,
    /// Independent structural ceilings on the response, including a full-state fallback.
    ///
    /// Delta output is checked after bounded construction: these are final-entry
    /// ceilings, not peak-allocation bounds. A delta whose context exceeds them
    /// gives way to the full state, which is checked before it is cloned.
    pub output: Limits,
}

impl SyncLimits {
    /// Sets the delta-work allowance and separate response entry-count ceilings.
    #[must_use]
    pub const fn new(delta_dot_visits: usize, output: Limits) -> Self {
        Self {
            delta_dot_visits,
            output,
        }
    }
}

/// Which kernel response path supplied a synchronization change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SyncMode {
    /// The shipped dot-granularity delta read was within its work allowance, and
    /// its context within the output ceilings.
    Delta,
    /// The shipped causal pair was cloned whole, because a delta was not.
    FullState,
}

/// An owned synchronization change and its observable response strategy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyncResponse<C> {
    pub(crate) change: C,
    pub(crate) mode: SyncMode,
}

impl<C> SyncResponse<C> {
    /// The change to deliver to the peer.
    #[must_use]
    pub const fn change(&self) -> &C {
        &self.change
    }

    /// Whether the response used a bounded delta read or full-state fallback.
    #[must_use]
    pub const fn mode(&self) -> SyncMode {
        self.mode
    }

    /// Takes ownership of the response change.
    #[must_use]
    pub fn into_change(self) -> C {
        self.change
    }
}

/// A locally published change and its committed operation identities.
///
/// Every operation, including clear/remove of absent content, allocates one
/// event. Removal events are context-only markers. In a batch an earlier
/// operation's binding can already be superseded by a later operation.
/// This receipt establishes neither durability nor peer acknowledgement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied<C> {
    pub(crate) change: C,
    pub(crate) events: Vec<ElementId>,
}

impl<C> Applied<C> {
    /// The owned change representing all locally applied operations.
    #[must_use]
    pub const fn change(&self) -> &C {
        &self.change
    }

    /// Committed operation identities in edit order; never provisional reservations.
    #[must_use]
    pub fn events(&self) -> &[ElementId] {
        &self.events
    }

    /// Takes the change and committed identities.
    #[must_use]
    pub fn into_parts(self) -> (C, Vec<ElementId>) {
        (self.change, self.events)
    }
}

/// A successful synchronous merge into one scoped owner.
///
/// This records local publication only. It authenticates no source, establishes
/// no remote possession, and is not a durability acknowledgement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiveReceipt {
    pub(crate) identity: Identity,
    pub(crate) changed: bool,
}

impl ReceiveReceipt {
    /// The owner that accepted the change.
    #[must_use]
    pub const fn identity(self) -> Identity {
        self.identity
    }

    /// Whether causal state or surviving bindings changed; duplicate delivery may be false.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.changed
    }
}

/// An entry-count resource refused before publication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Resource {
    /// Surviving dot bindings.
    LiveBindings,
    /// Nonempty causal-context station rows.
    ContextStations,
    /// Individual causal-context exceptions.
    ContextExceptions,
    /// Operations consumed from an atomic batch input.
    BatchOperations,
}

/// A protocol, identity-allocation, binding, or structural-resource refusal.
///
/// Ordinary concurrent register values and concurrent set additions are not errors.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// Object/domain/generation coordinates differ.
    IdentityMismatch {
        /// The owner's scope.
        expected: Identity,
        /// The supplied scope.
        received: Identity,
    },
    /// A fresh event would reuse the saturated station counter.
    CounterExhausted {
        /// The exhausted writer station.
        station: u32,
    },
    /// Input claims a writer counter beyond this owner's held frontier.
    ///
    /// This can signal allocator rollback or a duplicate writer. Explicit
    /// trusted snapshot recovery is separate from ordinary receive.
    WriterAhead {
        /// This owner's writer station.
        station: u32,
        /// The held station high water.
        held: u64,
        /// The incoming station high water.
        incoming: u64,
    },
    /// Comparable retained payload or key bindings disagree for one dot.
    BindingConflict {
        /// The conflicting scoped identity.
        element: ElementId,
    },
    /// A raw store binding is not covered by its supplied causal context.
    UncoveredBinding {
        /// The first uncovered scoped binding reported by Minerva's constructor.
        element: ElementId,
    },
    /// A structural entry-count ceiling would be exceeded.
    LimitExceeded {
        /// The measured resource.
        resource: Resource,
        /// The configured ceiling.
        limit: usize,
        /// Required count or a proven lower bound, without truncating dense prefixes.
        required: u128,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IdentityMismatch { .. } => f.write_str("object/domain/generation mismatch"),
            Self::CounterExhausted { station } => {
                write!(f, "writer {station} exhausted its counter")
            }
            Self::WriterAhead {
                station,
                held,
                incoming,
            } => write!(
                f,
                "writer {station} claims {incoming} beyond held frontier {held}"
            ),
            Self::BindingConflict { element } => {
                write!(f, "conflicting retained binding for {element:?}")
            }
            Self::UncoveredBinding { element } => write!(f, "uncovered binding for {element:?}"),
            Self::LimitExceeded {
                resource,
                limit,
                required,
            } => write!(f, "{resource:?} requires {required}, limit is {limit}"),
        }
    }
}

impl core::error::Error for Error {}
