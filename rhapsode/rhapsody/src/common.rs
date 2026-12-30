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
