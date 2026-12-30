//! What bounds and refuses the events of an object.

use crate::domain::{Dot, Scope};

/// Ceilings on what a view retains, all inclusive.
///
/// Give the replicas of one object the same ceilings. One with lower ceilings refuses what its
/// peers admit, and stays behind until they have removed enough. History is never forgotten, so
/// stations and runs only grow, except where a gap closes.
///
/// Nothing here counts bytes, and no replica refuses a long key or value. Whatever carries a state
/// can have bounds of its own. Keep the ceilings at or below those, or a state can fit here and
/// never be sent.
///
/// They bound the state that a change or a whole batch leaves, and nothing on the way there.
///
/// A set and a map use all five. A register has no keys, so [`Self::max_keys`] does nothing there,
/// and both [`Self::max_live`] and [`Self::max_versions`] count its versions, so the lower one
/// holds.
///
/// Later versions may add fields. Start from [`CollectionLimits::default`] and set those that
/// differ:
///
/// ```
/// use rhapsody::collections::CollectionLimits;
///
/// let limits = CollectionLimits::default().with_max_keys(500).with_max_versions(8);
/// assert_eq!((limits.max_keys, limits.max_versions), (500, 8));
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct CollectionLimits {
    /// Surviving versions or additions, of all keys.
    pub max_live: usize,
    /// Stations with any known event.
    pub max_stations: usize,
    /// Unbroken runs of known events. Each gap costs one.
    pub max_runs: usize,
    /// Keys that are present.
    pub max_keys: usize,
    /// Surviving versions of a register or of one key of a map, or additions of one key of a set.
    ///
    /// An honest station has at most one in a register. It can have more under a key where an edit
    /// was lost, until a claim is answered.
    pub max_versions: usize,
}

impl CollectionLimits {
    /// These limits with another [`Self::max_live`].
    #[must_use]
    pub const fn with_max_live(mut self, max_live: usize) -> Self {
        self.max_live = max_live;
        self
    }

    /// These limits with another [`Self::max_stations`].
    #[must_use]
    pub const fn with_max_stations(mut self, max_stations: usize) -> Self {
        self.max_stations = max_stations;
        self
    }

    /// These limits with another [`Self::max_runs`].
    #[must_use]
    pub const fn with_max_runs(mut self, max_runs: usize) -> Self {
        self.max_runs = max_runs;
        self
    }

    /// These limits with another [`Self::max_keys`].
    #[must_use]
    pub const fn with_max_keys(mut self, max_keys: usize) -> Self {
        self.max_keys = max_keys;
        self
    }

    /// These limits with another [`Self::max_versions`].
    #[must_use]
    pub const fn with_max_versions(mut self, max_versions: usize) -> Self {
        self.max_versions = max_versions;
        self
    }
}

/// 16,384 live records under as many keys, 1,024 of them under one key, from 1,024 stations in
/// 65,536 runs.
impl Default for CollectionLimits {
    fn default() -> Self {
        Self {
            max_live: 16_384,
            max_stations: 1_024,
            max_runs: 65_536,
            max_keys: 16_384,
            max_versions: 1_024,
        }
    }
}

/// The ceiling that a refused operation would have crossed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Resource {
    /// [`CollectionLimits::max_live`].
    Live,
    /// [`CollectionLimits::max_stations`].
    Stations,
    /// [`CollectionLimits::max_runs`].
    Runs,
    /// [`CollectionLimits::max_keys`].
    Keys,
    /// [`CollectionLimits::max_versions`].
    Versions,
}

impl Resource {
    /// The name of the variant in lower case, as the packages for other languages report it.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Live => "live",
            Self::Stations => "stations",
            Self::Runs => "runs",
            Self::Keys => "keys",
            Self::Versions => "versions",
        }
    }
}

/// A refused operation. A refusal changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum CollectionError {
    /// A change, claim or snapshot of another object, domain or generation.
    #[error("scope {received} is not {expected}")]
    ScopeMismatch {
        /// The scope that refused.
        expected: Scope,
        /// The scope supplied.
        received: Scope,
    },
    /// A peer knows an event of this writer's station that this writer does not.
    ///
    /// The writer resumed from stale state, or another one uses its station. Stop editing, and
    /// recover its latest state.
    #[error("the writer of station {station} is behind a peer ({held} < {incoming})")]
    WriterBehind {
        /// The writer's station.
        station: u32,
        /// Its latest counter here.
        held: u64,
        /// Its latest counter as the peer has it.
        incoming: u64,
    },
    /// Two different records under one dot, so two writers used one station.
    #[error("conflicting records for {dot}")]
    Conflict {
        /// The dot given twice.
        dot: Dot,
    },
    /// The writer's station has no counter left.
    #[error("station {station} has no counter left")]
    CounterExhausted {
        /// The spent station.
        station: u32,
    },
    /// The result would exceed a ceiling.
    #[error("{required} {} would exceed the limit of {limit}", .resource.name())]
    LimitExceeded {
        /// What there would be too much of.
        resource: Resource,
        /// The applicable ceiling.
        limit: usize,
        /// How much there would be at least.
        required: usize,
    },
}

impl CollectionError {
    /// The name of the variant, which stays the same however the message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::ScopeMismatch { .. } => "ScopeMismatch",
            Self::WriterBehind { .. } => "WriterBehind",
            Self::Conflict { .. } => "Conflict",
            Self::CounterExhausted { .. } => "CounterExhausted",
            Self::LimitExceeded { .. } => "LimitExceeded",
        }
    }
}

/// How much a state holds of everything that [`CollectionLimits`] bound.
#[derive(Clone, Copy)]
pub(super) struct Counts {
    pub(super) stations: usize,
    pub(super) runs: usize,
    pub(super) live: usize,
    pub(super) keys: usize,
    // The most of any key that could have gained some.
    pub(super) versions: usize,
}

impl Counts {
    pub(super) fn check(self, limits: CollectionLimits) -> Result<(), CollectionError> {
        for (resource, required, limit) in [
            (Resource::Stations, self.stations, limits.max_stations),
            (Resource::Runs, self.runs, limits.max_runs),
            (Resource::Live, self.live, limits.max_live),
            (Resource::Keys, self.keys, limits.max_keys),
            (Resource::Versions, self.versions, limits.max_versions),
        ] {
            if required > limit {
                return Err(CollectionError::LimitExceeded {
                    resource,
                    limit,
                    required,
                });
            }
        }
        Ok(())
    }
}
