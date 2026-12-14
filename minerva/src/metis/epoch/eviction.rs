//! The recorded-eviction value carried by one membership-bearing epoch.

use crate::metis::Departed;

use super::{Admission, PredecessorRecordCommitment};

/// The eviction fact committed by a declaration and its sealed record.
///
/// This is deliberately smaller than [`Departed`]. The live round retains
/// proposal provenance and the fence; the record carries only the station
/// removed from the active family and the bound agreed in that plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecordedEviction {
    station: u32,
    bound: u64,
}

impl RecordedEviction {
    /// Projects the record fact from a completed departure round.
    #[must_use]
    pub const fn from_departed(departed: &Departed) -> Self {
        Self {
            station: departed.station(),
            bound: departed.bound(),
        }
    }

    /// Rebuilds an inert peer claim from its canonical wire fields.
    pub(super) const fn from_parts(station: u32, bound: u64) -> Self {
        Self { station, bound }
    }

    /// The station removed from the active family.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.station
    }

    /// The agreed bound in the record's plane.
    #[must_use]
    pub const fn bound(self) -> u64 {
        self.bound
    }
}

/// The single membership act carried by a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum DeclaredMembership {
    Admission {
        admission: Admission,
        commitment: PredecessorRecordCommitment,
    },
    Eviction(RecordedEviction),
}

/// The single membership act retained by a sealed record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum SealedMembership {
    Admission(Admission),
    Eviction(RecordedEviction),
}
