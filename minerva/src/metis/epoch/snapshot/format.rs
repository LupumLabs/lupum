//! Shared facts for the canonical epoch-ledger frame.
//!
//! Byte identity is value identity (R-8). Collections encode in their
//! maintained ascending orders. Report rounds are family-implied, and
//! window candidates carry their adoption rounds inline. Counts are `u64`
//! so encoding is total for every constructible machine.
//!
//! Decode refuses framing, budgets, canonical form, nested codecs, and
//! finally machine invariants, in that order. State no
//! [`Epochs`](super::super::Epochs) run can produce is reported as
//! [`InvalidState`](super::EpochLedgerDecodeError::InvalidState). A latch
//! is deliberately not checked against its confirmation round's
//! completeness, nor the adoption bit against the winner's own report
//! slot. Both residues are harmless under the machine's merge-monotone
//! folds and are recorded by the R-57 counterweight.

use super::state::SnapshotState;

/// The canonical epoch-ledger sibling selected by state capabilities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EpochLedgerWireVersion {
    /// The original lifecycle state.
    V1,
    /// Admission-bearing lifecycle state.
    V2,
    /// State with an explicit active family and reserved departure slots.
    V3,
    /// State with an explicit immutable protocol profile.
    V4,
    /// Recorded state with exact authenticated inactive-seat bounds.
    V5,
}

impl EpochLedgerWireVersion {
    /// Selects the sole canonical sibling for `state`.
    pub(super) fn for_state(state: &SnapshotState) -> Self {
        if matches!(state.profile, super::super::EpochProfile::Recorded) {
            Self::V5
        } else if eviction_content(state) || state.family != state.roster {
            Self::V3
        } else if recorded_content(state) {
            Self::V2
        } else {
            Self::V1
        }
    }

    /// Decodes this frame family's private version tag.
    pub(super) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0x01 => Some(Self::V1),
            0x02 => Some(Self::V2),
            0x03 => Some(Self::V3),
            0x04 => Some(Self::V4),
            0x05 => Some(Self::V5),
            _ => None,
        }
    }

    /// The leading wire tag.
    pub(super) const fn tag(self) -> u8 {
        match self {
            Self::V1 => 0x01,
            Self::V2 => 0x02,
            Self::V3 => 0x03,
            Self::V4 => 0x04,
            Self::V5 => 0x05,
        }
    }

    /// Whether admission slots and the arrival section ride.
    pub(super) const fn carries_recorded_membership(self) -> bool {
        !matches!(self, Self::V1)
    }

    /// Whether an explicit immutable protocol profile rides.
    pub(super) const fn carries_profile(self) -> bool {
        matches!(self, Self::V4 | Self::V5)
    }

    /// Whether the active family rides explicitly after the roster.
    pub(super) const fn carries_family(self) -> bool {
        matches!(self, Self::V3 | Self::V4 | Self::V5)
    }

    /// Whether recorded-departure slots ride.
    pub(super) const fn carries_departure_state(self) -> bool {
        matches!(self, Self::V3 | Self::V4 | Self::V5)
    }

    /// Whether exact inactive-seat departure rows follow the family.
    pub(super) const fn carries_departure_bounds(self) -> bool {
        matches!(self, Self::V5)
    }
}
/// One wire dot: `u32` station plus `u64` counter.
pub(super) const DOT_LEN: usize = 12;
/// The smallest nested `VersionVector` frame: version byte plus entry count.
pub(super) const VECTOR_MIN_LEN: usize = 5;
/// One sealed-record fixed minimum: address, two counts, and an empty vector.
pub(super) const SEALED_MIN_LEN: usize = 20 + 8 + 8 + VECTOR_MIN_LEN;

/// Whether any admission-bearing content requires at least version 2.
pub(super) fn recorded_content(state: &SnapshotState) -> bool {
    state.arrival.is_some()
        || state
            .lineage
            .iter()
            .any(|sealed| sealed.admission().is_some())
        || state.window.as_ref().is_some_and(|window| {
            window
                .candidates
                .values()
                .any(|declaration| declaration.admission().is_some())
        })
}

/// Whether any eviction-bearing content occupies the v3-shaped body.
pub(super) fn eviction_content(state: &SnapshotState) -> bool {
    state.departure.is_some()
        || state
            .lineage
            .iter()
            .any(|sealed| sealed.eviction().is_some())
        || state.window.as_ref().is_some_and(|window| {
            window
                .candidates
                .values()
                .any(|declaration| declaration.eviction().is_some())
        })
}
