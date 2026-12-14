//! Passive epoch-shadow outputs and instrumentation values.

extern crate alloc;

use alloc::vec::Vec;

use crate::metis::{Dot, Dotted, Metatheses, RefoundMap, Rhapsody};

use super::super::{EpochAddress, EpochBasis, SealedEpoch};
use super::EpochShadow;

/// Structural accounting for one open epoch shadow.
#[cfg(feature = "instrumentation")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct EpochShadowProfile {
    /// The carried old-world text plane.
    pub text: crate::metis::RhapsodyProfile,
    /// Station rows in the carried text context.
    pub text_context_stations: usize,
    /// Sparse entries in the carried text context.
    pub text_context_exceptions: usize,
    /// Surviving carried movement testimonies.
    pub testimonies: usize,
    /// Station rows in the carried movement context.
    pub movement_context_stations: usize,
    /// Sparse entries in the carried movement context.
    pub movement_context_exceptions: usize,
    /// Explicit old-to-new identities in the frozen translation map.
    pub mapped_dots: usize,
    /// Station ceilings in the frozen translation map.
    pub mapped_ceiling_stations: usize,
    /// Station live counts in the frozen translation map.
    pub mapped_live_stations: usize,
    /// The maintained old-world decision surface.
    pub recension: crate::metis::RecensionProfile,
    /// Cached projected identities, zero when the lazy projection is absent.
    pub projected_dots: usize,
    /// Allocated cached-projection slots.
    pub projected_capacity: usize,
}

/// A projection of the shadow's effective reading into the new identity plane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochProjection {
    epoch: EpochAddress,
    order: Vec<Dot>,
}

impl EpochProjection {
    pub(super) const fn new(epoch: EpochAddress, order: Vec<Dot>) -> Self {
        Self { epoch, order }
    }

    /// The winning declaration that names the projected epoch.
    #[must_use]
    pub const fn epoch(&self) -> EpochAddress {
        self.epoch
    }

    /// Effective visible order under the frozen identity map.
    #[must_use]
    pub fn order(&self) -> &[Dot] {
        &self.order
    }

    #[cfg(feature = "instrumentation")]
    pub(super) const fn capacity(&self) -> usize {
        self.order.capacity()
    }
}

/// The next generation's opening base pair and retired identity map.
#[derive(Debug)]
pub struct EpochConsignment {
    basis: EpochBasis,
    text: Dotted<Rhapsody>,
    moves: Dotted<Metatheses>,
    map: RefoundMap,
}

impl EpochConsignment {
    pub(super) fn new(
        text: Dotted<Rhapsody>,
        moves: Dotted<Metatheses>,
        map: RefoundMap,
        sealed: &SealedEpoch,
    ) -> Self {
        let basis = EpochBasis::accepted(sealed.clone(), &text.context().merge(moves.context()));
        Self {
            basis,
            text,
            moves,
            map,
        }
    }

    /// The opening frontier and exact record accepted by this consignment.
    #[must_use]
    pub const fn basis(&self) -> &EpochBasis {
        &self.basis
    }

    /// The next generation's opening text pair.
    #[must_use]
    pub const fn text(&self) -> &Dotted<Rhapsody> {
        &self.text
    }

    /// The empty movement pair under the translated window context.
    #[must_use]
    pub const fn moves(&self) -> &Dotted<Metatheses> {
        &self.moves
    }

    /// The retired map used to translate external references.
    #[must_use]
    pub const fn map(&self) -> &RefoundMap {
        &self.map
    }

    /// Surrenders the base pair and retired map.
    #[must_use]
    pub fn into_parts(self) -> (Dotted<Rhapsody>, Dotted<Metatheses>, RefoundMap) {
        (self.text, self.moves, self.map)
    }
}

// The constructor retains both bases; its authority is derived from their contexts.
#[allow(dead_code)]
pub(super) fn epoch_consignment_basis_extraction_root(
    text: Dotted<Rhapsody>,
    moves: Dotted<Metatheses>,
    map: RefoundMap,
    sealed: &SealedEpoch,
) -> EpochConsignment {
    EpochConsignment::new(text, moves, map, sealed)
}

/// The two products of one validated adopted stratum.
#[derive(Debug)]
pub struct EpochTransition {
    /// The next generation's pristine native opening plane.
    pub native: Rhapsody,
    /// The old window's judgment context.
    pub shadow: EpochShadow,
}

impl EpochTransition {
    pub(super) const fn new(native: Rhapsody, shadow: EpochShadow) -> Self {
        Self { native, shadow }
    }
}
