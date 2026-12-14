//! Native-epoch holdback behind the adoption witness.

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::num::{NonZeroU64, NonZeroUsize};

use crate::metis::dot::Dot;
use crate::metis::{Adopted, EpochRefusal, Epochs, Gate, Ideal, Stability};

/// A durable epoch identity: lineage generation plus winning declaration dot.
///
/// The generation prevents a declaration tuple reused after horizon eviction
/// from aliasing traffic for the retired epoch. Both parts carry their own
/// laws on the type: the generation is one-based and the declaration is a
/// [`Dot`] (ruling R-91), so a held address never re-proves either.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EpochAddress {
    generation: NonZeroU64,
    declaration: Dot,
}

impl EpochAddress {
    pub(super) const fn new(generation: NonZeroU64, declaration: Dot) -> Self {
        Self {
            generation,
            declaration,
        }
    }

    /// The monotonically increasing lineage generation.
    #[must_use]
    pub const fn generation(self) -> u64 {
        self.generation.get()
    }

    /// The declaration's causal identity within its parent epoch.
    #[must_use]
    pub const fn declaration(self) -> Dot {
        self.declaration
    }

    /// Rehydrates a durable or wire address after validating its identity
    /// parts.
    ///
    /// The epoch machine starts lineage at generation one and declarations
    /// are dots, whose counters are one-based. Keeping this check on the
    /// nominal type prevents each consumer codec from reconstructing those
    /// invariants. The refusals are exactly the codec contract's two
    /// (R-8): station zero remains a decodable station id, and its refusal
    /// stays the consumer's authenticated-boundary law (ruling R-91).
    ///
    /// # Errors
    ///
    /// [`InvalidEpochAddress`] when `generation` is zero or `declaration`
    /// carries Minerva's non-dot counter.
    pub const fn try_from_parts(
        generation: u64,
        declaration: (u32, u64),
    ) -> Result<Self, InvalidEpochAddress> {
        let Some(generation) = NonZeroU64::new(generation) else {
            return Err(InvalidEpochAddress::ZeroGeneration);
        };
        match Dot::from_parts(declaration.0, declaration.1) {
            Ok(declaration) => Ok(Self {
                generation,
                declaration,
            }),
            Err(_) => Err(InvalidEpochAddress::ZeroDeclarationCounter {
                station: declaration.0,
            }),
        }
    }
}

impl core::fmt::Display for EpochAddress {
    /// Prints the address triple: `(generation, station, counter)` --- the
    /// raw-parts spelling from before the S346 re-typing. Refusal evidence
    /// formats the derived `Debug`; this is the compact human spelling.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "({}, {}, {})",
            self.generation,
            self.declaration.station(),
            self.declaration.counter()
        )
    }
}

/// A decoded epoch address does not name a possible lineage declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEpochAddress {
    /// Epoch lineage starts at generation one.
    #[error("epoch generation zero is invalid")]
    ZeroGeneration,
    /// A declaration is a dot and therefore has a nonzero counter.
    #[error("epoch declaration at station {station} has the non-dot counter zero")]
    ZeroDeclarationCounter {
        /// Station attached to the malformed declaration.
        station: u32,
    },
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn durable_address_parts_rehydrate_only_when_generation_and_counter_are_nonzero() {
        let address = EpochAddress::try_from_parts(7, (3, 11)).unwrap();
        assert_eq!(address.generation(), 7);
        assert_eq!(address.declaration(), Dot::from_parts(3, 11).unwrap());
        assert_eq!(
            EpochAddress::try_from_parts(0, (3, 11)),
            Err(InvalidEpochAddress::ZeroGeneration)
        );
        assert_eq!(
            EpochAddress::try_from_parts(7, (3, 0)),
            Err(InvalidEpochAddress::ZeroDeclarationCounter { station: 3 })
        );
        // Station zero stays a decodable station id: the nonzero-station
        // rule is the consumer's boundary law, not this type's (R-91).
        let wide = EpochAddress::try_from_parts(7, (0, 1)).unwrap();
        assert_eq!(wide.declaration().station(), 0);
    }

    proptest! {
        #[test]
        fn durable_address_rehydration_matches_its_coordinate_invariants(
            generation: u64,
            station: u32,
            counter: u64,
        ) {
            match EpochAddress::try_from_parts(generation, (station, counter)) {
                Err(InvalidEpochAddress::ZeroGeneration) => {
                    prop_assert_eq!(generation, 0);
                }
                Err(InvalidEpochAddress::ZeroDeclarationCounter { station: refused }) => {
                    prop_assert_ne!(generation, 0);
                    prop_assert_eq!(counter, 0);
                    prop_assert_eq!(refused, station);
                }
                Ok(address) => {
                    prop_assert_ne!(generation, 0);
                    prop_assert_ne!(counter, 0);
                    prop_assert_eq!(address.generation(), generation);
                    prop_assert_eq!(address.declaration().station(), station);
                    prop_assert_eq!(address.declaration().counter(), counter);
                }
            }
        }
    }
}

/// Holds native traffic until this replica adopts its declaration.
///
/// One buffer spans one transition. Before adoption every event waits;
/// after adoption events for the winner release and every competing address
/// is terminally stale. Reusing a buffer for another transition is therefore
/// deliberately impossible.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EpochGate;

/// Adoption attempted on a buffer already fixed to another declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("epoch buffer already adopted {adopted:?}; cannot adopt {requested:?}")]
pub struct EpochAdoptionMismatch {
    /// The declaration already fixed in the buffer.
    pub adopted: EpochAddress,
    /// The competing declaration the caller attempted to adopt.
    pub requested: EpochAddress,
}

impl Gate for EpochGate {
    type Dep = EpochAddress;
    type Progress = Option<EpochAddress>;

    #[allow(
        clippy::option_if_let_else,
        reason = "keeps the extraction contact free of Option higher-order externals"
    )]
    fn deliverable(progress: &Self::Progress, _sender: u32, dep: &Self::Dep) -> bool {
        match progress {
            Some(adopted) => adopted == dep,
            None => false,
        }
    }

    fn advance(progress: &mut Self::Progress, _sender: u32, dep: &Self::Dep) {
        if progress.is_none() {
            *progress = Some(*dep);
        }
    }

    #[allow(
        clippy::option_if_let_else,
        reason = "keeps the extraction contact free of Option higher-order externals"
    )]
    fn stale(progress: &Self::Progress, _sender: u32, dep: &Self::Dep) -> bool {
        match progress {
            Some(adopted) => adopted != dep,
            None => false,
        }
    }
}

fn validate_epoch_adoption(
    progress: Option<EpochAddress>,
    adopted: &Adopted,
) -> Result<EpochAddress, EpochAdoptionMismatch> {
    let requested = adopted.address();
    if let Some(adopted) = progress
        && adopted != requested
    {
        return Err(EpochAdoptionMismatch { adopted, requested });
    }
    Ok(requested)
}

// Source-selected contact for the capability-bearing latch policy. The root
// deliberately excludes Ideal's pending-event pruning and payload drops.
#[allow(dead_code)]
pub(super) fn epoch_latch_policy_extraction_root(
    mut progress: Option<EpochAddress>,
    adopted: &Adopted,
    dep: EpochAddress,
) -> (
    Result<(), EpochAdoptionMismatch>,
    Option<EpochAddress>,
    bool,
    bool,
) {
    let result = match validate_epoch_adoption(progress, adopted) {
        Ok(requested) => {
            EpochGate::advance(&mut progress, requested.declaration().station(), &requested);
            Ok(())
        }
        Err(error) => Err(error),
    };
    (
        result,
        progress,
        EpochGate::deliverable(&progress, dep.declaration().station(), &dep),
        EpochGate::stale(&progress, dep.declaration().station(), &dep),
    )
}

// Source-selected contact for public adoption and pending-event pruning. The
// generic payload remains opaque, and returning the buffer exposes the actual
// retained sequence without adding an observation helper.
#[allow(dead_code)]
pub(super) fn epoch_adoption_pruning_extraction_root<T>(
    mut ideal: Ideal<T, EpochGate>,
    adopted: &Adopted,
) -> (Result<(), EpochAdoptionMismatch>, Ideal<T, EpochGate>) {
    let result = ideal.adopt_epoch(adopted);
    (result, ideal)
}

// Source-selected contact for the durable address rehydration door.
#[allow(dead_code)]
pub(super) const fn epoch_address_parts_extraction_root(
    generation: u64,
    station: u32,
    counter: u64,
) -> Result<EpochAddress, InvalidEpochAddress> {
    EpochAddress::try_from_parts(generation, (station, counter))
}

type EpochLatchObservation = (
    Result<(), EpochAdoptionMismatch>,
    Option<EpochAddress>,
    bool,
    bool,
);
type EpochPruningObservation<T> = (Result<(), EpochAdoptionMismatch>, Ideal<T, EpochGate>);
type EpochAddressObservation = Result<EpochAddress, InvalidEpochAddress>;
type EpochAdoptObservation = (Result<Adopted, EpochRefusal>, Epochs);
type EpochRehydrateObservation = Result<Epochs, super::EpochLedgerRehydrateError>;

// Selects the eight Epoch assurance contacts into one generated module. Each child
// remains the theorem root; this function only defines the extraction graph.
#[allow(dead_code, clippy::too_many_arguments)]
pub(super) fn epoch_extraction_root<T>(
    progress: Option<EpochAddress>,
    ideal: Ideal<T, EpochGate>,
    adopted: &Adopted,
    dep: EpochAddress,
    generation: u64,
    station: u32,
    counter: u64,
    epochs: Epochs,
    adopting_station: u32,
    own_counter: u64,
    stability: &Stability,
    declaration: super::Declaration,
    adoptions: super::Round,
    candidates: super::Candidates,
    removed: EpochAddress,
    snapshot: &super::EpochLedgerSnapshot,
    configured_roster: &BTreeSet<u32>,
    configured_horizon: NonZeroUsize,
    assembled_candidates: super::Candidates,
    assembled_protocol: BTreeSet<Dot>,
    assembled_confirmations: super::Round,
    assembled_fixed: Option<super::LatchedWinner>,
    assembled_adopted: bool,
    snapshot_generation: NonZeroU64,
    snapshot_roster: BTreeSet<u32>,
    snapshot_family: BTreeSet<u32>,
    snapshot_horizon: u64,
    snapshot_lineage: Vec<super::SealedEpoch>,
    snapshot_arrival: Option<super::arrival::ArrivalRound>,
) -> (
    EpochLatchObservation,
    EpochPruningObservation<T>,
    EpochAddressObservation,
    EpochAdoptObservation,
    super::Candidates,
    super::Candidates,
    EpochRehydrateObservation,
    super::EpochLedgerSnapshot,
) {
    (
        epoch_latch_policy_extraction_root(progress, adopted, dep),
        epoch_adoption_pruning_extraction_root(ideal, adopted),
        epoch_address_parts_extraction_root(generation, station, counter),
        super::state::epoch_adopt_extraction_root(epochs, adopting_station, own_counter, stability),
        super::state::candidate_registry_extraction_root(declaration, adoptions),
        super::state::candidate_registry_remove_extraction_root(candidates, removed),
        Epochs::rehydrate_checked(
            snapshot,
            configured_roster,
            configured_horizon,
            super::ProfileState::CrashOnly,
        ),
        super::snapshot::decode::snapshot_assembly_extraction_root(
            assembled_candidates,
            assembled_protocol,
            assembled_confirmations,
            assembled_fixed,
            assembled_adopted,
            snapshot_generation,
            snapshot_roster,
            snapshot_family,
            snapshot_horizon,
            snapshot_lineage,
            snapshot_arrival,
        ),
    )
}

impl<T> Ideal<T, EpochGate> {
    /// Opens this one-transition buffer for the fixed winning declaration.
    ///
    /// Idempotent for the same declaration. A competing declaration is a
    /// typed refusal and cannot replace the monotone adoption witness.
    ///
    /// # Errors
    ///
    /// Returns [`EpochAdoptionMismatch`] when this buffer already adopted a
    /// different declaration.
    pub fn adopt_epoch(&mut self, adopted: &Adopted) -> Result<(), EpochAdoptionMismatch> {
        let requested = validate_epoch_adoption(*self.progress(), adopted)?;
        self.advance_progress(requested.declaration().station(), &requested);
        Ok(())
    }
}
