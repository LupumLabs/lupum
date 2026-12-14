extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use core::num::{NonZeroU64, NonZeroUsize};

use crate::metis::{CandidateContentCommitment, Dot, Stability, VersionVector};

use super::arrival::ArrivalRound;
use super::gate::EpochAddress;
use super::profile::EpochProfile;
use super::record::{Declaration, SealedEpoch};
use crate::metis::stability::UnknownStation;

/// Carrier-owned state attached to the machine's immutable protocol profile.
///
/// Candidate commitments are deliberately absent from Minerva's checkpoint
/// bytes. Their authenticated preimage includes carrier configuration and
/// lineage data outside this crate, so recorded rehydration rebinds them at
/// the trust boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ProfileState {
    CrashOnly,
    Recorded {
        candidates: BTreeMap<EpochAddress, CandidateContentCommitment>,
    },
}

impl ProfileState {
    pub(super) const fn kind(&self) -> EpochProfile {
        match self {
            Self::CrashOnly => EpochProfile::CrashOnly,
            Self::Recorded { .. } => EpochProfile::Recorded,
        }
    }

    pub(super) fn bind(&mut self, address: EpochAddress, content: CandidateContentCommitment) {
        let Self::Recorded { candidates } = self else {
            unreachable!("profile checked before binding candidate content");
        };
        let _ = candidates.insert(address, content);
    }

    pub(super) fn content(&self, address: EpochAddress) -> Option<CandidateContentCommitment> {
        match self {
            Self::CrashOnly => None,
            Self::Recorded { candidates } => candidates.get(&address).copied(),
        }
    }

    pub(super) fn remove(&mut self, address: EpochAddress) {
        if let Self::Recorded { candidates } = self {
            let _ = candidates.remove(&address);
        }
    }

    pub(super) fn clear_candidates(&mut self) {
        if let Self::Recorded { candidates } = self {
            candidates.clear();
        }
    }
}

/// One watermark round's per-member report slots: `None` until the member's
/// first report, folded by join thereafter. Duplicated, reordered, or stale
/// reports absorb. Completion means every slot reported; the round's join is
/// only read then.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Round {
    pub(super) reports: BTreeMap<u32, Option<VersionVector>>,
}

impl Round {
    pub(super) fn over(family: &BTreeSet<u32>) -> Self {
        Self {
            reports: family.iter().map(|&station| (station, None)).collect(),
        }
    }

    #[allow(clippy::option_if_let_else)]
    pub(super) fn fold(
        &mut self,
        station: u32,
        report: &VersionVector,
    ) -> Result<(), UnknownStation> {
        let Some(slot) = self.reports.get_mut(&station) else {
            return Err(UnknownStation { station });
        };
        let folded = match slot.take() {
            Some(held) => held.merge(report),
            None => report.clone(),
        };
        *slot = Some(folded);
        Ok(())
    }

    /// The join of every member's report, or `None` while any is silent. A
    /// late or repeated report can only raise the bar the watermark must
    /// clear, never lower it.
    ///
    /// Ranges over the active family captured when the window opened. A member
    /// the caller merely abandoned ([`Stability::abandon`]) remains in that
    /// round, and its silence still freezes progress. Membership changes never
    /// rewrite an open round.
    ///
    /// The current recorded departure substitutes its agreed coordinate.
    /// Earlier departures come from `carried`, which the owning [`Epochs`]
    /// derives from retained lineage rather than caller-supplied tracker state.
    #[allow(clippy::question_mark)]
    pub(super) fn join_when_complete(
        &self,
        stability: &Stability,
        profile: EpochProfile,
        substitution: Option<super::RecordedEviction>,
        carried: &VersionVector,
    ) -> Option<VersionVector> {
        let mut join = VersionVector::new();
        for (&station, slot) in &self.reports {
            match profile {
                EpochProfile::CrashOnly => {
                    if let Some(bound) = stability.attested(station) {
                        join.observe(station, bound);
                        continue;
                    }
                }
                EpochProfile::Recorded => {
                    if let Some(eviction) = substitution
                        && eviction.station() == station
                    {
                        join.observe(station, eviction.bound());
                        continue;
                    }
                }
            }
            let Some(report) = slot.as_ref() else {
                return None;
            };
            join = join.merge(report);
        }
        if profile == EpochProfile::Recorded {
            join = join.merge(carried);
        }
        Some(join)
    }
}

/// Keeps a declaration and its adoption state inseparable.
#[derive(Clone, Debug, PartialEq, Eq)]
struct CandidateState {
    declaration: Declaration,
    adoptions: Round,
}

/// Couples each candidate with its address and adoption round.
/// The map is private so every key is derived from its declaration and every
/// candidate is born with exactly one adoption round. Removal consumes both;
/// loser-addressed reports remain quarantined in their paired entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Candidates {
    by_address: BTreeMap<EpochAddress, CandidateState>,
}

impl Candidates {
    pub(super) const fn new() -> Self {
        Self {
            by_address: BTreeMap::new(),
        }
    }

    pub(super) fn one(declaration: Declaration, adoptions: Round) -> Self {
        let mut candidates = Self::new();
        candidates.insert(declaration, adoptions);
        candidates
    }

    pub(super) fn insert(&mut self, declaration: Declaration, adoptions: Round) {
        let address = declaration.address();
        let _ = self.by_address.insert(
            address,
            CandidateState {
                declaration,
                adoptions,
            },
        );
    }

    pub(super) fn remove(&mut self, address: &EpochAddress) {
        let _ = self.by_address.remove(address);
    }

    pub(super) fn contains(&self, address: &EpochAddress) -> bool {
        self.by_address.contains_key(address)
    }

    pub(super) fn get(&self, address: &EpochAddress) -> Option<&Declaration> {
        self.by_address
            .get(address)
            .map(|candidate| &candidate.declaration)
    }

    pub(super) fn adoption_round(&self, address: &EpochAddress) -> Option<&Round> {
        self.by_address
            .get(address)
            .map(|candidate| &candidate.adoptions)
    }

    #[allow(
        clippy::question_mark,
        reason = "the explicit branch is required by the pinned extraction backend"
    )]
    pub(super) fn fold_adoption(
        &mut self,
        address: &EpochAddress,
        station: u32,
        report: &VersionVector,
    ) -> Option<Result<(), UnknownStation>> {
        let Some(candidate) = self.by_address.get_mut(address) else {
            return None;
        };
        Some(candidate.adoptions.fold(station, report))
    }

    pub(super) fn len(&self) -> usize {
        self.by_address.len()
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &EpochAddress> {
        self.by_address.keys()
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &Declaration> {
        self.by_address
            .values()
            .map(|candidate| &candidate.declaration)
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = (&EpochAddress, &Declaration, &Round)> {
        self.by_address
            .iter()
            .map(|(address, candidate)| (address, &candidate.declaration, &candidate.adoptions))
    }

    pub(super) fn adoption_rounds(&self) -> impl Iterator<Item = &Round> {
        self.by_address
            .values()
            .map(|candidate| &candidate.adoptions)
    }

    /// Selects the deterministic maximum and binds the declaration itself
    /// into the latch. No address-only winner can be constructed.
    #[allow(
        clippy::manual_map,
        reason = "the explicit branch is required by the pinned extraction backend"
    )]
    pub(super) fn winner(&self) -> Option<LatchedWinner> {
        let mut winner: Option<((crate::kairos::Kairos, Dot), Declaration)> = None;
        for candidate in self.by_address.values() {
            let key = candidate.declaration.key();
            match winner {
                Some((best, _)) if best >= key => {}
                _ => winner = Some((key, candidate.declaration.clone())),
            }
        }
        match winner {
            Some((_, declaration)) => Some(LatchedWinner(declaration)),
            None => None,
        }
    }
}

/// A winner selected from a [`Candidates`] registry.
///
/// Owning the declaration makes candidate membership and address agreement
/// part of the latch value. Snapshot decoding can mint one only by rerunning
/// the same deterministic selection and matching its encoded address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LatchedWinner(Declaration);

impl LatchedWinner {
    pub(super) const fn address(&self) -> EpochAddress {
        self.0.address()
    }

    pub(super) const fn declaration(&self) -> &Declaration {
        &self.0
    }
}

/// The open window: the candidate set, the two report rounds, and the winner
/// latch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Window {
    pub(super) candidates: Candidates,
    /// Every declaration dot this window accepted, displaced ones included:
    /// the generation's protocol-plane event ledger. A displaced dot still
    /// raised floors, so omitting it here makes the consignment's sealed-join
    /// coverage unsatisfiable.
    pub(super) protocol: BTreeSet<Dot>,
    pub(super) confirmations: Round,
    /// The recorded profile's declared substitution input, fixed at the
    /// first candidate entry and identical across every accepted candidate.
    pub(super) substitution: Option<super::RecordedEviction>,
    /// Fixed only after confirmation completeness is covered by the witnessed
    /// watermark. `None` means this has not yet been observed locally.
    /// Its declaration remains the authority source for later folds.
    /// Once present, it is never cleared or replaced. This is the local R5
    /// irrevocability state.
    pub(super) fixed: Option<LatchedWinner>,
    /// Whether this replica has adopted and reported its own adoption.
    pub(super) adopted: bool,
}

/// One replica's epoch lifecycle record: the declaration door, the two
/// report rounds over the caller's [`Stability`] witness, the seal, and the
/// retained lineage.
///
/// Mechanism, not policy. The machine refuses what the witness cannot license
/// and settles what the rounds prove. The caller decides when to declare, how
/// declarations travel, and who is on the roster. Construction initializes
/// the current generation's roster. Only an admission-bearing seal widens it
/// (PRD 0028 R1). After a widening seal, rebuild the caller's tracker from the
/// record just sealed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Epochs {
    /// Fixed at construction or trusted rehydration. No lifecycle door can
    /// switch report or departure semantics mid-window.
    pub(super) profile: ProfileState,
    /// Permanent occupied seats. Admissions widen this set; departures never
    /// remove from it.
    pub(super) roster: BTreeSet<u32>,
    /// Active members whose words lifecycle rounds consume.
    pub(super) family: BTreeSet<u32>,
    pub(super) horizon: NonZeroUsize,
    /// The next window's lineage generation, advanced only at seal. The
    /// lineage starts at one and only rises, so the one-based law rides the
    /// type and no address door re-proves it (ruling R-91).
    pub(super) generation: NonZeroU64,
    pub(super) window: Option<Window>,
    /// Sealed epochs, oldest first, at most `horizon` retained.
    pub(super) lineage: VecDeque<SealedEpoch>,
    /// The open arrival round, or `None` (PRD 0028 R2/R3). Opened before a
    /// boundary's window, read by `declare` for the tagging license and by
    /// `adopt` for assent, and ended by every seal: consumed when the record
    /// carries its boundary, superseded otherwise.
    pub(super) arrival: Option<ArrivalRound>,
    /// The recorded profile's durable departure round. Crash-only machines
    /// keep this absent and continue to use tracker attestations.
    pub(super) departure: Option<crate::metis::Departure>,
}

// Selects the registry's sole insertion boundary for source-to-model
// extraction. The key and paired round are observed through the result.
#[allow(dead_code)]
pub(super) fn candidate_registry_extraction_root(
    declaration: Declaration,
    adoptions: Round,
) -> Candidates {
    Candidates::one(declaration, adoptions)
}

// Selects the registry's removal boundary for source-to-model extraction.
// Removal consumes the key and its paired candidate state together.
#[allow(dead_code)]
pub(super) fn candidate_registry_remove_extraction_root(
    mut candidates: Candidates,
    address: EpochAddress,
) -> Candidates {
    candidates.remove(&address);
    candidates
}

// Selects the public adoption path and returns its state transition for
// source-to-model extraction.
#[allow(dead_code)]
pub(super) fn epoch_adopt_extraction_root(
    mut epochs: Epochs,
    station: u32,
    own_counter: u64,
    stability: &Stability,
) -> (
    Result<super::record::Adopted, super::error::EpochRefusal>,
    Epochs,
) {
    let result = epochs.adopt(station, own_counter, stability);
    (result, epochs)
}
