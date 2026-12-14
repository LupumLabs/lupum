//! The bootstrap admission door (S292): verified lineage proof to
//! recognizer horizon.
//!
//! The lifecycle machine has two restore doors with two distinct trust
//! postures. [`Epochs::rehydrate_crash_only`] and
//! [`Epochs::rehydrate_recorded`] install a
//! *trusted local checkpoint*: the caller vouches for its own storage,
//! and the whole machine state rides, open window and all.
//! [`Epochs::bootstrap`] is the peer-evidence door: a joiner holds
//! sealed records that are *verified peer claims*, checked against an
//! authenticated checkpoint certificate in the consumer's layer, and
//! needs the duplicate-recognizer horizon those records spell without
//! ever holding the fleet's live authority. The door installs exactly
//! the recognizer state (the retained lineage and the next window
//! generation) and nothing else: no open window, no latched winner, no
//! adoption bit, and never the affine
//! [`Adopted`](super::Adopted) witness, which stays live-only and must
//! be re-earned through [`adopt`](super::Epochs::adopt) against current
//! stability evidence.
//!
//! # What the door re-proves
//!
//! A [`SealRecord`](super::SealRecord) decode is structural (framing,
//! canonical form, addresses), deliberately not semantic: the S273 rule
//! keeps decoded values report records, and every lifecycle invariant is
//! re-proven at the door that installs them. This door re-proves exactly
//! the machine invariants the epoch-ledger codec re-proves for its own
//! sealed entries (the refuse-impossible-combinations duty, stated once
//! there and mirrored here): every candidate and ledger dot is minted by
//! the active family, the winner is among its candidates, and the ledger is
//! covered by the sealed join, plus two checks the ledger codec never
//! needed: generation homogeneity of the candidate set (the seal frame
//! spells candidates as full addresses, so a crafted frame can claim a
//! foreign generation the machine could never retire), and permanent-roster
//! containment of the sealed join's support (adoption coordinates are
//! family-keyed, while retained lineage preserves departure coordinates for
//! inactive seats; but
//! [`recognize`](super::Epochs::recognize) grants the duplicate verdict
//! off the join alone, so an installed foreign entry would absorb
//! inactive traffic). Entry
//! consecutiveness is not re-proven: it is
//! [`LineageProofRecord`](super::LineageProofRecord)'s own construction
//! invariant, held by both of that type's doors. Candidate membership in
//! the ledger is deliberately *not* required, matching the ledger codec:
//! an adoption report's own-counter is caller data the machine records
//! without proof, so honest machines can seal states where a candidate
//! outruns the canonicalized ledger.

extern crate alloc;

use alloc::collections::{BTreeMap, VecDeque};
use core::num::{NonZeroU64, NonZeroUsize};

use super::eviction::SealedMembership;
use super::{Epochs, SealedEpoch, VerifiedRetainedGround};
use crate::metis::dot::Dot;

/// The bootstrap door's typed refusals, each naming its evidence.
///
/// Every variant is a state no honest fleet's exported proof can carry,
/// so a refusal here is a verification-layer failure or a hostile
/// frame, never a repair case.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EpochBootstrapError {
    /// A narrowed family or retained eviction requires the recorded profile.
    #[error("retained eviction or narrowed active family requires the recorded epoch profile")]
    RecordedProfileRequired,
    /// A retained seal's immutable profile differs from the selected door.
    #[error("sealed generation {generation}: profile is {found:?}, expected {expected:?}")]
    SealProfileMismatch {
        /// The selected bootstrap profile.
        expected: super::EpochProfile,
        /// The seal's encoded profile.
        found: super::EpochProfile,
        /// The conflicting generation.
        generation: u64,
    },
    /// The proof retains more generations than the caller's declared
    /// horizon. Trimming to the newest suffix is the caller's visible
    /// act (the generation link to its carried state runs through the
    /// newest entry), never a silent truncation here.
    #[error(
        "bootstrap proof retains {generations} generations, past the declared horizon {horizon}"
    )]
    HorizonExceeded {
        /// The proof's retained generation count.
        generations: usize,
        /// The caller's declared retention horizon.
        horizon: usize,
    },
    /// The newest sealed generation sits at or directly below the
    /// integer ceiling, so no *sealable* next window generation exists:
    /// a wrapped successor would alias, and a window at `u64::MAX`
    /// itself can never seal
    /// ([`try_seal`](super::Epochs::try_seal)'s terminal refusal), so
    /// admitting it would hand the joiner a wedge. Checked rather than
    /// saturated (the ledger codec's posture for the same arithmetic).
    #[error("bootstrap proof ends at the generation ceiling: no next window generation exists")]
    CeilingGeneration,
    /// A retained candidate address claims a generation other than its
    /// seal's: one window seals one generation, so its candidates share
    /// the winner's.
    #[error("sealed generation {generation}: candidate claims foreign generation {found}")]
    CandidateOutsideGeneration {
        /// The seal's winner generation.
        generation: u64,
        /// The foreign generation the candidate address claims.
        found: u64,
    },
    /// A retained candidate or ledger dot names a station outside that
    /// generation's active family.
    #[error("sealed generation {generation}: station {station} is outside the active family")]
    StationOutsideFamily {
        /// The seal's winner generation.
        generation: u64,
        /// The inactive station.
        station: u32,
    },
    /// A sealed-join entry names a station outside the permanent roster.
    #[error("sealed generation {generation}: station {station} is outside the permanent roster")]
    StationOutsideRoster {
        /// The seal's generation.
        generation: u64,
        /// The unallocated station.
        station: u32,
    },
    /// The seal's winner address is not among its own retired
    /// candidates: the seal retains the winner as a candidate, and a
    /// recognizer missing it could not absorb the winning declaration's
    /// own replay.
    #[error("sealed generation {generation}: winner {winner} is not among its candidates")]
    WinnerNotCandidate {
        /// The seal's winner generation.
        generation: u64,
        /// The winner's declaration dot.
        winner: Dot,
    },
    /// A ledger dot rides above the sealed join. The seal canonicalizes
    /// its ledger against the join (nothing above it was delivered
    /// everywhere), so an uncovered ledger dot is a claim no seal can
    /// make.
    #[error("sealed generation {generation}: ledger dot {dot} is above the sealed join")]
    UncoveredLedgerDot {
        /// The seal's winner generation.
        generation: u64,
        /// The uncovered ledger dot.
        dot: Dot,
    },
    /// A retained admission's base is not the entry's own predecessor:
    /// a boundary rides exactly the record sealed one past its base
    /// (PRD 0028 R1), so any other base is a claim no seal can make.
    #[error("sealed generation {generation}: the admission base is not the predecessor")]
    AdmissionBaseMismatch {
        /// The admission-bearing generation.
        generation: u64,
    },
    /// A retained admission's joiner is already a member at that
    /// generation --- admitted earlier, or a founding member --- which
    /// the live doors refuse before any seal could retain it.
    #[error("sealed generation {generation}: joiner {station} is already a member")]
    AdmissionAlreadyMember {
        /// The admission-bearing generation.
        generation: u64,
        /// The twice-admitted or founding-member joiner.
        station: u32,
    },
    /// A retained eviction names a station outside that generation's family.
    #[error(
        "sealed generation {generation}: evicted station {station} is outside the active family"
    )]
    EvictionOutsideFamily {
        /// The eviction-bearing generation.
        generation: u64,
        /// The station named by the record.
        station: u32,
    },
    /// A retained eviction would leave no active member.
    #[error("sealed generation {generation}: station {station} is the last active member")]
    EvictionLastSurvivor {
        /// The eviction-bearing generation.
        generation: u64,
        /// The sole active station.
        station: u32,
    },
    /// The recorded bound disagrees with the seal's coordinate for the evictee.
    #[error(
        "sealed generation {generation}: station {station} has sealed coordinate {sealed}, not recorded bound {recorded}"
    )]
    EvictionBoundMismatch {
        /// The eviction-bearing generation.
        generation: u64,
        /// The evicted station.
        station: u32,
        /// The coordinate retained by the sealed join.
        sealed: u64,
        /// The coordinate carried by the eviction record.
        recorded: u64,
    },
    /// The oldest seal disagrees with its ground, or a retired coordinate increases.
    #[error(
        "sealed generation {generation}: carried departure {station} has {sealed}, expected {expected}"
    )]
    CarriedDepartureMismatch {
        /// The generation whose carried join disagrees.
        generation: u64,
        /// The previously departed station.
        station: u32,
        /// The coordinate in this seal.
        sealed: u64,
        /// The exact oldest-plane bound or the preceding plane's upper bound.
        expected: u64,
    },
}

/// One retained entry's containment proof, against the roster of that
/// entry's own generation: candidate homogeneity and active membership, the
/// winner among its candidates, ledger dots minted inside and covered by
/// the join, and the join's support inside its profile-owned membership
/// scope: active family for crash-only, permanent roster for recorded. The
/// support clause keeps `recognize` from absorbing foreign traffic because it
/// grants the duplicate verdict off `sealed_join.get(dot.station())` alone. A
/// zero-counter member is lawfully absent, so the reverse containment is
/// deliberately not required.
fn verify_entry_containment(
    seal: &super::wire::SealRecord,
    winner: super::gate::EpochAddress,
    generation: u64,
    roster: &alloc::collections::BTreeSet<u32>,
    family: &alloc::collections::BTreeSet<u32>,
    recorded: bool,
) -> Result<(), EpochBootstrapError> {
    for candidate in seal.candidates() {
        if candidate.generation() != generation {
            return Err(EpochBootstrapError::CandidateOutsideGeneration {
                generation,
                found: candidate.generation(),
            });
        }
        if !family.contains(&candidate.declaration().station()) {
            return Err(EpochBootstrapError::StationOutsideFamily {
                generation,
                station: candidate.declaration().station(),
            });
        }
    }
    if !seal.candidates().any(|candidate| candidate == winner) {
        return Err(EpochBootstrapError::WinnerNotCandidate {
            generation,
            winner: winner.declaration(),
        });
    }
    for dot in seal.declaration_dots() {
        if !family.contains(&dot.station()) {
            return Err(EpochBootstrapError::StationOutsideFamily {
                generation,
                station: dot.station(),
            });
        }
        if dot.counter() > seal.sealed_join().get(dot.station()) {
            return Err(EpochBootstrapError::UncoveredLedgerDot { generation, dot });
        }
    }
    let join_scope = if recorded { roster } else { family };
    if let Some((station, _)) = seal
        .sealed_join()
        .iter()
        .find(|(station, _)| !join_scope.contains(station))
    {
        return Err(if recorded {
            EpochBootstrapError::StationOutsideRoster {
                generation,
                station,
            }
        } else {
            EpochBootstrapError::StationOutsideFamily {
                generation,
                station,
            }
        });
    }
    Ok(())
}

impl Epochs {
    /// Constructs a joiner's lifecycle machine from a verified lineage
    /// proof: the recognizer horizon installed, the authority left
    /// where it lives.
    ///
    /// `ground` binds the oldest retained generation's permanent roster,
    /// active family, and inactive-seat bounds to this exact proof. Retained admissions evolve both
    /// sets forward, so the machine derives its current membership rather than
    /// accepting current configuration. The consumer authenticates the claim
    /// before minting [`VerifiedRetainedGround`]; this door owns only the total
    /// membership fold and lifecycle invariants. `horizon` remains caller
    /// configuration. The entries install oldest first and the next window
    /// opens at the newest seal's successor. That matches the kind-9 law: the
    /// carried state directly succeeds the proof. The
    /// returned machine holds no window, no latched winner, and no adoption:
    /// old-addressed traffic answers through [`recognize`](Self::recognize)
    /// and the report doors identically to a machine that lived through the
    /// sealed generations, and native authority is re-earned through the
    /// ordinary rounds.
    ///
    /// # Errors
    ///
    /// The [`EpochBootstrapError`] vocabulary: the horizon overrun, generation
    /// ceiling, and per-entry machine-invariant refusals. The verified ground
    /// remains available to the caller on refusal.
    pub fn bootstrap(
        ground: &VerifiedRetainedGround,
        horizon: NonZeroUsize,
    ) -> Result<Self, EpochBootstrapError> {
        Self::bootstrap_with_profile(ground, horizon, super::EpochProfile::CrashOnly)
    }

    /// Constructs a recorded-profile joiner from verified retained ground.
    ///
    /// Each seal retains its own closing-plane coordinates. Inactive coordinates
    /// may decrease under refoundation but cannot increase. Before opening a
    /// successor window, the caller must also obtain an [`super::EpochBasis`]
    /// from the actual restored document base and the exact newest record.
    ///
    /// # Errors
    ///
    /// Returns the same structural and horizon refusals as [`Self::bootstrap`].
    pub fn bootstrap_recorded(
        ground: &VerifiedRetainedGround,
        horizon: NonZeroUsize,
    ) -> Result<Self, EpochBootstrapError> {
        Self::bootstrap_with_profile(ground, horizon, super::EpochProfile::Recorded)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "the oldest-to-newest membership and lineage fold is one invariant"
    )]
    fn bootstrap_with_profile(
        ground: &VerifiedRetainedGround,
        horizon: NonZeroUsize,
        profile: super::EpochProfile,
    ) -> Result<Self, EpochBootstrapError> {
        let proof = ground.proof();
        let recorded = profile == super::EpochProfile::Recorded;
        if !recorded
            && (ground.family_set() != ground.roster_set()
                || proof
                    .entries()
                    .iter()
                    .any(|entry| entry.seal().eviction().is_some()))
        {
            return Err(EpochBootstrapError::RecordedProfileRequired);
        }
        if proof.len() > horizon.get() {
            return Err(EpochBootstrapError::HorizonExceeded {
                generations: proof.len(),
                horizon: horizon.get(),
            });
        }
        // The next window generation must itself be sealable: a window at
        // the `u64::MAX` ceiling can never seal (`try_seal`'s terminal
        // refusal, because its successor would alias its generation), so a
        // proof that would open one refuses here instead of wedging the
        // joiner (the review-round finding).
        // The successor of a one-based generation is one-based, so the
        // `NonZeroU64` step adds no refusal (ruling R-91).
        let Some(generation) = ground
            .newest()
            .generation()
            .checked_add(1)
            .filter(|&next| next < u64::MAX)
            .and_then(NonZeroU64::new)
        else {
            return Err(EpochBootstrapError::CeilingGeneration);
        };
        // Each retained admission widens both membership sets for later
        // generations. Containment ranges over the active family, while
        // permanent-seat reuse is checked against the roster. Both start at
        // independently authenticated ground rather than state subtracted
        // from the proof whose validity is being decided.
        let mut roster = ground.roster_set().clone();
        let mut family = ground.family_set().clone();
        let mut departures = ground.departure_map().clone();
        let mut lineage = VecDeque::with_capacity(proof.len());
        let mut previous = ground.boundary().record();
        for entry in proof.entries() {
            let seal = entry.seal();
            let winner = seal.declaration();
            let generation = winner.generation();
            if seal.profile() != profile {
                return Err(EpochBootstrapError::SealProfileMismatch {
                    expected: profile,
                    found: seal.profile(),
                    generation,
                });
            }
            verify_entry_containment(seal, winner, generation, &roster, &family, recorded)?;
            // Refoundation can remove retired dots but cannot create new ones.
            // Exact current coordinates still require the consigned basis.
            if recorded {
                for (&station, expected) in &mut departures {
                    let sealed = seal.sealed_join().get(station);
                    if (lineage.is_empty() && sealed != *expected) || sealed > *expected {
                        return Err(EpochBootstrapError::CarriedDepartureMismatch {
                            generation,
                            station,
                            sealed,
                            expected: *expected,
                        });
                    }
                    *expected = sealed;
                }
            }
            if let Some(admission) = seal.admission() {
                if admission.base().generation().checked_add(1) != Some(generation)
                    || previous.is_some_and(|previous| previous != admission.base())
                {
                    return Err(EpochBootstrapError::AdmissionBaseMismatch { generation });
                }
                if let Some(station) = admission.joiners().find(|joiner| roster.contains(joiner)) {
                    return Err(EpochBootstrapError::AdmissionAlreadyMember {
                        generation,
                        station,
                    });
                }
                roster.extend(admission.joiners());
                family.extend(admission.joiners());
            }
            if let Some(eviction) = seal.eviction() {
                let station = eviction.station();
                if !family.contains(&station) {
                    return Err(EpochBootstrapError::EvictionOutsideFamily {
                        generation,
                        station,
                    });
                }
                if family.len() == 1 {
                    return Err(EpochBootstrapError::EvictionLastSurvivor {
                        generation,
                        station,
                    });
                }
                let sealed = seal.sealed_join().get(station);
                if sealed != eviction.bound() {
                    return Err(EpochBootstrapError::EvictionBoundMismatch {
                        generation,
                        station,
                        sealed,
                        recorded: eviction.bound(),
                    });
                }
                let _ = departures.insert(station, eviction.bound());
                let removed = family.remove(&station);
                debug_assert!(removed, "membership was checked before removal");
            }
            previous = Some(winner);
            lineage.push_back(SealedEpoch {
                profile,
                declaration: winner,
                candidates: seal.candidates().collect(),
                protocol: seal.declaration_dots().collect(),
                sealed_join: seal.sealed_join().clone(),
                membership: match (seal.admission(), seal.eviction()) {
                    (Some(admission), None) => Some(SealedMembership::Admission(admission.clone())),
                    (None, Some(eviction)) => Some(SealedMembership::Eviction(eviction)),
                    (None, None) => None,
                    (Some(_), Some(_)) => unreachable!("wire membership is exclusive"),
                },
            });
        }
        Ok(Self {
            profile: match profile {
                super::EpochProfile::CrashOnly => super::ProfileState::CrashOnly,
                super::EpochProfile::Recorded => super::ProfileState::Recorded {
                    candidates: BTreeMap::new(),
                },
            },
            roster,
            family,
            horizon,
            generation,
            window: None,
            lineage,
            arrival: None,
            departure: None,
        })
    }
}
