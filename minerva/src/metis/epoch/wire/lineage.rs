extern crate alloc;

use alloc::vec::Vec;
use thiserror::Error;

use crate::metis::HaveSetEncodeError;

use super::super::{EpochProfile, RetainedMembership};
use super::seal::{SEAL_WIRE_MIN_LEN, SealDecodeBudget, SealDecodeError, SealRecord};
use super::shared::read_u32;

/// Version tag for the canonical lineage-proof wire encoding.
const LINEAGE_PROOF_WIRE_V1: u8 = 0x01;
/// Version tag for the admission-bearing sibling encoding (PRD 0028 R7,
/// ruling R-89): the version-1 layout whose embedded seals may spell
/// version 2. Emitted exactly when any entry carries an admission, so a
/// version-1 frame embeds only version-1 seals. This is the frozen v1
/// contract. A version-1 reader refuses a heterogeneous proof
/// whole at its first byte.
const LINEAGE_PROOF_WIRE_V2: u8 = 0x02;
/// Legacy tag for a proof whose suffix contains an eviction-bearing seal.
/// Legacy versions 1, 2, and 3 may coexist inside this sibling.
const LINEAGE_PROOF_WIRE_V3: u8 = 0x03;
/// Recorded-profile proof. Every embedded seal uses its recorded sibling.
const LINEAGE_PROOF_WIRE_V4: u8 = 0x04;
/// Version and entry count.
const LINEAGE_PROOF_WIRE_HEADER_LEN: usize = 5;
/// The opaque boundary-node digest width.
const LINEAGE_NODE_LEN: usize = 32;
/// One node plus the smallest possible embedded seal.
const LINEAGE_PROOF_ENTRY_MIN_LEN: usize = LINEAGE_NODE_LEN + SEAL_WIRE_MIN_LEN;

/// One opaque node in the carrier-owned retained-lineage chain.
///
/// Minerva preserves this value byte-for-byte but does not compute or
/// authenticate it. A consumer verifies the chain before minting a
/// [`VerifiedRetainedGround`](super::super::VerifiedRetainedGround).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineageNode([u8; LINEAGE_NODE_LEN]);

impl LineageNode {
    /// Brands one carrier-produced node value.
    #[must_use]
    pub const fn new(bytes: [u8; LINEAGE_NODE_LEN]) -> Self {
        Self(bytes)
    }

    /// Borrows the opaque node bytes.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; LINEAGE_NODE_LEN] {
        &self.0
    }

    /// Returns the opaque node bytes.
    #[must_use]
    pub const fn into_bytes(self) -> [u8; LINEAGE_NODE_LEN] {
        self.0
    }
}

/// Ceilings for what a [`LineageProofRecord`] decoder may materialize.
///
/// The generation ceiling applies to the proof, and the candidate and
/// admission-joiner ceilings are threaded unchanged into every embedded
/// seal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LineageProofDecodeBudget {
    generations: usize,
    candidates: usize,
    joiners: usize,
}

impl LineageProofDecodeBudget {
    /// Builds generation and per-seal candidate ceilings, with the seal
    /// codec's default admission-joiner ceiling.
    #[must_use]
    pub const fn new(max_generations: usize, max_candidates: usize) -> Self {
        Self {
            generations: max_generations,
            candidates: max_candidates,
            joiners: SealDecodeBudget::new(0).max_joiners(),
        }
    }

    /// Replaces the per-seal admission-joiner ceiling.
    #[must_use]
    pub const fn with_max_joiners(self, max_joiners: usize) -> Self {
        Self {
            joiners: max_joiners,
            ..self
        }
    }

    /// Maximum sealed generations.
    #[must_use]
    pub const fn max_generations(self) -> usize {
        self.generations
    }

    /// Per-set candidate ceiling for every embedded seal.
    #[must_use]
    pub const fn max_candidates(self) -> usize {
        self.candidates
    }
}

/// Decode and construction failure for a [`LineageProofRecord`].
#[non_exhaustive]
#[derive(Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum LineageProofDecodeError {
    /// A legacy omission cannot distinguish zero from a dropped nonzero coordinate.
    #[error(
        "sealed generation {generation}: departure {station} requires authenticated per-plane bounds"
    )]
    AmbiguousDeparture {
        /// The plane whose closing coordinate is unknown.
        generation: u64,
        /// The inactive station.
        station: u32,
    },
    /// The leading version byte is not recognized.
    #[error("unknown lineage-proof wire version: {0:#04x}")]
    UnknownVersion(u8),
    /// A version-1 proof embeds an admission-bearing seal: the frozen
    /// version-1 contract embeds only version-1 seals, and the canonical
    /// spelling for a heterogeneous proof is the version-2 sibling.
    #[error("lineage-proof v1 embeds an admission-bearing seal at generation {generation}")]
    AdmissionInVersionOne {
        /// The admission-bearing generation.
        generation: u64,
    },
    /// A version-2 proof with no admission-bearing seal: the version-1
    /// spelling is the canonical one, so this frame is non-canonical by
    /// construction.
    #[error("lineage-proof v2 carries no admission-bearing seal")]
    VersionTwoWithoutAdmissions,
    /// A version-1 proof embeds an eviction-bearing seal.
    #[error("lineage-proof v1 embeds an eviction-bearing seal at generation {generation}")]
    EvictionInVersionOne {
        /// The eviction-bearing generation.
        generation: u64,
    },
    /// A version-2 proof embeds an eviction-bearing seal.
    #[error("lineage-proof v2 embeds an eviction-bearing seal at generation {generation}")]
    EvictionInVersionTwo {
        /// The eviction-bearing generation.
        generation: u64,
    },
    /// A version-3 proof without an eviction-bearing seal is non-canonical.
    #[error("lineage-proof v3 carries no eviction-bearing seal")]
    VersionThreeWithoutEvictions,
    /// An empty proof has no profile and therefore uses version 1.
    #[error("lineage-proof v4 carries no recorded seal")]
    VersionFourWithoutEntries,
    /// One proof cannot cross immutable protocol profiles.
    #[error("lineage proof mixes {expected:?} and {found:?} profiles at generation {generation}")]
    MixedProfiles {
        /// The profile fixed by the oldest entry.
        expected: EpochProfile,
        /// The conflicting profile.
        found: EpochProfile,
        /// The conflicting generation.
        generation: u64,
    },
    /// A legacy outer frame embeds a recorded-profile seal.
    #[error("legacy lineage-proof version embeds a recorded seal at generation {generation}")]
    RecordedSealInLegacyProof {
        /// The recorded seal's generation.
        generation: u64,
    },
    /// The recorded outer frame embeds a legacy crash-only seal.
    #[error("recorded lineage-proof version embeds a legacy seal at generation {generation}")]
    LegacySealInRecordedProof {
        /// The legacy seal's generation.
        generation: u64,
    },
    /// The legacy migration door accepts only legacy seal semantics.
    #[error(
        "legacy recorded migration received an already-recorded seal at generation {generation}"
    )]
    AlreadyRecorded {
        /// The recorded seal's generation.
        generation: u64,
    },
    /// A present legacy coordinate conflicts with authenticated history.
    #[error(
        "legacy seal generation {generation} has departure {station} at {sealed}, authenticated as {authenticated}"
    )]
    HistoricalBoundMismatch {
        /// The conflicting seal generation.
        generation: u64,
        /// The inactive station.
        station: u32,
        /// The nonzero legacy coordinate.
        sealed: u64,
        /// The authenticated historical bound.
        authenticated: u64,
    },
    /// The input is too short for its count or carries trailing bytes.
    #[error("unexpected lineage-proof frame length: expected {expected}, found {found}")]
    UnexpectedLength {
        /// Required lower bound, or exact length for trailing input.
        expected: usize,
        /// Supplied input length.
        found: usize,
    },
    /// The entry count exceeds the caller's generation budget.
    #[error("lineage proof declares {count} generations, past the budget's {budget}")]
    TooManyGenerations {
        /// Declared entry count.
        count: u64,
        /// Caller generation budget.
        budget: u64,
    },
    /// Entries are not consecutive ascending generations.
    #[error("lineage proof generations not consecutive: {found} after {previous}")]
    NonConsecutiveGenerations {
        /// Preceding generation.
        previous: u64,
        /// Offending generation.
        found: u64,
    },
    /// An embedded seal refused.
    #[error("lineage proof seal entry: {0}")]
    Seal(#[from] SealDecodeError),
}

/// Validates strict successor generations without wrapping at `u64::MAX`.
const fn consecutive(
    previous: Option<u64>,
    generation: u64,
) -> Result<(), LineageProofDecodeError> {
    match previous {
        None => Ok(()),
        Some(previous) => match previous.checked_add(1) {
            Some(next) if next == generation => Ok(()),
            _ => Err(LineageProofDecodeError::NonConsecutiveGenerations {
                previous,
                found: generation,
            }),
        },
    }
}

/// One retained lineage entry: a sealed epoch record beside its opaque
/// boundary-node chain value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineageProofEntry {
    seal: SealRecord,
    node: LineageNode,
}

impl LineageProofEntry {
    /// Builds one entry from a seal record and boundary-node value.
    #[must_use]
    pub const fn new(seal: SealRecord, node: LineageNode) -> Self {
        Self { seal, node }
    }

    /// The sealed epoch record.
    #[must_use]
    pub const fn seal(&self) -> &SealRecord {
        &self.seal
    }

    /// The boundary-node chain value.
    #[must_use]
    pub const fn node(&self) -> LineageNode {
        self.node
    }
}

/// The bootstrap lineage proof in wire shape (S284; the Minerva half of
/// the PRD 0025 kind-9 payload).
///
/// Entries are consecutive generations in oldest-first order. Trust and
/// installation remain outside the codec at the consumer checkpoint door
/// and [`Epochs::bootstrap`](crate::metis::Epochs::bootstrap).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineageProofRecord {
    entries: Vec<LineageProofEntry>,
}

impl LineageProofRecord {
    /// Builds a proof from consecutive oldest-first entries. An empty
    /// proof is valid for a fresh fleet.
    ///
    /// # Errors
    ///
    /// Returns [`LineageProofDecodeError::NonConsecutiveGenerations`]
    /// when an entry is not its predecessor's exact successor.
    pub fn try_new(entries: Vec<LineageProofEntry>) -> Result<Self, LineageProofDecodeError> {
        let mut previous: Option<u64> = None;
        let mut profile: Option<EpochProfile> = None;
        for entry in &entries {
            let generation = entry.seal.declaration().generation();
            consecutive(previous, generation)?;
            match profile {
                None => profile = Some(entry.seal.profile()),
                Some(expected) if expected != entry.seal.profile() => {
                    return Err(LineageProofDecodeError::MixedProfiles {
                        expected,
                        found: entry.seal.profile(),
                        generation,
                    });
                }
                Some(_) => {}
            }
            previous = Some(generation);
        }
        Ok(Self { entries })
    }

    /// The retained entries, oldest first.
    #[must_use]
    pub fn entries(&self) -> &[LineageProofEntry] {
        &self.entries
    }

    /// The retained generation count.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the proof is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Whether any entry's seal carries an admission: the version-2
    /// tag's exact condition, so each version keeps its own canonical
    /// bijection.
    fn carries_admission(&self) -> bool {
        self.entries
            .iter()
            .any(|entry| entry.seal.admission().is_some())
    }

    /// Whether any entry carries an eviction: the version-3 condition.
    fn carries_eviction(&self) -> bool {
        self.entries
            .iter()
            .any(|entry| entry.seal.eviction().is_some())
    }

    /// The immutable profile shared by every entry, or `None` when empty.
    #[must_use]
    pub fn profile(&self) -> Option<EpochProfile> {
        self.entries.first().map(|entry| entry.seal.profile())
    }

    /// Reinterprets legacy records against authenticated oldest-plane membership.
    /// Later explicit coordinates may decrease; an omitted coordinate is
    /// recoverable only when the preceding bound is already zero.
    ///
    /// # Errors
    ///
    /// Returns [`LineageProofDecodeError::AlreadyRecorded`] when any seal
    /// already has recorded semantics, or [`LineageProofDecodeError::AmbiguousDeparture`]
    /// when a later omission needs per-plane evidence. Structural membership claims remain
    /// checked by [`Epochs::bootstrap`](crate::metis::Epochs::bootstrap).
    pub fn migrate_legacy_recorded(
        mut self,
        membership: &RetainedMembership,
    ) -> Result<Self, LineageProofDecodeError> {
        if let Some(entry) = self
            .entries
            .iter()
            .find(|entry| entry.seal.profile() == EpochProfile::Recorded)
        {
            return Err(LineageProofDecodeError::AlreadyRecorded {
                generation: entry.seal.declaration().generation(),
            });
        }
        let mut departures = membership.departure_map().clone();
        for (index, entry) in self.entries.iter_mut().enumerate() {
            for (&station, authenticated) in &mut departures {
                let sealed = entry.seal.sealed_join().get(station);
                if sealed == 0 && index != 0 && *authenticated != 0 {
                    return Err(LineageProofDecodeError::AmbiguousDeparture {
                        generation: entry.seal.declaration().generation(),
                        station,
                    });
                }
                if (index == 0 && sealed != 0 && sealed != *authenticated)
                    || sealed > *authenticated
                {
                    return Err(LineageProofDecodeError::HistoricalBoundMismatch {
                        generation: entry.seal.declaration().generation(),
                        station,
                        sealed,
                        authenticated: *authenticated,
                    });
                }
                if index != 0 {
                    *authenticated = sealed;
                }
            }
            entry.seal.migrate_recorded(&departures);
            if let Some(eviction) = entry.seal.eviction() {
                let _ = departures.insert(eviction.station(), eviction.bound());
            }
        }
        Ok(self)
    }

    /// Encodes this proof at its canonical profile and membership sibling.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] if an embedded seal's cut is not
    /// v1-encodable.
    pub fn to_bytes(&self) -> Result<Vec<u8>, HaveSetEncodeError> {
        let mut out = Vec::with_capacity(self.encoded_len()?);
        out.push(if self.profile() == Some(EpochProfile::Recorded) {
            LINEAGE_PROOF_WIRE_V4
        } else if self.carries_eviction() {
            LINEAGE_PROOF_WIRE_V3
        } else if self.carries_admission() {
            LINEAGE_PROOF_WIRE_V2
        } else {
            LINEAGE_PROOF_WIRE_V1
        });
        let count = u32::try_from(self.entries.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&count.to_be_bytes());
        for entry in &self.entries {
            out.extend_from_slice(entry.node.as_bytes());
            out.extend_from_slice(&entry.seal.to_bytes()?);
        }
        Ok(out)
    }

    /// The exact frame length, computed allocation-free.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] under the same condition as [`to_bytes`](Self::to_bytes).
    pub fn encoded_len(&self) -> Result<usize, HaveSetEncodeError> {
        self.entries
            .iter()
            .try_fold(LINEAGE_PROOF_WIRE_HEADER_LEN, |length, entry| {
                Ok(length + LINEAGE_NODE_LEN + entry.seal.encoded_len()?)
            })
    }

    /// Decodes one canonical frame under the input-length ceiling.
    ///
    /// # Errors
    ///
    /// Returns [`LineageProofDecodeError`] for malformed structure or
    /// content.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LineageProofDecodeError> {
        Self::decode(bytes, None)
    }

    /// Decodes one canonical frame under caller-owned generation and
    /// per-seal retained-set budgets.
    ///
    /// # Errors
    ///
    /// Returns [`LineageProofDecodeError`] for budget, structure, or
    /// content refusals.
    pub fn from_bytes_with_budget(
        bytes: &[u8],
        budget: LineageProofDecodeBudget,
    ) -> Result<Self, LineageProofDecodeError> {
        Self::decode(bytes, Some(budget))
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one pass preserves outer and embedded canonical error precedence"
    )]
    fn decode(
        bytes: &[u8],
        budget: Option<LineageProofDecodeBudget>,
    ) -> Result<Self, LineageProofDecodeError> {
        if bytes.len() < LINEAGE_PROOF_WIRE_HEADER_LEN {
            return Err(LineageProofDecodeError::UnexpectedLength {
                expected: LINEAGE_PROOF_WIRE_HEADER_LEN,
                found: bytes.len(),
            });
        }
        let version = bytes[0];
        if version != LINEAGE_PROOF_WIRE_V1
            && version != LINEAGE_PROOF_WIRE_V2
            && version != LINEAGE_PROOF_WIRE_V3
            && version != LINEAGE_PROOF_WIRE_V4
        {
            return Err(LineageProofDecodeError::UnknownVersion(version));
        }
        let admission = matches!(version, LINEAGE_PROOF_WIRE_V2 | LINEAGE_PROOF_WIRE_V3);
        let eviction = version == LINEAGE_PROOF_WIRE_V3;
        let recorded = version == LINEAGE_PROOF_WIRE_V4;
        let (count, rest) =
            read_u32(&bytes[1..]).ok_or(LineageProofDecodeError::UnexpectedLength {
                expected: LINEAGE_PROOF_WIRE_HEADER_LEN,
                found: bytes.len(),
            })?;
        if let Some(budget) = budget
            && u64::from(count) > budget.max_generations() as u64
        {
            return Err(LineageProofDecodeError::TooManyGenerations {
                count: u64::from(count),
                budget: budget.max_generations() as u64,
            });
        }
        if count as usize > rest.len() / LINEAGE_PROOF_ENTRY_MIN_LEN {
            let expected = (count as usize)
                .saturating_mul(LINEAGE_PROOF_ENTRY_MIN_LEN)
                .saturating_add(LINEAGE_PROOF_WIRE_HEADER_LEN);
            return Err(LineageProofDecodeError::UnexpectedLength {
                expected,
                found: bytes.len(),
            });
        }

        let mut entries = Vec::with_capacity(count as usize);
        let mut previous: Option<u64> = None;
        let mut rest = rest;
        for _ in 0..count {
            let node: [u8; LINEAGE_NODE_LEN] = rest
                .get(..LINEAGE_NODE_LEN)
                .and_then(|node| node.try_into().ok())
                .ok_or(LineageProofDecodeError::UnexpectedLength {
                    expected: bytes.len() - rest.len() + LINEAGE_PROOF_ENTRY_MIN_LEN,
                    found: bytes.len(),
                })?;
            rest = &rest[LINEAGE_NODE_LEN..];
            let (seal, tail) = SealRecord::from_prefix_with_budget(
                rest,
                budget.map(|budget| {
                    SealDecodeBudget::new(budget.max_candidates()).with_max_joiners(budget.joiners)
                }),
            )?;
            rest = tail;
            // The outer version is the highest embedded seal version.
            if !admission && !recorded && seal.admission().is_some() {
                return Err(LineageProofDecodeError::AdmissionInVersionOne {
                    generation: seal.declaration().generation(),
                });
            }
            if version == LINEAGE_PROOF_WIRE_V1 && seal.eviction().is_some() {
                return Err(LineageProofDecodeError::EvictionInVersionOne {
                    generation: seal.declaration().generation(),
                });
            }
            if version == LINEAGE_PROOF_WIRE_V2 && seal.eviction().is_some() {
                return Err(LineageProofDecodeError::EvictionInVersionTwo {
                    generation: seal.declaration().generation(),
                });
            }
            if !recorded && seal.profile() == EpochProfile::Recorded {
                return Err(LineageProofDecodeError::RecordedSealInLegacyProof {
                    generation: seal.declaration().generation(),
                });
            }
            if recorded && seal.profile() != EpochProfile::Recorded {
                return Err(LineageProofDecodeError::LegacySealInRecordedProof {
                    generation: seal.declaration().generation(),
                });
            }
            let generation = seal.declaration().generation();
            consecutive(previous, generation)?;
            previous = Some(generation);
            entries.push(LineageProofEntry {
                seal,
                node: LineageNode::new(node),
            });
        }
        if version == LINEAGE_PROOF_WIRE_V2
            && !entries.iter().any(|entry| entry.seal.admission().is_some())
        {
            return Err(LineageProofDecodeError::VersionTwoWithoutAdmissions);
        }
        if eviction && !entries.iter().any(|entry| entry.seal.eviction().is_some()) {
            return Err(LineageProofDecodeError::VersionThreeWithoutEvictions);
        }
        if recorded && entries.is_empty() {
            return Err(LineageProofDecodeError::VersionFourWithoutEntries);
        }

        if rest.is_empty() {
            Ok(Self { entries })
        } else {
            Err(LineageProofDecodeError::UnexpectedLength {
                expected: bytes.len() - rest.len(),
                found: bytes.len(),
            })
        }
    }
}
