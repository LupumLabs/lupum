use core::fmt;

use thiserror::Error;

use crate::kairos::DecodeError as KairosDecodeError;
use crate::metis::dot::Dot;
use crate::metis::{
    DecodeError as VectorDecodeError, EpochProfile, VersionVectorEncodeError as VectorEncodeError,
};

/// Collection identified by an epoch-ledger decode refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EpochLedgerCollection {
    /// The base declaration of an admission.
    AdmissionBase,
    /// Stations joining through an admission.
    AdmissionJoiners,
    /// Members of an arrival round.
    ArrivalFamily,
    /// Survivor proposal slots in a departure round.
    DepartureProposals,
    /// The fixed winner of an open window.
    FixedWinner,
    /// Snapshot active-family stations.
    Family,
    /// Exact inactive-seat historical bounds.
    HistoricalDepartures,
    /// Retained sealed epochs.
    Lineage,
    /// Snapshot roster stations.
    Roster,
    /// Candidate dots in a sealed epoch.
    SealedCandidates,
    /// The declaration sealing an epoch.
    SealedDeclaration,
    /// Protocol dots in a sealed epoch.
    SealedProtocol,
    /// Candidate dots in an open window.
    WindowCandidates,
    /// Protocol dots in an open window.
    WindowProtocol,
}

impl fmt::Display for EpochLedgerCollection {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::AdmissionBase => "admission base",
            Self::AdmissionJoiners => "admission joiners",
            Self::ArrivalFamily => "arrival family",
            Self::DepartureProposals => "departure proposals",
            Self::FixedWinner => "fixed winner",
            Self::Family => "family",
            Self::HistoricalDepartures => "historical departures",
            Self::Lineage => "lineage",
            Self::Roster => "roster",
            Self::SealedCandidates => "sealed candidates",
            Self::SealedDeclaration => "sealed declaration",
            Self::SealedProtocol => "sealed protocol",
            Self::WindowCandidates => "window candidates",
            Self::WindowProtocol => "window protocol",
        })
    }
}

/// Nested version-vector field in an epoch-ledger snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EpochLedgerVectorField {
    /// Candidate adoption reports.
    CandidateAdoptions,
    /// A candidate declaration's witnessed cut.
    CandidateCut,
    /// Candidate confirmation reports.
    Confirmations,
    /// Join accumulated by a retained sealed epoch.
    SealedJoin,
}

impl fmt::Display for EpochLedgerVectorField {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.label())
    }
}

impl EpochLedgerVectorField {
    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::CandidateAdoptions => "candidate adoptions",
            Self::CandidateCut => "candidate cut",
            Self::Confirmations => "confirmations",
            Self::SealedJoin => "sealed join",
        }
    }
}

#[cfg(test)]
mod collection_tests {
    extern crate alloc;

    use alloc::string::ToString;

    use super::{EpochLedgerCollection, EpochLedgerVectorField};

    #[test]
    fn diagnostic_labels_are_stable() {
        let cases = [
            (EpochLedgerCollection::AdmissionBase, "admission base"),
            (EpochLedgerCollection::AdmissionJoiners, "admission joiners"),
            (EpochLedgerCollection::ArrivalFamily, "arrival family"),
            (
                EpochLedgerCollection::DepartureProposals,
                "departure proposals",
            ),
            (EpochLedgerCollection::FixedWinner, "fixed winner"),
            (EpochLedgerCollection::Family, "family"),
            (
                EpochLedgerCollection::HistoricalDepartures,
                "historical departures",
            ),
            (EpochLedgerCollection::Lineage, "lineage"),
            (EpochLedgerCollection::Roster, "roster"),
            (EpochLedgerCollection::SealedCandidates, "sealed candidates"),
            (
                EpochLedgerCollection::SealedDeclaration,
                "sealed declaration",
            ),
            (EpochLedgerCollection::SealedProtocol, "sealed protocol"),
            (EpochLedgerCollection::WindowCandidates, "window candidates"),
            (EpochLedgerCollection::WindowProtocol, "window protocol"),
        ];
        for (collection, expected) in cases {
            assert_eq!(collection.to_string(), expected);
        }
    }

    #[test]
    fn vector_field_labels_are_stable() {
        let cases = [
            (
                EpochLedgerVectorField::CandidateAdoptions,
                "candidate adoptions",
            ),
            (EpochLedgerVectorField::CandidateCut, "candidate cut"),
            (EpochLedgerVectorField::Confirmations, "confirmations"),
            (EpochLedgerVectorField::SealedJoin, "sealed join"),
        ];
        for (field, expected) in cases {
            assert_eq!(field.to_string(), expected);
        }
    }
}

/// Encode failure for an [`EpochLedgerSnapshot`](super::EpochLedgerSnapshot).
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EpochLedgerEncodeError {
    /// Private snapshot state violates a construction invariant.
    #[error("invalid epoch-ledger state: {0}")]
    InvalidState(&'static str),
    /// A nested version vector cannot be represented canonically.
    #[error("epoch-ledger {field} vector: {source}")]
    Vector {
        /// Nested vector field that refused encoding.
        field: EpochLedgerVectorField,
        /// Nested codec refusal.
        #[source]
        source: VectorEncodeError,
    },
    /// Fallible reservation refused growth of the private output buffer.
    #[error(
        "epoch-ledger frame reservation failed at {current_bytes} bytes for {additional_bytes} more"
    )]
    ReservationFailed {
        /// Bytes already encoded in the private buffer.
        current_bytes: usize,
        /// Additional bytes required by the next append.
        additional_bytes: usize,
    },
}

/// Caller-owned allocation limits for an epoch-ledger snapshot decode.
///
/// Each ceiling is stated in the collection's own unit. Together they bound
/// every materialized map and set: round slots are the roster product, window
/// adoption rounds are the roster by candidate product, and each carried
/// vector has its own entry ceiling. Zero is valid for every collection except
/// the snapshot's encoded horizon, whose nonzero invariant is structural.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EpochLedgerDecodeBudget {
    roster: usize,
    lineage: usize,
    candidates: usize,
    protocol_dots: usize,
    vector_entries: usize,
}

impl EpochLedgerDecodeBudget {
    /// Builds a complete decode budget.
    #[must_use]
    pub const fn new(
        max_roster: usize,
        max_lineage: usize,
        max_candidates: usize,
        max_protocol_dots: usize,
        max_vector_entries: usize,
    ) -> Self {
        Self {
            roster: max_roster,
            lineage: max_lineage,
            candidates: max_candidates,
            protocol_dots: max_protocol_dots,
            vector_entries: max_vector_entries,
        }
    }

    pub(super) const fn max_roster(self) -> usize {
        self.roster
    }

    pub(super) const fn max_lineage(self) -> usize {
        self.lineage
    }

    pub(super) const fn max_candidates(self) -> usize {
        self.candidates
    }

    pub(super) const fn max_protocol_dots(self) -> usize {
        self.protocol_dots
    }

    pub(super) const fn max_vector_entries(self) -> usize {
        self.vector_entries
    }
}

/// Why a validated local epoch checkpoint cannot seed the current machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum EpochLedgerRehydrateError {
    /// The checkpoint's immutable protocol profile differs from the requested
    /// machine profile.
    #[error("epoch checkpoint profile is {checkpoint:?}, requested {configured:?}")]
    ProfileMismatch {
        /// The profile persisted in the checkpoint.
        checkpoint: EpochProfile,
        /// The profile selected by the rehydration door.
        configured: EpochProfile,
    },
    /// The checkpoint's recorded roster differs from the caller's current
    /// roster.
    #[error("epoch checkpoint roster does not match the configured roster")]
    RosterMismatch,
    /// The checkpoint's recognizer horizon differs from the configured horizon.
    #[error("epoch checkpoint horizon {checkpoint} does not match configured horizon {configured}")]
    HorizonMismatch {
        /// The horizon persisted in the checkpoint.
        checkpoint: u64,
        /// The caller's configured horizon.
        configured: u64,
    },
}

/// Decode failure for an [`EpochLedgerSnapshot`](super::EpochLedgerSnapshot).
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EpochLedgerDecodeError {
    /// The leading version byte is not understood.
    #[error("unknown epoch-ledger snapshot version: {0:#04x}")]
    UnknownVersion(u8),
    /// The input ended before the declared frame or carried a trailing suffix.
    #[error(
        "unexpected epoch-ledger frame length at byte {offset}: need {needed}, have {remaining}"
    )]
    UnexpectedLength {
        /// Byte offset of the failed read.
        offset: usize,
        /// Bytes required by that read.
        needed: usize,
        /// Bytes remaining in the input.
        remaining: usize,
    },
    /// The encoded generation was zero.
    #[error("epoch-ledger generation zero is invalid")]
    ZeroGeneration,
    /// The encoded retention horizon was zero.
    #[error("epoch-ledger horizon zero is invalid")]
    ZeroHorizon,
    /// A declared collection count exceeds the caller's budget.
    #[error("epoch-ledger {collection} count {count} exceeds budget {budget}")]
    TooMany {
        /// Collection whose count exceeded its budget.
        collection: EpochLedgerCollection,
        /// Count declared by the frame.
        count: u64,
        /// Maximum count licensed by the caller.
        budget: u64,
    },
    /// Ordered station ids were duplicated or out of order.
    #[error("non-canonical epoch-ledger roster: station {found} does not ascend past {previous}")]
    NonAscendingRoster {
        /// Previous station id.
        previous: u32,
        /// Offending station id.
        found: u32,
    },
    /// Active-family station ids were duplicated or out of order.
    #[error("non-canonical epoch-ledger family: station {found} does not ascend past {previous}")]
    NonAscendingFamily {
        /// Previous station id.
        previous: u32,
        /// Offending station id.
        found: u32,
    },
    /// Historical-bound station ids were duplicated or out of order.
    #[error(
        "non-canonical epoch-ledger historical departures: station {found} does not ascend past {previous}"
    )]
    NonAscendingHistoricalDepartures {
        /// Previous station id.
        previous: u32,
        /// Offending station id.
        found: u32,
    },
    /// Ordered dots were duplicated or out of order.
    #[error("non-canonical epoch-ledger {collection}: dot {found} does not ascend past {previous}")]
    NonAscendingDots {
        /// Collection containing the non-canonical dot.
        collection: EpochLedgerCollection,
        /// Previous dot.
        previous: Dot,
        /// Offending dot.
        found: Dot,
    },
    /// A dot carried the non-dot counter zero.
    #[error("non-canonical epoch-ledger {collection}: station {station} has counter zero")]
    ZeroDot {
        /// Collection containing the zero counter.
        collection: EpochLedgerCollection,
        /// Station attached to the malformed dot.
        station: u32,
    },
    /// A one-byte option or state tag was outside its closed vocabulary.
    #[error("invalid epoch-ledger {field} tag: {tag:#04x}")]
    BadTag {
        /// Stable field name for diagnostics.
        field: &'static str,
        /// Unrecognized tag.
        tag: u8,
    },
    /// A nested declaration rank failed to decode.
    #[error("epoch-ledger declaration rank: {0}")]
    Rank(#[source] KairosDecodeError),
    /// A nested version-vector frame failed to decode.
    #[error("epoch-ledger {field} vector: {source}")]
    Vector {
        /// Nested vector field that refused decoding.
        field: EpochLedgerVectorField,
        /// Nested codec refusal.
        #[source]
        source: VectorDecodeError,
    },
    /// A nested vector exceeds the per-vector entry budget.
    #[error("epoch-ledger {field} vector has {count} entries, past budget {budget}")]
    TooManyVectorEntries {
        /// Nested vector field whose count exceeded its budget.
        field: EpochLedgerVectorField,
        /// Entry count declared by the nested frame.
        count: u64,
        /// Maximum entries licensed for one vector.
        budget: u64,
    },
    /// A present legacy coordinate conflicts with authenticated history.
    #[error(
        "legacy epoch-ledger generation {generation} has departure {station} at {sealed}, authenticated as {authenticated}"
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
    /// Cross-field state could not have been produced by [`Epochs`](crate::metis::Epochs).
    #[error("invalid epoch-ledger state: {0}")]
    InvalidState(&'static str),
}
