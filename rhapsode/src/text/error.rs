use minerva::metis::Dot;

use super::DocumentId;

/// A refused edit, snapshot, change, or merge. Errors carry coordinates and counts.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum TextError {
    /// An edit range is reversed or extends past the current text.
    #[error("invalid scalar range {start}..{end} for text of length {len}")]
    InvalidRange {
        /// Inclusive start offset.
        start: usize,
        /// Exclusive end offset.
        end: usize,
        /// Current visible length.
        len: usize,
    },
    /// The characters and tombstones to retain exceed [`TextLimits`](super::TextLimits).
    #[error("at least {required} retained loci are required, limit is {limit}")]
    LimitExceeded {
        /// The applicable limit.
        limit: usize,
        /// Required count or a proven lower bound.
        required: usize,
    },
    /// No writer assigns this rank given the element's anchor and history.
    #[error("rank for {dot} is outside its retained history")]
    InvalidRank {
        /// Dot whose rank is out of range.
        dot: Dot,
    },
    /// The incoming snapshot, change, or claim names another document.
    #[error("document {received} is not {expected}")]
    DocumentMismatch {
        /// The document of the state that refused.
        expected: DocumentId,
        /// The supplied document.
        received: DocumentId,
    },
    /// A full snapshot must record each station's dots as an unbroken prefix.
    #[error("snapshot history for station {station} has a gap")]
    HistoryGap {
        /// Station whose retained history is sparse.
        station: u32,
    },
    /// An element's anchor chain does not reach the document origin.
    #[error("snapshot dot {dot} has no reachable locus")]
    Unplaced {
        /// Unplaced element or tombstone.
        dot: Dot,
    },
    /// A shared dot describes different loci or different retained characters.
    #[error("conflicting elements for {dot}")]
    Conflict {
        /// Conflicting dot.
        dot: Dot,
    },
    /// A change builds on history this replica lacks. Send a claim to fetch it.
    #[error("change at {dot} builds on history this replica does not hold")]
    Premature {
        /// First element that cannot be applied yet.
        dot: Dot,
    },
    /// A peer knows later edits of this writer than the writer itself.
    ///
    /// It resumed from stale state and would reuse counters. Stop editing with
    /// it and recover its latest state. A [`DurableText`](crate::DurableText)
    /// stops itself.
    #[error("the writer of station {station} is behind a peer ({held} < {incoming})")]
    WriterBehind {
        /// Local writer station.
        station: u32,
        /// Largest counter held locally.
        held: u64,
        /// Largest counter reported by the peer.
        incoming: u64,
    },
    /// Generation rollover requested the same document ID as the source snapshot.
    #[error("compacted generation must use a fresh document ID distinct from {document}")]
    SameDocument {
        /// Document ID that was reused.
        document: DocumentId,
    },
}

impl TextError {
    /// The name of the variant, which stays the same however the message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidRange { .. } => "InvalidRange",
            Self::LimitExceeded { .. } => "LimitExceeded",
            Self::InvalidRank { .. } => "InvalidRank",
            Self::DocumentMismatch { .. } => "DocumentMismatch",
            Self::HistoryGap { .. } => "HistoryGap",
            Self::Unplaced { .. } => "Unplaced",
            Self::Conflict { .. } => "Conflict",
            Self::Premature { .. } => "Premature",
            Self::WriterBehind { .. } => "WriterBehind",
            Self::SameDocument { .. } => "SameDocument",
        }
    }
}
