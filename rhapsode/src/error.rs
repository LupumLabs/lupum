use minerva::metis::{Dot, SnapshotDecodeError};

use crate::DocumentId;

/// A refused edit, snapshot, change, or merge. Errors carry coordinates and counts.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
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
    /// The retained loci, including tombstones, exceed the effective cap.
    #[error("at least {required} retained loci are required, limit is {limit}")]
    Capacity {
        /// The applicable limit.
        limit: usize,
        /// Required count or a proven lower bound.
        required: usize,
    },
    /// The sequence frame failed Minerva's canonical decoding.
    #[error("invalid sequence snapshot")]
    SequenceDecode(#[source] SnapshotDecodeError),
    /// No writer assigns this rank given the element's anchor and history.
    #[error("rank for {dot:?} is outside its retained history")]
    InvalidRank {
        /// Dot whose rank is out of range.
        dot: Dot,
    },
    /// The incoming snapshot, change, or claim names another document.
    #[error("incoming state belongs to a different document")]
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
    #[error("snapshot dot {dot:?} has no reachable locus")]
    Unplaced {
        /// Unplaced element or tombstone.
        dot: Dot,
    },
    /// A visible dot has no character in the snapshot.
    #[error("snapshot is missing a character for {dot:?}")]
    MissingCharacter {
        /// Dot without a character.
        dot: Dot,
    },
    /// The snapshot associates a character with an invisible or unknown dot.
    #[error("snapshot character for {dot:?} has no visible element")]
    UnexpectedCharacter {
        /// Dot with an unexpected character.
        dot: Dot,
    },
    /// A shared dot describes different loci or different retained characters.
    #[error("conflicting binding for {dot:?}")]
    BindingConflict {
        /// Conflicting dot.
        dot: Dot,
    },
    /// A change builds on history this replica lacks. Send a claim to fetch it.
    #[error("change at {dot:?} builds on history this replica does not hold")]
    Premature {
        /// First element that cannot be applied yet.
        dot: Dot,
    },
    /// Incoming state records a local dot beyond the writer's recovered history.
    /// The writer resumed from stale state and would reuse counters. Stop
    /// editing with it and recover its latest state. A `DurableText` stops
    /// itself.
    #[error("writer station {station} is ahead in the incoming state ({incoming} > {held})")]
    WriterAhead {
        /// Local writer station.
        station: u32,
        /// Largest counter held locally.
        held: u64,
        /// Largest counter reported by the peer.
        incoming: u64,
    },
}
