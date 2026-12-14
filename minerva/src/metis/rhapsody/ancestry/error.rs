//! Ancestry construction and query failures.

use super::super::placement::Dot;

/// Representation failures are structural, never movement verdicts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum CoordinateError {
    /// The effective identity plane exceeds the coordinate's node ceiling.
    #[error("{nodes} resident identities exceed the ancestry ceiling of {maximum}")]
    CapacityExceeded {
        /// Resident woven identities requested.
        nodes: usize,
        /// Maximum resident woven identities supported.
        maximum: usize,
    },
    /// The effective placement plane and coordinate disagree structurally.
    #[error("the ancestry coordinate violates its structural invariant")]
    InvariantViolation,
}

/// Inclusive exact ancestry over the effective parent plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AncestryRelation {
    /// Both operands name the same effective identity.
    Same,
    /// The first operand reaches the second through one or more parent edges.
    Descendant,
    /// Both operands are known and placed, but no such parent path exists.
    NotDescendant,
}

pub(in crate::metis::rhapsody) type Relation = AncestryRelation;

/// Failure to answer an admitted exact ancestry query.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AncestryQueryError {
    /// The descendant is not woven into the effective reading.
    #[error("the ancestry descendant {dot:?} is not woven")]
    UnknownDescendant {
        /// The unknown identity.
        dot: Dot,
    },
    /// The ancestor is not woven into the effective reading.
    #[error("the ancestry ancestor {dot:?} is not woven")]
    UnknownAncestor {
        /// The unknown identity.
        dot: Dot,
    },
    /// The coordinate could not complete its bounded structural operation.
    #[error("the ancestry coordinate violates its structural invariant")]
    InvariantViolation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::metis::rhapsody) enum QueryError {
    UnknownDescendant { dot: Dot },
    UnknownAncestor { dot: Dot },
    UnplacedReading { first_unplaced: Dot },
    InvariantViolation,
}

impl QueryError {
    pub(in crate::metis::rhapsody) const fn into_public(self) -> AncestryQueryError {
        match self {
            Self::UnknownDescendant { dot } => AncestryQueryError::UnknownDescendant { dot },
            Self::UnknownAncestor { dot } => AncestryQueryError::UnknownAncestor { dot },
            Self::UnplacedReading { .. } | Self::InvariantViolation => {
                AncestryQueryError::InvariantViolation
            }
        }
    }
}
