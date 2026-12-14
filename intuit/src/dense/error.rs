//! Structural certificate errors retain their table and coordinate context.

use crate::Refusal;

/// Complete dense input table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DenseTable {
    /// One optional exclusion per signature.
    Exclusions,
    /// One reason per boundary assignment.
    Reasons,
}

/// Malformed dense evidence, before any logical checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DenseRejection {
    /// The table must cover exactly its admitted finite space.
    Length {
        /// Offending input table.
        table: DenseTable,
        /// Exact admitted row count.
        expected: usize,
        /// Supplied row count.
        actual: usize,
    },
    /// A present exclusion has rank zero.
    Rank {
        /// Dense signature row.
        signature: usize,
    },
    /// An exclusion reason does not name an explicit implication.
    Implication {
        /// Dense signature row.
        signature: usize,
        /// Supplied raw DAG position.
        node: usize,
    },
    /// A case reason names a world outside the observation.
    World {
        /// Dense assignment row.
        assignment: usize,
        /// Supplied observed-world position.
        world: usize,
    },
}

/// Failed admission grants no certificate handle or logical result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum DenseError {
    /// A table or coordinate violates the structural contract.
    #[error("dense certificate rejected: {0:?}")]
    Rejected(DenseRejection),
    /// An execution limit is insufficient.
    #[error("dense certificate refused: {0}")]
    Refused(Refusal),
}

impl From<Refusal> for DenseError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<DenseRejection> for DenseError {
    fn from(rejection: DenseRejection) -> Self {
        Self::Rejected(rejection)
    }
}
