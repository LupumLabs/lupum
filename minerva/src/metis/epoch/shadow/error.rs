//! Epoch-shadow refusal taxonomy.

use crate::metis::dot::{Dot, RawDot};

use super::super::EpochAddress;

/// A delta attempts to introduce a live identity swept by the frozen map.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("epoch shadow cannot project swept identity {dot}")]
pub struct SweptIdentity {
    /// The old-epoch identity with no image in the frozen map.
    pub dot: Dot,
}

/// The seal consignment's refusals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EpochConsignmentError {
    /// The seal witness names a different epoch than this shadow judges.
    #[error("seal witness names epoch {sealed:?}, not this shadow's {shadow:?}")]
    ForeignSeal {
        /// The epoch the presented seal actually closed.
        sealed: EpochAddress,
        /// The epoch this shadow was opened for.
        shadow: EpochAddress,
    },
    /// The shadow does not cover the sealed join.
    #[error("the shadow is missing sealed-window delivery {dot}")]
    Incomplete {
        /// The first missing slot, one past its station's carried coverage.
        dot: RawDot,
    },
    /// The shadow carries an identity above the sealed join.
    #[error("the shadow carries post-seal identity {dot}")]
    BeyondSeal {
        /// The first carried high water above the sealed join.
        dot: RawDot,
    },
    /// The final reading contains unplaced or unsupported state.
    #[error("the sealed window carries unfoldable state at {dot}")]
    Unfoldable {
        /// The first unplaced birth or pending testimony.
        dot: Dot,
    },
}

/// A candidate stratum failed validation at the declaration cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EpochStratumError {
    /// The pair contexts do not cover the adopted cut.
    #[error("epoch stratum is incomplete at {dot}")]
    Incomplete {
        /// The first cut identity missing from both causal-pair contexts.
        dot: Dot,
    },
    /// State carries an identity above the declaration cut.
    #[error("epoch stratum identity {dot} lies above the adopted cut")]
    BeyondCut {
        /// The first above-cut identity in ascending pair order.
        dot: Dot,
    },
    /// The bounded state is not causally closed and foldable.
    #[error("epoch stratum is not sealed at {dot}")]
    Unsealed {
        /// The first unreachable text dot or pending movement testimony.
        dot: Dot,
    },
}
