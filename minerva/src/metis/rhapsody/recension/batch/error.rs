use crate::metis::dot::RawDot;

use super::super::super::ancestry::CoordinateError;
use super::super::super::placement::Dot;

/// A forward movement batch refused before it could mutate the record.
///
/// The batch fast path is deliberately narrower than the total
/// [`super::super::Recension::collate`] contract. It accepts only
/// placed-to-placed moves whose ranks strictly extend the replay. Those are
/// the live editor shape: each accepted move changes the batch's effective
/// topology immediately, while the positional thread is materialized once
/// when the batch ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum MovementBatchError {
    /// The composer cannot mint another fresh testimony dot at this station.
    #[error("the movement composer station exhausted its dot space")]
    StationExhausted {
        /// The exhausted station.
        station: u32,
    },
    /// Some woven identity is not placed in the current effective topology.
    #[error("the movement batch requires a fully placed effective topology")]
    UnplacedReading,
    /// A fully placed reading could not admit its exact ancestry coordinate.
    #[error("the exact ancestry coordinate is unavailable")]
    AncestryUnavailable(#[source] CoordinateError),
    /// Tentative suffix replay did not restore a fully placed result.
    #[error("moving {target:?} leaves {first_unplaced:?} unplaced")]
    UnplacedResult {
        /// The requested movement target.
        target: RawDot,
        /// The first effective identity left without a place.
        first_unplaced: RawDot,
    },
    /// The target has no effective locus in this recension.
    #[error("the movement target is not woven")]
    UnknownTarget {
        /// The requested target.
        target: RawDot,
    },
    /// The target is pending behind an unborn anchor.
    #[error("the movement target is not placed")]
    UnplacedTarget {
        /// The requested target.
        target: RawDot,
    },
    /// The destination anchor has no effective locus in this recension.
    #[error("the movement anchor is not woven")]
    UnknownAnchor {
        /// The requested anchor dot.
        anchor: RawDot,
    },
    /// The destination anchor is pending behind an unborn anchor.
    #[error("the movement anchor is not placed")]
    UnplacedAnchor {
        /// The requested anchor dot.
        anchor: RawDot,
    },
    /// The move does not extend the replay's rank order.
    #[error("the movement rank does not strictly extend the replay")]
    NonmonotonicRank,
    /// A caller-selected supersession witness is not retained.
    #[error("the selected movement witness {witness:?} is not retained")]
    UnknownSuperseded {
        /// The absent testimony identity.
        witness: Dot,
    },
    /// A caller-selected supersession witness names another target.
    #[error("the selected movement witness {witness:?} names {actual:?}, not {target:?}")]
    SupersededTargetMismatch {
        /// The testimony identity whose payload disagrees.
        witness: Dot,
        /// The requested movement target.
        target: RawDot,
        /// The target named by the retained testimony.
        actual: RawDot,
    },
}
