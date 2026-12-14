use super::super::PlacementEffect;
use super::super::ancestry::{
    AncestryQueryError, AncestryRelation, Coordinate, CoordinateError, QueryError,
};
use super::super::identity::IdentityPlane;
use super::super::placement::Dot;

/// Failure to borrow exact ancestry from a recension.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AncestryAdmissionError {
    /// The effective reading contains at least one unplaced identity.
    #[error("exact ancestry requires a fully placed effective reading")]
    UnplacedReading,
    /// The derived coordinate could not cover or validate the effective plane.
    #[error("the exact ancestry coordinate is unavailable")]
    Coordinate(#[source] CoordinateError),
}

/// A borrow-scoped exact ancestry capability over one effective reading.
pub struct ExactAncestry<'a> {
    coordinate: &'a mut Coordinate,
}

impl<'a> ExactAncestry<'a> {
    pub(super) const fn new(coordinate: &'a mut Coordinate) -> Self {
        Self { coordinate }
    }

    /// Returns the inclusive relation from `descendant` to `ancestor`.
    ///
    /// # Errors
    ///
    /// Returns a typed error for unknown operands or bounded structural
    /// exhaustion. Admission guarantees a fully placed reading.
    pub fn relation(
        &mut self,
        descendant: Dot,
        ancestor: Dot,
    ) -> Result<AncestryRelation, AncestryQueryError> {
        self.coordinate
            .relation(descendant, ancestor)
            .map_err(QueryError::into_public)
    }
}

pub(super) fn synchronize_coordinate(
    coordinate: &mut Coordinate,
    skeleton: &IdentityPlane,
    first_unplaced: Option<Dot>,
    effect: PlacementEffect,
) -> Result<(), CoordinateError> {
    match effect {
        PlacementEffect::Unchanged => {}
        PlacementEffect::Reparented { dot, parent } => {
            coordinate.replace_parent(dot, parent)?;
        }
        PlacementEffect::Parked(region) => {
            for dot in region {
                coordinate.park(dot)?;
            }
        }
        PlacementEffect::Repaired(region) => {
            for dot in region {
                let parent = skeleton
                    .get(&dot)
                    .ok_or(CoordinateError::InvariantViolation)?
                    .anchor
                    .dot();
                coordinate.repair(dot, parent)?;
            }
        }
    }
    coordinate.publish_state(first_unplaced);
    Ok(())
}
