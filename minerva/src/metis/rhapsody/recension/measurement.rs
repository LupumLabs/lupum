use super::super::RhapsodyProfile;
use super::super::ancestry::{AncestryProfile, Coordinate};
use super::{CoordinateError, Recension};

/// Structural accounting for every variable-size component of a maintained
/// effective reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct RecensionProfile {
    /// The materialized sequence coordinates.
    pub sequence: RhapsodyProfile,
    /// The exact ancestry coordinate, or its structural unavailability.
    pub ancestry: Result<AncestryProfile, CoordinateError>,
    /// Refused move verdicts retained in replay order.
    pub refused: usize,
    /// Allocated refused-verdict slots.
    pub refused_capacity: usize,
    /// Pending testimony dots awaiting their targets.
    pub pending: usize,
    /// Allocated pending-testimony slots.
    pub pending_capacity: usize,
    /// Participating move plays in the unwind log.
    pub plays: usize,
    /// Allocated unwind-log slots.
    pub play_capacity: usize,
    /// Monotone anchored-dot guard entries.
    pub anchored: usize,
    /// Unborn termini tracked for replay.
    pub dangling: usize,
    /// Testimonies in the last-collated record.
    pub folded: usize,
    /// Station rows in the last-collated woven mark.
    pub woven_mark_stations: usize,
    /// Sparse entries in the last-collated woven mark.
    pub woven_mark_exceptions: usize,
    /// Station fibers in the last-collated visible mark.
    pub visible_mark_stations: usize,
    /// Nonzero pages in the last-collated visible mark.
    pub visible_mark_pages: usize,
}

impl Recension {
    /// Captures the effective sequence's structural measurement profile.
    #[must_use]
    pub fn profile(&self) -> RecensionProfile {
        RecensionProfile {
            sequence: self.performed.profile(),
            ancestry: self
                .ancestry
                .as_ref()
                .map(Coordinate::profile)
                .map_err(|error| *error),
            refused: self.refused.len(),
            refused_capacity: self.refused.capacity(),
            pending: self.pending.len(),
            pending_capacity: self.pending.capacity(),
            plays: self.plays.len(),
            play_capacity: self.plays.capacity(),
            anchored: self.anchored.len(),
            dangling: self.dangling.len(),
            folded: self.folded.len(),
            woven_mark_stations: self.woven_mark.station_count(),
            woven_mark_exceptions: self.woven_mark.exceptions_len(),
            visible_mark_stations: self.visible_mark.station_count(),
            visible_mark_pages: self.visible_mark.page_count(),
        }
    }
}
