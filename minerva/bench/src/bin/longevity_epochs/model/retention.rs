//! Retained-state accounting at epoch boundaries.

use minerva::metis::{EpochProjection, EpochShadowProfile, SealedEpoch};

use super::{Delta, Moves, Text};

#[derive(Clone, Copy, Default)]
pub(super) struct PairCounts {
    pub(super) text_skeleton: usize,
    pub(super) testimonies: usize,
    pub(super) context_stations: usize,
    pub(super) context_exceptions: usize,
}

impl PairCounts {
    pub(super) fn of(text: &Text, moves: &Moves) -> Self {
        Self {
            text_skeleton: text.store().profile().skeleton_dots,
            testimonies: moves.store().len(),
            context_stations: text.context().station_count() + moves.context().station_count(),
            context_exceptions: text.context().exceptions_len() + moves.context().exceptions_len(),
        }
    }

    pub(super) fn of_log(log: &[(Vec<minerva::metis::RawDot>, Delta)]) -> Self {
        log.iter().fold(Self::default(), |mut counts, (_, delta)| {
            let delta = match delta {
                Delta::Text(text) => Self {
                    text_skeleton: text.store().profile().skeleton_dots,
                    testimonies: 0,
                    context_stations: text.context().station_count(),
                    context_exceptions: text.context().exceptions_len(),
                },
                Delta::Moves(moves) => Self {
                    text_skeleton: 0,
                    testimonies: moves.store().len(),
                    context_stations: moves.context().station_count(),
                    context_exceptions: moves.context().exceptions_len(),
                },
            };
            counts.add(delta);
            counts
        })
    }

    fn add(&mut self, other: Self) {
        self.text_skeleton = self
            .text_skeleton
            .checked_add(other.text_skeleton)
            .expect("retained text count fits usize");
        self.testimonies = self
            .testimonies
            .checked_add(other.testimonies)
            .expect("retained testimony count fits usize");
        self.context_stations = self
            .context_stations
            .checked_add(other.context_stations)
            .expect("retained context-row count fits usize");
        self.context_exceptions = self
            .context_exceptions
            .checked_add(other.context_exceptions)
            .expect("retained context-exception count fits usize");
    }
}

/// Every variable-size document-state component retained just before a seal.
pub(super) struct RetentionPeak {
    pub(super) frozen: PairCounts,
    pub(super) opening_base: PairCounts,
    pub(super) generation_log: PairCounts,
    pub(super) shadow: EpochShadowProfile,
    pub(super) native: PairCounts,
    pub(super) native_log: PairCounts,
    pub(super) lineage_epochs: usize,
    pub(super) lineage_protocol_dots: usize,
    pub(super) lineage_join_entries: usize,
}

pub(super) struct BoundaryWitness {
    pub(super) sealed: SealedEpoch,
    pub(super) projection: EpochProjection,
    pub(super) base_text: Text,
    pub(super) base_moves: Moves,
}

impl RetentionPeak {
    pub(super) fn total_text_skeleton(&self) -> usize {
        [
            self.frozen.text_skeleton,
            self.opening_base.text_skeleton,
            self.generation_log.text_skeleton,
            self.shadow.text.skeleton_dots,
            self.shadow.recension.sequence.skeleton_dots,
            self.native.text_skeleton,
            self.native_log.text_skeleton,
        ]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .expect("retained text count fits usize")
    }

    pub(super) fn total_testimonies(&self) -> usize {
        [
            self.frozen.testimonies,
            self.opening_base.testimonies,
            self.generation_log.testimonies,
            self.shadow.testimonies,
            self.native.testimonies,
            self.native_log.testimonies,
        ]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .expect("retained testimony count fits usize")
    }

    pub(super) fn total_context_stations(&self) -> usize {
        [
            self.frozen.context_stations,
            self.opening_base.context_stations,
            self.generation_log.context_stations,
            self.shadow.text_context_stations,
            self.shadow.movement_context_stations,
            self.native.context_stations,
            self.native_log.context_stations,
        ]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .expect("retained context-row count fits usize")
    }

    pub(super) fn total_context_exceptions(&self) -> usize {
        [
            self.frozen.context_exceptions,
            self.opening_base.context_exceptions,
            self.generation_log.context_exceptions,
            self.shadow.text_context_exceptions,
            self.shadow.movement_context_exceptions,
            self.native.context_exceptions,
            self.native_log.context_exceptions,
        ]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .expect("retained context-exception count fits usize")
    }
}
