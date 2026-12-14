#[cfg(feature = "timing")]
use super::super::MovementBatchMoveProfile;
#[cfg(any(test, feature = "timing"))]
use super::super::cycle::CycleCheck;

pub(super) trait MovementObserver {
    #[cfg(any(test, feature = "timing"))]
    const OBSERVES_CYCLE_DETAILS: bool = false;

    type Mark: Copy;
    type Output;

    fn mark(&self) -> Self::Mark;
    fn play_searched(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        visits: usize,
        suffix_start: usize,
        raw_suffix_len: usize,
    );
    fn suffix_unwound(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        applied: usize,
        refused: usize,
    );
    fn suffix_edited(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        superseded: usize,
        replay_len: usize,
    );
    #[cfg(any(test, feature = "timing"))]
    fn cycle_checked(&mut self, since: Self::Mark, until: Self::Mark, check: CycleCheck);
    fn locus_replaced(&mut self);
    fn suffix_replayed(&mut self, since: Self::Mark, until: Self::Mark);
    fn topology_placed(&mut self, since: Self::Mark);
    fn record_composed(&mut self, since: Self::Mark);
    fn finish(self) -> Self::Output;
}

pub(super) struct UnobservedMovement;

impl MovementObserver for UnobservedMovement {
    type Mark = ();
    type Output = ();

    fn mark(&self) -> Self::Mark {}
    fn play_searched(&mut self, (): Self::Mark, (): Self::Mark, _: usize, _: usize, _: usize) {}
    fn suffix_unwound(&mut self, (): Self::Mark, (): Self::Mark, _: usize, _: usize) {}
    fn suffix_edited(&mut self, (): Self::Mark, (): Self::Mark, _: usize, _: usize) {}
    #[cfg(any(test, feature = "timing"))]
    fn cycle_checked(&mut self, (): Self::Mark, (): Self::Mark, _: CycleCheck) {}
    fn locus_replaced(&mut self) {}
    fn suffix_replayed(&mut self, (): Self::Mark, (): Self::Mark) {}
    fn topology_placed(&mut self, (): Self::Mark) {}
    fn record_composed(&mut self, (): Self::Mark) {}
    fn finish(self) -> Self::Output {}
}

#[cfg(feature = "timing")]
#[derive(Default)]
pub(super) struct MovementTimer {
    profile: MovementBatchMoveProfile,
}

#[cfg(feature = "timing")]
impl MovementObserver for MovementTimer {
    const OBSERVES_CYCLE_DETAILS: bool = true;

    type Mark = std::time::Instant;
    type Output = MovementBatchMoveProfile;

    fn mark(&self) -> Self::Mark {
        std::time::Instant::now()
    }

    fn play_searched(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        visits: usize,
        suffix_start: usize,
        raw_suffix_len: usize,
    ) {
        self.profile.topology.phases.play_search = until.duration_since(since);
        self.profile.topology.work.play_search_visits = visits;
        self.profile.topology.work.suffix_start = suffix_start;
        self.profile.topology.work.raw_suffix_len = raw_suffix_len;
    }

    fn suffix_unwound(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        applied: usize,
        refused: usize,
    ) {
        self.profile.topology.phases.suffix_unwind = until.duration_since(since);
        self.profile.topology.work.applied_plays_unwound = applied;
        self.profile.topology.work.refused_plays_skipped_unwind = refused;
    }

    fn suffix_edited(
        &mut self,
        since: Self::Mark,
        until: Self::Mark,
        superseded: usize,
        replay_len: usize,
    ) {
        self.profile.topology.phases.suffix_edit = until.duration_since(since);
        self.profile.topology.work.superseded_plays_removed = superseded;
        self.profile.topology.work.replay_len = replay_len;
    }

    fn cycle_checked(&mut self, since: Self::Mark, until: Self::Mark, check: CycleCheck) {
        let validation = &mut self.profile.topology.cycle_validation;
        validation.total += until.duration_since(since);
        check.add_to(&mut validation.work);
    }

    fn locus_replaced(&mut self) {
        self.profile.topology.work.locus_replacements += 1;
    }

    fn suffix_replayed(&mut self, since: Self::Mark, until: Self::Mark) {
        self.profile.topology.phases.suffix_replay = until.duration_since(since);
    }

    fn topology_placed(&mut self, since: Self::Mark) {
        self.profile.topology.total = since.elapsed();
        #[allow(deprecated)]
        {
            self.profile.topology_placement = self.profile.topology.total;
        }
    }

    fn record_composed(&mut self, since: Self::Mark) {
        self.profile.record_composition = since.elapsed();
    }

    fn finish(self) -> Self::Output {
        self.profile
    }
}
