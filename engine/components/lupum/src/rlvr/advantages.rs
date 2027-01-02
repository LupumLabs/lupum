//! Share the same hard gate across typed episodes and host receipts.

use super::{EpisodeId, GroupAdvantageReport, OptimizerError, ValidatedName, Verdict};
use crate::kernel::score_gate;
use alloc::vec::Vec;
use core::{fmt, num::NonZeroU64};
use lupo::RolloutReward;

/// Failure to stage or evaluate a group of rewards.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum AdvantageError {
    /// Could not reserve space for the bounded reward table.
    Storage,
    /// The optimizer rejected the group.
    Optimizer(OptimizerError),
}

impl fmt::Display for AdvantageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Storage => f.write_str("reward storage unavailable"),
            Self::Optimizer(error) => error.fmt(f),
        }
    }
}

impl core::error::Error for AdvantageError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Storage => None,
            Self::Optimizer(error) => Some(error),
        }
    }
}

pub(crate) fn advantages(
    task: &ValidatedName,
    signals: impl ExactSizeIterator<Item = (EpisodeId, Verdict)>,
    work_per_bp: Option<NonZeroU64>,
) -> Result<GroupAdvantageReport, AdvantageError> {
    let count = signals.len();
    let mut rewards = Vec::new();
    rewards
        .try_reserve_exact(count)
        .map_err(|_| AdvantageError::Storage)?;
    let mut passed = Vec::new();
    passed
        .try_reserve_exact(count)
        .map_err(|_| AdvantageError::Storage)?;
    let unit = work_per_bp.map_or(0, NonZeroU64::get);
    let mut best_fail = i32::MIN;
    let mut worst_pass = i32::MAX;
    for (episode_id, verdict) in signals {
        let score_bps = score_gate::adjust(verdict.score_bps, verdict.cost_work, unit);
        if verdict.passed {
            worst_pass = worst_pass.min(score_bps);
        } else {
            best_fail = best_fail.max(score_bps);
        }
        rewards
            .try_reserve(1)
            .map_err(|_| AdvantageError::Storage)?;
        passed.try_reserve(1).map_err(|_| AdvantageError::Storage)?;
        rewards.push(RolloutReward {
            episode_id,
            score_bps,
        });
        passed.push(verdict.passed);
    }

    // Ordered disjoint ranges preserve the exact charged scores without re-iterating.
    if let Some(boundary) = score_gate::floor(best_fail, worst_pass) {
        for (reward, ok) in rewards.iter_mut().zip(passed) {
            reward.score_bps = score_gate::clip(ok, reward.score_bps, boundary);
        }
    }
    lupo::compute_group_advantages(task.clone(), &rewards).map_err(AdvantageError::Optimizer)
}

#[cfg(feature = "host")]
impl From<&super::VerifierSignal> for Verdict {
    fn from(signal: &super::VerifierSignal) -> Self {
        Self {
            passed: signal.passed,
            score_bps: signal.score_bps(),
            cost_work: signal.cost_work,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn report(group: &[(bool, i32, u64)], unit: NonZeroU64) -> GroupAdvantageReport {
        let signals = group
            .iter()
            .enumerate()
            .map(|(id, &(passed, score, work))| {
                (
                    EpisodeId(id as u64),
                    Verdict::new(passed, score, work).unwrap(),
                )
            });
        advantages(&ValidatedName::new("cost").unwrap(), signals, Some(unit)).unwrap()
    }

    #[test]
    fn crossing_the_gate_by_spending_more_cannot_turn_a_loss_into_a_win() {
        let score = |work| {
            report(
                &[(true, 1, work), (true, 100, 0), (false, 0, 0)],
                NonZeroU64::MIN,
            )
        };
        let before = score(0);
        let after = score(1);
        assert_eq!(before.advantages[0].rloo_advantage, -0.0049);
        assert_eq!(after.advantages[0].rloo_advantage, -0.00495);
        assert!(after.advantages[0].centered_advantage < before.advantages[0].centered_advantage);
    }

    #[test]
    fn single_pass_accepts_non_clone_exact_size_iterator() {
        struct OnceIter(alloc::vec::IntoIter<(EpisodeId, Verdict)>);
        impl Iterator for OnceIter {
            type Item = (EpisodeId, Verdict);
            fn next(&mut self) -> Option<Self::Item> {
                self.0.next()
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.0.size_hint()
            }
        }
        impl ExactSizeIterator for OnceIter {}

        let items = alloc::vec![
            (EpisodeId(0), Verdict::new(true, 10, 0).unwrap()),
            (EpisodeId(1), Verdict::new(false, 500, 0).unwrap()),
        ];
        let out = advantages(
            &ValidatedName::new("single").unwrap(),
            OnceIter(items.into_iter()),
            None,
        )
        .unwrap();
        assert!(out.advantages[0].reward > out.advantages[1].reward);
    }

    proptest! {
        #[test]
        fn more_work_never_improves_the_charged_lane(
            mut group in prop::collection::vec((any::<bool>(), -10000..=10000i32, 0..100_000u64), 1..12),
            index in 0..12usize, extra in prop_oneof![1..=100_000u64, Just(u64::MAX)],
            unit in 1..500u64
        ) {
            let i = index % group.len();
            let unit = NonZeroU64::new(unit).unwrap();
            let before = report(&group, unit);
            group[i].2 = group[i].2.saturating_add(extra);
            let after = report(&group, unit);
            let (a, b) = (&before.advantages[i], &after.advantages[i]);
            prop_assert!(b.reward <= a.reward);
            prop_assert!(b.centered_advantage <= a.centered_advantage);
            prop_assert!(b.rloo_advantage <= a.rloo_advantage);
        }
    }
}
