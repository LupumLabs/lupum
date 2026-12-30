//! Host verification of settled component results.
//!
//! A task group binds one operation and one verifier. The host assigns episode
//! IDs and checks policy-approved receipts against independent evidence.
//! Neither a proposal nor a guest-supplied score is a verification event.

use alloc::{
    collections::{BTreeMap, btree_map::Entry},
    vec::Vec,
};
use core::{fmt, num::NonZeroU16};

pub use lupo;
use lupo::loup::pipeline::{MAX_SCORE_BPS, MIN_SCORE_BPS};
pub use lupo::loup::{EpisodeId, ValidatedName, VerifierSignal};
use lupo::{GroupAdvantageReport, OptimizerError, RolloutReward};

use super::{Receipt, Revision, Rollout};
use crate::{Component, Manifest};

/// A host verifier's proposed assessment. A hard pass and a graded reward
/// are independent. Out-of-range scores are refused before recording.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Hard verification result.
    pub passed: bool,
    /// Signed integer reward from -10,000 through 10,000.
    pub score_bps: i32,
    /// Work spent on verification alone.
    pub cost_work: u64,
}

/// Bounded observations for one task. The verifier never receives a
/// component, private state, a pending settlement or the original request.
pub struct Group<V> {
    task: ValidatedName,
    operation: &'static str,
    verifier: ValidatedName,
    capacity: NonZeroU16,
    verify: V,
    observations: BTreeMap<EpisodeId, (Revision, VerifierSignal)>,
}

impl<V, E> Group<V>
where
    V: Fn(&Receipt) -> Result<Verdict, E>,
{
    /// Bind a host function to an approved operation and task. Reuse the
    /// same independent reference data across all comparable episodes.
    pub fn new(
        task: ValidatedName,
        manifest: Manifest,
        verifier: ValidatedName,
        capacity: NonZeroU16,
        verify: V,
    ) -> Self {
        Self {
            task,
            operation: manifest.name(),
            verifier,
            capacity,
            verify,
            observations: BTreeMap::new(),
        }
    }

    /// Score an exact current revision once, even across groups. A verifier
    /// refusal records nothing and permits a retry. No text from the receipt
    /// or verifier crosses into the signal.
    pub fn score<C: Component>(
        &mut self,
        episode: EpisodeId,
        rollout: &mut Rollout<C>,
        revision: &Revision,
    ) -> Result<&VerifierSignal, ScoreError<E>> {
        if rollout.manifest().name() != self.operation {
            return Err(ScoreError::Operation);
        }
        let receipt = rollout
            .current
            .receipt
            .as_mut()
            .filter(|r| r.revision() == revision)
            .ok_or(ScoreError::Stale)?;
        if receipt.scored {
            return Err(ScoreError::AlreadyScored);
        }
        let full = self.observations.len() >= usize::from(self.capacity.get());
        let Entry::Vacant(slot) = self.observations.entry(episode) else {
            return Err(ScoreError::Duplicate(episode));
        };
        if full {
            return Err(ScoreError::Full);
        }
        let verdict = (self.verify)(receipt).map_err(ScoreError::Verifier)?;
        if !(MIN_SCORE_BPS..=MAX_SCORE_BPS).contains(&verdict.score_bps) {
            return Err(ScoreError::Reward);
        }
        let signal = VerifierSignal::new(
            self.verifier.clone(),
            verdict.passed,
            verdict.score_bps,
            verdict.cost_work,
            "",
        );
        let observation = slot.insert((revision.clone(), signal));
        receipt.scored = true;
        Ok(&observation.1)
    }

    /// Inspect the exact scored revision and its verifier signal.
    pub fn observation(&self, episode: EpisodeId) -> Option<(&Revision, &VerifierSignal)> {
        self.observations
            .get(&episode)
            .map(|(rev, signal)| (rev, signal))
    }

    /// Compute GRPO and RLOO advantages over the admitted episodes. This
    /// does not create model responses, route choices or billing records.
    pub fn advantages(&self) -> Result<GroupAdvantageReport, OptimizerError> {
        let rewards: Vec<_> = self
            .observations
            .iter()
            .map(|(&episode_id, (_, signal))| RolloutReward {
                episode_id,
                score_bps: signal.score_bps(),
            })
            .collect();
        lupo::compute_group_advantages(self.task.clone(), &rewards)
    }
}

/// No observation or scoring right was consumed by this refusal.
#[derive(PartialEq, Eq)]
pub enum ScoreError<E> {
    /// The rollout belongs to a different operation.
    Operation,
    /// Uncommitted, foreign or superseded revision.
    Stale,
    /// The current revision has already been scored.
    AlreadyScored,
    /// The task already has an observation for this episode.
    Duplicate(EpisodeId),
    /// The host's episode ceiling was reached.
    Full,
    /// The host verifier could not establish a verdict.
    Verifier(E),
    /// The proposed score exceeds the signed basis-point range.
    Reward,
}

impl<E> fmt::Display for ScoreError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Operation => "different operation",
            Self::Stale => "stale revision",
            Self::AlreadyScored => "revision already scored",
            Self::Duplicate(_) => "duplicate episode",
            Self::Full => "task group full",
            Self::Verifier(_) => "verification refused",
            Self::Reward => "reward out of range",
        })
    }
}

// Verifier evidence is available only by explicitly matching the variant.
impl<E> fmt::Debug for ScoreError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<E> core::error::Error for ScoreError<E> {}
