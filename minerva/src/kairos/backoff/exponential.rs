use super::jitter::{Jitter, jitter_spins};
use super::{Backoff, spin};

/// An exponential backoff: the spin count doubles each attempt, capped at a
/// maximum, plus optional jitter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExponentialBackoff {
    base_spins: u32,
    max_spins: u32,
    jitter: Option<Jitter>,
}

impl ExponentialBackoff {
    /// A backoff whose spin count starts at `base_spins`, doubles each attempt, and
    /// caps at `max_spins`, plus an extra count in `[0, jitter)`. With `rand`,
    /// the thread RNG supplies entropy; without it, a fixed LCG seed provides
    /// deterministic jitter. The signature is identical in both cases; use
    /// [`new_seeded`](Self::new_seeded) for feature-independent behavior.
    ///
    /// Spin counts are relative contention knobs, not wall-clock durations.
    #[must_use]
    pub const fn new(base_spins: u32, max_spins: u32, jitter: Option<u32>) -> Self {
        let jitter = match jitter {
            Some(max) => Some(Jitter::Automatic(max)),
            None => None,
        };
        Self {
            base_spins,
            max_spins,
            jitter,
        }
    }

    /// A backoff whose spin count starts at `base_spins`, doubles each attempt, and
    /// caps at `max_spins`, with deterministic extra spins in
    /// `[0, max_extra_spins)`. The in-crate LCG folds `attempt` into `seed`;
    /// its sequence is feature-independent.
    ///
    /// Spin counts are relative contention knobs, not wall-clock durations.
    #[must_use]
    pub const fn new_seeded(
        base_spins: u32,
        max_spins: u32,
        seed: u64,
        max_extra_spins: u32,
    ) -> Self {
        Self {
            base_spins,
            max_spins,
            jitter: Some(Jitter::Seeded(seed, max_extra_spins)),
        }
    }

    /// Spin count for `attempt`: `base_spins << (attempt - 1)`, saturating, capped
    /// at `max_spins`. The shift is bounded at 31 because attempts are unbounded
    /// under infallible generation and `1u32 << 32` would overflow; past the cap the
    /// count pins at `max_spins`.
    pub(in crate::kairos) const fn spins(&self, attempt: u32) -> u32 {
        let shift = attempt.saturating_sub(1);
        let shift = if shift > 31 { 31 } else { shift };
        let scaled = self.base_spins.saturating_mul(1u32 << shift);
        if scaled < self.max_spins {
            scaled
        } else {
            self.max_spins
        }
    }
}

impl Backoff for ExponentialBackoff {
    fn backoff(&self, attempt: u32) {
        spin(
            self.spins(attempt)
                .saturating_add(jitter_spins(self.jitter, attempt)),
        );
    }
}
