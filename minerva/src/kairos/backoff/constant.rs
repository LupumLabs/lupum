use super::jitter::{Jitter, jitter_spins};
use super::{Backoff, spin};

/// A constant-intensity backoff: the same spin count every attempt, plus optional
/// jitter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantBackoff {
    spins: u32,
    jitter: Option<Jitter>,
}

impl ConstantBackoff {
    /// A backoff that spins `spins` times per attempt, plus a random extra
    /// count in `[0, jitter)`. With `rand`, the thread RNG supplies entropy;
    /// without it, a fixed LCG seed provides deterministic jitter.
    ///
    /// The signature is identical with or without `rand`. Use
    /// [`new_seeded`](Self::new_seeded) to choose a seed and retain deterministic
    /// behavior when another dependency enables `rand` through feature unification.
    ///
    /// The spin count is a relative contention knob, not a wall-clock duration: a
    /// clockless core cannot honor real time, so backoff is measured in spin-loop
    /// iterations.
    #[must_use]
    pub const fn new(spins: u32, jitter: Option<u32>) -> Self {
        let jitter = match jitter {
            Some(max) => Some(Jitter::Automatic(max)),
            None => None,
        };
        Self { spins, jitter }
    }

    /// A backoff with deterministic extra spins in `[0, max_extra_spins)`.
    ///
    /// The in-crate LCG folds `attempt` into `seed`. Distinct seeds can
    /// de-correlate contending sites; the sequence is feature-independent.
    /// Spin counts are relative contention knobs, not wall-clock durations.
    #[must_use]
    pub const fn new_seeded(spins: u32, seed: u64, max_extra_spins: u32) -> Self {
        Self {
            spins,
            jitter: Some(Jitter::Seeded(seed, max_extra_spins)),
        }
    }
}

impl Backoff for ConstantBackoff {
    fn backoff(&self, attempt: u32) {
        spin(
            self.spins
                .saturating_add(jitter_spins(self.jitter, attempt)),
        );
    }
}
