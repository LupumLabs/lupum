#[cfg(feature = "rand")]
use rand::Rng;

/// The built-in strategies keep one constructor signature across feature sets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Jitter {
    /// Thread entropy with `rand`; a fixed fallback seed without it.
    Automatic(u32),
    /// The same deterministic sequence regardless of enabled features.
    Seeded(u64, u32),
}

/// A minimal MINSTD LCG for explicitly seeded jitter and the `no_std` fallback.
struct LcgJitter {
    state: u64,
}

impl LcgJitter {
    /// A generator seeded with `seed`, forced non-zero.
    const fn new(seed: u64) -> Self {
        Self { state: seed | 1 }
    }

    // MINSTD parameters: a = 48271, c = 0, m = 2^31 - 1 (a Mersenne prime).
    const fn next(&mut self) -> u64 {
        const M: u64 = (1u64 << 31) - 1;
        self.state = self.state.wrapping_mul(48271) % M;
        self.state
    }

    /// A deterministic jitter in `[0, max_spins)` for this attempt. Folding
    /// `attempt` into the seed varies the value across a thread's retries without
    /// interior mutability, so the shared strategy needs none.
    fn spins(seed: u64, attempt: u32, max_spins: u32) -> u32 {
        if max_spins == 0 {
            return 0;
        }
        let mut lcg = Self::new(seed.wrapping_add(u64::from(attempt)));
        // The modulo lands in [0, max_spins), so the narrowing cast cannot truncate.
        u32::try_from(lcg.next() % u64::from(max_spins)).unwrap_or(0)
    }
}

/// Extra spin iterations of jitter for `attempt`, or `0` when jitter is disabled.
///
/// Explicit seeds always use the LCG. Automatic jitter uses thread entropy when
/// available, otherwise a fixed seed that callers can override with `new_seeded`.
pub(super) fn jitter_spins(jitter: Option<Jitter>, attempt: u32) -> u32 {
    match jitter {
        None => 0,
        Some(Jitter::Seeded(seed, max)) => LcgJitter::spins(seed, attempt, max),
        Some(Jitter::Automatic(max)) => {
            #[cfg(feature = "rand")]
            {
                if max == 0 {
                    0
                } else {
                    rand::rng().random_range(0..max)
                }
            }
            #[cfg(not(feature = "rand"))]
            {
                LcgJitter::spins(1, attempt, max)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Jitter, jitter_spins};

    #[test]
    fn seeded_jitter_retains_the_legacy_sequence_in_every_feature_set() {
        let jitter = Some(Jitter::Seeded(123, 16));
        let actual: [u32; 5] =
            core::array::from_fn(|attempt| jitter_spins(jitter, u32::try_from(attempt).unwrap()));
        assert_eq!(actual, [5, 3, 3, 1, 1]);
        assert_eq!(jitter_spins(Some(Jitter::Seeded(u64::MAX, 0)), u32::MAX), 0);
        assert_eq!(jitter_spins(Some(Jitter::Automatic(0)), u32::MAX), 0);
        assert_eq!(jitter_spins(None, u32::MAX), 0);
    }
}
