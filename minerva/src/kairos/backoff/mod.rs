mod constant;
mod exponential;
mod jitter;
mod model;

pub use constant::ConstantBackoff;
pub use exponential::ExponentialBackoff;
pub use model::ModelBasedBackoff;

/// Strategy for spacing out contended compare-and-swap retries.
pub trait Backoff: Send + Sync + core::fmt::Debug {
    /// Spins briefly before the next retry. `attempt` is 1-based.
    ///
    /// Generation is infallible and retries until the CAS commits, so this never
    /// signals "give up"; it only spaces out the loser of a CAS race. The currency
    /// is spin-loop iterations, not wall-clock time: the `no_std` core has no clock
    /// to measure a delay against, and reusing the stamp
    /// [`TimeSource`](crate::kairos::TimeSource) would
    /// conflate advancing logical time with measuring a wait. A strategy wanting
    /// real wall-time backoff (meaningful only with an OS clock) must read that
    /// clock itself; this seam stays time-free.
    ///
    /// The trait is implementable, but
    /// [`ClockConfig`](crate::kairos::ClockConfig) accepts only the closed
    /// [`BackoffStrategy`] set, so an external implementation cannot be
    /// installed in a clock today.
    fn backoff(&self, attempt: u32);
}

/// Spins `count` times as a pure contention-reduction hint.
///
/// The CAS loop is correct with no backoff at all; spinning only lowers the odds
/// that the losers of a race re-collide. Iterations, not nanoseconds, are the
/// honest unit on a clockless core.
fn spin(count: u32) {
    for _ in 0..count {
        core::hint::spin_loop();
    }
}

/// Closed set of built-in backoff strategies.
///
/// The jitter parameter of [`ConstantBackoff::new`] and
/// [`ExponentialBackoff::new`] is `Option<u32>` in every feature set. `rand`
/// changes the entropy source, not the call shape. Use their `new_seeded`
/// constructors for deterministic jitter independent of feature unification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackoffStrategy {
    /// A backoff strategy using a constant delay with optional jitter.
    Constant(ConstantBackoff),
    /// A backoff strategy using an exponential delay with optional jitter.
    Exponential(ExponentialBackoff),
    /// A backoff strategy using a precomputed array of delays.
    ModelBased(ModelBasedBackoff),
}

impl Backoff for BackoffStrategy {
    fn backoff(&self, attempt: u32) {
        match self {
            Self::Constant(b) => b.backoff(attempt),
            Self::Exponential(b) => b.backoff(attempt),
            Self::ModelBased(b) => b.backoff(attempt),
        }
    }
}
