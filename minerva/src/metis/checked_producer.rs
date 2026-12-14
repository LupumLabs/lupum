use core::fmt;

use super::{ClockCarrier, Event, Producer, VersionVector};
use crate::kairos::{DynClock, SkewExceeded, ToU16};

/// Causal event production with checks protecting the local allocation frontier.
///
/// The self coordinate starts at zero and is allocated locally by
/// [`try_produce`](Self::try_produce); neither receipt can raise it. Both
/// receipt methods reject claims above
/// that frontier before joining any dependencies or touching the clock. This
/// applies to local-origin echoes too: an event's own dot is its dependency
/// coordinate at `event.stamp.station_id()`.
///
/// These checks do not establish other-station dependency truth, authentication,
/// timestamp uniqueness, or durable recovery. Receipts within the local frontier
/// can still contain false history or forged content. Callers retain those trust
/// obligations and the clock's finite physical-horizon preconditions.
///
/// # Allocation ownership and restart
///
/// One producer must exclusively allocate each station's causal sequence in its
/// allocation plane, including against legacy [`Producer`] instances. Sharing or
/// borrowing a clock shares stamp generation, not allocation authority. The
/// clock's station identity is immutable, but a second producer using that same
/// identity can still allocate colliding dots.
///
/// [`new`](Self::new) is for a fresh allocation plane. It does not restore history.
/// A restart must use a previously unused station identity in the surrounding
/// plane, or an explicitly disjoint fresh plane. Reusing a station resets its
/// counter, loses its causal history, and can mint duplicate dots even with the
/// same shared clock. Same-station durable recovery requires an external recovery
/// protocol and is not provided by this constructor.
///
/// There is no conversion from an existing legacy producer, mutable inner access,
/// or `Clone`: legacy receipts may already have contaminated its self coordinate.
/// The existing extracted legacy contracts do not cover this additional wrapper.
pub struct CheckedProducer<C = DynClock> {
    inner: Producer<C>,
}

/// A receipt refused by [`CheckedProducer`].
///
/// Neither citation knowledge nor clock commitment changes on these errors.
/// A skew check samples the source, whose reads may themselves have effects;
/// a self-claim refusal does not read it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum ProducerObserveError {
    /// The event cites local events this producer has not allocated.
    #[error("local claim {claimed} exceeds allocation frontier {allocated}")]
    #[non_exhaustive]
    SelfClaimAhead {
        /// The event's dependency coordinate at this producer's station.
        claimed: u64,
        /// This producer's authoritative local allocation frontier.
        allocated: u64,
    },
    /// The stamp exceeds the caller's forward-skew bound.
    #[error(transparent)]
    SkewExceeded(#[from] SkewExceeded),
}

/// Local causal counter exhaustion, retaining the unconsumed payload.
///
/// No clock read, stamp mint, or knowledge change occurs on this refusal.
pub struct ProducerCounterExhausted<P> {
    payload: P,
}

impl<P> ProducerCounterExhausted<P> {
    /// Returns the payload for retry or another caller policy.
    #[must_use]
    pub fn into_payload(self) -> P {
        self.payload
    }

    /// Borrows the retained payload.
    #[must_use]
    pub const fn payload(&self) -> &P {
        &self.payload
    }
}

impl<P> fmt::Debug for ProducerCounterExhausted<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProducerCounterExhausted")
            .finish_non_exhaustive()
    }
}

impl<P> fmt::Display for ProducerCounterExhausted<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("local causal allocation counter is exhausted")
    }
}

impl<P> core::error::Error for ProducerCounterExhausted<P> {}

impl<C: ClockCarrier> CheckedProducer<C> {
    /// Creates an empty producer for a fresh allocation plane at this clock's
    /// station. Owned, borrowed, and shared carriers are accepted.
    ///
    /// The caller must ensure this station has not already allocated events in
    /// that plane, and that no other producer allocates its sequence. This is
    /// not a same-station restart or recovery operation; see the type contract.
    #[must_use]
    pub const fn new(clock: C) -> Self {
        Self {
            inner: Producer::new(clock),
        }
    }

    /// Allocates the next local causal counter and mints an event.
    ///
    /// # Errors
    ///
    /// Returns [`ProducerCounterExhausted`] with the payload when the frontier
    /// is `u64::MAX`, before touching the clock or knowledge. Otherwise the
    /// effect is [`Producer::produce`], retaining its allocation and caller
    /// time-source/tag panic behavior and finite clock-horizon limits. An
    /// abnormal exit can consume a counter before returning an event; the
    /// fresh-plane/recovery requirements also apply after that history loss.
    pub fn try_produce<P>(
        &mut self,
        kairotic: impl ToU16,
        payload: P,
    ) -> Result<Event<P>, ProducerCounterExhausted<P>> {
        if self.knowledge().get(self.station_id()) == u64::MAX {
            return Err(ProducerCounterExhausted { payload });
        }
        Ok(self.inner.produce(kairotic, payload))
    }

    /// Joins citation claims and receives the stamp if the event's self
    /// coordinate does not exceed the local allocation frontier.
    ///
    /// Lower/equal claims and self echoes are admitted; receipt is a clock tick,
    /// so replay is not a literal no-op. Admission does not authenticate the
    /// origin, content, or dependency history. No coordinate is dropped.
    ///
    /// # Errors
    ///
    /// Returns [`ProducerObserveError::SelfClaimAhead`] before changing either
    /// component or reading the time source when a local claim is unallocated.
    pub fn observe<P>(&mut self, event: &Event<P>) -> Result<(), ProducerObserveError> {
        self.check_self_claim(event)?;
        self.inner.observe(event);
        Ok(())
    }

    /// Performs [`observe`](Self::observe) only within the forward-skew bound,
    /// in the time source's units. The self-claim check precedes the source read.
    ///
    /// # Errors
    ///
    /// Returns [`ProducerObserveError`] without changing citation knowledge or
    /// clock commitment. Skew refusal may still advance a side-effecting source.
    pub fn try_observe<P>(
        &mut self,
        event: &Event<P>,
        max_forward_skew: u64,
    ) -> Result<(), ProducerObserveError> {
        self.check_self_claim(event)?;
        self.inner.try_observe(event, max_forward_skew)?;
        Ok(())
    }

    /// The immutable station identity supplied by the carried clock.
    #[must_use]
    pub fn station_id(&self) -> u32 {
        self.inner.station_id()
    }

    /// Citation knowledge. The self coordinate is the authoritative allocation
    /// frontier; remote coordinates remain unverified citation high-waters.
    #[must_use]
    pub const fn knowledge(&self) -> &VersionVector {
        self.inner.knowledge()
    }

    fn check_self_claim<P>(&self, event: &Event<P>) -> Result<(), ProducerObserveError> {
        let station = self.station_id();
        let allocated = self.knowledge().get(station);
        let claimed = event.deps.get(station);
        if claimed > allocated {
            return Err(ProducerObserveError::SelfClaimAhead { claimed, allocated });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
