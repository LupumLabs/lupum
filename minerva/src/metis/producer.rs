extern crate alloc;

use alloc::sync::Arc;

use crate::kairos::{Clock, DynClock, SkewExceeded, TimeSource, ToU16};

use super::{Event, VersionVector};

pub(super) struct ExtractionTimeSource(u64);

impl TimeSource for ExtractionTimeSource {
    fn now(&self) -> u64 {
        self.0
    }
}

/// Local causal event production over one validated station clock.
///
/// [`produce`](Self::produce) increments the local causal counter, snapshots
/// the dependency vector, and mints a stamp after the observed history.
/// [`observe`](Self::observe) joins an event's dependency claims and receives
/// its stamp. [`try_observe`](Self::try_observe) performs the same receipt only
/// within the caller's physical-skew bound; refusal changes neither component.
/// Dependency truth remains a caller premise.
///
/// # Ownership
///
/// The sealed [`ClockCarrier`] accepts an owned [`Clock`], `&Clock<TS>`, or
/// `Arc<Clock<TS>>`. The default owns [`DynClock`]; inferred construction can
/// retain a concrete source. Every carrier preserves the clock's lock-free
/// contract. Share one logical clock across the station's stamping sites.
///
/// One producer owns each station's causal allocation plane. Independent
/// producers in the same plane can mint colliding dots despite sharing a clock.
/// Planes later adopted together need an explicitly shared allocation ledger.
///
/// # Receipt and delivery
///
/// Compose with an [`Ideal`](crate::metis::Ideal): the producer tracks causal
/// citations while the buffer controls release. Observing trusted arrivals in
/// any order preserves knowledge joins and stamp dominance, although exact
/// clock values can differ. At an untrusted dependency boundary, learning from
/// causal releases avoids propagating unresolved citations into local output.
/// Neither choice establishes durable application progress.
///
/// Produced events are already counted locally. Feeding a self-echo back is
/// unnecessary and advances the clock again. Payloads are not retained by the
/// producer, so its methods, rather than the struct, are payload-generic.
///
/// [`new`](Self::new) reuses the carrier's validated station identity.
/// `try_observe` is the explicit receive-refusal path. These signatures do not
/// establish panic freedom for allocation or caller-supplied time sources.
pub struct Producer<C = DynClock> {
    /// Identity (`clock.station_id()`), stamp source, *and* high-water. Identity is
    /// single-sourced here, so the producer never holds a `station_id` that could
    /// disagree with the clock; the clock is also the high-water, since each
    /// [`observe`](Self::observe) folds a receipt in via
    /// [`Clock::observe`](crate::kairos::Clock::observe), so a plain
    /// [`now`](crate::kairos::Clock::now) mint already dominates every observed stamp.
    /// Held through a `ClockCarrier` (owned, borrowed, or shared).
    clock: C,
    /// Citation knowledge: `knowledge[self]` is this station's produced count;
    /// `knowledge[k]` is the greatest station-`k` index cited by an observed event.
    /// It is not an exact receipt set; use [`DotSet`](crate::metis::DotSet) for possession.
    knowledge: VersionVector,
}

/// An ownership carrier that gives a producer one validated lock-free HLC.
///
/// This trait is sealed: producers accept an owned [`Clock`], `&Clock<TS>`, or
/// `Arc<Clock<TS>>`, but callers cannot substitute a different minting machine
/// or weaken its progress contract.
pub trait ClockCarrier: private::Sealed {
    /// The clock's physical-time source.
    type Source: TimeSource;

    /// Borrows the carried clock.
    fn clock(&self) -> &Clock<Self::Source>;
}

impl<TS: TimeSource> ClockCarrier for Clock<TS> {
    type Source = TS;

    fn clock(&self) -> &Clock<Self::Source> {
        self
    }
}

impl<TS: TimeSource> ClockCarrier for &Clock<TS> {
    type Source = TS;

    fn clock(&self) -> &Clock<Self::Source> {
        self
    }
}

impl<TS: TimeSource> ClockCarrier for Arc<Clock<TS>> {
    type Source = TS;

    fn clock(&self) -> &Clock<Self::Source> {
        self
    }
}

mod private {
    use super::Arc;
    use crate::kairos::{Clock, TimeSource};

    pub trait Sealed {}

    impl<TS: TimeSource> Sealed for Clock<TS> {}
    impl<TS: TimeSource> Sealed for &Clock<TS> {}
    impl<TS: TimeSource> Sealed for Arc<Clock<TS>> {}
}

impl<C: ClockCarrier> Producer<C> {
    /// Creates a producer for `clock`'s station: empty knowledge, no events yet.
    ///
    /// `clock` is any [`ClockCarrier`]: pass a [`Clock`] by value for the
    /// sole-owner shape, or an `Arc<Clock<TS>>` / `&Clock<TS>` to share the station's one
    /// clock with its other stamping sites (see the type-level *Clock ownership*
    /// section).
    ///
    /// Infallible; the [`Clock`] already validated its `station_id` at construction.
    #[must_use]
    pub const fn new(clock: C) -> Self {
        Self {
            clock,
            knowledge: VersionVector::new(),
        }
    }

    /// Mints the next event: the Birman-Schiper-Stephenson send step.
    ///
    /// Advances this station's own count, snapshots the resulting knowledge as the
    /// event's `deps` (so `deps[self]` is the event's own causal sequence number,
    /// `>= 1`), mints a [`Kairos`](crate::kairos::Kairos) with [`now`](crate::kairos::Clock::now), and returns
    /// the event to broadcast. A plain `now` suffices because the clock *is* the
    /// high-water: every [`observe`](Self::observe) already folded each receipt in via
    /// [`observe`](crate::kairos::Clock::observe), so the minted stamp strictly exceeds
    /// every stamp this station has produced or observed.
    pub fn produce<P>(&mut self, kairotic: impl ToU16, payload: P) -> Event<P> {
        let _ = self.knowledge.increment(self.clock.clock().station_id());
        let deps = self.knowledge.clone();
        let stamp = self.clock.clock().now(kairotic);
        Event {
            stamp,
            deps,
            payload,
        }
    }

    /// *Observes* a received event: folds its dependency claims into citation knowledge and advances the
    /// clock past its stamp with the Hybrid Logical Clock receive rule
    /// ([`observe`](crate::kairos::Clock::observe)).
    ///
    /// This is *receipt*, not application *delivery*. "Deliver" in
    /// Birman-Schiper-Stephenson vocabulary is the ordered, once-only release
    /// to the application, which is
    /// [`pop_ready`](crate::metis::Ideal::pop_ready); a node observes an event
    /// on arrival, before any buffer releases it. One observed tip may cite
    /// predecessors this node never received, so remote coordinates are
    /// citation high-waters, not object counts. This causality is stronger than the
    /// application-visible kind
    /// (`docs/metis-production-recording-decision.adoc`).
    ///
    /// Knowledge folds by join, so it is order-independent. The clock's
    /// receive rule is *not* a join: it ticks once per call. Exact clock
    /// values therefore depend on how many events are observed. The guarantee
    /// [`produce`](Self::produce) rests on still holds in any order.
    ///
    /// For *remote* events only: a producer self-counts in `produce` and must
    /// not observe its own output. A stray self-echo leaves knowledge
    /// untouched and only ticks the clock, so it is harmless but not a
    /// literal no-op.
    pub fn observe<P>(&mut self, event: &Event<P>) {
        self.knowledge = self.knowledge.merge(&event.deps);
        self.clock.clock().observe(event.stamp);
    }

    /// The bounded, trust-aware [`observe`](Self::observe): folds the event in only
    /// if its stamp's forward skew is within `max_forward_skew`, else rejects it and
    /// leaves the producer untouched.
    ///
    /// [`Clock::try_observe`](crate::kairos::Clock::try_observe)'s skew check
    /// lifted over the whole receipt: on `Ok` the effect is exactly
    /// [`observe`](Self::observe), on `Err` neither knowledge nor clock has
    /// moved.
    ///
    /// That all-or-nothing pairing is why this exists rather than the caller
    /// composing the two. Merging a rejected event's `deps` while refusing its
    /// stamp is unsafe. A later [`produce`](Self::produce) could then snapshot
    /// dependencies that cover an event its own stamp does not dominate. That
    /// breaks the embedding of causal order in stamp order, which the whole
    /// layer rests on.
    ///
    /// The bound defends only when the event's origin is authenticated.
    /// Without authentication an adversary simply rotates the claimed
    /// identity. Verify the sender *before* the fold, and apply your own
    /// policy to a rejection: minerva owns the mechanism, never the trust.
    ///
    /// # Errors
    ///
    /// [`SkewExceeded`] when the stamp's forward skew over the current time-source
    /// reading exceeds `max_forward_skew`; knowledge and clock are both unchanged.
    pub fn try_observe<P>(
        &mut self,
        event: &Event<P>,
        max_forward_skew: u64,
    ) -> Result<(), SkewExceeded> {
        self.clock
            .clock()
            .try_observe(event.stamp, max_forward_skew)?;
        self.knowledge = self.knowledge.merge(&event.deps);
        Ok(())
    }

    /// This producer's station identity, single-sourced from its [`Clock`].
    #[must_use]
    pub fn station_id(&self) -> u32 {
        self.clock.clock().station_id()
    }

    /// The station's citation knowledge. The self coordinate is the produced
    /// count; each remote coordinate is the greatest cited index, not a count
    /// or proof of received objects.
    #[must_use]
    pub const fn knowledge(&self) -> &VersionVector {
        &self.knowledge
    }
}

/// Owned-clock contacts for source-derived producer traces.
#[allow(dead_code)]
pub(super) fn producer_clock_new_extraction_root(
    reading: u64,
    station_id: u32,
) -> Result<Producer<Clock<ExtractionTimeSource>>, crate::kairos::ClockError> {
    Clock::with_default_config(ExtractionTimeSource(reading), station_id).map(Producer::new)
}

#[allow(dead_code)]
pub(super) fn producer_clock_observe_extraction_root(
    mut producer: Producer<Clock<ExtractionTimeSource>>,
    event: Event<()>,
) -> (Producer<Clock<ExtractionTimeSource>>, Event<()>) {
    producer.observe(&event);
    (producer, event)
}

#[allow(dead_code)]
pub(super) fn producer_clock_produce_extraction_root(
    mut producer: Producer<Clock<ExtractionTimeSource>>,
    kairotic: u16,
) -> (Producer<Clock<ExtractionTimeSource>>, Event<()>) {
    let event = producer.produce(kairotic, ());
    (producer, event)
}
