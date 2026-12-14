extern crate alloc;

use super::{CheckedProducer, ProducerObserveError};
use crate::kairos::{Clock, DynClock, Kairos, TickCounter, TimeSource, VirtualTimeSource};
use crate::metis::{ClockCarrier, Event, Producer, VersionVector};
use alloc::sync::Arc;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

#[derive(Clone)]
struct CountingSource(Arc<AtomicU64>);

impl TimeSource for CountingSource {
    fn now(&self) -> u64 {
        let _ = self.0.fetch_add(1, Ordering::SeqCst);
        100
    }
}

fn event(origin: u32, local: u64, physical: u64) -> Event<()> {
    let mut deps = VersionVector::new();
    deps.observe(origin, 1);
    deps.observe(1, local);
    Event {
        stamp: Kairos::new(physical, 0, origin, 0u16),
        deps,
        payload: (),
    }
}

fn exercise_carrier<C: ClockCarrier>(clock: C) {
    let station = clock.clock().station_id();
    let mut p = CheckedProducer::new(clock);
    assert_eq!(p.station_id(), station);
    let first = p.try_produce(0u16, ()).unwrap();
    assert_eq!(first.deps.get(station), 1);
    p.observe(&first).unwrap();
    p.try_observe(&first, u64::MAX).unwrap();
    assert_eq!(p.knowledge().get(station), 1);
    assert_eq!(p.try_produce(0u16, ()).unwrap().deps.get(station), 2);
}

#[test]
fn every_carrier_starts_one_checked_allocation_sequence() {
    exercise_carrier(Clock::with_default_config(TickCounter::new(), 1).unwrap());
    let borrowed = Clock::with_default_config(TickCounter::new(), 1).unwrap();
    exercise_carrier(&borrowed);
    exercise_carrier(Arc::new(
        Clock::with_default_config(TickCounter::new(), 1).unwrap(),
    ));
    let erased: DynClock = Clock::with_default_config(
        alloc::boxed::Box::new(TickCounter::new()) as alloc::boxed::Box<dyn TimeSource>,
        1,
    )
    .unwrap();
    exercise_carrier(erased);
}

#[test]
fn both_receipts_reject_unallocated_claims_for_every_origin_without_reading_source() {
    for origin in [1, 2] {
        for claimed in [1, u64::MAX] {
            for bounded in [false, true] {
                let reads = Arc::new(AtomicU64::new(0));
                let clock =
                    Arc::new(Clock::with_default_config(CountingSource(reads.clone()), 1).unwrap());
                let mut p = CheckedProducer::new(clock.clone());
                let before = p.knowledge().clone();
                let stats = clock.stats();
                let incoming = event(origin, claimed, 10_000);
                let result = if bounded {
                    p.try_observe(&incoming, 0)
                } else {
                    p.observe(&incoming)
                };
                assert_eq!(
                    result,
                    Err(ProducerObserveError::SelfClaimAhead {
                        claimed,
                        allocated: 0
                    })
                );
                assert_eq!(p.knowledge(), &before);
                assert_eq!(reads.load(Ordering::SeqCst), 0);
                assert_eq!(clock.stats().peak_attempts, stats.peak_attempts);
                assert_eq!(clock.stats().max_forward_skew_ns, stats.max_forward_skew_ns);
                let next = p.try_produce(0u16, ()).unwrap();
                assert_eq!(next.stamp.physical(), 100);
                assert_eq!(next.stamp.logical(), 0);
                assert_eq!(next.deps.get(1), 1);
                assert_eq!(next.deps.get(2), 0);
            }
        }
    }
}

#[test]
fn lower_equal_and_replayed_claims_preserve_the_local_frontier_on_both_doors() {
    for bounded in [false, true] {
        let mut p = CheckedProducer::new(
            Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap(),
        );
        let own = p.try_produce(0u16, ()).unwrap();
        let _ = p.try_produce(0u16, ()).unwrap();
        for incoming in [event(2, 0, 100), event(2, 1, 100), event(2, 2, 100), own] {
            let receive = |p: &mut CheckedProducer<Clock<VirtualTimeSource>>| {
                if bounded {
                    p.try_observe(&incoming, 0)
                } else {
                    p.observe(&incoming)
                }
            };
            receive(&mut p).unwrap();
            let before_replay = p.knowledge().clone();
            receive(&mut p).unwrap();
            assert_eq!(p.knowledge(), &before_replay);
            assert_eq!(p.knowledge().get(1), 2);
        }
        let next = p.try_produce(0u16, ()).unwrap();
        assert_eq!(next.deps.get(1), 3);
        assert_eq!(next.deps.get(2), 1);
    }
}

#[test]
fn bounded_skew_refusal_keeps_both_components_but_reads_the_source() {
    let reads = Arc::new(AtomicU64::new(0));
    let clock = Arc::new(Clock::with_default_config(CountingSource(reads.clone()), 1).unwrap());
    let mut p = CheckedProducer::new(clock.clone());
    let incoming = event(2, 0, 10_000);
    let before = p.knowledge().clone();
    let error = p.try_observe(&incoming, 99).unwrap_err();
    assert!(
        matches!(error, ProducerObserveError::SkewExceeded(e) if e.observed_forward_skew == 9_900 && e.max_forward_skew == 99)
    );
    assert_eq!(p.knowledge(), &before);
    assert_eq!(reads.load(Ordering::SeqCst), 1);
    assert_eq!(clock.stats().peak_attempts, 0);
    assert_eq!(clock.stats().max_forward_skew_ns, 0);
    let next = p.try_produce(0u16, ()).unwrap();
    assert_eq!((next.stamp.physical(), next.stamp.logical()), (100, 0));
    assert_eq!(next.deps.get(2), 0);
}

#[test]
fn valid_receipt_joins_every_coordinate_and_the_stamp() {
    for bounded in [false, true] {
        let mut local = CheckedProducer::new(
            Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap(),
        );
        let own = local.try_produce(0u16, ()).unwrap();
        let mut remote = CheckedProducer::new(
            Clock::with_default_config(VirtualTimeSource::new(1_000), 2).unwrap(),
        );
        remote.observe(&own).unwrap();
        let tip = remote.try_produce(0u16, ()).unwrap();
        if bounded {
            local.try_observe(&tip, 1_000).unwrap();
        } else {
            local.observe(&tip).unwrap();
        }
        let next = local.try_produce(0u16, ()).unwrap();
        assert_eq!(next.deps.get(1), 2);
        assert_eq!(next.deps.get(2), 1);
        assert!(tip.deps <= next.deps);
        assert!(tip.stamp < next.stamp);
    }
}

#[derive(Debug)]
struct Payload(Arc<AtomicUsize>);

impl Drop for Payload {
    fn drop(&mut self) {
        let _ = self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn exhaustion_retains_payload_without_reading_or_committing() {
    let reads = Arc::new(AtomicU64::new(0));
    let clock = Arc::new(Clock::with_default_config(CountingSource(reads.clone()), 1).unwrap());
    // Private boundary fixture: represent an already exhausted allocation plane.
    // This is not a public conversion or a remote restoration protocol.
    let mut inner = Producer::new(clock.clone());
    inner.observe(&event(2, u64::MAX, 100));
    let mut p = CheckedProducer { inner };
    let before = p.knowledge().clone();
    let before_reads = reads.load(Ordering::SeqCst);
    let before_stats = clock.stats();
    let drops = Arc::new(AtomicUsize::new(0));
    let error = p.try_produce(0u16, Payload(drops.clone())).unwrap_err();
    assert!(Arc::ptr_eq(&error.payload().0, &drops));
    assert_eq!(drops.load(Ordering::SeqCst), 0);
    assert_eq!(p.knowledge(), &before);
    assert_eq!(reads.load(Ordering::SeqCst), before_reads);
    assert_eq!(clock.stats().peak_attempts, before_stats.peak_attempts);
    assert_eq!(
        clock.stats().max_forward_skew_ns,
        before_stats.max_forward_skew_ns
    );
    let payload = error.into_payload();
    assert!(Arc::ptr_eq(&payload.0, &drops));
    assert_eq!(drops.load(Ordering::SeqCst), 0);
    drop(payload);
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    let next_stamp = clock.now(0u16);
    assert_eq!((next_stamp.physical(), next_stamp.logical()), (100, 2));
}

#[test]
fn shared_clock_activity_cannot_advance_the_allocation_frontier() {
    let clock = Arc::new(Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap());
    let mut p = CheckedProducer::new(clock.clone());
    let _ = clock.now(0u16);
    clock.observe(event(2, u64::MAX, 100).stamp);
    assert_eq!(p.knowledge().get(1), 0);
    assert_eq!(p.try_produce(0u16, ()).unwrap().deps.get(1), 1);
}

#[test]
fn forged_content_with_an_allocated_coordinate_is_not_authenticated() {
    let mut p =
        CheckedProducer::new(Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap());
    let _ = p.try_produce(0u16, ()).unwrap();
    let forged = event(1, 1, 500);
    p.observe(&forged).unwrap();
    assert_eq!(p.knowledge().get(1), 1);
    assert!(p.try_produce(0u16, ()).unwrap().stamp > forged.stamp);
}

#[test]
fn same_station_restart_loses_history_even_with_the_same_clock() {
    let clock = Arc::new(Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap());
    let mut original = CheckedProducer::new(clock.clone());
    let first = original.try_produce(0u16, ()).unwrap();
    let mut remote =
        CheckedProducer::new(Clock::with_default_config(VirtualTimeSource::new(100), 2).unwrap());
    remote.observe(&first).unwrap();
    let reply = remote.try_produce(0u16, ()).unwrap();
    drop(original);
    // Deliberate violation of new's fresh-plane precondition: the type cannot
    // discover a previous process's durable allocation history from a clock.
    let mut restarted = CheckedProducer::new(clock);
    assert_eq!(restarted.knowledge().get(1), 0);
    assert_eq!(
        restarted.observe(&reply),
        Err(ProducerObserveError::SelfClaimAhead {
            claimed: 1,
            allocated: 0
        })
    );
    let duplicate_dot = restarted.try_produce(0u16, ()).unwrap();
    assert_eq!(duplicate_dot.deps.get(1), first.deps.get(1));
    assert_ne!(duplicate_dot.stamp, first.stamp);
}

#[test]
fn final_counter_is_minted_once_then_exhaustion_refuses() {
    let clock = Arc::new(Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap());
    let mut inner = Producer::new(clock.clone());
    inner.observe(&event(2, u64::MAX - 1, 100));
    let mut producer = CheckedProducer { inner };
    let last = producer.try_produce(0u16, ()).unwrap();
    assert_eq!(last.deps.get(1), u64::MAX);
    let before = producer.knowledge().clone();
    assert_eq!(
        producer.try_produce(0u16, 42).unwrap_err().into_payload(),
        42
    );
    assert_eq!(producer.knowledge(), &before);
    let next_stamp = clock.now(0u16);
    assert_eq!(next_stamp.logical(), last.stamp.logical() + 1);
}

#[test]
fn opaque_payloads_need_no_debug_bound_to_mint() {
    struct Opaque;
    let mut producer =
        CheckedProducer::new(Clock::with_default_config(VirtualTimeSource::new(100), 1).unwrap());
    let _ = producer.try_produce(0u16, Opaque).unwrap();
}
