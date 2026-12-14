extern crate alloc;

use super::super::support::{arb_history, deliverable, drain, perm_of};
use crate::metis::{CausalIdeal, VersionVector};
use alloc::vec::Vec;
use proptest::prelude::*;

proptest! {
    /// Every released event is deliverable against the events already released.
    #[test]
    fn prop_release_respects_causality(
        (history, perm) in arb_history()
            .prop_flat_map(|history| {
                let perm = perm_of(history.len());
                (Just(history), perm)
            }),
    ) {
        let mut buf = CausalIdeal::new();
        for &index in &perm {
            buf.insert(history[index].clone());
        }
        let released = drain(&mut buf);

        let mut delivered = VersionVector::new();
        for &payload in &released {
            let event = &history[payload as usize];
            prop_assert!(deliverable(event, &delivered));
            delivered = delivered.merge(&event.deps);
        }
    }

    /// A valid history carries the full closure, so every distinct event releases once.
    #[test]
    fn prop_every_event_released_once(
        (history, perm) in arb_history()
            .prop_flat_map(|history| {
                let perm = perm_of(history.len());
                (Just(history), perm)
            }),
    ) {
        let mut buf = CausalIdeal::new();
        for &index in &perm {
            buf.insert(history[index].clone());
        }
        let mut released = drain(&mut buf);

        prop_assert_eq!(buf.pending_len(), 0);
        prop_assert_eq!(released.len(), history.len());
        released.sort_unstable();
        let n = u32::try_from(history.len()).unwrap();
        prop_assert_eq!(released, (0..n).collect::<Vec<u32>>());
    }

    /// Inserting every event twice still releases each exactly once.
    #[test]
    fn prop_duplicates_dropped(
        (history, perm) in arb_history()
            .prop_flat_map(|history| {
                let perm = perm_of(history.len() * 2);
                (Just(history), perm)
            }),
    ) {
        let n = history.len();
        let mut buf = CausalIdeal::new();
        for &index in &perm {
            buf.insert(history[index % n].clone());
        }
        let mut released = drain(&mut buf);

        prop_assert_eq!(released.len(), n);
        released.sort_unstable();
        released.dedup();
        prop_assert_eq!(released.len(), n);
    }

    /// Distinct stamps make release order independent of arrival order.
    #[test]
    fn prop_unique_stamp_release_order_is_permutation_invariant(
        (history, perm_a, perm_b) in arb_history()
            .prop_flat_map(|history| {
                let len = history.len();
                (Just(history), perm_of(len), perm_of(len))
            }),
    ) {
        let release = |perm: &[usize]| {
            let mut buf = CausalIdeal::new();
            for &index in perm {
                buf.insert(history[index].clone());
            }
            drain(&mut buf)
        };
        prop_assert_eq!(release(&perm_a), release(&perm_b));
    }
}

proptest! {
    /// Each FIFO release is the stamp-minimal occurrence the gate reports
    /// deliverable, checked against an independent multiset oracle: the
    /// one-step contract of `pop_ready_event` (the proof-lane statement in
    /// `proofs/MinervaExtract/Ideal`), exercised here on the shipped crate.
    #[test]
    fn prop_fifo_release_is_stamp_minimal_among_deliverable(
        spec in proptest::collection::vec((1u32..4, 1u64..5, 0u64..40), 0..24),
    ) {
        let mut buf = crate::metis::FifoIdeal::default();
        let mut oracle: Vec<crate::metis::Event<u64, u64>> = Vec::new();
        let mut watermark = VersionVector::new();
        for &(station, seq, physical) in &spec {
            let event = crate::metis::Event {
                stamp: crate::kairos::Kairos::new(physical, 0, station, 0u16),
                deps: seq,
                payload: physical,
            };
            // Mirror the entry gate: a stale occurrence never enters.
            if seq > watermark.get(station) {
                oracle.push(event.clone());
            }
            buf.insert(event);
        }

        loop {
            let deliverable_min = oracle
                .iter()
                .filter(|event| {
                    watermark.get(event.stamp.station_id()) + 1 == event.deps
                })
                .map(|event| event.stamp)
                .min();
            match buf.pop_ready_event() {
                None => {
                    prop_assert_eq!(deliverable_min, None);
                    break;
                }
                Some(released) => {
                    prop_assert_eq!(Some(released.stamp()), deliverable_min);
                    let position = oracle
                        .iter()
                        .position(|event| {
                            event.stamp == released.stamp()
                                && event.deps == *released.deps()
                        })
                        .expect("the released occurrence is buffered");
                    let _ = oracle.swap_remove(position);
                    watermark.observe(
                        released.stamp().station_id(),
                        *released.deps(),
                    );
                }
            }
        }
    }
}
