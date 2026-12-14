extern crate alloc;

use super::super::support::{Payload, arb_history, deliverable, perm_of};
use crate::kairos::Kairos;
use crate::metis::{
    CausalHistory, CausalIdeal, ClosedCut, Dot, Event, HistoryBudget, HistoryError,
    ScheduleRankRefusal, VersionVector,
};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The properties' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// The largest schedule family a property enumerates whole; the generator's
/// worst case is `8! / (2!)^4 = 2520`.
const MAX_SCHEDULES: u64 = 4096;

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// Whether `vector` is a down-set of the generated history, re-derived
/// independently of the type under test.
fn is_causally_closed(vector: &VersionVector, history: &[Event<Payload>]) -> bool {
    history.iter().all(|event| {
        let dot = event_dot(event);
        dot.counter() > vector.get(dot.station())
            || event
                .deps
                .iter()
                .all(|(station, count)| count <= vector.get(station))
    })
}

/// Small histories keep exhaustive reads bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// A bounded history plus one arrival mask selecting the base drive.
fn arb_history_with_mask() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>)> {
    arb_small_history().prop_flat_map(|history| {
        let len = history.len();
        (Just(history), prop::collection::vec(any::<bool>(), len))
    })
}

/// Drives the masked arrivals through a fresh buffer and returns the
/// delivered witness plus the suffix the witness does not summarize.
fn witness_and_suffix<'a>(
    history: &'a [Event<Payload>],
    mask: &[bool],
) -> (ClosedCut, Vec<&'a Event<Payload>>) {
    let mut buffer = CausalIdeal::new();
    for (event, &keep) in history.iter().zip(mask) {
        if keep {
            buffer.insert(event.clone());
        }
    }
    while buffer.pop_ready().is_some() {}
    let base = ClosedCut::delivered_by(&buffer);
    let suffix = history
        .iter()
        .filter(|event| {
            let dot = event_dot(event);
            dot.counter() > base.as_vector().get(dot.station())
        })
        .collect();
    (base, suffix)
}

proptest! {
    /// A complete generated history validates above bottom, with the
    /// derived tip equal to the join of its dependency vectors.
    #[test]
    fn prop_a_complete_history_validates_above_bottom(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history is closed from bottom");
        prop_assert_eq!(whole.len(), history.len());
        let expected = history
            .iter()
            .fold(VersionVector::new(), |tip, event| tip.merge(&event.deps));
        prop_assert_eq!(whole.tip().as_vector(), &expected);
        prop_assert_eq!(whole.base(), &ClosedCut::bottom());
    }

    /// At every step of a stamp-greedy walk, the frontier agrees with the
    /// independently re-derived gate and with a buffer resumed above the
    /// witnessed base, and the walked cut is the buffer's delivered cut.
    #[test]
    fn prop_the_walk_agrees_with_the_gate_and_the_machine(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");

        let mut buffer = CausalIdeal::above(base);
        for &event in &suffix {
            buffer.insert(event.clone());
        }

        let mut walk = whole.walk();
        loop {
            let position = walk.cut();
            let mut expected: Vec<Dot> = suffix
                .iter()
                .filter(|event| {
                    let dot = event_dot(event);
                    dot.counter() > position.as_vector().get(dot.station())
                        && deliverable(event, position.as_vector())
                })
                .map(|event| event_dot(event))
                .collect();
            expected.sort_unstable();
            let walked: Vec<Dot> = walk.frontier().collect();
            prop_assert_eq!(&walked, &expected);
            let mut machine: Vec<Dot> = buffer.frontier().map(event_dot).collect();
            machine.sort_unstable();
            prop_assert_eq!(&walked, &machine);

            if walk.is_complete() {
                break;
            }
            let chosen = walked.into_iter().next().expect("a residue has a frontier");
            let delivered = walk.deliver(chosen).expect("a frontier step is lawful");
            prop_assert_eq!(event_dot(delivered), chosen);
            let released = buffer
                .pop_ready_event_where(|event| event_dot(event) == chosen)
                .expect("the machine frontier holds the chosen event");
            prop_assert_eq!(released.stamp(), delivered.stamp);
            let advanced = walk.cut();
            prop_assert_eq!(advanced.as_vector(), buffer.delivered());
        }
        prop_assert_eq!(&walk.cut(), whole.tip());
    }

    /// Stopping a walk anywhere decomposes the interval: the delivered
    /// prefix and the undelivered suffix both validate, their tips chain,
    /// their identities partition the whole, and the walked cut is closed
    /// for the full original history.
    #[test]
    fn prop_the_decomposition_composes_at_every_walk_prefix(
        (history, mask) in arb_history_with_mask(),
        steps in any::<prop::sample::Index>(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");

        let mut walk = whole.walk();
        let target = steps.index(whole.len() + 1);
        for _ in 0..target {
            let chosen = walk.frontier().next().expect("a residue has a frontier");
            let _ = walk.deliver(chosen).expect("a frontier step is lawful");
        }

        let middle = walk.cut();
        prop_assert!(is_causally_closed(middle.as_vector(), &history));

        let delivered: BTreeSet<Dot> = walk.delivered().collect();
        let front_events: Vec<&Event<Payload>> = suffix
            .iter()
            .copied()
            .filter(|event| delivered.contains(&event_dot(event)))
            .collect();
        let back_events: Vec<&Event<Payload>> = suffix
            .iter()
            .copied()
            .filter(|event| !delivered.contains(&event_dot(event)))
            .collect();

        let front = CausalHistory::try_new(base, front_events, BUDGET)
            .expect("the delivered prefix is closed above the base");
        prop_assert_eq!(front.tip(), &middle);

        let back = CausalHistory::try_new(middle, back_events, BUDGET)
            .expect("the undelivered suffix is closed above the walked cut");
        prop_assert_eq!(back.tip(), whole.tip());

        let mut recovered: Vec<Dot> = front.dots().collect();
        recovered.extend(back.dots());
        recovered.sort_unstable();
        prop_assert_eq!(recovered, whole.dots().collect::<Vec<Dot>>());
    }

    /// The enumerated family matches the preflight count, every member is a
    /// distinct frontier walk to the tip, and one below the count is the
    /// exact typed refusal.
    #[test]
    fn prop_count_matches_the_enumerated_family_and_the_refusal(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");

        let count = whole.count_schedules();
        prop_assert!(count >= 1);
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");
        prop_assert_eq!(u64::try_from(family.len()).expect("bounded"), count);

        let mut seen: BTreeSet<Vec<Dot>> = BTreeSet::new();
        for schedule in &family {
            prop_assert!(seen.insert(schedule.clone()));
            let mut walk = whole.walk();
            for &dot in schedule {
                prop_assert!(walk.frontier().any(|ready| ready == dot));
                let _ = walk.deliver(dot).expect("a frontier step is lawful");
            }
            prop_assert!(walk.is_complete());
        }

        if count > 1 {
            prop_assert_eq!(whole.schedules(count - 1).unwrap_err().count, count);
        }
    }

    /// The rank read is the enumeration's own order without the family:
    /// `schedule_at(k)` equals the `k`-th enumerated member at every rank,
    /// so the ranks are a bijection with the family, and the first
    /// out-of-range rank is the exact typed refusal.
    #[test]
    fn prop_the_rank_read_agrees_with_the_enumeration_and_refuses_beyond_it(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");
        for (rank, member) in family.iter().enumerate() {
            let rank = u64::try_from(rank).expect("bounded");
            prop_assert_eq!(
                &whole.schedule_at(rank).expect("an in-range rank names a schedule"),
                member
            );
        }
        let count = u64::try_from(family.len()).expect("bounded");
        let refusal = whole
            .schedule_at(count)
            .expect_err("the first out-of-range rank refuses");
        prop_assert_eq!(
            refusal,
            ScheduleRankRefusal::Exhausted { rank: count, count }
        );
    }

    /// The normal form is the stamp-least member of the enumerated family
    /// and equals the resumed buffer's full drain above the same base.
    #[test]
    fn prop_the_normal_schedule_is_least_and_matches_the_drain(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");

        let stamps_of = |schedule: &[Dot]| -> Vec<Kairos> {
            schedule
                .iter()
                .map(|&dot| {
                    whole
                        .event_of(dot)
                        .expect("a schedule names retained identities")
                        .stamp
                })
                .collect()
        };

        let normal = whole.normal_schedule();
        let least = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling")
            .iter()
            .map(|schedule| stamps_of(schedule))
            .min()
            .expect("the empty interval has the empty schedule");
        prop_assert_eq!(stamps_of(&normal), least);

        let mut buffer = CausalIdeal::above(base);
        for &event in &suffix {
            buffer.insert(event.clone());
        }
        let mut drained: Vec<Kairos> = Vec::new();
        while let Some(released) = buffer.pop_ready_event() {
            drained.push(released.stamp());
        }
        prop_assert_eq!(drained, stamps_of(&normal));
    }

    /// Layers are the repeated whole frontier: pairwise concurrent, closed
    /// over earlier layers, and exhaustive to the tip.
    #[test]
    fn prop_layers_partition_into_antichains(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");

        let mut position = base.as_vector().clone();
        let mut covered: BTreeSet<Dot> = BTreeSet::new();
        for layer in whole.layers() {
            let mut expected: Vec<Dot> = suffix
                .iter()
                .filter(|event| {
                    let dot = event_dot(event);
                    !covered.contains(&dot) && deliverable(event, &position)
                })
                .map(|event| event_dot(event))
                .collect();
            expected.sort_unstable();
            prop_assert_eq!(&layer, &expected);

            for (offset, &left) in layer.iter().enumerate() {
                for &right in &layer[offset + 1..] {
                    let left_deps = &whole.event_of(left).expect("retained").deps;
                    let right_deps = &whole.event_of(right).expect("retained").deps;
                    prop_assert!(left_deps.concurrent(right_deps));
                }
            }
            for &dot in &layer {
                position.observe(dot.station(), dot.counter());
                prop_assert!(covered.insert(dot));
            }
        }
        prop_assert_eq!(&position, whole.tip().as_vector());
    }

    /// Construction is independent of input order, for the validated value
    /// and for the reported error alike.
    #[test]
    fn prop_construction_is_order_independent(
        (history, mask, permutation) in arb_history_with_mask().prop_flat_map(|(history, mask)| {
            let permutation = perm_of(history.len());
            (Just(history), Just(mask), permutation)
        }),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let retained: BTreeSet<Dot> = suffix.iter().map(|event| event_dot(event)).collect();
        let shuffled: Vec<&Event<Payload>> = permutation
            .iter()
            .map(|&index| &history[index])
            .filter(|event| retained.contains(&event_dot(event)))
            .collect();

        let straight = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let permuted = CausalHistory::try_new(base.clone(), shuffled, BUDGET)
            .expect("closure does not depend on arrival order");
        prop_assert_eq!(straight.dots().collect::<Vec<Dot>>(),
            permuted.dots().collect::<Vec<Dot>>());
        prop_assert_eq!(straight.tip(), permuted.tip());

        if let Some((&first, tail)) = suffix.split_first() {
            let mut duplicate_last: Vec<&Event<Payload>> = suffix.clone();
            duplicate_last.push(first);
            let mut duplicate_first: Vec<&Event<Payload>> = alloc::vec![first, first];
            duplicate_first.extend(tail.iter().copied());
            let late = CausalHistory::try_new(base.clone(), duplicate_last, BUDGET)
                .expect_err("a repeated identity is rejected");
            let early = CausalHistory::try_new(base, duplicate_first, BUDGET)
                .expect_err("a repeated identity is rejected");
            prop_assert_eq!(late, early);
        }
    }

    /// The evidence budget is a typed refusal carrying the exact retained
    /// count, and the count itself validates.
    #[test]
    fn prop_the_evidence_budget_is_a_typed_refusal(
        history in arb_small_history(),
    ) {
        prop_assume!(!history.is_empty());
        let tight = HistoryBudget::new(history.len());
        let admitted = CausalHistory::try_new(ClosedCut::bottom(), &history, tight);
        prop_assert!(admitted.is_ok());

        let short = HistoryBudget::new(history.len() - 1);
        let refused = CausalHistory::try_new(ClosedCut::bottom(), &history, short);
        prop_assert_eq!(
            refused.unwrap_err(),
            HistoryError::EvidenceBeyondBudget {
                retained: history.len(),
                max_events: history.len() - 1,
            }
        );
    }
}
