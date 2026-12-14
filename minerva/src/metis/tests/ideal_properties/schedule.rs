extern crate alloc;

use super::super::support::{Payload, arb_history};
use crate::kairos::Kairos;
use crate::metis::{CausalIdeal, ClosedCut, Dot, Event, VersionVector};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive walks stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The largest schedule family a property enumerates whole. The generator's
/// worst case is four stations with two events each, whose interval has
/// `8! / (2!)^4 = 2520` schedules, so the ceiling holds with headroom.
const MAX_SCHEDULES: u64 = 4096;

/// The typed refusal of an over-budget enumeration.
///
/// The count is exact and comes from the dynamic-programming preflight over
/// the cut DAG, so the refusal is priced before any schedule materializes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Exhausted {
    count: u64,
}

/// The schedule model over one generated interval.
///
/// A schedule is a maximal chain of the interval's cut lattice: a
/// linearization that adjoins one frontier event per step. The model derives
/// strict predecessors from dependency vectors and never calls the causal
/// gate. Its input comes from the generator's closed histories and their
/// model-derived cuts, so it validates identity facts and trusts closure,
/// the S374 discipline.
struct ScheduleModel<'a> {
    /// Retained events in dot order.
    events: Vec<&'a Event<Payload>>,
    /// Strict predecessors of each event, by position in `events`.
    predecessors: Vec<Vec<usize>>,
}

impl<'a> ScheduleModel<'a> {
    /// Builds the model over closed generated evidence.
    fn new(events: impl IntoIterator<Item = &'a Event<Payload>>) -> Self {
        let mut by_dot: BTreeMap<Dot, &'a Event<Payload>> = BTreeMap::new();
        for event in events {
            assert!(
                by_dot.insert(event_dot(event), event).is_none(),
                "generated dots are unique"
            );
        }
        assert!(
            by_dot.len() <= MAX_MODEL_EVENTS,
            "exhaustive walks stay bounded"
        );

        let dots: Vec<Dot> = by_dot.keys().copied().collect();
        let events: Vec<&'a Event<Payload>> = by_dot.values().copied().collect();
        let predecessors = events
            .iter()
            .zip(&dots)
            .map(|(event, &own)| {
                dots.iter()
                    .enumerate()
                    .filter_map(|(index, &candidate)| {
                        (candidate != own
                            && event.deps.get(candidate.station()) >= candidate.counter())
                        .then_some(index)
                    })
                    .collect()
            })
            .collect();

        Self {
            events,
            predecessors,
        }
    }

    /// Returns the minimal complement of one reachable down-set.
    fn frontier(&self, delivered: &[bool]) -> Vec<usize> {
        self.predecessors
            .iter()
            .enumerate()
            .filter_map(|(event, predecessors)| {
                (!delivered[event]
                    && predecessors
                        .iter()
                        .all(|&predecessor| delivered[predecessor]))
                .then_some(event)
            })
            .collect()
    }

    /// Enumerates every reachable down-set, the S374 walk.
    fn reachable_cuts(&self) -> Vec<Vec<bool>> {
        let bottom = alloc::vec![false; self.events.len()];
        let mut seen = BTreeSet::from([bottom.clone()]);
        let mut cuts = alloc::vec![bottom];
        let mut cursor = 0;

        while cursor < cuts.len() {
            let cut = cuts[cursor].clone();
            cursor += 1;
            for event in self.frontier(&cut) {
                let mut successor = cut.clone();
                successor[event] = true;
                if seen.insert(successor.clone()) {
                    cuts.push(successor);
                }
            }
        }
        cuts
    }

    /// Converts one down-set to its vector coordinate above `base`.
    fn cut_vector(&self, base: &VersionVector, delivered: &[bool]) -> VersionVector {
        let mut cut = base.clone();
        for (event, &present) in self.events.iter().zip(delivered) {
            if present {
                let dot = event_dot(event);
                cut.observe(dot.station(), dot.counter());
            }
        }
        cut
    }

    /// Splits the events at one down-set: delivered prefix, undelivered
    /// suffix, both in dot order.
    fn partition(&self, delivered: &[bool]) -> (Vec<&'a Event<Payload>>, Vec<&'a Event<Payload>>) {
        let mut prefix = Vec::new();
        let mut suffix = Vec::new();
        for (&event, &present) in self.events.iter().zip(delivered) {
            if present {
                prefix.push(event);
            } else {
                suffix.push(event);
            }
        }
        (prefix, suffix)
    }

    /// Counts the maximal chains of the cut lattice by dynamic programming
    /// over reachable down-sets: the enumeration preflight.
    fn count_schedules(&self) -> u64 {
        let mut memo: BTreeMap<Vec<bool>, u64> = BTreeMap::new();
        self.count_from(&alloc::vec![false; self.events.len()], &mut memo)
    }

    fn count_from(&self, cut: &[bool], memo: &mut BTreeMap<Vec<bool>, u64>) -> u64 {
        if cut.iter().all(|&present| present) {
            return 1;
        }
        if let Some(&count) = memo.get(cut) {
            return count;
        }
        let mut count = 0u64;
        for event in self.frontier(cut) {
            let mut successor = cut.to_vec();
            successor[event] = true;
            count = count.saturating_add(self.count_from(&successor, memo));
        }
        let _ = memo.insert(cut.to_vec(), count);
        count
    }

    /// Enumerates every schedule, or refuses with the exact count when the
    /// family exceeds `budget`. The preflight prices the walk first, so an
    /// over-budget family costs one dynamic program, never one enumeration.
    fn schedules(&self, budget: u64) -> Result<Vec<Vec<usize>>, Exhausted> {
        let count = self.count_schedules();
        if count > budget {
            return Err(Exhausted { count });
        }
        let mut complete = Vec::new();
        let mut delivered = alloc::vec![false; self.events.len()];
        let mut chain = Vec::new();
        self.extend_schedules(&mut delivered, &mut chain, &mut complete);
        Ok(complete)
    }

    fn extend_schedules(
        &self,
        delivered: &mut Vec<bool>,
        chain: &mut Vec<usize>,
        complete: &mut Vec<Vec<usize>>,
    ) {
        if chain.len() == self.events.len() {
            complete.push(chain.clone());
            return;
        }
        for event in self.frontier(delivered) {
            delivered[event] = true;
            chain.push(event);
            self.extend_schedules(delivered, chain, complete);
            let _ = chain.pop();
            delivered[event] = false;
        }
    }

    /// The stamp word one schedule spells.
    fn stamps(&self, schedule: &[usize]) -> Vec<Kairos> {
        schedule
            .iter()
            .map(|&event| self.events[event].stamp)
            .collect()
    }
}

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// Small histories keep exhaustive walks bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// A bounded history plus one reachable base cut of its whole interval.
fn arb_interval() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>)> {
    arb_small_history().prop_flat_map(|history| {
        let cuts = ScheduleModel::new(&history).reachable_cuts();
        (Just(history), prop::sample::select(cuts))
    })
}

/// The base coordinate and the suffix interval the chosen cut leaves.
fn suffix_interval<'a>(
    history: &'a [Event<Payload>],
    cut: &[bool],
) -> (VersionVector, Vec<&'a Event<Payload>>) {
    let whole = ScheduleModel::new(history);
    let base = whole.cut_vector(&VersionVector::new(), cut);
    let (_, suffix) = whole.partition(cut);
    (base, suffix)
}

proptest! {
    /// Every enumerated schedule is a distinct frontier walk, the family's
    /// size equals the dynamic-programming count, and every schedule reaches
    /// the same coordinate: the class is the causal content, the
    /// representative is only an order.
    #[test]
    fn prop_every_schedule_is_a_distinct_frontier_walk(
        (history, cut) in arb_interval(),
    ) {
        let (base, suffix) = suffix_interval(&history, &cut);
        let model = ScheduleModel::new(suffix);
        let schedules = model
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");

        let count = u64::try_from(schedules.len()).expect("a bounded family");
        prop_assert_eq!(count, model.count_schedules());

        let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
        let top = model.cut_vector(&base, &alloc::vec![true; model.events.len()]);
        for schedule in &schedules {
            prop_assert!(seen.insert(schedule.clone()));
            let mut delivered = alloc::vec![false; model.events.len()];
            for &event in schedule {
                prop_assert!(model.frontier(&delivered).contains(&event));
                delivered[event] = true;
            }
            prop_assert_eq!(&model.cut_vector(&base, &delivered), &top);
        }
    }

    /// The buffer's full drain above the base is the stamp-lexicographic
    /// least schedule: the `Kairos`-minimal greedy rule is a normal form of
    /// the class, not merely one member.
    #[test]
    fn prop_the_drain_is_the_stamp_least_schedule(
        (history, cut) in arb_interval(),
    ) {
        let (base_vector, suffix) = suffix_interval(&history, &cut);
        let model = ScheduleModel::new(suffix.iter().copied());

        // Witness the base by driving a bottom buffer to the cut.
        let mut witness = CausalIdeal::new();
        for event in &history {
            witness.insert(event.clone());
        }
        while witness
            .pop_ready_event_where(|event| {
                let dot = event_dot(event);
                dot.counter() <= base_vector.get(dot.station())
            })
            .is_some()
        {}
        prop_assert_eq!(witness.delivered(), &base_vector);

        let mut buffer = CausalIdeal::above(ClosedCut::delivered_by(&witness));
        for &event in &suffix {
            buffer.insert(event.clone());
        }
        let mut drained: Vec<Kairos> = Vec::new();
        while let Some(released) = buffer.pop_ready_event() {
            drained.push(released.stamp());
        }
        prop_assert_eq!(drained.len(), suffix.len());

        let least = model
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling")
            .iter()
            .map(|schedule| model.stamps(schedule))
            .min()
            .expect("the empty interval has the empty schedule");
        prop_assert_eq!(drained, least);
    }

    /// The family is one class under adjacent concurrent swaps: every
    /// schedule reaches every other by exchanging adjacent concurrent
    /// pairs, every such exchange lands inside the family, and exchanging
    /// an adjacent causally ordered pair never does.
    #[test]
    fn prop_the_schedules_form_one_class_under_concurrent_swaps(
        (history, cut) in arb_interval(),
    ) {
        let (_, suffix) = suffix_interval(&history, &cut);
        let model = ScheduleModel::new(suffix);
        let schedules = model
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");
        let family: BTreeSet<Vec<usize>> = schedules.iter().cloned().collect();

        let mut visited: BTreeSet<Vec<usize>> = BTreeSet::new();
        let mut queue: Vec<Vec<usize>> = alloc::vec![schedules[0].clone()];
        let _ = visited.insert(schedules[0].clone());
        while let Some(schedule) = queue.pop() {
            for position in 1..schedule.len() {
                let (left, right) = (schedule[position - 1], schedule[position]);
                let concurrent = model.events[left]
                    .deps
                    .concurrent(&model.events[right].deps);
                let mut swapped = schedule.clone();
                swapped.swap(position - 1, position);
                if concurrent {
                    prop_assert!(family.contains(&swapped));
                    if visited.insert(swapped.clone()) {
                        queue.push(swapped);
                    }
                } else {
                    prop_assert!(!family.contains(&swapped));
                }
            }
        }
        prop_assert_eq!(visited.len(), family.len());
    }

    /// The budget is a typed refusal carrying the exact count, priced by
    /// the preflight: one below the count refuses, the count itself
    /// enumerates whole.
    #[test]
    fn prop_the_budget_is_a_typed_refusal(
        (history, cut) in arb_interval(),
    ) {
        let (_, suffix) = suffix_interval(&history, &cut);
        let model = ScheduleModel::new(suffix);
        let count = model.count_schedules();
        prop_assert!(count >= 1);

        if count > 1 {
            prop_assert_eq!(model.schedules(count - 1), Err(Exhausted { count }));
        }
        let complete = model
            .schedules(count)
            .expect("a budget equal to the count enumerates whole");
        prop_assert_eq!(u64::try_from(complete.len()).expect("bounded"), count);
    }
}
