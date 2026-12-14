extern crate alloc;

use super::super::support::{Payload, arb_history};
use crate::metis::{CausalIdeal, Dot, Event, VersionVector};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive cut enumeration stays below `2^8` states.
const MAX_MODEL_EVENTS: usize = 8;

/// The finite event poset induced by one generated causal history.
///
/// The model derives order from dependency vectors and never calls the causal
/// gate. Its input comes from `build_history`, so it assumes full closure from
/// bottom and validates the identity facts on which the derivation depends.
struct HistoryModel<'a> {
    /// Events in generator order. Payloads equal their indices.
    events: &'a [Event<Payload>],
    /// Strict predecessors of each event, by event index.
    predecessors: Vec<Vec<usize>>,
}

impl<'a> HistoryModel<'a> {
    /// Builds the closed-poset model over a generated history.
    fn new(events: &'a [Event<Payload>]) -> Self {
        let mut dots = BTreeSet::new();
        for (index, event) in events.iter().enumerate() {
            assert_eq!(event_index(event), index);
            assert!(dots.insert(event_dot(event)), "generated dots are unique");
        }

        let predecessors = events
            .iter()
            .enumerate()
            .map(|(event_index, event)| {
                events
                    .iter()
                    .enumerate()
                    .filter_map(|(candidate_index, candidate)| {
                        (candidate_index != event_index && depends_on(event, candidate))
                            .then_some(candidate_index)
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

    /// Enumerates every down-set reachable by adjoining one frontier event.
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

    /// Partitions the history by repeatedly adjoining the whole frontier.
    fn layers(&self) -> Vec<Vec<usize>> {
        let mut delivered = alloc::vec![false; self.events.len()];
        let mut layers = Vec::new();
        while delivered.iter().any(|&present| !present) {
            let layer = self.frontier(&delivered);
            assert!(!layer.is_empty(), "a generated causal history is acyclic");
            for &event in &layer {
                delivered[event] = true;
            }
            layers.push(layer);
        }
        layers
    }

    /// Converts one model down-set to its witnessed vector coordinate.
    fn cut_vector(&self, delivered: &[bool]) -> VersionVector {
        let mut cut = VersionVector::new();
        for (event, &present) in self.events.iter().zip(delivered) {
            if present {
                let dot = event_dot(event);
                cut.observe(dot.station(), dot.counter());
            }
        }
        cut
    }
}

/// Whether `event` causally depends on the distinct `candidate` occurrence.
fn depends_on(event: &Event<Payload>, candidate: &Event<Payload>) -> bool {
    let candidate = event_dot(candidate);
    event.deps.get(candidate.station()) >= candidate.counter()
}

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// The generator's payload-to-index contract.
fn event_index(event: &Event<Payload>) -> usize {
    usize::try_from(event.payload).expect("a generated history fits in memory")
}

/// Small histories keep exhaustive cut enumeration bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

proptest! {
    /// The independent minimal complement agrees with `Ideal::frontier` at every cut.
    #[test]
    fn prop_model_frontier_matches_ideal_at_every_reachable_cut(
        history in arb_small_history(),
    ) {
        let model = HistoryModel::new(&history);
        for cut in model.reachable_cuts() {
            let mut buffer = CausalIdeal::new();
            for event in &history {
                buffer.insert(event.clone());
            }
            while buffer
                .pop_ready_event_where(|event| cut[event_index(event)])
                .is_some()
            {}

            prop_assert_eq!(buffer.delivered(), &model.cut_vector(&cut));
            let mut actual: Vec<usize> = buffer
                .frontier()
                .map(event_index)
                .collect();
            actual.sort_unstable();
            prop_assert_eq!(actual, model.frontier(&cut));
        }
    }

    /// Repeated frontiers partition the history into causal antichains.
    #[test]
    fn prop_model_layers_partition_and_reconstruct_the_history(
        history in arb_small_history(),
    ) {
        let model = HistoryModel::new(&history);
        let mut delivered = alloc::vec![false; history.len()];
        for layer in model.layers() {
            prop_assert_eq!(&layer, &model.frontier(&delivered));
            for (offset, &left) in layer.iter().enumerate() {
                for &right in &layer[offset + 1..] {
                    prop_assert!(history[left].deps.concurrent(&history[right].deps));
                }
                for &predecessor in &model.predecessors[left] {
                    prop_assert!(delivered[predecessor]);
                }
            }
            for event in layer {
                prop_assert!(!delivered[event]);
                delivered[event] = true;
            }
        }

        prop_assert!(delivered.iter().all(|&present| present));
        let expected = history
            .iter()
            .fold(VersionVector::new(), |tip, event| tip.merge(&event.deps));
        prop_assert_eq!(model.cut_vector(&delivered), expected);
    }

    /// Any two events on one frontier remain enabled across either first step.
    #[test]
    fn prop_model_frontier_pairs_form_causal_diamonds(
        history in arb_small_history(),
    ) {
        let model = HistoryModel::new(&history);
        for cut in model.reachable_cuts() {
            let frontier = model.frontier(&cut);
            for (offset, &left) in frontier.iter().enumerate() {
                for &right in &frontier[offset + 1..] {
                    let mut after_left = cut.clone();
                    after_left[left] = true;
                    prop_assert!(model.frontier(&after_left).contains(&right));

                    let mut after_right = cut.clone();
                    after_right[right] = true;
                    prop_assert!(model.frontier(&after_right).contains(&left));

                    after_left[right] = true;
                    after_right[left] = true;
                    prop_assert_eq!(after_left, after_right);
                }
            }
        }
    }
}
