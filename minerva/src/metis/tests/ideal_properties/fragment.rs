extern crate alloc;

use super::super::support::{Payload, arb_history, arb_vv, perm_of};
use crate::kairos::Kairos;
use crate::metis::{CausalIdeal, ClosedCut, Dot, Event, VersionVector};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive cut enumeration stays below `2^8` states.
const MAX_MODEL_EVENTS: usize = 8;

/// Why a claimed base-relative fragment is not a closed history interval.
///
/// The derived `Ord` fixes the report: the constructor returns the least
/// error of the earliest failing phase, so validation is independent of
/// input order. Identity errors (the first four variants) precede the
/// resource bound, which precedes the closure errors (the last two).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum FragmentError {
    /// The event's dependency vector carries no nonzero self-coordinate,
    /// so the event has no causal identity.
    MissingSelfCoordinate { station: u32 },
    /// The occurrence is already summarized by the declared base.
    OccurrenceAtOrBelowBase { dot: Dot },
    /// Identical inputs repeat one causal identity.
    DuplicateOccurrence { dot: Dot },
    /// Disagreeing inputs contest one causal identity.
    ConflictingOccurrence { dot: Dot },
    /// The retained evidence exceeds the exhaustive-enumeration bound.
    EvidenceBeyondBound { retained: usize },
    /// A dependency coordinate above the base has no retained occurrence.
    MissingPredecessor { event: Dot, missing: Dot },
    /// The event claims an occurrence whose own testimony does not happen
    /// before the event's, so the claim proves no precedence.
    UndominatedClaim { event: Dot, claimed: Dot },
}

/// Keeps the least error, so the identity phase reports one deterministic
/// failure for any input order.
fn note(slot: &mut Option<FragmentError>, error: FragmentError) {
    if slot.is_none_or(|existing| error < existing) {
        *slot = Some(error);
    }
}

/// One validated history interval above a declared base.
///
/// The value is `declared base + finite evidence closed above that base`.
/// Construction is the only path to it. The constructor establishes: every
/// retained occurrence lies strictly above the base; causal identities are
/// unique; every dependency coordinate above the base is retained whole,
/// because a vector coordinate summarizes a prefix, never a sparse dot set;
/// every above-base claim is dominated, so precedence strictly descends the
/// vector order and the interval is acyclic; and the tip is derived, never
/// declared. The operations are then total over the validated value.
///
/// The model generalizes the S374 `HistoryModel`, whose base is bottom. It
/// derives order from dependency vectors and never calls the causal gate.
#[derive(Debug)]
struct HistoryFragment<'a> {
    /// The declared base: causal knowledge summarized before the interval.
    base: VersionVector,
    /// The derived tip: the base joined with every retained dependency vector.
    tip: VersionVector,
    /// Retained events in dot order.
    events: Vec<&'a Event<Payload>>,
    /// Strict predecessors of each retained event, by position in `events`.
    predecessors: Vec<Vec<usize>>,
}

impl<'a> HistoryFragment<'a> {
    /// Validates a claimed fragment. Construction is the abstraction
    /// boundary: no `is_closed` read exists because no unclosed value does.
    fn try_from_events(
        base: VersionVector,
        events: impl IntoIterator<Item = &'a Event<Payload>>,
    ) -> Result<Self, FragmentError> {
        // Identity phase: derive each occurrence's dot and bucket by identity.
        let mut buckets: BTreeMap<Dot, Vec<&'a Event<Payload>>> = BTreeMap::new();
        let mut worst: Option<FragmentError> = None;
        for event in events {
            let station = event.stamp.station_id();
            match Dot::from_parts(station, event.deps.get(station)) {
                Ok(dot) => buckets.entry(dot).or_default().push(event),
                Err(_) => note(&mut worst, FragmentError::MissingSelfCoordinate { station }),
            }
        }
        for (&dot, bucket) in &buckets {
            if dot.counter() <= base.get(dot.station()) {
                note(&mut worst, FragmentError::OccurrenceAtOrBelowBase { dot });
            }
            if bucket.len() > 1 {
                let error = if bucket.iter().all(|event| *event == bucket[0]) {
                    FragmentError::DuplicateOccurrence { dot }
                } else {
                    FragmentError::ConflictingOccurrence { dot }
                };
                note(&mut worst, error);
            }
        }
        if let Some(error) = worst {
            return Err(error);
        }

        // The resource bound is explicit and constructor-enforced, so every
        // exhaustive operation below is total over validated values.
        if buckets.len() > MAX_MODEL_EVENTS {
            return Err(FragmentError::EvidenceBeyondBound {
                retained: buckets.len(),
            });
        }

        // Closure phase, in dot order: every claimed coordinate above the
        // base is retained, and every retained claim proves precedence by
        // its own testimony. The second check is what makes acyclicity a
        // theorem: predecessor edges strictly descend the vector order,
        // which is well founded.
        for (&dot, bucket) in &buckets {
            let event = bucket[0];
            for (station, claimed) in &event.deps {
                let summarized = base.get(station);
                if claimed <= summarized {
                    // The base satisfies the claim whole, including at the
                    // counter ceiling, where a saturating successor would
                    // fabricate an above-base coordinate.
                    continue;
                }
                for counter in (summarized + 1)..=claimed {
                    let needed = Dot::from_parts(station, counter)
                        .expect("a coordinate above a base entry is nonzero");
                    if needed == dot {
                        continue;
                    }
                    let Some(held) = buckets.get(&needed) else {
                        return Err(FragmentError::MissingPredecessor {
                            event: dot,
                            missing: needed,
                        });
                    };
                    if !held[0].deps.happens_before(&event.deps) {
                        return Err(FragmentError::UndominatedClaim {
                            event: dot,
                            claimed: needed,
                        });
                    }
                }
            }
        }

        let events: Vec<&'a Event<Payload>> = buckets.values().map(|bucket| bucket[0]).collect();
        let dots: Vec<Dot> = buckets.keys().copied().collect();
        let tip = events
            .iter()
            .fold(base.clone(), |tip, event| tip.merge(&event.deps));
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

        Ok(Self {
            base,
            tip,
            events,
            predecessors,
        })
    }

    /// Returns the minimal complement of one reachable local down-set.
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

    /// Enumerates every local down-set reachable by adjoining one frontier
    /// event. Exhaustive, and total because construction bounds retained
    /// evidence at `MAX_MODEL_EVENTS`.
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

    /// Partitions the interval by repeatedly adjoining the whole frontier.
    fn layers(&self) -> Vec<Vec<usize>> {
        let mut delivered = alloc::vec![false; self.events.len()];
        let mut layers = Vec::new();
        while delivered.iter().any(|&present| !present) {
            let layer = self.frontier(&delivered);
            assert!(
                !layer.is_empty(),
                "dominated claims descend a well-founded order, so a residue has a frontier"
            );
            for &event in &layer {
                delivered[event] = true;
            }
            layers.push(layer);
        }
        layers
    }

    /// Converts one local down-set to its vector coordinate above the base.
    fn cut_vector(&self, delivered: &[bool]) -> VersionVector {
        let mut cut = self.base.clone();
        for (event, &present) in self.events.iter().zip(delivered) {
            if present {
                let dot = event_dot(event);
                cut.observe(dot.station(), dot.counter());
            }
        }
        cut
    }

    /// Splits the retained events at one local down-set: the delivered
    /// prefix and the undelivered suffix, both in dot order.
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

    /// The retained causal identities, ascending.
    fn dots(&self) -> Vec<Dot> {
        self.events.iter().map(|event| event_dot(event)).collect()
    }
}

/// The causal occurrence key carried by one event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a validated event carries a nonzero self-coordinate")
}

/// Small histories keep exhaustive cut enumeration bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// A bounded history plus one reachable cut of its bottom-based interval.
fn arb_history_with_cut() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>)> {
    arb_small_history().prop_flat_map(|history| {
        let cuts = HistoryFragment::try_from_events(VersionVector::new(), &history)
            .expect("a generated history is a fragment above bottom")
            .reachable_cuts();
        (Just(history), prop::sample::select(cuts))
    })
}

/// A bounded history plus two independently chosen reachable cuts.
fn arb_history_with_two_cuts() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>, Vec<bool>)>
{
    arb_small_history().prop_flat_map(|history| {
        let cuts = HistoryFragment::try_from_events(VersionVector::new(), &history)
            .expect("a generated history is a fragment above bottom")
            .reachable_cuts();
        (
            Just(history),
            prop::sample::select(cuts.clone()),
            prop::sample::select(cuts),
        )
    })
}

/// The chosen cut's coordinate and the suffix interval above it.
fn suffix_above<'a>(
    history: &'a [Event<Payload>],
    cut: &[bool],
) -> (VersionVector, Vec<&'a Event<Payload>>) {
    let whole = HistoryFragment::try_from_events(VersionVector::new(), history)
        .expect("a generated history is a fragment above bottom");
    let base = whole.cut_vector(cut);
    let (_, suffix) = whole.partition(cut);
    (base, suffix)
}

#[test]
fn test_a_missing_self_coordinate_is_refused() {
    let orphan = Event {
        stamp: Kairos::new(1, 0, 3, 0u16),
        deps: VersionVector::new(),
        payload: 0u32,
    };
    let result = HistoryFragment::try_from_events(VersionVector::new(), [&orphan]);
    assert_eq!(
        result.unwrap_err(),
        FragmentError::MissingSelfCoordinate { station: 3 }
    );
}

#[test]
fn test_an_undominated_claim_is_refused() {
    // Two events on different stations claim each other with equal vectors.
    // Closure holds, but neither testimony proves precedence, and admitting
    // the pair would wedge layer decomposition on an empty frontier.
    let mut deps = VersionVector::new();
    deps.observe(1, 1);
    deps.observe(2, 1);
    let left = Event {
        stamp: Kairos::new(1, 0, 1, 0u16),
        deps: deps.clone(),
        payload: 0u32,
    };
    let right = Event {
        stamp: Kairos::new(2, 0, 2, 0u16),
        deps,
        payload: 1u32,
    };
    let result = HistoryFragment::try_from_events(VersionVector::new(), [&left, &right]);
    assert_eq!(
        result.unwrap_err(),
        FragmentError::UndominatedClaim {
            event: Dot::from_parts(1, 1).unwrap(),
            claimed: Dot::from_parts(2, 1).unwrap(),
        }
    );
}

#[test]
fn test_evidence_beyond_the_model_bound_is_refused() {
    // A valid nine-event chain is refused at construction, before any
    // exhaustive operation can walk an unbounded cut space.
    let mut deps = VersionVector::new();
    let chain: Vec<Event<Payload>> = (0..9u32)
        .map(|position| {
            let _ = deps.increment(1);
            Event {
                stamp: Kairos::new(u64::from(position) + 1, 0, 1, 0u16),
                deps: deps.clone(),
                payload: position,
            }
        })
        .collect();
    let result = HistoryFragment::try_from_events(VersionVector::new(), &chain);
    assert_eq!(
        result.unwrap_err(),
        FragmentError::EvidenceBeyondBound { retained: 9 }
    );
}

#[test]
fn test_a_dependency_at_the_base_ceiling_is_summarized() {
    // A claim equal to the base at the counter ceiling is satisfied by the
    // base. A saturating successor would fabricate an above-base coordinate
    // at `u64::MAX` and misreport the fragment as missing a predecessor.
    let mut base = VersionVector::new();
    base.observe(1, u64::MAX);
    let mut deps = VersionVector::new();
    deps.observe(1, u64::MAX);
    deps.observe(2, 1);
    let event = Event {
        stamp: Kairos::new(1, 0, 2, 0u16),
        deps,
        payload: 0u32,
    };
    let fragment = HistoryFragment::try_from_events(base, [&event])
        .expect("a ceiling claim is summarized by the base");
    assert_eq!(fragment.tip.get(1), u64::MAX);
    assert_eq!(fragment.tip.get(2), 1);
}

#[test]
fn test_the_report_is_the_least_error_in_every_input_order() {
    // One occurrence below the base and one duplicated identity: every
    // input order reports the below-base occurrence, the least error.
    let mut base = VersionVector::new();
    base.observe(1, 5);
    let mut below_deps = VersionVector::new();
    below_deps.observe(1, 1);
    let below = Event {
        stamp: Kairos::new(1, 0, 1, 0u16),
        deps: below_deps,
        payload: 0u32,
    };
    let mut twin_deps = VersionVector::new();
    twin_deps.observe(2, 1);
    let twin = Event {
        stamp: Kairos::new(2, 0, 2, 0u16),
        deps: twin_deps,
        payload: 1u32,
    };

    let expected = FragmentError::OccurrenceAtOrBelowBase {
        dot: Dot::from_parts(1, 1).unwrap(),
    };
    let forward = HistoryFragment::try_from_events(base.clone(), [&below, &twin, &twin]);
    assert_eq!(forward.unwrap_err(), expected);
    let backward = HistoryFragment::try_from_events(base, [&twin, &twin, &below]);
    assert_eq!(backward.unwrap_err(), expected);
}

proptest! {
    /// A complete bounded history validates as a fragment above bottom, with
    /// the derived tip equal to the join of its dependency vectors.
    #[test]
    fn prop_a_complete_history_is_a_fragment_above_bottom(
        history in arb_small_history(),
    ) {
        let fragment = HistoryFragment::try_from_events(VersionVector::new(), &history)
            .expect("a generated history is closed from bottom");
        prop_assert_eq!(fragment.events.len(), history.len());
        let expected = history
            .iter()
            .fold(VersionVector::new(), |tip, event| tip.merge(&event.deps));
        prop_assert_eq!(&fragment.tip, &expected);
    }

    /// The empty fragment over any base has tip equal to the base.
    #[test]
    fn prop_the_empty_fragment_tip_is_its_base(base in arb_vv()) {
        let fragment =
            HistoryFragment::try_from_events(base.clone(), core::iter::empty())
                .expect("the empty fragment is closed over any base");
        prop_assert!(fragment.events.is_empty());
        prop_assert_eq!(&fragment.tip, &base);
    }

    /// Cutting a valid interval `H[b, t]` at one of its own reachable local
    /// cuts `c` yields two valid intervals, `H[b, c]` and `H[c, t]`, whose
    /// tips and identity sets reconstruct the whole: the interval
    /// decomposition `H[b, t] = H[b, c] ; H[c, t]`, with the base `b`
    /// itself an arbitrary reachable cut, bottom included.
    #[test]
    fn prop_partition_at_a_reachable_cut_round_trips(
        (history, cut) in arb_history_with_cut(),
        index in any::<prop::sample::Index>(),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        let whole = HistoryFragment::try_from_events(base.clone(), suffix)
            .expect("a reachable suffix is closed above its cut");
        let locals = whole.reachable_cuts();
        let local = &locals[index.index(locals.len())];
        let middle = whole.cut_vector(local);
        let (front_events, back_events) = whole.partition(local);

        prop_assert!(base <= middle);
        prop_assert!(middle <= whole.tip);

        let front = HistoryFragment::try_from_events(base.clone(), front_events)
            .expect("the delivered prefix is closed above the base");
        prop_assert_eq!(&front.base, &base);
        prop_assert_eq!(&front.tip, &middle);

        let back = HistoryFragment::try_from_events(middle.clone(), back_events)
            .expect("the undelivered suffix is closed above the local cut");
        prop_assert_eq!(&back.base, &middle);
        prop_assert_eq!(&back.tip, &whole.tip);

        let mut recovered = front.dots();
        recovered.extend(back.dots());
        recovered.sort_unstable();
        prop_assert_eq!(recovered, whole.dots());

        for dot in back.dots() {
            prop_assert!(dot.counter() > middle.get(dot.station()));
            prop_assert!(dot.counter() <= back.tip.get(dot.station()));
        }
    }

    /// At every local cut of the suffix interval, the model frontier and
    /// coordinate agree with a causal buffer resumed above the witnessed
    /// base, holding only the suffix events.
    #[test]
    fn prop_fragment_frontier_matches_an_ideal_resumed_above_the_base(
        (history, cut) in arb_history_with_cut(),
    ) {
        let (base_vector, suffix) = suffix_above(&history, &cut);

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
        let base = ClosedCut::delivered_by(&witness);

        let fragment = HistoryFragment::try_from_events(base_vector, suffix.clone())
            .expect("a reachable suffix is closed above its cut");
        for local in fragment.reachable_cuts() {
            let target = fragment.cut_vector(&local);
            let mut buffer = CausalIdeal::above(base.clone());
            for &event in &suffix {
                buffer.insert(event.clone());
            }
            while buffer
                .pop_ready_event_where(|event| {
                    let dot = event_dot(event);
                    dot.counter() <= target.get(dot.station())
                })
                .is_some()
            {}

            prop_assert_eq!(buffer.delivered(), &target);
            let mut actual: Vec<Dot> = buffer.frontier().map(event_dot).collect();
            actual.sort_unstable();
            let expected: Vec<Dot> = fragment
                .frontier(&local)
                .into_iter()
                .map(|index| event_dot(fragment.events[index]))
                .collect();
            prop_assert_eq!(actual, expected);
        }
    }

    /// Repeated frontiers partition the suffix interval into causal
    /// antichains, never release an event before an above-base predecessor,
    /// and terminate at the derived tip.
    #[test]
    fn prop_fragment_layers_partition_the_interval(
        (history, cut) in arb_history_with_cut(),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        let fragment = HistoryFragment::try_from_events(base, suffix)
            .expect("a reachable suffix is closed above its cut");

        let mut delivered = alloc::vec![false; fragment.events.len()];
        for layer in fragment.layers() {
            prop_assert_eq!(&layer, &fragment.frontier(&delivered));
            for (offset, &left) in layer.iter().enumerate() {
                for &right in &layer[offset + 1..] {
                    prop_assert!(
                        fragment.events[left].deps.concurrent(&fragment.events[right].deps)
                    );
                }
                for &predecessor in &fragment.predecessors[left] {
                    prop_assert!(delivered[predecessor]);
                }
            }
            for event in layer {
                prop_assert!(!delivered[event]);
                delivered[event] = true;
            }
        }

        prop_assert!(delivered.iter().all(|&present| present));
        let reached = fragment.cut_vector(&delivered);
        prop_assert_eq!(&reached, &fragment.tip);
    }

    /// Any two events on one local frontier remain enabled across either
    /// first step, and both orders reach the same local cut.
    #[test]
    fn prop_fragment_frontier_pairs_form_causal_diamonds(
        (history, cut) in arb_history_with_cut(),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        let fragment = HistoryFragment::try_from_events(base, suffix)
            .expect("a reachable suffix is closed above its cut");

        for local in fragment.reachable_cuts() {
            let frontier = fragment.frontier(&local);
            for (offset, &left) in frontier.iter().enumerate() {
                for &right in &frontier[offset + 1..] {
                    let mut after_left = local.clone();
                    after_left[left] = true;
                    prop_assert!(fragment.frontier(&after_left).contains(&right));

                    let mut after_right = local.clone();
                    after_right[right] = true;
                    prop_assert!(fragment.frontier(&after_right).contains(&left));

                    after_left[right] = true;
                    after_right[left] = true;
                    prop_assert_eq!(after_left, after_right);
                }
            }
        }
    }

    /// Removing a claimed predecessor is a construction error naming the
    /// missing dot; removing an unclaimed event narrows the interval
    /// validly; and a base advanced across a removed minimal event cures
    /// the otherwise identical fragment.
    #[test]
    fn prop_a_missing_predecessor_is_a_construction_error(
        (history, cut) in arb_history_with_cut(),
        index in any::<prop::sample::Index>(),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        prop_assume!(!suffix.is_empty());
        let victim_index = index.index(suffix.len());
        let victim = suffix[victim_index];
        let victim_dot = event_dot(victim);
        let rest: Vec<&Event<Payload>> = suffix
            .iter()
            .enumerate()
            .filter_map(|(position, &event)| (position != victim_index).then_some(event))
            .collect();

        let claimed = rest
            .iter()
            .any(|event| event.deps.get(victim_dot.station()) >= victim_dot.counter());
        let result = HistoryFragment::try_from_events(base.clone(), rest.iter().copied());
        if claimed {
            match result.expect_err("a removed claimed predecessor must be missed") {
                FragmentError::MissingPredecessor { missing, .. } => {
                    prop_assert_eq!(missing, victim_dot);
                }
                other => prop_assert!(false, "expected a missing predecessor, got {:?}", other),
            }
        } else {
            prop_assert!(result.is_ok());
        }

        let minimal = victim_dot.counter() == base.get(victim_dot.station()).saturating_add(1)
            && victim.deps.iter().all(|(station, counter)| {
                station == victim_dot.station() || counter <= base.get(station)
            });
        if minimal {
            let mut advanced = base.clone();
            advanced.observe(victim_dot.station(), victim_dot.counter());
            let cured = HistoryFragment::try_from_events(advanced, rest)
                .expect("a base advanced across a minimal event summarizes it");
            let original = HistoryFragment::try_from_events(base, suffix)
                .expect("a reachable suffix is closed above its cut");
            prop_assert_eq!(&cured.tip, &original.tip);
        }
    }

    /// A repeated identity is rejected: identical repetition and
    /// disagreeing content are distinct failures.
    #[test]
    fn prop_repeated_identities_are_rejected(
        (history, cut) in arb_history_with_cut(),
        index in any::<prop::sample::Index>(),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        prop_assume!(!suffix.is_empty());
        let victim = suffix[index.index(suffix.len())];
        let dot = event_dot(victim);

        let mut doubled = suffix.clone();
        doubled.push(victim);
        let duplicated = HistoryFragment::try_from_events(base.clone(), doubled);
        prop_assert_eq!(
            duplicated.unwrap_err(),
            FragmentError::DuplicateOccurrence { dot }
        );

        let fork = Event {
            stamp: victim.stamp,
            deps: victim.deps.clone(),
            payload: victim.payload.wrapping_add(1),
        };
        let mut contested: Vec<&Event<Payload>> = suffix.clone();
        contested.push(&fork);
        let conflicted = HistoryFragment::try_from_events(base, contested);
        prop_assert_eq!(
            conflicted.unwrap_err(),
            FragmentError::ConflictingOccurrence { dot }
        );
    }

    /// The base is semantic, not metadata: revalidating one interval against
    /// another reachable coordinate rejects a swallowed occurrence, misses a
    /// dependency the lowered base no longer summarizes, and accepts exactly
    /// the remainder.
    #[test]
    fn prop_the_base_binds_the_interval(
        (history, cut_a, cut_b) in arb_history_with_two_cuts(),
    ) {
        let whole = HistoryFragment::try_from_events(VersionVector::new(), &history)
            .expect("a generated history is a fragment above bottom");
        let base = whole.cut_vector(&cut_a);
        let (_, suffix) = whole.partition(&cut_a);
        let other = whole.cut_vector(&cut_b);

        let swallowed: Option<Dot> = suffix
            .iter()
            .map(|event| event_dot(event))
            .filter(|dot| dot.counter() <= other.get(dot.station()))
            .min();
        let uncovered = suffix.iter().any(|event| {
            event.deps.iter().any(|(station, claimed)| {
                claimed > other.get(station) && base.get(station) > other.get(station)
            })
        });

        let result = HistoryFragment::try_from_events(other, suffix);
        if let Some(dot) = swallowed {
            prop_assert_eq!(
                result.unwrap_err(),
                FragmentError::OccurrenceAtOrBelowBase { dot }
            );
        } else if uncovered {
            match result.unwrap_err() {
                FragmentError::MissingPredecessor { .. } => {}
                other => prop_assert!(false, "expected a missing predecessor, got {:?}", other),
            }
        } else {
            prop_assert!(result.is_ok());
        }
    }

    /// Construction is independent of input order, for the validated value
    /// and for the reported error alike.
    #[test]
    fn prop_construction_is_order_independent(
        (history, cut, permutation) in arb_history_with_cut().prop_flat_map(|(history, cut)| {
            let permutation = perm_of(history.len());
            (Just(history), Just(cut), permutation)
        }),
    ) {
        let (base, suffix) = suffix_above(&history, &cut);
        let retained: BTreeSet<Dot> = suffix.iter().map(|event| event_dot(event)).collect();
        let shuffled: Vec<&Event<Payload>> = permutation
            .iter()
            .map(|&position| &history[position])
            .filter(|event| retained.contains(&event_dot(event)))
            .collect();

        let straight = HistoryFragment::try_from_events(base.clone(), suffix.clone())
            .expect("a reachable suffix is closed above its cut");
        let permuted = HistoryFragment::try_from_events(base.clone(), shuffled)
            .expect("closure does not depend on arrival order");
        prop_assert_eq!(straight.dots(), permuted.dots());
        prop_assert_eq!(&straight.tip, &permuted.tip);
        prop_assert_eq!(&straight.predecessors, &permuted.predecessors);

        if let Some((&first, tail)) = suffix.split_first() {
            let mut duplicate_last: Vec<&Event<Payload>> = suffix.clone();
            duplicate_last.push(first);
            let mut duplicate_first: Vec<&Event<Payload>> = alloc::vec![first, first];
            duplicate_first.extend(tail.iter().copied());
            let late = HistoryFragment::try_from_events(base.clone(), duplicate_last)
                .expect_err("a repeated identity is rejected");
            let early = HistoryFragment::try_from_events(base, duplicate_first)
                .expect_err("a repeated identity is rejected");
            prop_assert_eq!(late, early);
        }
    }
}
