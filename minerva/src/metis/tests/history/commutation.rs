extern crate alloc;

use super::super::support::{Payload, arb_history, dot, vv};
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The properties' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// The largest schedule family a property enumerates whole; the generator's
/// worst case is `8! / (2!)^4 = 2520`.
const MAX_SCHEDULES: u64 = 4096;

/// Small histories keep exhaustive reads bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// Whether the retained occurrence `left` causally precedes `right`,
/// re-derived from testimony alone.
fn precedes(history: &CausalHistory<'_, Payload>, left: Dot, right: Dot) -> bool {
    let left = &history
        .event_of(left)
        .expect("a retained dot has an event")
        .deps;
    let right = &history
        .event_of(right)
        .expect("a retained dot has an event")
        .deps;
    left.happens_before(right)
}

/// Whether two retained occurrences are concurrent.
fn concurrent(history: &CausalHistory<'_, Payload>, left: Dot, right: Dot) -> bool {
    !precedes(history, left, right) && !precedes(history, right, left)
}

/// The frontier of one delivered down-set, replayed through the public
/// walk one lawful step at a time.
fn frontier_of(history: &CausalHistory<'_, Payload>, delivered: &BTreeSet<Dot>) -> Vec<Dot> {
    let mut walk = history.walk();
    while walk.delivered_len() < delivered.len() {
        let next = walk
            .frontier()
            .find(|dot| delivered.contains(dot))
            .expect("a down-set residue has a frontier member");
        let _ = walk.deliver(next).expect("a frontier step is lawful");
    }
    walk.frontier().collect()
}

/// Records `state` among the distinct states reached at `delivered`.
fn note_state<S: Clone + Eq>(
    reached: &mut BTreeMap<BTreeSet<Dot>, Vec<S>>,
    delivered: &BTreeSet<Dot>,
    state: &S,
) {
    let states = reached.entry(delivered.clone()).or_default();
    if !states.contains(state) {
        states.push(state.clone());
    }
}

/// Folds `step` along every member of `family` and returns, for each cut
/// on the way, every distinct state the fold reaches there: the fold's
/// whole reachable orbit, keyed by down-set.
fn states_by_cut<S: Clone + Eq>(
    family: &[Vec<Dot>],
    init: &S,
    step: &impl Fn(S, Dot) -> S,
) -> BTreeMap<BTreeSet<Dot>, Vec<S>> {
    let mut reached: BTreeMap<BTreeSet<Dot>, Vec<S>> = BTreeMap::new();
    for schedule in family {
        let mut delivered: BTreeSet<Dot> = BTreeSet::new();
        let mut state = init.clone();
        note_state(&mut reached, &delivered, &state);
        for &next in schedule {
            state = step(state, next);
            let _ = delivered.insert(next);
            note_state(&mut reached, &delivered, &state);
        }
    }
    reached
}

/// The commutation certificate, checked over the whole reachable orbit:
/// at every state the fold reaches at any cut, either order of two
/// frontier occurrences lands in one state. Sufficient for cut invariance
/// by swap-path induction (the S376 connectivity law), and necessary for
/// it too: a failing enabled diamond at a reachable state is itself two
/// schedules disagreeing at the cut above the swap.
fn certificate_holds<S: Clone + Eq>(
    history: &CausalHistory<'_, Payload>,
    reached: &BTreeMap<BTreeSet<Dot>, Vec<S>>,
    step: &impl Fn(S, Dot) -> S,
) -> bool {
    reached.iter().all(|(delivered, states)| {
        let frontier = frontier_of(history, delivered);
        states.iter().all(|state| {
            frontier.iter().enumerate().all(|(offset, &first)| {
                frontier[offset + 1..].iter().all(|&second| {
                    step(step(state.clone(), first), second)
                        == step(step(state.clone(), second), first)
                })
            })
        })
    })
}

/// Whether the fold reaches exactly one state at every cut: invariance at
/// every prefix of every schedule, not merely at the tip.
fn cut_invariant<S>(reached: &BTreeMap<BTreeSet<Dot>, Vec<S>>) -> bool {
    reached.values().all(|states| states.len() == 1)
}

/// One slot of the faithful resource realization: each occurrence occupies
/// a private slot plus one shared slot per comparable pair, so two
/// occurrences share a slot exactly when they are causally ordered.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Resource {
    /// The occurrence's private slot.
    Own(Dot),
    /// The shared slot of one comparable pair, lesser identity first.
    Pair(Dot, Dot),
}

/// The shared slot of one comparable pair, in canonical order.
fn pair(first: Dot, second: Dot) -> Resource {
    if first <= second {
        Resource::Pair(first, second)
    } else {
        Resource::Pair(second, first)
    }
}

/// The slots `dot` occupies under the faithful realization.
fn slots_of(history: &CausalHistory<'_, Payload>, dot: Dot) -> Vec<Resource> {
    let mut slots = alloc::vec![Resource::Own(dot)];
    for other in history.dots() {
        if other != dot && !concurrent(history, dot, other) {
            slots.push(pair(dot, other));
        }
    }
    slots
}

/// A deterministic per-occurrence duration, nonzero by the station floor.
fn duration(dot: Dot) -> u64 {
    u64::from(dot.station()) + dot.counter()
}

/// The completion-profile fold's step: the delivered occurrence starts
/// when the last of its slots falls free and finishes `duration` later.
/// This is the max-plus matrix product of the heap representation, read
/// as a state transformer.
fn profile_step(
    history: &CausalHistory<'_, Payload>,
    mut profile: BTreeMap<Resource, u64>,
    dot: Dot,
) -> BTreeMap<Resource, u64> {
    let slots = slots_of(history, dot);
    let start = slots
        .iter()
        .map(|slot| profile.get(slot).copied().unwrap_or(0))
        .max()
        .unwrap_or(0);
    for slot in slots {
        let _ = profile.insert(slot, start + duration(dot));
    }
    profile
}

/// Per-occurrence finish times by the longest-weighted-chain recursion,
/// independent of any schedule: an occurrence finishes its duration after
/// the latest finish among its strict predecessors.
fn critical_finishes(history: &CausalHistory<'_, Payload>) -> BTreeMap<Dot, u64> {
    let mut finishes: BTreeMap<Dot, u64> = BTreeMap::new();
    for dot in history.normal_schedule() {
        let start = history
            .dots()
            .filter(|&other| precedes(history, other, dot))
            .map(|other| finishes[&other])
            .max()
            .unwrap_or(0);
        let _ = finishes.insert(dot, start + duration(dot));
    }
    finishes
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The completion-profile fold holds the commutation certificate over
    /// its whole reachable orbit, and the certificate delivers what it
    /// promises: one state per reachable cut across the entire enumerated
    /// family, the normal form included. This is the executable form of
    /// the heap commutation property (independent pieces occupy disjoint
    /// slots, so their max-plus steps commute), and the family of folds it
    /// exemplifies is exactly the family whose R-96 per-swap preservation
    /// proof holds by algebra rather than by enumeration.
    #[test]
    fn prop_the_certified_profile_fold_is_invariant_at_every_cut(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("the generator's families stay within the enumeration budget");
        let step = |state, delivered| profile_step(&whole, state, delivered);
        let reached = states_by_cut(&family, &BTreeMap::new(), &step);
        prop_assert!(certificate_holds(&whole, &reached, &step));
        prop_assert!(cut_invariant(&reached));
    }

    /// The certificate is exactly cut invariance, quantified over
    /// arbitrary bounded folds: for a generated three-state transition
    /// table, the enabled diamonds commute on the whole reachable orbit
    /// exactly when the fold reaches one state per reachable cut.
    /// Sufficiency is swap-path induction; necessity holds because a
    /// failing enabled diamond is itself two schedules disagreeing at
    /// the cut above the swap.
    #[test]
    fn prop_the_certificate_is_exactly_cut_invariance(
        (history, table) in arb_small_history().prop_flat_map(|history| {
            let table = prop::collection::vec(0u8..3, 3 * history.len());
            (Just(history), table)
        }),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("the generator's families stay within the enumeration budget");
        let positions: BTreeMap<Dot, usize> = whole
            .dots()
            .enumerate()
            .map(|(position, delivered)| (delivered, position))
            .collect();
        let step = |state: u8, delivered: Dot| {
            table[usize::from(state) * positions.len() + positions[&delivered]]
        };
        let reached = states_by_cut(&family, &0u8, &step);
        prop_assert_eq!(certificate_holds(&whole, &reached, &step), cut_invariant(&reached));
    }
}

proptest! {
    /// The realization is faithful: two occurrences share a slot exactly
    /// when they are causally ordered, and a comparable pair shares
    /// exactly its one pair slot. Faithfulness is what turns concurrency
    /// into slot disjointness, and slot disjointness into commutation on
    /// every state, reachable or not.
    #[test]
    fn prop_the_resource_realization_is_faithful(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        for first in whole.dots() {
            for second in whole.dots() {
                if first >= second {
                    continue;
                }
                let left: BTreeSet<Resource> = slots_of(&whole, first).into_iter().collect();
                let right: BTreeSet<Resource> = slots_of(&whole, second).into_iter().collect();
                let shared: Vec<&Resource> = left.intersection(&right).collect();
                if concurrent(&whole, first, second) {
                    prop_assert!(shared.is_empty());
                } else {
                    let expected = pair(first, second);
                    let expected = alloc::vec![&expected];
                    prop_assert_eq!(shared, expected);
                }
            }
        }
    }

    /// The profile's private slots are the per-occurrence critical finish
    /// times and its maximum is the longest weighted chain, computed by
    /// one online fold along the drain alone: the class invariant a
    /// latency read wants, priced at one representative.
    #[test]
    fn prop_the_makespan_is_the_longest_weighted_chain(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let profile = whole
            .normal_schedule()
            .into_iter()
            .fold(BTreeMap::new(), |state, next| profile_step(&whole, state, next));
        let finishes = critical_finishes(&whole);
        for dot in whole.dots() {
            prop_assert_eq!(profile[&Resource::Own(dot)], finishes[&dot]);
        }
        prop_assert_eq!(
            profile.values().max().copied().unwrap_or(0),
            finishes.values().max().copied().unwrap_or(0)
        );
    }
}

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// The contrapositive is the informative half: a fold whose steps do not
/// commute fails the certificate, and the failure is real, because the
/// family detects it: the two schedules of one concurrent pair fold to
/// two distinct terminal states.
#[test]
fn test_a_non_commuting_fold_fails_the_certificate_and_the_family_shows_it() {
    let events = [event(1, 1, &[(1, 1)], 0), event(2, 2, &[(2, 1)], 1)];
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(2))
        .expect("a concurrent pair validates above bottom");
    let increment = dot(1, 1);
    let step = |state: u64, delivered: Dot| {
        if delivered == increment {
            state + 1
        } else {
            state * 2
        }
    };
    let family = whole
        .schedules(MAX_SCHEDULES)
        .expect("two schedules fit any budget");
    let reached = states_by_cut(&family, &0u64, &step);
    assert!(!certificate_holds(&whole, &reached, &step));
    let top: BTreeSet<Dot> = whole.dots().collect();
    assert_eq!(reached[&top].len(), 2);
}

/// Downstream cancellation bounds the certificate: a resetting successor
/// erases the failed diamond, so the terminal state agrees across the
/// family while the middle cut holds two states. The certificate is
/// complete for cut invariance and only sufficient for terminal-only
/// observation, which is why R-96 refuses the blanket semantic claim: a
/// consumer that observes only tips can be order-blind without commuting,
/// and no local check of its steps can say so.
#[test]
fn test_cancellation_makes_the_certificate_sufficient_not_necessary() {
    let events = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 2, &[(2, 1)], 1),
        event(3, 3, &[(1, 1), (2, 1), (3, 1)], 2),
    ];
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(3))
        .expect("a covered concurrent pair validates above bottom");
    let increment = dot(1, 1);
    let reset = dot(3, 1);
    let step = |state: u64, delivered: Dot| {
        if delivered == reset {
            7
        } else if delivered == increment {
            state + 1
        } else {
            state * 2
        }
    };
    let family = whole
        .schedules(MAX_SCHEDULES)
        .expect("two schedules fit any budget");
    let reached = states_by_cut(&family, &0u64, &step);
    assert!(!certificate_holds(&whole, &reached, &step));
    let middle: BTreeSet<Dot> = [dot(1, 1), dot(2, 1)].into_iter().collect();
    assert_eq!(reached[&middle].len(), 2);
    let top: BTreeSet<Dot> = whole.dots().collect();
    assert_eq!(reached[&top], alloc::vec![7]);
}

/// The price of faithfulness is quadratic on the crate's own motivating
/// shape: two rounds of three stations form the ordinal sum of two
/// antichains, whose comparability graph is complete bipartite and
/// triangle-free. A slot's occupants are mutually comparable and no
/// three occurrences here are, so every faithful slot family pays one
/// slot per comparable pair: nine, the product of the round sizes. The
/// completion profile spends one private slot per occurrence on top ---
/// its own choice, retaining per-occurrence finishes, never a cost of
/// faithfulness --- for six plus nine slots in all. This is why the heap
/// stays a suite-side oracle: a resource-encoded mechanism would carry
/// `O(n^2)` state on round-structured intervals.
#[test]
fn test_the_round_shape_prices_faithful_slots_quadratically() {
    let mut events = Vec::new();
    let mut rank = 0u32;
    for round in 1u64..=2 {
        for station in 1u32..=3 {
            let deps: Vec<(u32, u64)> = (1u32..=3)
                .map(|other| (other, if other == station { round } else { round - 1 }))
                .collect();
            rank += 1;
            events.push(event(u64::from(rank), station, &deps, rank));
        }
    }
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(6))
        .expect("the round structure validates above bottom");

    let dots: Vec<Dot> = whole.dots().collect();
    let mut comparable_pairs = 0usize;
    for (offset, &first) in dots.iter().enumerate() {
        for &second in &dots[offset + 1..] {
            if !concurrent(&whole, first, second) {
                comparable_pairs += 1;
            }
        }
    }
    assert_eq!(comparable_pairs, 9);

    for (offset, &first) in dots.iter().enumerate() {
        for (extent, &second) in dots.iter().enumerate().skip(offset + 1) {
            for &third in &dots[extent + 1..] {
                assert!(
                    concurrent(&whole, first, second)
                        || concurrent(&whole, first, third)
                        || concurrent(&whole, second, third),
                    "the two-round shape holds no three mutually comparable occurrences"
                );
            }
        }
    }

    let profile = whole
        .normal_schedule()
        .into_iter()
        .fold(BTreeMap::new(), |state, next| {
            profile_step(&whole, state, next)
        });
    assert_eq!(profile.len(), 6 + 9);
}
