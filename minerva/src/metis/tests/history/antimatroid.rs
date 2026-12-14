extern crate alloc;

use super::super::support::{Payload, arb_history};
use crate::metis::{CausalHistory, CausalIdeal, ClosedCut, Dot, Event, HistoryBudget};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The laws' evidence budget: the model bound, caller-declared.
pub(super) const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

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

/// A bounded history plus one arrival mask selecting the base drive.
pub(super) fn arb_history_with_mask() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>)> {
    arb_small_history().prop_flat_map(|history| {
        let len = history.len();
        (Just(history), prop::collection::vec(any::<bool>(), len))
    })
}

/// Drives the masked arrivals through a fresh buffer and returns the
/// delivered witness plus the suffix the witness does not summarize.
pub(super) fn witness_and_suffix<'a>(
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

/// One feasible set of the interval: a walk-reachable delivered set,
/// carried beside its walked witness.
pub(super) type Feasible = BTreeSet<Dot>;

/// Enumerates the interval's feasible family by breadth-first walk, with
/// each member's [`ClosedCut`] witness minted at its own walk position.
pub(super) fn feasible_family(
    history: &CausalHistory<'_, Payload>,
) -> BTreeMap<Feasible, ClosedCut> {
    let mut family: BTreeMap<Feasible, ClosedCut> = BTreeMap::new();
    let start = history.walk();
    let _ = family.insert(start.delivered().collect(), start.cut());
    let mut queue = alloc::vec![start];
    while let Some(walk) = queue.pop() {
        let ready: Vec<Dot> = walk.frontier().collect();
        for dot in ready {
            let mut advanced = walk.clone();
            let _ = advanced.deliver(dot).expect("a frontier step is lawful");
            let member: Feasible = advanced.delivered().collect();
            if let alloc::collections::btree_map::Entry::Vacant(slot) = family.entry(member) {
                let _ = slot.insert(advanced.cut());
                queue.push(advanced);
            }
        }
    }
    family
}

/// Whether `subset` is a down-set of the interval's derived order,
/// re-derived from dependency vectors independently of the walk.
fn is_down_set(history: &CausalHistory<'_, Payload>, subset: &Feasible) -> bool {
    subset.iter().all(|&member| {
        let event = history
            .event_of(member)
            .expect("a feasible member is retained");
        history.dots().all(|candidate| {
            candidate == member
                || event.deps.get(candidate.station()) < candidate.counter()
                || subset.contains(&candidate)
        })
    })
}

/// Whether `family` is closed under pairwise union.
fn is_union_closed(family: &BTreeSet<BTreeSet<u8>>) -> bool {
    family.iter().all(|left| {
        family
            .iter()
            .all(|right| family.contains(&left.union(right).copied().collect()))
    })
}

/// Whether `family` is closed under pairwise intersection.
fn is_intersection_closed(family: &BTreeSet<BTreeSet<u8>>) -> bool {
    family.iter().all(|left| {
        family
            .iter()
            .all(|right| family.contains(&left.intersection(right).copied().collect()))
    })
}

/// Whether every nonempty member of `family` surrenders one element and
/// stays a member.
fn is_accessible(family: &BTreeSet<BTreeSet<u8>>) -> bool {
    family.iter().all(|member| {
        member.is_empty()
            || member.iter().any(|&element| {
                let mut shrunk = member.clone();
                let _ = shrunk.remove(&element);
                family.contains(&shrunk)
            })
    })
}

/// The boundary exhibit for conflict: the configurations of two
/// conflicting events stay accessible and intersection-closed and lose
/// *union* closure, because two lawful histories straddling the conflict
/// do not merge. The generator can never produce this family (`Producer`
/// histories are conflict-free), so the exhibit pins which law an
/// event-structure generalization owes its inputs to: the day conflict
/// becomes represented fact, its family must be routed through the union
/// law above and must fail it exactly here.
#[test]
fn test_conflict_breaks_union_closure_and_nothing_else() {
    let family: BTreeSet<BTreeSet<u8>> = [
        BTreeSet::new(),
        BTreeSet::from(*b"a"),
        BTreeSet::from(*b"b"),
    ]
    .into_iter()
    .collect();

    assert!(is_accessible(&family));
    assert!(is_intersection_closed(&family));
    assert!(!is_union_closed(&family), "{{a}} ∪ {{b}} straddles a # b");
}

/// The boundary exhibit for disjunctive enablement ("`e` needs `a` *or*
/// `b`"): the family is a lawful general antimatroid --- accessible and
/// union-closed --- and loses *intersection* closure, the pin that
/// separates poset antimatroids from general ones. This is the geometric
/// shadow of the gate algebra's refused `Or`: an `Or`-shaped widening of
/// the interval model owes its inputs to the intersection law above and
/// must fail it exactly here.
#[test]
fn test_disjunctive_enablement_breaks_intersection_closure_and_nothing_else() {
    let family: BTreeSet<BTreeSet<u8>> = [
        BTreeSet::new(),
        BTreeSet::from(*b"a"),
        BTreeSet::from(*b"b"),
        BTreeSet::from(*b"ab"),
        BTreeSet::from(*b"ae"),
        BTreeSet::from(*b"be"),
        BTreeSet::from(*b"abe"),
    ]
    .into_iter()
    .collect();

    assert!(is_accessible(&family));
    assert!(is_union_closed(&family));
    assert!(
        !is_intersection_closed(&family),
        "{{a, e}} ∩ {{b, e}} = {{e}}, which no single enabler admits"
    );
}

proptest! {
    /// The feasible family is exactly the down-set family of the derived
    /// order: every subset of the retained identities is walk-reachable
    /// precisely when it contains each member's retained predecessors.
    /// This is the Birkhoff ground truth behind every law below.
    #[test]
    fn prop_the_feasible_family_is_the_down_set_family(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family = feasible_family(&whole);
        let dots: Vec<Dot> = whole.dots().collect();

        for choice in 0u32..(1u32 << dots.len()) {
            let subset: Feasible = dots
                .iter()
                .enumerate()
                .filter(|&(position, _)| choice & (1 << position) != 0)
                .map(|(_, &dot)| dot)
                .collect();
            prop_assert_eq!(
                family.contains_key(&subset),
                is_down_set(&whole, &subset)
            );
        }
    }

    /// Accessibility: every nonempty feasible set surrenders one element
    /// and stays feasible. With union closure below, this is the
    /// antimatroid characterization of the reachable-cut family.
    #[test]
    fn prop_the_family_is_accessible(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family = feasible_family(&whole);

        for member in family.keys() {
            if member.is_empty() {
                continue;
            }
            let accessible = member.iter().any(|&dot| {
                let mut shrunk = member.clone();
                let _ = shrunk.remove(&dot);
                family.contains_key(&shrunk)
            });
            prop_assert!(accessible);
        }
    }

    /// The family is closed under union and intersection, and the walked
    /// witnesses obey the same lattice: `merge` is the witness of the
    /// union, `meet` the witness of the intersection. The two halves
    /// guard two distinct doors --- union closure fails under conflict,
    /// intersection closure under disjunctive enablement --- but the
    /// generator produces only conflict-free conjunctive histories, so
    /// this law cannot see either failure by itself: the two boundary
    /// exhibits above pin each counterexample family and the law it
    /// fails, and a slice that widens the interval model owes its
    /// generalized inputs to these laws.
    #[test]
    fn prop_the_family_is_a_lattice_and_the_witnesses_agree(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family = feasible_family(&whole);

        for (left, left_witness) in &family {
            for (right, right_witness) in family.range(left.clone()..) {
                let union: Feasible = left.union(right).copied().collect();
                let meet: Feasible = left.intersection(right).copied().collect();
                let union_witness = family.get(&union);
                let meet_witness = family.get(&meet);
                prop_assert!(union_witness.is_some());
                prop_assert!(meet_witness.is_some());
                prop_assert_eq!(
                    union_witness.expect("closed under union"),
                    &left_witness.merge(right_witness)
                );
                prop_assert_eq!(
                    meet_witness.expect("closed under intersection"),
                    &left_witness.meet(right_witness)
                );
            }
        }
    }

    /// The exchange law: a larger feasible set always lends a smaller one
    /// an element that keeps it feasible. This is the antimatroid exchange
    /// property, the structure behind the S376 swap connectivity.
    #[test]
    fn prop_the_family_satisfies_the_exchange_law(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family = feasible_family(&whole);

        for larger in family.keys() {
            for smaller in family.keys() {
                if larger.len() <= smaller.len() {
                    continue;
                }
                let exchanges = larger.difference(smaller).any(|&dot| {
                    let mut grown = smaller.clone();
                    let _ = grown.insert(dot);
                    family.contains_key(&grown)
                });
                prop_assert!(exchanges);
            }
        }
    }
}
