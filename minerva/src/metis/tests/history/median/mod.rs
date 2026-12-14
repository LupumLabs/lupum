//! The median and the quorum family: robust aggregation on the cut
//! lattice at suite grade (ruling R-110).
//!
//! The laws pin the 2026-08-08 research brief's verdicts over the shipped
//! types. The ternary majority term is the lattice median and the cover
//! graph is a median graph; the order statistics are the lattice terms of
//! the quorum family, with the shipped `Stability` watermark as the
//! `k = 1` endpoint (R-83's chosen certification grade); the honest-hull
//! envelope forces the quorum median exactly at `n = 2f + 1`; and at the
//! conflict boundary the majority survives while disjunctive enablement
//! kills it, the aggregation face of the refused `Or` gate. No mechanism
//! ships: every aggregate here is a term in the public `meet` and `merge`
//! doors. The quorum-median note owns the derivations and the gate.

extern crate alloc;

use super::super::support::{Payload, arb_history, arb_vv, build_history, vv};
use crate::metis::{
    CausalHistory, CausalIdeal, ClosedCut, Cut, Dot, Event, HistoryBudget, Stability, VersionVector,
};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The laws' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// Every generator in this file speaks stations below this ceiling, so a
/// coordinate loop over `0..STATION_CEILING` reads every held counter.
/// Shared with the coterie laws, which read the same generator domain.
pub(super) const STATION_CEILING: u32 = 8;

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

/// Arbitrary witnessed cuts over the support generator's station domain.
pub(super) fn arb_cut() -> impl Strategy<Value = Cut> {
    arb_vv().prop_map(Cut::from_witnessed)
}

/// The lattice order read through the operations: `left <= right` exactly
/// when the meet returns `left`. Canonical vectors make this the exact
/// pointwise comparison, absent stations included.
pub(super) fn leq(left: &Cut, right: &Cut) -> bool {
    &left.meet(right) == left
}

/// The ternary majority term in its join/meet spelling, the
/// Birkhoff--Kiss median.
fn median(a: &Cut, b: &Cut, c: &Cut) -> Cut {
    a.merge(b).meet(&b.merge(c)).meet(&a.merge(c))
}

/// The same term spelled dually. Agreement of the two spellings is the
/// signature of distributivity and is pinned, never assumed.
fn median_dual(a: &Cut, b: &Cut, c: &Cut) -> Cut {
    a.meet(b).merge(&b.meet(c)).merge(&a.meet(c))
}

/// The ternary majority term over closure witnesses: the same term, two
/// levels deep in the R-98 constructor set, so the result carries
/// closure by construction.
fn closed_median(a: &ClosedCut, b: &ClosedCut, c: &ClosedCut) -> ClosedCut {
    a.merge(b).meet(&b.merge(c)).meet(&a.merge(c))
}

/// The `k`-th smallest of a profile as a lattice term: the join over
/// every `(n - k + 1)`-subset of the profile's meets, Goodstein's normal
/// form. `k` is 1-based; `k = 1` is the meet and `k = n` the join.
pub(super) fn statistic_term(profile: &[Cut], k: usize) -> Cut {
    let n = profile.len();
    let size = u32::try_from(n + 1 - k).expect("model profiles stay small");
    let mut result: Option<Cut> = None;
    for choice in 0u32..(1u32 << n) {
        if choice.count_ones() != size {
            continue;
        }
        let mut held: Option<Cut> = None;
        for (position, cut) in profile.iter().enumerate() {
            if choice & (1 << position) != 0 {
                held = Some(held.map_or_else(|| cut.clone(), |meet| meet.meet(cut)));
            }
        }
        let meet = held.expect("a chosen subset is nonempty");
        result = Some(result.map_or_else(|| meet.clone(), |join| join.merge(&meet)));
    }
    result.expect("a nonempty profile has every order statistic")
}

/// The same statistic spelled dually: the meet over every `k`-subset of
/// the profile's joins.
fn statistic_term_dual(profile: &[Cut], k: usize) -> Cut {
    let n = profile.len();
    let size = u32::try_from(k).expect("model profiles stay small");
    let mut result: Option<Cut> = None;
    for choice in 0u32..(1u32 << n) {
        if choice.count_ones() != size {
            continue;
        }
        let mut held: Option<Cut> = None;
        for (position, cut) in profile.iter().enumerate() {
            if choice & (1 << position) != 0 {
                held = Some(held.map_or_else(|| cut.clone(), |join| join.merge(cut)));
            }
        }
        let join = held.expect("a chosen subset is nonempty");
        result = Some(result.map_or_else(|| join.clone(), |meet| meet.meet(&join)));
    }
    result.expect("a nonempty profile has every order statistic")
}

/// The `k`-th smallest over closure witnesses, built from the R-98
/// constructor set alone, so closure rides the type.
fn closed_statistic_term(profile: &[ClosedCut], k: usize) -> ClosedCut {
    let n = profile.len();
    let size = u32::try_from(n + 1 - k).expect("model profiles stay small");
    let mut result: Option<ClosedCut> = None;
    for choice in 0u32..(1u32 << n) {
        if choice.count_ones() != size {
            continue;
        }
        let mut held: Option<ClosedCut> = None;
        for (position, witness) in profile.iter().enumerate() {
            if choice & (1 << position) != 0 {
                held = Some(held.map_or_else(|| witness.clone(), |meet| meet.meet(witness)));
            }
        }
        let meet = held.expect("a chosen subset is nonempty");
        result = Some(result.map_or_else(|| meet.clone(), |join| join.merge(&meet)));
    }
    result.expect("a nonempty profile has every order statistic")
}

/// The `k`-th smallest per station coordinate, computed by sorting and
/// blind to the lattice operations: the product-of-chains oracle.
fn statistic_by_coordinate(profile: &[Cut], k: usize) -> Cut {
    let mut pairs = Vec::new();
    for station in 0..STATION_CEILING {
        let mut counts: Vec<u64> = profile
            .iter()
            .map(|cut| cut.as_vector().get(station))
            .collect();
        counts.sort_unstable();
        pairs.push((station, counts[k - 1]));
    }
    Cut::from_witnessed(vv(&pairs))
}

/// Whether `vector` is a down-set of the generated history: every covered
/// occurrence's dependency vector is covered whole. Independent of the
/// witness under test, so the property tests the spec rather than the
/// implementation against itself.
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

/// Inserts the masked subset of one shared history and drains fully: the
/// delivered set is the largest deliverable down-set of the arrivals.
fn witness_of(history: &[Event<Payload>], mask: &[bool]) -> ClosedCut {
    let mut buffer = CausalIdeal::new();
    for (event, &keep) in history.iter().zip(mask) {
        if keep {
            buffer.insert(event.clone());
        }
    }
    while buffer.pop_ready().is_some() {}
    ClosedCut::delivered_by(&buffer)
}

/// One shared history plus a profile of independent arrival masks.
fn arb_history_with_profile() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<Vec<bool>>)> {
    arb_small_history().prop_flat_map(|history| {
        let len = history.len();
        let mask = prop::collection::vec(any::<bool>(), len);
        (Just(history), prop::collection::vec(mask, 3..=5))
    })
}

/// One feasible set of the interval: a walk-reachable delivered set,
/// carried beside its walked witness.
type Feasible = BTreeSet<Dot>;

/// Enumerates the interval's feasible family by breadth-first walk, with
/// each member's [`ClosedCut`] witness minted at its own walk position.
fn feasible_family(history: &CausalHistory<'_, Payload>) -> BTreeMap<Feasible, ClosedCut> {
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

/// The event-level majority of three feasible sets: the members at least
/// two of the three carry, the set form of the majority term.
fn majority_of(a: &Feasible, b: &Feasible, c: &Feasible) -> Feasible {
    let ab: Feasible = a.intersection(b).copied().collect();
    let bc: Feasible = b.intersection(c).copied().collect();
    let ac: Feasible = a.intersection(c).copied().collect();
    ab.union(&bc)
        .copied()
        .collect::<Feasible>()
        .union(&ac)
        .copied()
        .collect()
}

/// Breadth-first distances over the family's cover graph, adjacency being
/// a one-occurrence difference. Blind to the vector arithmetic, so the
/// metric laws compare graph truth against the `L1` reading.
fn graph_distances(members: &[&Feasible], from: usize) -> Vec<usize> {
    let unreached = usize::MAX;
    let mut distance = alloc::vec![unreached; members.len()];
    distance[from] = 0;
    let mut queue = alloc::collections::VecDeque::from([from]);
    while let Some(current) = queue.pop_front() {
        for (candidate, member) in members.iter().enumerate() {
            if distance[candidate] != unreached {
                continue;
            }
            let differing = members[current].symmetric_difference(member).count();
            if differing == 1 {
                distance[candidate] = distance[current] + 1;
                queue.push_back(candidate);
            }
        }
    }
    distance
}

/// The `L1` distance between two witnesses' vectors over the generator
/// domain.
fn l1_distance(left: &ClosedCut, right: &ClosedCut) -> usize {
    (0..STATION_CEILING)
        .map(|station| {
            let gap = left
                .as_vector()
                .get(station)
                .abs_diff(right.as_vector().get(station));
            usize::try_from(gap).expect("model distances stay small")
        })
        .sum()
}

mod exact;
mod laws;

pub(super) use exact::threshold_table;
