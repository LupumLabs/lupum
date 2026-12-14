//! Median-geometry audit (S820 intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/MedianFamily.lean` owns the
//! theorems at arbitrary size: in a rooted union-closed family,
//! closure under coordinate majority is intersection closure; the
//! conflict-free ideals of a causal relation under a binary conflict
//! are majority-closed; in a rooted accessible family closed under
//! union and intersection, one-event distance is Hamming distance and
//! the majority of three members is the only vertex on all three
//! geodesic intervals; the least closed floor of a bridge witness is a
//! Horn fixed point. This suite is the bounded audit over explicit
//! bitmask families:
//!
//! * the two closure tripwires of the cut-antimatroid note are one
//!   boundary, with the report's countermodels graded beside them:
//!   the stable-label family has a graph median at every triple and
//!   no coordinate majority, and the two-literal clause is
//!   majority-closed with no least member;
//! * sampled monotone gates: majority closure equals intersection
//!   closure;
//! * sampled conflict structures: configurations are majority-closed
//!   and intersection-closed, lose union closure exactly when two
//!   realizable configurations are incompatible, and carry Hamming
//!   geodesics with the majority as the unique graph median;
//! * sampled unary Horn systems with required and forbidden literals:
//!   the worklist closure is the least model exactly when it avoids
//!   every forbidden literal;
//! * the shipped causal interval carries Hamming geodesics with the
//!   majority as the unique graph median.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::antimatroid::{BUDGET, arb_history_with_mask, feasible_family, witness_and_suffix};
use super::family_audit::{Family, arb_partial_order, atoms, has};
use crate::metis::{CausalHistory, Dot};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Coordinate majority.
fn majority(x: u32, y: u32, z: u32) -> u32 {
    (x & y) | (y & z) | (z & x)
}

pub(super) fn majority_closed(family: &Family) -> bool {
    family.members.iter().all(|&x| {
        family.members.iter().all(|&y| {
            family
                .members
                .iter()
                .all(|&z| family.contains(majority(x, y, z)))
        })
    })
}

fn hamming(x: u32, y: u32) -> u32 {
    (x ^ y).count_ones()
}

/// Breadth-first one-event distances from `source` inside the family.
fn distances(family: &Family, source: u32) -> BTreeMap<u32, u32> {
    super::spine::distances(source, |&x| {
        family
            .members
            .iter()
            .copied()
            .filter(|&y| hamming(x, y) == 1)
            .collect()
    })
    .into_iter()
    .map(|(y, d)| (y, u32::try_from(d).expect("small")))
    .collect()
}

/// Whether one-event distance is Hamming distance on every pair.
fn geodesics_are_hamming(family: &Family) -> bool {
    family.members.iter().all(|&x| {
        let dist = distances(family, x);
        family
            .members
            .iter()
            .all(|&y| dist.get(&y) == Some(&hamming(x, y)))
    })
}

/// The vertices on all three graph intervals of a triple.
fn graph_medians(family: &Family, x: u32, y: u32, z: u32) -> Vec<u32> {
    let dx = distances(family, x);
    let dy = distances(family, y);
    let dz = distances(family, z);
    let between = |a: &BTreeMap<u32, u32>, b: &BTreeMap<u32, u32>, ab: u32, m: u32| {
        a.get(&m)
            .zip(b.get(&m))
            .is_some_and(|(am, mb)| am + mb == ab)
    };
    family
        .members
        .iter()
        .copied()
        .filter(|&m| {
            between(&dx, &dy, dx[&y], m)
                && between(&dy, &dz, dy[&z], m)
                && between(&dz, &dx, dz[&x], m)
        })
        .collect()
}

/// Whether every triple with its first two members among the first
/// `limit` has exactly one graph median, and whether that median is
/// the coordinate majority. Distances are computed once per member.
fn median_report_within(family: &Family, limit: usize) -> (bool, bool) {
    let dists: BTreeMap<u32, BTreeMap<u32, u32>> = family
        .members
        .iter()
        .map(|&x| (x, distances(family, x)))
        .collect();
    let between = |a: u32, b: u32, m: u32| {
        dists[&a]
            .get(&m)
            .zip(dists[&b].get(&m))
            .is_some_and(|(am, mb)| am + mb == dists[&a][&b])
    };
    let mut unique = true;
    let mut is_majority = true;
    for &x in family.members.iter().take(limit) {
        for &y in family.members.iter().take(limit) {
            for &z in &family.members {
                let medians: Vec<u32> = family
                    .members
                    .iter()
                    .copied()
                    .filter(|&m| between(x, y, m) && between(y, z, m) && between(z, x, m))
                    .collect();
                unique &= medians.len() == 1;
                is_majority &= medians == alloc::vec![majority(x, y, z)];
            }
        }
    }
    (unique, is_majority)
}

/// The report over every triple.
fn median_report(family: &Family) -> (bool, bool) {
    median_report_within(family, family.members.len())
}

const A: u32 = 1;
const B: u32 = 2;
const C: u32 = 4;

/// The two tripwires and the report's countermodels, graded together.
#[test]
fn test_the_tripwires_are_one_boundary() {
    let conflict = Family::new(2, [0, A, B]);
    assert!(majority_closed(&conflict) && conflict.inter_closed() && !conflict.union_closed());
    assert_eq!(
        median_report(&conflict),
        (true, true),
        "the conflict pair is a median tree"
    );

    let disjunctive = Family::subsets(3, |x| x != C);
    assert!(disjunctive.union_closed() && !disjunctive.inter_closed());
    assert!(!majority_closed(&disjunctive));
    assert_eq!(
        majority(A | C, B | C, 0),
        C,
        "the failing triple assembles the unenabled event"
    );
    assert!(
        graph_medians(&disjunctive, A | C, B | C, 0).is_empty(),
        "no graph median either"
    );

    let stable = Family::new(3, [0, A, B, A | C, B | C]);
    assert_eq!(
        median_report(&stable),
        (true, false),
        "a graph median at every triple, never the majority"
    );
    assert!(!majority_closed(&stable) && !stable.inter_closed());
    assert_eq!(
        distances(&stable, A | C)[&(B | C)],
        4,
        "the shared label is not one hyperplane"
    );
    assert_eq!(hamming(A | C, B | C), 2);

    let ternary = Family::subsets(3, |x| x != A | B | C);
    assert!(ternary.contains(A | B) && ternary.contains(B | C) && ternary.contains(A | C));
    assert!(!ternary.contains(A | B | C) && ternary.inter_closed() && !majority_closed(&ternary));

    let or_clause = Family::new(2, [A, B, A | B]);
    assert!(majority_closed(&or_clause) && or_clause.least().is_none());
}

/// A random binary conflict on `count` atoms, hereditary upward along
/// the order: a mask of conflicting partners per atom.
pub(super) fn arb_conflict(
    count: u32,
    pred: Vec<u32>,
) -> impl Strategy<Value = (Vec<u32>, Vec<u32>)> {
    let full = (1u32 << count) - 1;
    prop::collection::vec(0u32..=full, count as usize).prop_map(move |draw| {
        let mut conflict: Vec<u32> = (0..count).map(|_| 0).collect();
        for e in 0..count {
            for f in atoms(draw[e as usize]) {
                if e != f && !has(pred[e as usize], f) && !has(pred[f as usize], e) {
                    conflict[e as usize] |= 1 << f;
                    conflict[f as usize] |= 1 << e;
                }
            }
        }
        // Heredity: a successor of a conflicting atom conflicts too.
        for _ in 0..count {
            for e in 0..count as usize {
                for d in atoms(pred[e]) {
                    conflict[e] |= conflict[d as usize];
                }
            }
            for e in 0..count as usize {
                for f in atoms(conflict[e]) {
                    conflict[f as usize] |= 1 << e;
                }
            }
        }
        (pred.clone(), conflict)
    })
}

/// A unary Horn system: implication arcs, required and forbidden
/// literals, over `count` literals.
fn arb_horn_unary(count: u32) -> impl Strategy<Value = (Vec<u32>, u32, u32)> {
    let full = (1u32 << count) - 1;
    (
        prop::collection::vec(0u32..=full, count as usize),
        0u32..=full,
        0u32..=full,
    )
}

proptest! {
    /// Sampled monotone gates reach rooted union-closed families; on
    /// them majority closure is intersection closure
    /// (`majorityClosed_iff_interClosed`).
    #[test]
    fn prop_majority_closure_is_intersection_closure(
        guards in (1u32..=5).prop_flat_map(super::fiber_audit::arb_monotone),
    ) {
        let count = u32::try_from(guards.len()).expect("small roster");
        let enabled = |occurrence: u32, executed: u32| guards[occurrence as usize].holds(executed);
        let accept = |_: u32| true;
        let gate = super::fiber_audit::Gate { count, enabled: &enabled, accept: &accept };
        let family = Family::new(count, gate.feasible_sets());
        prop_assert!(family.rooted() && family.union_closed());
        prop_assert_eq!(majority_closed(&family), family.inter_closed());
    }

    /// Sampled binary-conflict structures: the configurations are
    /// rooted, accessible, intersection-closed, and majority-closed
    /// (`Conf_majority`); union closure fails exactly when two
    /// configurations are incompatible; distance is Hamming distance
    /// and the majority is the unique graph median.
    #[test]
    fn prop_conflict_configurations_are_median(
        (count, pred, conflict) in (1u32..=5)
            .prop_flat_map(|n| (Just(n), arb_partial_order(n)))
            .prop_flat_map(|(n, pred)| (Just(n), arb_conflict(n, pred)))
            .prop_map(|(n, (pred, conflict))| (n, pred, conflict)),
    ) {
        let carrier = (1u32 << count) - 1;
        let family = Family::subsets(count, |x| {
            x & !carrier == 0
                && atoms(x).all(|e| pred[e as usize] & !x == 0)
                && atoms(x).all(|e| conflict[e as usize] & x == 0)
        });
        prop_assert!(family.rooted() && family.accessible());
        prop_assert!(family.inter_closed() && majority_closed(&family));
        prop_assert!(family.bounded_union());
        let incompatible = family
            .members
            .iter()
            .any(|&x| family.members.iter().any(|&y| !family.contains(x | y)));
        prop_assert_eq!(family.union_closed(), !incompatible);
        prop_assert!(geodesics_are_hamming(&family));
        prop_assert_eq!(median_report(&family), (true, true));
    }

    /// Sampled unary Horn systems with required and forbidden literals:
    /// the worklist closure of the required literals is the least model
    /// exactly when it avoids every forbidden literal, and no model
    /// exists otherwise (the report's least-floor computation, in its
    /// generic shape).
    #[test]
    fn prop_unary_horn_closure_is_the_least_model(
        (count, arcs, required, forbidden) in (1u32..=6)
            .prop_flat_map(|n| (Just(n), arb_horn_unary(n)))
            .prop_map(|(n, (arcs, required, forbidden))| (n, arcs, required, forbidden)),
    ) {
        let mut closure = required;
        let mut queue: Vec<u32> = atoms(required).collect();
        while let Some(p) = queue.pop() {
            for q in atoms(arcs[p as usize]) {
                if !has(closure, q) {
                    closure |= 1 << q;
                    queue.push(q);
                }
            }
        }
        let is_model = |x: u32| {
            required & !x == 0
                && forbidden & x == 0
                && atoms(x).all(|p| arcs[p as usize] & !x == 0)
        };
        let models: Vec<u32> = (0..(1u32 << count)).filter(|&x| is_model(x)).collect();
        if closure & forbidden == 0 {
            prop_assert!(is_model(closure));
            prop_assert!(models.iter().all(|&x| closure & !x == 0), "the closure is least");
        } else {
            prop_assert!(models.is_empty(), "a forbidden consequence leaves no model");
        }
        let steps = closure.count_ones() - required.count_ones();
        prop_assert!(steps <= count, "at most one insertion per literal");
    }

    /// The shipped causal interval: one-event distance between
    /// reachable delivered sets is Hamming distance, and the majority
    /// term is the unique graph median of every triple
    /// (`reach_hamming`, `graph_median`, at the shipped surface).
    #[test]
    fn prop_the_shipped_interval_is_a_median_graph(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let dots: Vec<Dot> = whole.dots().collect();
        let index: BTreeMap<Dot, u32> = dots
            .iter()
            .enumerate()
            .map(|(i, &dot)| (dot, u32::try_from(i).expect("bounded interval")))
            .collect();
        let width = u32::try_from(dots.len()).expect("bounded interval");
        let family = Family::new(
            width,
            feasible_family(&whole)
                .keys()
                .map(|member| member.iter().fold(0, |acc, dot| acc | (1 << index[dot]))),
        );
        prop_assert!(geodesics_are_hamming(&family));
        prop_assert_eq!(median_report_within(&family, 6), (true, true));
    }
}

/// The empty family of conflicts is the premium grade; a live conflict
/// removes exactly the joins across it. Two events under one cause,
/// in conflict: the four configurations form a path, and the majority
/// of the two leaves with the root is the cause.
#[test]
fn test_a_conflict_under_a_shared_cause_keeps_the_median() {
    let family = Family::new(3, [0, A, A | B, A | C]);
    assert!(majority_closed(&family) && family.inter_closed() && !family.union_closed());
    assert_eq!(majority(A | B, A | C, 0), A);
    assert_eq!(median_report(&family), (true, true));
    let ideals: BTreeSet<u32> = [0, A, A | B, A | C, A | B | C].into_iter().collect();
    assert!(
        family.members.is_subset(&ideals),
        "configurations are ideals of the cause order"
    );
}
