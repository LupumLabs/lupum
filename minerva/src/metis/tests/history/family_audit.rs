//! Floor-family grade audit (S819 intake).
//!
//! A realizable-floor family is a finite family of finite sets. The
//! report places such families in the configuration-structure
//! taxonomy by their closure grades: rooted, accessible,
//! coincidence-free, bounded and global union, bounded and global
//! intersection, pairwise-consistent union, coherence, binary
//! conflict, and majority closure.
//! `proofs/MinervaOrder/MinervaOrder/FloorFamily.lean` owns
//! the theorems at arbitrary size: the inseparability of the grades,
//! the poset-ideal calibration through the canonical relation, the
//! Moore and Horn placement of monotone forcedness, the greatest
//! member below a candidate, and the decided witness matrix. This
//! suite is the bounded audit those theorems license, over explicit
//! bitmask families:
//!
//! * the report's witness matrix recomputes row by row;
//! * the one-shot and eager bridge carriers, replayed from their
//!   transition systems, grade as the fork and the eager singleton;
//! * ideal families of sampled partial orders grade premium and
//!   reconstruct their order; re-rooting an interval gives the ideals
//!   of the induced order;
//! * sampled monotone gates reach antimatroids, and intersection
//!   closure is exactly poset-antimatroid recognition;
//! * sampled Horn theories have Moore model families, fixed under
//!   their own closure, with a least member and no union closure in
//!   general; the greatest member below a candidate exists exactly
//!   when the union of the members below it is a member;
//! * no asymmetric-conflict structure on four events has the
//!   three-triple family, exhaustively over every asymmetric relation;
//! * the shipped causal interval's feasible family grades premium and
//!   its canonical relation is the dependency order.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::antimatroid::{BUDGET, arb_history_with_mask, feasible_family, witness_and_suffix};
use super::bridge_audit::{eager_states, one_shot_states};
use super::fiber_audit::{Gate, arb_monotone};
use crate::metis::{CausalHistory, Dot};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A finite family over atoms `0..width`, each member a bitmask.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Family {
    pub(super) width: u32,
    pub(super) members: BTreeSet<u32>,
}

/// The atoms of a mask.
pub(super) fn atoms(mask: u32) -> impl Iterator<Item = u32> {
    (0..32).filter(move |&e| mask & (1 << e) != 0)
}

pub(super) fn has(mask: u32, atom: u32) -> bool {
    mask & (1 << atom) != 0
}

/// The eleven grade columns of the report, in its order: root, access,
/// coincidence, bounded union, global union, bounded intersection,
/// global intersection, pairwise-consistent union, coherence, binary
/// conflict, majority closure.
type Grades = [bool; 11];

impl Family {
    pub(super) fn new(width: u32, members: impl IntoIterator<Item = u32>) -> Self {
        Self {
            width,
            members: members.into_iter().collect(),
        }
    }

    /// Every subset of `width` atoms that satisfies `keep`.
    pub(super) fn subsets(width: u32, keep: impl Fn(u32) -> bool) -> Self {
        Self::new(width, (0..(1u32 << width)).filter(|&x| keep(x)))
    }

    pub(super) fn contains(&self, x: u32) -> bool {
        self.members.contains(&x)
    }

    /// The union of the members.
    pub(super) fn carrier(&self) -> u32 {
        self.members.iter().fold(0, |acc, &x| acc | x)
    }

    /// Some member contains the set.
    pub(super) fn consistent(&self, u: u32) -> bool {
        self.members.iter().any(|&z| u & !z == 0)
    }

    pub(super) fn rooted(&self) -> bool {
        self.contains(0)
    }

    pub(super) fn accessible(&self) -> bool {
        self.members
            .iter()
            .all(|&x| x == 0 || atoms(x).any(|e| self.contains(x & !(1 << e))))
    }

    pub(super) fn coincidence_free(&self) -> bool {
        self.members.iter().all(|&x| {
            atoms(x).all(|e| {
                atoms(x).all(|f| {
                    e == f
                        || self
                            .members
                            .iter()
                            .any(|&y| y & !x == 0 && has(y, e) != has(y, f))
                })
            })
        })
    }

    pub(super) fn pairs(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.members
            .iter()
            .flat_map(move |&x| self.members.iter().map(move |&y| (x, y)))
    }

    pub(super) fn bounded_union(&self) -> bool {
        self.pairs()
            .all(|(x, y)| !self.consistent(x | y) || self.contains(x | y))
    }

    pub(super) fn union_closed(&self) -> bool {
        self.pairs().all(|(x, y)| self.contains(x | y))
    }

    pub(super) fn bounded_inter(&self) -> bool {
        self.pairs()
            .all(|(x, y)| !self.consistent(x | y) || self.contains(x & y))
    }

    pub(super) fn inter_closed(&self) -> bool {
        self.pairs().all(|(x, y)| self.contains(x & y))
    }

    /// Every subfamily, as a list of members. Exponential in the member
    /// count, so only the small fixed carriers call it.
    pub(super) fn subfamilies(&self) -> impl Iterator<Item = Vec<u32>> + '_ {
        let listed: Vec<u32> = self.members.iter().copied().collect();
        assert!(
            listed.len() <= 16,
            "subfamily enumeration is for small families"
        );
        (0..(1u64 << listed.len())).map(move |choice| {
            listed
                .iter()
                .enumerate()
                .filter(|&(i, _)| choice & (1 << i) != 0)
                .map(|(_, &x)| x)
                .collect()
        })
    }

    pub(super) fn pairwise_consistent(&self, u: u32) -> bool {
        atoms(u).all(|e| atoms(u).all(|f| self.consistent((1 << e) | (1 << f))))
    }

    pub(super) fn pairwise_consistent_union(&self) -> bool {
        self.subfamilies().all(|sub| {
            let union = sub.iter().fold(0, |acc, &x| acc | x);
            !self.pairwise_consistent(union) || self.contains(union)
        })
    }

    pub(super) fn coherent(&self) -> bool {
        self.subfamilies().all(|sub| {
            let union = sub.iter().fold(0, |acc, &x| acc | x);
            let compatible = sub
                .iter()
                .all(|&x| sub.iter().all(|&y| self.consistent(x | y)));
            !compatible || self.contains(union)
        })
    }

    pub(super) fn binary_conflict(&self) -> bool {
        let carrier = self.carrier();
        (0..(1u32 << self.width))
            .filter(|&u| u & !carrier == 0)
            .all(|u| !self.pairwise_consistent(u) || self.consistent(u))
    }

    pub(super) fn majority_closed(&self) -> bool {
        self.members.iter().all(|&x| {
            self.members.iter().all(|&y| {
                self.members.iter().all(|&z| {
                    let majority = (x & y) | (y & z) | (z & x);
                    self.contains(majority)
                })
            })
        })
    }

    pub(super) fn grades(&self) -> Grades {
        [
            self.rooted(),
            self.accessible(),
            self.coincidence_free(),
            self.bounded_union(),
            self.union_closed(),
            self.bounded_inter(),
            self.inter_closed(),
            self.pairwise_consistent_union(),
            self.coherent(),
            self.binary_conflict(),
            self.majority_closed(),
        ]
    }

    /// The least member: the intersection scan, then one membership
    /// test.
    pub(super) fn least(&self) -> Option<u32> {
        let meet = self.members.iter().copied().reduce(|acc, x| acc & x)?;
        self.contains(meet).then_some(meet)
    }

    /// The greatest member: the union scan, then one membership test.
    pub(super) fn greatest(&self) -> Option<u32> {
        let join = self.carrier();
        self.contains(join).then_some(join)
    }

    pub(super) fn maximal(&self) -> Vec<u32> {
        self.members
            .iter()
            .copied()
            .filter(|&x| !self.members.iter().any(|&y| y != x && x & !y == 0))
            .collect()
    }

    /// The greatest member below a candidate: the union of the members
    /// below it, when that union is a member.
    pub(super) fn greatest_below(&self, candidate: u32) -> Option<u32> {
        let join = self
            .members
            .iter()
            .filter(|&&x| x & !candidate == 0)
            .fold(0, |acc, &x| acc | x);
        self.contains(join).then_some(join)
    }

    /// The canonical relation: `pred[e]` is the mask of atoms in every
    /// member containing `e`, and zero for an atom outside the carrier.
    pub(super) fn canonical_predecessors(&self) -> Vec<u32> {
        (0..self.width)
            .map(|e| {
                self.members
                    .iter()
                    .filter(|&&x| has(x, e))
                    .copied()
                    .reduce(|acc, x| acc & x)
                    .unwrap_or(0)
            })
            .collect()
    }

    /// The ideal family of a predecessor relation on the atoms of
    /// `carrier`.
    pub(super) fn ideals(width: u32, carrier: u32, pred: &[u32]) -> Self {
        Self::subsets(width, |x| {
            x & !carrier == 0 && atoms(x).all(|e| pred[e as usize] & carrier & !x == 0)
        })
    }

    /// Rooted, union-closed, and intersection-closed exactly when the
    /// family is the ideals of its canonical relation.
    pub(super) fn is_poset_antimatroid(&self) -> bool {
        *self == Self::ideals(self.width, self.carrier(), &self.canonical_predecessors())
    }

    /// Whether the canonical relation is antisymmetric on the carrier.
    pub(super) fn canonical_antisymmetric(&self) -> bool {
        let pred = self.canonical_predecessors();
        atoms(self.carrier()).all(|d| {
            atoms(self.carrier())
                .all(|e| d == e || !(has(pred[e as usize], d) && has(pred[d as usize], e)))
        })
    }

    /// The conflict-free ideals of the canonical relation and the
    /// canonical conflict: the binary prime reconstruction.
    pub(super) fn conflict_free_ideals(&self) -> Self {
        let carrier = self.carrier();
        let pred = self.canonical_predecessors();
        Self::subsets(self.width, |x| {
            x & !carrier == 0
                && atoms(x).all(|e| pred[e as usize] & carrier & !x == 0)
                && self.pairwise_consistent(x)
        })
    }

    pub(super) fn is_prime_binary(&self) -> bool {
        self.canonical_antisymmetric() && *self == self.conflict_free_ideals()
    }

    pub(super) fn is_stable(&self) -> bool {
        self.rooted() && self.coincidence_free() && self.bounded_union() && self.bounded_inter()
    }

    pub(super) fn is_antimatroid(&self) -> bool {
        self.accessible() && self.union_closed()
    }

    /// Contains the universe and is intersection-closed.
    pub(super) fn is_moore(&self) -> bool {
        self.contains((1u32 << self.width) - 1) && self.inter_closed()
    }

    /// The meet of the members above a set, in a Moore family.
    pub(super) fn close(&self, j: u32) -> u32 {
        self.members
            .iter()
            .filter(|&&x| j & !x == 0)
            .fold((1u32 << self.width) - 1, |acc, &x| acc & x)
    }

    pub(super) fn reroot(&self, core: u32) -> Self {
        Self::new(self.width, self.members.iter().map(|&x| x & !core))
    }

    pub(super) fn condition(&self, terminal: u32) -> Self {
        Self::new(
            self.width,
            self.members
                .iter()
                .filter(|&&x| has(x, terminal))
                .map(|&x| x & !(1 << terminal)),
        )
    }
}

const A: u32 = 1;
const B: u32 = 2;
const C: u32 = 4;
const D: u32 = 8;

const FORK_ROW: Grades = [
    false, false, true, true, false, true, false, false, false, true, true,
];
const EAGER_ROW: Grades = [
    false, false, true, true, true, true, true, false, false, true, true,
];
const TRIGGER_ROW: Grades = [
    true, true, true, false, false, true, true, false, false, true, false,
];
const DISJUNCTIVE_ROW: Grades = [
    true, true, true, true, true, false, false, true, true, true, false,
];
const COINCIDENT_ROW: Grades = [
    true, false, false, true, true, true, true, true, true, true, true,
];
const TERNARY_ROW: Grades = [
    true, true, true, true, false, true, true, false, false, false, false,
];
const RENSINK_ROW: Grades = [
    true, true, true, true, false, true, false, false, true, false, false,
];

/// The report's witness matrix, `W0` through `W7`, recomputed. `W4`
/// and `W7` are one family; `W8` is the four-atom power set, whose
/// canonical relation is discrete, so any station cover of its atoms
/// by author chains needs four stations.
#[test]
fn test_the_witness_matrix_recomputes() {
    let fork = Family::new(3, [A, B]);
    let eager = Family::new(3, [A]);
    let trigger = Family::subsets(3, |x| x != A | B);
    let disjunctive = Family::subsets(3, |x| x != C);
    let coincident = Family::new(3, [0, A | B]);
    let ternary = Family::subsets(3, |x| x != A | B | C);
    let rensink = Family::new(3, [0, A, B, A | B, A | C, B | C]);
    assert_eq!(fork.grades(), FORK_ROW, "W0");
    assert_eq!(eager.grades(), EAGER_ROW, "W1");
    assert_eq!(trigger.grades(), TRIGGER_ROW, "W2");
    assert_eq!(disjunctive.grades(), DISJUNCTIVE_ROW, "W3");
    assert_eq!(coincident.grades(), COINCIDENT_ROW, "W4, W7");
    assert_eq!(ternary.grades(), TERNARY_ROW, "W5");
    assert_eq!(rensink.grades(), RENSINK_ROW, "W6");

    assert!(
        trigger.is_moore() && !trigger.is_stable(),
        "W2 is Moore, not stable"
    );
    assert!(disjunctive.is_antimatroid() && !disjunctive.is_poset_antimatroid());
    assert!(
        ternary.is_stable() && !ternary.is_prime_binary(),
        "W5 separates binary from arbitrary conflict"
    );
    assert!(
        !rensink.is_prime_binary(),
        "W6 is coherent yet not binary prime"
    );
    assert_eq!(fork.least(), None);
    assert_eq!(fork.greatest(), None);
    assert_eq!(fork.maximal(), alloc::vec![A, B]);
    assert_eq!(
        fork.greatest_below(A | B),
        None,
        "no greatest subfloor of {{a, b}}"
    );

    let width4 = Family::subsets(4, |_| true);
    let pred = width4.canonical_predecessors();
    assert!(
        (0..4u32).all(|e| pred[e as usize] == 1 << e),
        "W8's canonical relation is discrete: width four"
    );
}

/// The mandatory filter on the discrete three-atom structure: a path of
/// two pair tokens keeps `{b}` and `{a, c}`, a triangle keeps nothing,
/// and conditioning the two-alternative bundle on its terminal event is
/// the fork. Conditioning keeps the root exactly when the terminal
/// event alone is a member.
#[test]
fn test_mandatory_tokens_filter_and_condition() {
    let mandatory = |carrier: u32, tokens: &[u32]| {
        Family::subsets(3, |j| {
            j & !carrier == 0
                && tokens.iter().all(|&t| t & !j != 0)
                && tokens.iter().all(|&t| (j & t).is_power_of_two())
        })
    };
    assert_eq!(mandatory(A | B, &[A | B]), Family::new(3, [A, B]));
    assert_eq!(
        mandatory(A | B | C, &[A | B, B | C]),
        Family::new(3, [B, A | C])
    );
    assert_eq!(
        mandatory(A | B | C, &[A | B, B | C, A | C]),
        Family::new(3, [])
    );

    let bundle = Family::new(3, [0, A, B, A | C, B | C]);
    assert_eq!(bundle.condition(2), Family::new(3, [A, B]));
    assert!(!bundle.condition(2).rooted() && !bundle.contains(C));
    let accepted = Family::new(3, [0, A, C, A | C]);
    assert!(accepted.condition(2).rooted() && accepted.contains(C));
}

/// The one-shot carrier of the bridge audit, replayed: within the
/// evidence class and receipt endpoint, the consumed-token endpoints
/// realize the application sets `{a}` and `{b}`, and that family grades
/// as the fork. Its common intersection is empty and not realizable,
/// so subtracting it roots nothing.
#[test]
fn test_the_one_shot_carrier_grades_as_the_fork() {
    let real = Family::new(
        2,
        one_shot_states()
            .iter()
            .map(|c| u32::from(c.d[1][1] == 1) | (u32::from(c.d[2][2] == 1) << 1)),
    );
    assert_eq!(real, Family::new(2, [A, B]));
    assert_eq!(real.grades(), FORK_ROW);
    let core = real.members.iter().copied().reduce(|acc, x| acc & x);
    assert_eq!(core, Some(0));
    assert!(!real.contains(0), "the core is not realizable");
    assert_eq!(
        real.reroot(0),
        real,
        "re-rooting at the core changes nothing"
    );
}

/// The eager carrier, replayed: the admissible endpoints realize only
/// the applied floor, which grades as the eager singleton. The seed
/// floor is reachable and inadmissible: a lower-bound phenomenon, not
/// a conflict.
#[test]
fn test_the_eager_carrier_grades_as_the_eager_singleton() {
    let (fiber, admissible) = eager_states();
    let reachable = Family::new(1, fiber.iter().map(|c| u32::from(c.d[1][0] == 1)));
    let real = Family::new(1, admissible.iter().map(|c| u32::from(c.d[1][0] == 1)));
    assert_eq!(reachable, Family::new(1, [0, A]));
    assert_eq!(real, Family::new(1, [A]));
    assert_eq!(real.grades(), EAGER_ROW);
    assert_eq!(
        real.least(),
        Some(A),
        "the mandatory floor is the least member"
    );
}

/// **The asymmetric-conflict gap.** No asymmetric event structure on
/// four events has the family whose minimal inconsistent sets are the
/// triples `abc`, `abd`, `acd`. Every singleton is a configuration, so
/// causality is discrete and only the asymmetric relation remains;
/// every irreflexive relation on four events is enumerated. The family
/// itself carries the prime arbitrary-conflict package.
#[test]
fn test_no_asymmetric_structure_has_the_three_triple_family() {
    let gap = Family::subsets(4, |x| {
        [A | B | C, A | B | D, A | C | D]
            .iter()
            .all(|&t| t & !x != 0)
    });
    assert!(gap.rooted() && gap.coincidence_free() && gap.bounded_union() && gap.inter_closed());
    assert!(!gap.is_prime_binary(), "three-way conflict is not binary");

    let acyclic = |relation: u32, x: u32| {
        let arc = |d: u32, e: u32| relation & (1 << (d * 4 + e)) != 0;
        let mut remaining = x;
        loop {
            let sink = atoms(remaining).find(|&e| !atoms(remaining).any(|f| f != e && arc(e, f)));
            match sink {
                Some(e) => remaining &= !(1 << e),
                None => return remaining == 0,
            }
        }
    };
    let irreflexive = (0..(1u32 << 16)).filter(|&r| (0..4).all(|e| r & (1 << (e * 4 + e)) == 0));
    let mut count = 0;
    for relation in irreflexive {
        count += 1;
        let configurations = Family::subsets(4, |x| acyclic(relation, x));
        assert_ne!(
            configurations, gap,
            "relation {relation:#06x} realizes the gap family"
        );
    }
    assert_eq!(count, 1 << 12, "every irreflexive relation was visited");
}

/// A random partial order on `count` atoms as predecessor masks, each
/// reflexive and transitively closed.
pub(super) fn arb_partial_order(count: u32) -> impl Strategy<Value = Vec<u32>> {
    let full = (1u32 << count) - 1;
    prop::collection::vec(0u32..=full, count as usize).prop_map(move |draw| {
        let mut pred: Vec<u32> = draw
            .iter()
            .enumerate()
            .map(|(j, &mask)| {
                let below = (1u32 << j) - 1;
                (mask & below) | (1 << j)
            })
            .collect();
        for _ in 0..count {
            for j in 0..count as usize {
                for i in atoms(pred[j]) {
                    pred[j] |= pred[i as usize];
                }
            }
        }
        pred
    })
}

/// A random definite Horn theory over `count` atoms.
pub(super) fn arb_horn(count: u32) -> impl Strategy<Value = Vec<(u32, u32)>> {
    let full = (1u32 << count) - 1;
    prop::collection::vec((0u32..=full, 0..count), 0..6)
}

proptest! {
    /// Ideal families of sampled partial orders grade premium: rooted,
    /// accessible, coincidence-free, union- and intersection-closed,
    /// with a least and a greatest member. The canonical relation
    /// reconstructs the order exactly (`eq_ideals_canon`,
    /// `canon_antisymm_of_accessible`, `ideals_accessible`).
    #[test]
    fn prop_ideal_families_grade_premium(
        (count, pred) in (1u32..=5).prop_flat_map(|n| (Just(n), arb_partial_order(n))),
    ) {
        let carrier = (1u32 << count) - 1;
        let family = Family::ideals(count, carrier, &pred);
        prop_assert!(family.rooted() && family.accessible() && family.coincidence_free());
        prop_assert!(family.union_closed() && family.inter_closed());
        prop_assert_eq!(family.least(), Some(0));
        prop_assert_eq!(family.greatest(), Some(carrier));
        prop_assert!(family.is_poset_antimatroid() && family.is_prime_binary());
        prop_assert_eq!(family.canonical_predecessors(), pred);
        prop_assert!(family.canonical_antisymmetric());
    }

    /// Re-rooting an ideal interval between two ideals gives the ideal
    /// family of the induced relation on the residual carrier
    /// (`reroot_interval`).
    #[test]
    fn prop_rerooting_an_interval_gives_the_induced_ideals(
        (count, pred, lower, upper) in (1u32..=5).prop_flat_map(|n| {
            let full = (1u32 << n) - 1;
            (Just(n), arb_partial_order(n), 0u32..=full, 0u32..=full)
        }),
    ) {
        let carrier = (1u32 << count) - 1;
        let ideals = Family::ideals(count, carrier, &pred);
        let close = |x: u32| atoms(x).fold(x, |acc, e| acc | pred[e as usize]);
        let core = close(lower);
        let cap = close(lower | upper);
        let interval = Family::new(
            count,
            ideals.members.iter().copied().filter(|&j| core & !j == 0 && j & !cap == 0),
        );
        prop_assert_eq!(
            interval.reroot(core),
            Family::ideals(count, cap & !core, &pred),
            "the residual family is the induced ideal family"
        );
    }

    /// Sampled monotone gates reach antimatroids
    /// (`MonotoneGate.antimatroid`), and their families are
    /// intersection-closed exactly when they are the ideals of the
    /// canonical relation (`closed_iff_eq_ideals`). The greatest member
    /// below every candidate exists exactly when the union of the
    /// members below it is a member (`greatestBelow_iff`).
    #[test]
    fn prop_monotone_gates_reach_antimatroids(guards in (1u32..=5).prop_flat_map(arb_monotone)) {
        let count = u32::try_from(guards.len()).expect("small roster");
        let enabled = |occurrence: u32, executed: u32| guards[occurrence as usize].holds(executed);
        let accept = |_: u32| true;
        let gate = Gate { count, enabled: &enabled, accept: &accept };
        let family = Family::new(count, gate.feasible_sets());
        prop_assert!(family.is_antimatroid());
        prop_assert!(family.rooted() && family.coincidence_free());
        prop_assert_eq!(family.inter_closed(), family.is_poset_antimatroid());
        prop_assert_eq!(family.greatest(), Some(family.carrier()));
        for candidate in 0..(1u32 << count) {
            let below: Vec<u32> = family.members.iter().copied().filter(|&x| x & !candidate == 0).collect();
            let brute = below
                .iter()
                .copied()
                .find(|&g| below.iter().all(|&x| x & !g == 0));
            prop_assert_eq!(family.greatest_below(candidate), brute);
        }
    }

    /// Sampled Horn theories have Moore model families: the universe is
    /// a model, models are intersection-closed, the least model exists
    /// and is the closure of the empty seed, and the family is the fixed
    /// family of its own closure (`fixedFamily_interClosed`,
    /// `fixedFamily_close`, `isHornModel_iff_mem`). Union closure and
    /// accessibility are not implied; the trigger family shows both
    /// failures are real.
    #[test]
    fn prop_horn_models_are_moore_families(
        (count, rules) in (1u32..=5).prop_flat_map(|n| (Just(n), arb_horn(n))),
    ) {
        let models = Family::subsets(count, |x| {
            rules.iter().all(|&(body, head)| body & !x != 0 || has(x, head))
        });
        prop_assert!(models.is_moore());
        prop_assert_eq!(models.least(), Some(models.close(0)));
        let fixed = Family::subsets(count, |j| models.close(j) == j);
        prop_assert_eq!(&fixed, &models, "the model family is fixed under its closure");
        for j in 0..(1u32 << count) {
            let closed = models.close(j);
            prop_assert!(j & !closed == 0 && models.contains(closed));
            prop_assert_eq!(models.close(closed), closed);
        }
        let trigger = Family::subsets(3, |x| x != A | B);
        prop_assert!(trigger.is_moore() && !trigger.union_closed());
        let jump = Family::new(2, [0, A | B]);
        prop_assert!(jump.is_moore() && !jump.accessible());
    }

    /// The shipped causal interval: its walk-reachable delivered family
    /// grades premium under the same audit, and its canonical relation
    /// is the dependency order the events carry. This is the
    /// interval-theorem family at the shipped surface, read through the
    /// taxonomy rather than through the antimatroid laws alone.
    #[test]
    fn prop_the_shipped_interval_grades_premium(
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
        prop_assert!(family.rooted() && family.accessible() && family.coincidence_free());
        prop_assert!(family.union_closed() && family.inter_closed() && family.binary_conflict());
        prop_assert!(family.is_poset_antimatroid() && family.is_prime_binary());
        let derived: Vec<u32> = dots
            .iter()
            .map(|&dot| {
                let event = whole.event_of(dot).expect("a retained identity");
                dots.iter()
                    .filter(|&&candidate| {
                        candidate == dot || event.deps.get(candidate.station()) >= candidate.counter()
                    })
                    .fold(0, |acc, candidate| acc | (1 << index[candidate]))
            })
            .collect();
        prop_assert_eq!(family.canonical_predecessors(), derived, "the canonical relation is the dependency order");
    }
}
