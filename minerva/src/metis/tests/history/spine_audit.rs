//! Spine audit (S830).
//!
//! `proofs/MinervaOrder/MinervaOrder/Spine.lean` owns the theorems at
//! arbitrary size: a closed presentation is a bisimulation onto a finite
//! table, so reachability, terminality, and every Hennessy–Milner formula
//! transport along it, while a sound table that a budget truncated reports
//! a live state terminal; apartness, one challenge and every reply, is
//! exactly non-bisimilarity, its complement is a bisimulation, and on finite
//! carriers every apart pair has a finite rank and a distinguishing formula
//! of that depth; the spoiler's attractor region on the owned arena is
//! exactly apartness; the existential quotient's projection is a
//! bisimulation exactly when the equivalence is one; and the decided
//! carriers. `proofs/MinervaExtract/Influence/Spine.lean` restates the
//! reach-set instance at the generated `post`: the walker is bisimilar to
//! the semantic system, and the shipped `horizon` of any declared word is a
//! lower bound on the switching horizon. This suite is the bounded audit
//! over the shared engine and the shipped [`Influence`] walker:
//!
//! * closure: exhaustive tables pass the recomputed check; a table a budget
//!   stopped fails it, its retained row sees only itself, and the root moves;
//! * negatives: the apartness rank is finite exactly when partition
//!   refinement, an independent oracle, separates the pair; it is at most
//!   the pair count (`apart_rank_le_card`) and at most `|S| + |S'| - 1`, the
//!   refinement bound (`apart_rank_le_card_add`); the extracted spoiler tree checks, its rank is
//!   the apartness rank, its formula readout distinguishes at that depth,
//!   and deleting a reply or forging a challenge is rejected;
//! * positives: the complement of apartness checks as a bisimulation and
//!   any apart pair added breaks it;
//! * arena: the spoiler's attractor rank on the owned arena marks exactly
//!   the apart pairs, at twice the apartness rank;
//! * the carriers: the truncated chain, preservation without reflection,
//!   the quotient decreed too early, silently terminal components with a
//!   silent product step, and the trace-equal pair apart at rank two, with
//!   the weak adapter identifying `τ.a` and `a`;
//! * the reach-set instance: the table of reach sets under the shipped
//!   `post` closes and checks, its all-universal attractor rank from each
//!   singleton is the declared-set game value, every word fills within it
//!   and some word not one round earlier, and the shipped `horizon` of any
//!   declared word is at most the largest rank.
//!
//! `proofs/MinervaOrder/MinervaOrder/OwnedGame.lean` and `PricedArena.lean`
//! (S832 intake) own the certificate rules of the kernel and the
//! priced kernel. This suite is their bounded audit:
//!
//! * the local rule: the ranked certificate extracted from the attractor
//!   checks by recomputation alone, its ranks are the attractor ranks, and
//!   raising a rank, forging a choice, or dropping an opponent's successor is
//!   rejected (`Ranked.attractorAt`, `ranked_attractor`);
//! * the trap: the complement of the attractor checks as a trap, adding an
//!   attracted vertex breaks it, on the bisimulation arena its pairs are
//!   exactly the bisimilar pairs and the greatest bisimulation lifts to a trap
//!   that checks (`isTrap_not_attractor`, `trap_pair_iff_bisimilar`,
//!   `Bisimulation.isTrap`);
//! * the arena rank: the attractor rank of a pair is twice its apartness rank
//!   (`arena_attractorAt_iff`);
//! * the trace arena: from two singletons the attractor is exactly a word one
//!   state reads and the other does not, the word walked off the ranked
//!   certificate replays as that distinction, the reachable set pairs check
//!   as a trap, and bisimilar states are never attracted
//!   (`trace_attractor_singleton`, `isTrap_trace_iff`,
//!   `Bisimilar.not_trace_attractor`);
//! * the side-switch arena: at every budget the attacker wins from a pair on
//!   the left exactly when the direct nested-simulation oracle refutes level
//!   budget-plus-one, budget zero is simulation, budget zero under the
//!   enabled-set observation is ready simulation, wins are upward closed in
//!   the budget, and at one budget past twice the pair count no win is
//!   bisimilarity by partition refinement, the stabilization point audited
//!   only (`nested_win_iff`, `sim_win_iff`, `ready_win_iff`,
//!   `Priced.win_mono`, `bisimilar_iff_never_win`);
//! * the carriers: the defender the sink saves and pruning condemns
//!   (`Counter.underflow_escapes`), and `a.b + a` against `a.b`, similar both
//!   ways, not two-nested, won at budget one and not at zero
//!   (`Counter.nested_strict`).
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::spine::{
    Budget, Config, Formula, Graph, Spoiler, Sys, Table, arb_sys, attractor, check_ranked,
    check_trap, expand, labels, ranked_of, reach, table, trace_equal_pair, trap_of,
};
use crate::metis::Influence;
use crate::metis::tests::history::influence_support::{arb_influence, graph};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Partition refinement on the disjoint union: the independent oracle for
/// bisimilarity. Returns one class per combined state.
fn refine(t: &Table<usize>, u: &Table<usize>) -> Vec<usize> {
    let n = t.len() + u.len();
    let out = |i: usize, a: usize| -> Vec<usize> {
        if i < t.len() {
            t.out[i][a].clone()
        } else {
            u.out[i - t.len()][a].iter().map(|&j| j + t.len()).collect()
        }
    };
    let mut class = alloc::vec![0usize; n];
    loop {
        let mut ids: BTreeMap<(usize, Vec<BTreeSet<usize>>), usize> = BTreeMap::new();
        let next: Vec<usize> = (0..n)
            .map(|i| {
                let signature: Vec<BTreeSet<usize>> = (0..t.labels)
                    .map(|a| out(i, a).into_iter().map(|j| class[j]).collect())
                    .collect();
                let fresh = ids.len();
                *ids.entry((class[i], signature)).or_insert(fresh)
            })
            .collect();
        let before = class.iter().collect::<BTreeSet<_>>().len();
        if ids.len() == before {
            return next;
        }
        class = next;
    }
}

/// The bisimulation arena over two tables: pairs the spoiler owns, and
/// challenges the duplicator must answer.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Pos {
    Pair(usize, usize),
    Left(usize, usize, usize),
    Right(usize, usize, usize),
}

fn arena(t: &Table<usize>, u: &Table<usize>) -> (Vec<Pos>, impl Fn(&Pos) -> Vec<Pos>) {
    let mut vertices = Vec::new();
    for p in 0..t.len() {
        for (q, _) in u.states.iter().enumerate() {
            vertices.push(Pos::Pair(p, q));
            for a in 0..t.labels {
                for &p2 in &t.out[p][a] {
                    vertices.push(Pos::Left(a, p2, q));
                }
                for &q2 in &u.out[q][a] {
                    vertices.push(Pos::Right(a, p, q2));
                }
            }
        }
    }
    vertices.sort();
    vertices.dedup();
    let t = t.clone();
    let u = u.clone();
    let succ = move |v: &Pos| -> Vec<Pos> {
        match *v {
            Pos::Pair(p, q) => (0..t.labels)
                .flat_map(|a| {
                    let left = t.out[p][a].iter().map(move |&p2| Pos::Left(a, p2, q));
                    let right = u.out[q][a].iter().map(move |&q2| Pos::Right(a, p, q2));
                    left.chain(right).collect::<Vec<_>>()
                })
                .collect(),
            Pos::Left(a, p2, q) => u.out[q][a].iter().map(|&q2| Pos::Pair(p2, q2)).collect(),
            Pos::Right(a, p, q2) => t.out[p][a].iter().map(|&p2| Pos::Pair(p2, q2)).collect(),
        }
    };
    (vertices, succ)
}

/// The side the attacker challenges from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Side {
    Left,
    Right,
}

/// The side a move lands on: a challenge fixes the side, a reply keeps it.
const fn side_after(pos: &Pos, side: Side) -> Side {
    match pos {
        Pos::Pair(..) => side,
        Pos::Left(..) => Side::Left,
        Pos::Right(..) => Side::Right,
    }
}

/// The attractor ranks of an expanded side-switch arena.
type SwitchRanks = BTreeMap<Config<(Pos, Side), usize>, usize>;

/// The side-switch arena expanded from every pair on both sides at the
/// budget: a same-side challenge is free, a switch costs one, a reply keeps
/// the side, and a pair satisfying `obs` is the target (`nested`).
fn nested_arena(
    t: &Table<usize>,
    u: &Table<usize>,
    obs: impl Fn(usize, usize) -> bool,
    budget: usize,
) -> Graph<Config<(Pos, Side), usize>> {
    let (_, succ) = arena(t, u);
    let roots = (0..t.len()).flat_map(|left| {
        (0..u.len()).flat_map(move |right| {
            [
                ((Pos::Pair(left, right), Side::Left), budget),
                ((Pos::Pair(left, right), Side::Right), budget),
            ]
        })
    });
    expand(
        roots,
        |(pos, _)| matches!(pos, Pos::Pair(..)),
        |(pos, side)| {
            succ(pos)
                .into_iter()
                .map(|next| {
                    let landed = side_after(&next, *side);
                    (next, landed)
                })
                .collect()
        },
        |(pos, _)| match pos {
            Pos::Pair(left, right) => obs(*left, *right),
            _ => false,
        },
        |(_, from), (_, to), &energy| {
            if from == to {
                Some(energy)
            } else {
                energy.checked_sub(1)
            }
        },
        false,
        Budget(1 << 16),
    )
    .expect("the side-switch arena closes")
}

/// The largest simulation of `t` by `u` inside `within` that avoids `obs`:
/// the greatest fixed point from `within`.
fn largest_simulation(
    t: &Table<usize>,
    u: &Table<usize>,
    within: &BTreeSet<(usize, usize)>,
    obs: &dyn Fn(usize, usize) -> bool,
) -> BTreeSet<(usize, usize)> {
    let mut relation: BTreeSet<(usize, usize)> = within
        .iter()
        .copied()
        .filter(|&(p, q)| !obs(p, q))
        .collect();
    loop {
        let next: BTreeSet<(usize, usize)> = relation
            .iter()
            .copied()
            .filter(|&(p, q)| {
                (0..t.labels).all(|a| {
                    t.out[p][a]
                        .iter()
                        .all(|&p2| u.out[q][a].iter().any(|&q2| relation.contains(&(p2, q2))))
                })
            })
            .collect();
        if next == relation {
            return relation;
        }
        relation = next;
    }
}

/// Level `n` of observation-constrained nested simulation of `t` by `u`, by
/// the direct definition and independently of any arena: level zero is every
/// pair; level `n + 1` is the largest simulation avoiding `obs` whose every
/// pair is nested at level `n` in the reverse direction under the flipped
/// observation (`NestedSim`).
fn nested_sim(
    t: &Table<usize>,
    u: &Table<usize>,
    obs: &dyn Fn(usize, usize) -> bool,
    n: usize,
) -> BTreeSet<(usize, usize)> {
    let all: BTreeSet<(usize, usize)> = (0..t.len())
        .flat_map(|p| (0..u.len()).map(move |q| (p, q)))
        .collect();
    if n == 0 {
        return all;
    }
    let reverse = nested_sim(u, t, &|q, p| obs(p, q), n - 1);
    let within: BTreeSet<(usize, usize)> = all
        .into_iter()
        .filter(|&(p, q)| reverse.contains(&(q, p)))
        .collect();
    largest_simulation(t, u, &within, obs)
}

/// Some label is enabled on one side only (`ReadyMismatch`).
fn ready_mismatch(t: &Table<usize>, u: &Table<usize>, p: usize, q: usize) -> bool {
    (0..t.labels).any(|a| t.out[p][a].is_empty() != u.out[q][a].is_empty())
}

/// The image of a state set under one label, as a bitmask (`LTS.post`).
fn post(t: &Table<usize>, set: u64, a: usize) -> u64 {
    (0..t.len())
        .filter(|&p| set & (1u64 << p) != 0)
        .flat_map(|p| t.out[p][a].iter().copied())
        .fold(0, |mask, q| mask | (1u64 << q))
}

/// The trace arena from every singleton pair: every vertex owned, one label
/// read through both images, and a nonemptiness mismatch as the target
/// (`traceStep`, `traceTarget`).
fn trace_arena(t: &Table<usize>, u: &Table<usize>) -> Graph<(u64, u64)> {
    let roots = (0..t.len()).flat_map(|p| (0..u.len()).map(move |q| (1u64 << p, 1u64 << q)));
    Graph::close(
        roots,
        |_| true,
        |&(x, y)| {
            (0..t.labels)
                .map(|a| (post(t, x, a), post(u, y, a)))
                .collect()
        },
        |&(x, y)| (x != 0) != (y != 0),
        Budget(1 << 16),
    )
    .expect("the trace arena closes")
}

/// Whether some state of `set` reads `word` (`LTS.Reads`).
fn reads(t: &Table<usize>, mut set: u64, word: &[usize]) -> bool {
    for &a in word {
        set = post(t, set, a);
    }
    set != 0
}

fn full(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// Every word of length `len` over `letters` letters.
fn words(letters: usize, len: usize) -> impl Iterator<Item = Vec<usize>> {
    let total = letters.pow(u32::try_from(len).expect("small"));
    (0..total).map(move |mut code| {
        let mut w = Vec::with_capacity(len);
        for _ in 0..len {
            w.push(code % letters);
            code /= letters;
        }
        w
    })
}

/// The first prefix length after which `sources` fills under `word`.
fn fill_time(n: usize, set: &[Influence], word: &[usize], mut sources: u64) -> Option<usize> {
    for (t, &a) in word.iter().enumerate() {
        if sources == full(n) {
            return Some(t);
        }
        sources = set[a].post(sources);
    }
    (sources == full(n)).then_some(word.len())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// Exhaustive closure checks; a budget that stops early yields a sound table that
    /// fails the check and calls the root terminal or self-looped while the root moves
    /// (`Closed.bisimulation`, `Closed.terminal_iff`, `truncation_lies`).
    #[test]
    fn prop_closure_checks_and_truncation_lies(sys in arb_sys(5, 2)) {
        let step = |&p: &usize, a: usize| sys[p][a].clone();
        let t = table(&sys);
        prop_assert!(t.check(step));
        let cone = t.reach(0);
        if cone.len() > 1 {
            let truncated = Table::closed_within([0usize], labels(&sys), step, Budget(1));
            prop_assert_eq!(truncated.len(), 1, "one state retained");
            prop_assert!(!truncated.check(step), "a stopped table is not complete");
            prop_assert!(
                truncated.successors(0).iter().all(|&j| j == 0),
                "the retained row sees only itself"
            );
            prop_assert!(!t.terminal(0), "the root moves in the full table");
        }
    }

    /// Apartness is exactly non-bisimilarity, with the independent refinement oracle,
    /// and the least rank is at most `|S| + |S'| - 1` (`apart_iff_not_bisimilar`,
    /// `apart_iff_exists_rank`).
    #[test]
    fn prop_apart_is_not_bisimilar(left in arb_sys(4, 2), right in arb_sys(4, 2)) {
        let (t, u) = (table(&left), table(&right));
        let apart = t.apart(&u);
        let class = refine(&t, &u);
        for p in 0..t.len() {
            for q in 0..u.len() {
                let separated = class[p] != class[t.len() + q];
                prop_assert_eq!(apart.contains_key(&(p, q)), separated, "apart iff refined apart");
                if let Some(&rank) = apart.get(&(p, q)) {
                    prop_assert!(rank <= t.len() * u.len(), "rank within the pair count (`apart_rank_le_card`)");
                    prop_assert!(rank < t.len() + u.len(), "rank within the refinement bound (`apart_rank_le_card_add`)");
                }
            }
        }
    }

    /// The spoiler tree checks, its rank is the apartness rank, its readout formula is
    /// true on the left and false on the right at that depth, and mutations are rejected
    /// (`Apart.not_bisimilar`, `Apart.exists_formula`, `bisimilar_iff_sat`).
    #[test]
    fn prop_spoiler_checks_and_distinguishes(left in arb_sys(4, 2), right in arb_sys(4, 2)) {
        let (t, u) = (table(&left), table(&right));
        let apart = t.apart(&u);
        for (&(p, q), &rank) in &apart {
            let tree = t.spoiler(&u, &apart, p, q).expect("apart pairs have trees");
            prop_assert!(t.check_spoiler(&u, &tree, p, q), "the tree checks");
            prop_assert_eq!(tree.rank(), rank, "tree rank is the apartness rank");
            let formula = Table::<usize>::distinguish(&tree);
            prop_assert!(t.sat(p, &formula) && !u.sat(q, &formula), "the readout distinguishes");
            prop_assert_eq!(formula.depth(), rank, "readout depth is the rank");
            if let Some((_, _)) = tree.replies.last() {
                let mut pruned = tree.clone();
                let _ = pruned.replies.pop();
                prop_assert!(!t.check_spoiler(&u, &pruned, p, q), "a missing reply is rejected");
            }
            let forged = Spoiler { target: usize::MAX, ..tree };
            prop_assert!(!t.check_spoiler(&u, &forged, p, q), "a forged challenge is rejected");
        }
    }

    /// The complement of apartness checks as a bisimulation and any apart pair added
    /// breaks it (`bisimulation_not_apart`, `Bisimulation` as the positive certificate).
    #[test]
    fn prop_complement_is_bisimulation(left in arb_sys(4, 2), right in arb_sys(4, 2)) {
        let (t, u) = (table(&left), table(&right));
        let relation = t.bisimilar(&u);
        prop_assert!(t.check_bisimulation(&u, &relation), "the complement checks");
        if let Some(&pair) = t.apart(&u).keys().next() {
            let mut widened = relation;
            let _ = widened.insert(pair);
            prop_assert!(!t.check_bisimulation(&u, &widened), "an apart pair breaks it");
        }
    }

    /// The spoiler's attractor on the owned arena marks exactly the apart pairs, at twice
    /// the apartness rank: one choice and one force per round (`arena_attractor_iff_apart`,
    /// `arena_attractorAt_iff`).
    #[test]
    fn prop_arena_attractor_is_apartness(left in arb_sys(3, 2), right in arb_sys(3, 2)) {
        let (t, u) = (table(&left), table(&right));
        let apart = t.apart(&u);
        let (vertices, succ) = arena(&t, &u);
        let ranks = attractor(&vertices, |v| matches!(v, Pos::Pair(..)), succ, |_| false);
        for p in 0..t.len() {
            for q in 0..u.len() {
                let attracted = ranks.get(&Pos::Pair(p, q)).copied();
                prop_assert_eq!(attracted, apart.get(&(p, q)).map(|r| 2 * r), "attractor is apartness");
            }
        }
    }

    /// The reach-set instance over the shipped walker: the table from every singleton
    /// closes and checks, the all-universal attractor rank is the declared-set game value,
    /// every word fills within it and some word not one round earlier, and the shipped
    /// horizon of any declared word is a lower bound (`ReachSet.path_iff`,
    /// `Influence.Spine.bisimulation`, `horizon_le_switchingHorizon`).
    #[test]
    fn prop_reach_set_walker(
        n in 2usize..=4,
        set in proptest::collection::vec(arb_influence(4), 1..=3),
        word in proptest::collection::vec(0usize..3, 0..=4),
    ) {
        let set: Vec<Influence> = set
            .into_iter()
            .map(|g| {
                let mut h = Influence::identity(n).expect("in range");
                for r in 0..n {
                    for s in 0..n {
                        if g.reads(r, s) {
                            assert!(h.connect(r, s));
                        }
                    }
                }
                h
            })
            .collect();
        let word: Vec<usize> = word.into_iter().map(|a| a % set.len()).collect();
        let step = |&m: &u64, a: usize| alloc::vec![set[a].post(m)];
        let t = Table::close((0..n).map(|p| 1u64 << p), set.len(), step, Budget(1 << n))
            .expect("reach sets close");
        prop_assert!(t.check(step));
        let vertices: Vec<usize> = (0..t.len()).collect();
        let ranks = attractor(&vertices, |_| false, |&i| t.successors(i), |&i| t.states[i] == full(n));
        let all_sc = set.iter().all(Influence::is_strongly_connected);
        if all_sc {
            let value = (0..n)
                .map(|p| ranks[&t.index[&(1u64 << p)]])
                .max()
                .expect("stations");
            prop_assert!(value < n, "the game value is within n - 1");
            for w in words(set.len(), value) {
                for p in 0..n {
                    prop_assert!(fill_time(n, &set, &w, 1 << p).is_some(), "every word fills within the value");
                }
            }
            if value > 0 {
                let escapes = words(set.len(), value - 1)
                    .any(|w| (0..n).any(|p| fill_time(n, &set, &w, 1 << p).is_none()));
                prop_assert!(escapes, "some word does not fill one round earlier");
            }
            let rounds: Vec<Influence> = word.iter().map(|&a| set[a]).collect();
            if let Some(k) = Influence::horizon(n, &rounds) {
                prop_assert!(k <= value, "the shipped horizon of a declared word is a lower bound");
            }
        } else {
            prop_assert!(
                (0..n).any(|p| !ranks.contains_key(&t.index[&(1u64 << p)])),
                "a member that is not strongly connected leaves some source unfilled"
            );
        }
    }
    /// The ranked certificate extracted from the attractor checks by recomputation, its
    /// ranks are the attractor ranks, and raising a rank, forging a choice, or dropping an
    /// opponent's successor is rejected (`Ranked.attractorAt`, `ranked_attractor`).
    #[test]
    fn prop_ranked_certificate_checks(left in arb_sys(3, 2), right in arb_sys(3, 2)) {
        let (t, u) = (table(&left), table(&right));
        let (vertices, succ) = arena(&t, &u);
        let own = |v: &Pos| matches!(v, Pos::Pair(..));
        let target = |_: &Pos| false;
        let ranks = attractor(&vertices, own, &succ, target);
        let cert = ranked_of(&ranks, own, &succ, target);
        prop_assert!(check_ranked(&cert, own, &succ, target), "the extracted certificate checks");
        prop_assert_eq!(cert.len(), ranks.len(), "one member per attracted vertex");
        for (v, (rank, choice)) in &cert {
            prop_assert_eq!(*rank, ranks[v], "the certificate carries the attractor rank");
            prop_assert_eq!(choice.is_some(), own(v), "a choice exactly at owned members");
        }
        if let Some((v, (rank, Some(choice)))) = cert.iter().find(|(_, (_, c))| c.is_some()) {
            let mut raised = cert.clone();
            let _ = raised.insert(v.clone(), (cert[choice].0, Some(choice.clone())));
            prop_assert!(!check_ranked(&raised, own, &succ, target), "a rank without decrease is rejected");
            let mut forged = cert.clone();
            let _ = forged.insert(v.clone(), (*rank, Some(Pos::Pair(usize::MAX, usize::MAX))));
            prop_assert!(!check_ranked(&forged, own, &succ, target), "a forged choice is rejected");
        }
        if let Some((v, _)) = cert.iter().find(|(v, _)| !own(v) && !succ(v).is_empty()) {
            let dropped_reply = succ(v)[0].clone();
            let mut dropped = cert.clone();
            let _ = dropped.remove(&dropped_reply);
            prop_assert!(!check_ranked(&dropped, own, &succ, target), "a dropped reply is rejected");
        }
    }

    /// The complement of the attractor checks as a trap, adding an attracted vertex breaks
    /// it, its pairs are exactly the bisimilar pairs, and the greatest bisimulation lifts to
    /// a trap that checks (`isTrap_not_attractor`, `trap_pair_iff_bisimilar`,
    /// `Bisimulation.isTrap`).
    #[test]
    fn prop_trap_certificate_checks(left in arb_sys(3, 2), right in arb_sys(3, 2)) {
        let (t, u) = (table(&left), table(&right));
        let (vertices, succ) = arena(&t, &u);
        let own = |v: &Pos| matches!(v, Pos::Pair(..));
        let target = |_: &Pos| false;
        let ranks = attractor(&vertices, own, &succ, target);
        let trap = trap_of(&vertices, &ranks, own, &succ);
        prop_assert!(check_trap(&trap, own, &succ, target), "the complement checks as a trap");
        let bisimilar = t.bisimilar(&u);
        for p in 0..t.len() {
            for q in 0..u.len() {
                prop_assert_eq!(
                    trap.contains_key(&Pos::Pair(p, q)),
                    bisimilar.contains(&(p, q)),
                    "a trap holds a pair exactly when it is bisimilar"
                );
            }
        }
        if let Some((v, _)) = ranks.iter().next() {
            let escape = succ(v).into_iter().find(|w| trap.contains_key(w));
            let mut widened = trap;
            let _ = widened.insert(v.clone(), escape);
            prop_assert!(!check_trap(&widened, own, &succ, target), "an attracted vertex breaks the trap");
        }
        let lifted: BTreeMap<Pos, Option<Pos>> = vertices
            .iter()
            .filter_map(|v| match *v {
                Pos::Pair(p, q) => bisimilar.contains(&(p, q)).then_some((v.clone(), None)),
                Pos::Left(a, p2, q) => u.out[q][a]
                    .iter()
                    .find(|&&q2| bisimilar.contains(&(p2, q2)))
                    .map(|&q2| (v.clone(), Some(Pos::Pair(p2, q2)))),
                Pos::Right(a, p, q2) => t.out[p][a]
                    .iter()
                    .find(|&&p2| bisimilar.contains(&(p2, q2)))
                    .map(|&p2| (v.clone(), Some(Pos::Pair(p2, q2)))),
            })
            .collect();
        prop_assert!(check_trap(&lifted, own, &succ, target), "the bisimulation lifts to a trap");
    }

    /// From two singletons the trace arena attracts exactly when some word is read by one
    /// state and not the other: the word walked off the ranked certificate replays as that
    /// distinction, the reachable set pairs check as a trap, and bisimilar states are never
    /// attracted (`trace_attractor_singleton`, `isTrap_trace_iff`,
    /// `Bisimilar.not_trace_attractor`).
    #[test]
    fn prop_trace_arena_is_one_word(left in arb_sys(4, 2), right in arb_sys(4, 2)) {
        let (t, u) = (table(&left), table(&right));
        let graph = trace_arena(&t, &u);
        let ranks = graph.attractor();
        let own = |v: &(u64, u64)| graph.owns(v);
        let succ = |v: &(u64, u64)| graph.successors(v);
        let target = |v: &(u64, u64)| graph.is_target(v);
        let cert = ranked_of(&ranks, own, succ, target);
        prop_assert!(check_ranked(&cert, own, succ, target), "the word certificate checks");
        let trap = trap_of(&graph.vertices, &ranks, own, succ);
        prop_assert!(check_trap(&trap, own, succ, target), "the set-pair invariant checks");
        let bisimilar = t.bisimilar(&u);
        for p in 0..t.len() {
            for q in 0..u.len() {
                let root = (1u64 << p, 1u64 << q);
                if bisimilar.contains(&(p, q)) {
                    prop_assert!(!ranks.contains_key(&root), "bisimilar states are trace equal");
                }
                if ranks.contains_key(&root) {
                    let mut word = Vec::new();
                    let mut here = root;
                    while !target(&here) {
                        let (_, choice) = &cert[&here];
                        let next = (*choice).expect("owned members choose");
                        let a = (0..t.labels)
                            .find(|&a| (post(&t, here.0, a), post(&u, here.1, a)) == next)
                            .expect("the choice reads one label");
                        word.push(a);
                        here = next;
                    }
                    prop_assert_ne!(reads(&t, 1 << p, &word), reads(&u, 1 << q, &word), "the word distinguishes");
                    prop_assert!(!bisimilar.contains(&(p, q)), "a distinguished pair is apart");
                }
            }
        }
    }

    /// The side-switch arena decides nested simulation at every budget against the direct
    /// oracle; budget zero is simulation and, under the enabled-set observation, ready
    /// simulation; wins are upward closed in the budget; at one budget past twice the pair
    /// count no win is bisimilarity by partition refinement, the stabilization point audited
    /// only (`nested_win_iff`,
    /// `nested_win_iff_right`, `sim_win_iff`, `ready_win_iff`, `Priced.win_mono`,
    /// `bisimilar_iff_never_win`).
    #[test]
    fn prop_side_switch_arena_decides_nested_simulation(left in arb_sys(3, 2), right in arb_sys(3, 2)) {
        let (t, u) = (table(&left), table(&right));
        let none = |_: usize, _: usize| false;
        let pairs = t.len() * u.len();
        let mut previous: Option<SwitchRanks> = None;
        for k in 0..=(2 * pairs + 1) {
            let graph = nested_arena(&t, &u, none, k);
            let ranks = graph.attractor();
            let forward = nested_sim(&t, &u, &none, k + 1);
            let backward = nested_sim(&u, &t, &none, k + 1);
            for p in 0..t.len() {
                for q in 0..u.len() {
                    let left_root = Some(((Pos::Pair(p, q), Side::Left), k));
                    let right_root = Some(((Pos::Pair(p, q), Side::Right), k));
                    prop_assert_eq!(ranks.contains_key(&left_root), !forward.contains(&(p, q)), "left wins iff not nested");
                    prop_assert_eq!(ranks.contains_key(&right_root), !backward.contains(&(q, p)), "right wins iff not nested in reverse");
                    if let Some(lower) = &previous {
                        let below = Some(((Pos::Pair(p, q), Side::Left), k - 1));
                        prop_assert!(!lower.contains_key(&below) || ranks.contains_key(&left_root), "wins are upward closed");
                    }
                }
            }
            previous = Some(ranks);
        }
        let similar = nested_sim(&t, &u, &none, 1);
        let zero = nested_arena(&t, &u, none, 0).attractor();
        let mismatch = |p: usize, q: usize| ready_mismatch(&t, &u, p, q);
        let ready = largest_simulation(&t, &u, &nested_sim(&t, &u, &none, 0), &mismatch);
        let ready_zero = nested_arena(&t, &u, mismatch, 0).attractor();
        let class = refine(&t, &u);
        let last = previous.expect("some budget was solved");
        for p in 0..t.len() {
            for q in 0..u.len() {
                let root = |k: usize| Some(((Pos::Pair(p, q), Side::Left), k));
                prop_assert_eq!(zero.contains_key(&root(0)), !similar.contains(&(p, q)), "budget zero is simulation");
                prop_assert_eq!(ready_zero.contains_key(&root(0)), !ready.contains(&(p, q)), "budget zero with the observation is ready simulation");
                let bisimilar = class[p] == class[t.len() + q];
                prop_assert_eq!(!last.contains_key(&root(2 * pairs + 1)), bisimilar, "past twice the pair count, no win is bisimilarity (audited)");
            }
        }
    }

}

/// The chain `0 → 1 → 2`, truncated after one state: sound, not complete, and the
/// stopped state is called terminal while it moves (`truncation_lies`).
#[test]
fn truncation_lies() {
    let sys: Sys = alloc::vec![
        alloc::vec![alloc::vec![1]],
        alloc::vec![alloc::vec![2]],
        alloc::vec![alloc::vec![]]
    ];
    let step = |&p: &usize, a: usize| sys[p][a].clone();
    let truncated = Table::closed_within([0usize], 1, step, Budget(2));
    assert_eq!(truncated.len(), 2, "budget of two");
    assert!(!truncated.check(step), "not complete at state 1");
    assert!(truncated.terminal(1), "the stopped state looks terminal");
    assert!(!table(&sys).terminal(1), "state 1 moves");
    assert_eq!(
        reach([0usize], |&p| sys[p][0].clone()).len(),
        3,
        "the full cone has three states"
    );
}

/// A still state mapped onto a live one: every edge is preserved and nothing is reflected;
/// the two are apart at rank one (`preservation_without_reflection`).
#[test]
fn preservation_without_reflection() {
    let still: Sys = alloc::vec![alloc::vec![alloc::vec![]]];
    let live: Sys = alloc::vec![alloc::vec![alloc::vec![1]], alloc::vec![alloc::vec![]]];
    let (t, u) = (table(&still), table(&live));
    let graph_map: BTreeSet<(usize, usize)> = core::iter::once((0, 0)).collect();
    let simulates = t.out[0][0].iter().all(|_| false);
    assert!(simulates, "the still state has no challenge");
    assert!(
        !t.check_bisimulation(&u, &graph_map),
        "the map is no bisimulation"
    );
    assert_eq!(t.apart(&u).get(&(0, 0)), Some(&1), "apart at rank one");
    let dia = Formula::Dia(0, alloc::boxed::Box::new(Formula::Tt));
    assert!(
        u.sat(0, &dia) && !t.sat(0, &dia),
        "the target can move, the source cannot"
    );
}

/// Decreeing `0 ≈ 2` on `0 → 1` with a terminal `2` is not a bisimulation
/// (`quotient_too_early`).
#[test]
fn quotient_too_early() {
    let fork: Sys = alloc::vec![
        alloc::vec![alloc::vec![1]],
        alloc::vec![alloc::vec![]],
        alloc::vec![alloc::vec![]]
    ];
    let t = table(&fork);
    let early: BTreeSet<(usize, usize)> = [(0, 0), (1, 1), (2, 2), (0, 2), (2, 0)]
        .into_iter()
        .collect();
    assert!(
        !t.check_bisimulation(&t, &early),
        "the decree is no bisimulation"
    );
    assert_eq!(
        t.apart(&t).get(&(0, 2)),
        Some(&1),
        "0 and 2 are apart at rank one"
    );
    assert!(
        t.bisimilar(&t).contains(&(1, 2)),
        "the two terminal states are bisimilar"
    );
}

/// Two silently terminal components synchronize into a silent product step
/// (`closed_components_open_product`). Labels: `0` output, `1` input, `2` silent.
#[test]
fn closed_components_open_product() {
    let sender: Sys = alloc::vec![
        alloc::vec![alloc::vec![1], alloc::vec![], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![], alloc::vec![]]
    ];
    let receiver: Sys = alloc::vec![
        alloc::vec![alloc::vec![], alloc::vec![1], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![], alloc::vec![]]
    ];
    let silent = 2usize;
    let (s, r) = (table(&sender), table(&receiver));
    assert!(
        s.out[0][silent].is_empty() && r.out[0][silent].is_empty(),
        "silently terminal apart"
    );
    let product = Table::close(
        [(0usize, 0usize)],
        3,
        |&(p, q), c| {
            let mut out: Vec<(usize, usize)> = sender[p][c].iter().map(|&p2| (p2, q)).collect();
            out.extend(receiver[q][c].iter().map(|&q2| (p, q2)));
            if c == silent {
                for &p2 in &sender[p][0] {
                    for &q2 in &receiver[q][1] {
                        out.push((p2, q2));
                    }
                }
            }
            out
        },
        Budget(4),
    )
    .expect("the product closes");
    assert!(
        !product.out[product.index[&(0, 0)]][silent].is_empty(),
        "the product steps silently"
    );
}

/// `a.(b + c)` and `a.b + a.c` read the same words and are apart at rank two; `τ.a` and
/// `a` are strongly apart and weakly bisimilar (`traces_not_branching`, `WeakStep`).
#[test]
fn traces_not_branching_and_weak_adapter() {
    let (late, early) = trace_equal_pair();
    let (t, u) = (table(&late), table(&early));
    let words_of = |sys: &Sys| -> BTreeSet<Vec<usize>> {
        let mut out: BTreeSet<Vec<usize>> = BTreeSet::new();
        let mut frontier: Vec<(usize, Vec<usize>)> = alloc::vec![(0, Vec::new())];
        while let Some((p, w)) = frontier.pop() {
            let _ = out.insert(w.clone());
            for (a, row) in sys[p].iter().enumerate() {
                for &q in row {
                    let mut w2 = w.clone();
                    w2.push(a);
                    frontier.push((q, w2));
                }
            }
        }
        out
    };
    assert_eq!(words_of(&late), words_of(&early), "the same words");
    assert_eq!(t.apart(&u).get(&(0, 0)), Some(&2), "apart at rank two");

    // Silent label `0`, visible label `1`: `τ.a` against `a`.
    let tau_a: Sys = alloc::vec![
        alloc::vec![alloc::vec![1], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![2]],
        alloc::vec![alloc::vec![], alloc::vec![]],
    ];
    let just_a: Sys = alloc::vec![
        alloc::vec![alloc::vec![], alloc::vec![1]],
        alloc::vec![alloc::vec![], alloc::vec![]]
    ];
    let (s, r) = (table(&tau_a), table(&just_a));
    assert!(s.apart(&r).contains_key(&(0, 0)), "strongly apart");
    let weak = |sys: &Sys| -> Table<usize> {
        let tau_star = |p: usize| reach([p], |&q| sys[q][0].clone());
        let weak_step = |&p: &usize, a: usize| -> Vec<usize> {
            if a == 0 {
                tau_star(p).into_iter().collect()
            } else {
                tau_star(p)
                    .into_iter()
                    .flat_map(|q| sys[q][a].clone())
                    .flat_map(tau_star)
                    .collect()
            }
        };
        Table::close(0..sys.len(), 2, weak_step, Budget(usize::MAX)).expect("closes")
    };
    let (ws, wr) = (weak(&tau_a), weak(&just_a));
    assert!(ws.bisimilar(&wr).contains(&(0, 0)), "weakly bisimilar");
}

/// The four-station carrier of the declared-set audit read through the spine: the
/// singleton cycle's reach-set table from one source has the game value three under the
/// all-universal attractor (`switching_horizon_exact` at `n = 4`).
#[test]
fn cycle_reach_sets_have_value_three() {
    let n = 4;
    let cycle = graph(n, &[(0, 1), (1, 2), (2, 3), (3, 0)]);
    let set = [cycle];
    let step = |&m: &u64, a: usize| alloc::vec![set[a].post(m)];
    let t = Table::close([1u64], 1, step, Budget(16)).expect("closes");
    assert_eq!(t.len(), 4, "four reach sets from one source");
    let vertices: Vec<usize> = (0..t.len()).collect();
    let ranks = attractor(
        &vertices,
        |_| false,
        |&i| t.successors(i),
        |&i| t.states[i] == full(n),
    );
    assert_eq!(ranks[&t.index[&1u64]], 3, "three rounds to fill");
}

/// A defender with one move to the target costing one: at budget zero the sink saves it and
/// pruning the underflow condemns it; at budget one the attacker wins
/// (`Counter.underflow_escapes`).
#[test]
fn underflow_escapes() {
    let own = |v: &bool| *v;
    let succ = |v: &bool| if *v { Vec::new() } else { alloc::vec![true] };
    let target = |v: &bool| *v;
    let price = |_: &bool, _: &bool, e: &usize| e.checked_sub(1);
    let with_sink = |budget: usize, prune: bool| {
        expand(
            [(false, budget)],
            own,
            succ,
            target,
            price,
            prune,
            Budget(8),
        )
        .expect("closes")
        .attractor()
        .contains_key(&Some((false, budget)))
    };
    assert!(
        !with_sink(0, false),
        "the sink saves the defender at budget zero"
    );
    assert!(with_sink(1, false), "the attacker wins at budget one");
    assert!(
        with_sink(0, true),
        "pruning the underflow condemns the defender"
    );
}

/// `a.b + a` against `a.b`: similar both ways, not two-nested, won at budget one and not at
/// budget zero (`Counter.nested_strict`, `two_nested_win_iff`, `sim_win_iff`).
#[test]
fn nested_strict() {
    let sum: Sys = alloc::vec![
        alloc::vec![alloc::vec![1, 2], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![3]],
        alloc::vec![alloc::vec![], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![]],
    ];
    let seq: Sys = alloc::vec![
        alloc::vec![alloc::vec![1], alloc::vec![]],
        alloc::vec![alloc::vec![], alloc::vec![2]],
        alloc::vec![alloc::vec![], alloc::vec![]],
    ];
    let (t, u) = (table(&sum), table(&seq));
    let none = |_: usize, _: usize| false;
    assert!(
        nested_sim(&t, &u, &none, 1).contains(&(0, 0)),
        "the sum is simulated by the sequence"
    );
    assert!(
        nested_sim(&u, &t, &none, 1).contains(&(0, 0)),
        "the sequence is simulated by the sum"
    );
    assert!(
        !nested_sim(&t, &u, &none, 2).contains(&(0, 0)),
        "not two-nested"
    );
    let root = |k: usize| Some(((Pos::Pair(0, 0), Side::Left), k));
    assert!(
        !nested_arena(&t, &u, none, 0)
            .attractor()
            .contains_key(&root(0)),
        "no win at budget zero"
    );
    assert!(
        nested_arena(&t, &u, none, 1)
            .attractor()
            .contains_key(&root(1)),
        "a win at budget one"
    );
    assert!(!t.bisimilar(&u).contains(&(0, 0)), "not bisimilar");
}

/// Every unary system over `n` and `m` states, `n, m <= 3`: the largest least rank is
/// `n + m - 2` with branching when both sides have two states or more, and `max(n, m)`
/// when one side is a single state or every state has at most one step. Audited only:
/// the report's classification, no theorem.
#[test]
fn unary_maxima_match_the_report_classification() {
    let systems = |n: usize| -> Vec<Sys> {
        (0..1usize << (n * n))
            .map(|code| {
                (0..n)
                    .map(|source| {
                        alloc::vec![
                            (0..n)
                                .filter(|target| code >> (source * n + target) & 1 == 1)
                                .collect::<Vec<_>>()
                        ]
                    })
                    .collect()
            })
            .collect()
    };
    let deterministic = |s: &Sys| s.iter().all(|rows| rows[0].len() <= 1);
    for n in 1..=3usize {
        for m in n..=3usize {
            let (mut worst, mut worst_det) = (0, 0);
            let rights = systems(m);
            for left in systems(n) {
                let t = table(&left);
                for right in &rights {
                    let u = table(right);
                    let Some(rank) = t.apart(&u).values().max().copied() else {
                        continue;
                    };
                    worst = worst.max(rank);
                    if deterministic(&left) && deterministic(right) {
                        worst_det = worst_det.max(rank);
                    }
                }
            }
            let expected = if n >= 2 { n + m - 2 } else { m };
            assert_eq!(worst, expected, "unary worst rank at ({n}, {m})");
            assert_eq!(worst_det, m, "unary deterministic worst rank at ({n}, {m})");
        }
    }
}
