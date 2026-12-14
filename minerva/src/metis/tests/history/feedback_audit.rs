//! Signed-feedback audit (S825 intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/SignedFeedback.lean` owns the
//! theorem at arbitrary size: two distinct fixed points of a network on
//! a product of chains force a positive simple circuit of the raw
//! signed interaction graph whose stations all lie where the fixed
//! points differ; the disjunctive and conjunctive gates have the same
//! positive arcs; the non-monotone guard carries both signs; roster
//! membership is antitone into the meet; the latching fork is
//! inflationary, not determinate, and carries a positive circuit of two
//! negative arcs; a parked state escapes only through a reset. This
//! suite is the bounded audit over explicit transition tables:
//!
//! * sampled networks on products of chains with at most three stations
//!   and three levels: two fixed points give a positive simple cycle in
//!   their difference support; a cyclic attractor of the direct
//!   asynchronous dynamics gives a negative simple cycle, the report's
//!   unmechanized negative rule; the parity double cover finds a
//!   negative cycle exactly when brute force does;
//! * sampled inflationary networks: no cyclic attractor at all, whatever
//!   the signs, which is the potential; and a fork of the local
//!   family from the empty state is exactly a failure of local
//!   confluence and forces a positive cycle in the difference support;
//! * the report's carriers: the one-station reflection with two direct
//!   cyclic attractors and one unitary attractor; the all-positive
//!   swap with a synchronous cycle and an asynchronous fork; the double
//!   negation with two synchronous attractors and one asynchronous;
//!   the latching fork; the parked bit with an external reset.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::closure_audit::{State, space};
use super::spine::{attractors, reach};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A network as an explicit table over the product of chains `heights`.
#[derive(Clone, Debug)]
pub(super) struct Net {
    pub(super) heights: Vec<u8>,
    pub(super) states: Vec<State>,
    pub(super) index: BTreeMap<State, usize>,
    pub(super) table: Vec<State>,
}

/// A signed arc `from → to`; `negative` when a raise of `from` lowers the target of `to`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Arc {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) negative: bool,
}

impl Net {
    pub(super) fn new(heights: Vec<u8>, target: impl Fn(&State) -> State) -> Self {
        let states = space(&heights);
        let index = states.iter().cloned().zip(0..).collect();
        let table = states.iter().map(target).collect();
        Self {
            heights,
            states,
            index,
            table,
        }
    }

    pub(super) fn stations(&self) -> usize {
        self.heights.len()
    }

    pub(super) fn target(&self, x: &State) -> &State {
        &self.table[self.index[x]]
    }

    pub(super) fn fixed_points(&self) -> Vec<State> {
        self.states
            .iter()
            .filter(|x| self.target(x) == *x)
            .cloned()
            .collect()
    }

    /// The raw signed graph from adjacent raises (`Arc`).
    pub(super) fn arcs(&self) -> BTreeSet<Arc> {
        let mut arcs = BTreeSet::new();
        for x in &self.states {
            for j in 0..self.stations() {
                if x[j] == self.heights[j] {
                    continue;
                }
                let mut y = x.clone();
                y[j] += 1;
                let (fx, fy) = (self.target(x), self.target(&y));
                for i in 0..self.stations() {
                    if fx[i] < fy[i] {
                        let _ = arcs.insert(Arc {
                            from: j,
                            to: i,
                            negative: false,
                        });
                    }
                    if fy[i] < fx[i] {
                        let _ = arcs.insert(Arc {
                            from: j,
                            to: i,
                            negative: true,
                        });
                    }
                }
            }
        }
        arcs
    }

    /// Direct asynchronous successors: one station replaced by its target.
    pub(super) fn direct(&self, x: &State) -> Vec<State> {
        let fx = self.target(x);
        (0..self.stations())
            .filter(|&i| fx[i] != x[i])
            .map(|i| {
                let mut y = x.clone();
                y[i] = fx[i];
                y
            })
            .collect()
    }

    /// Unitary asynchronous successors: one station moved one level toward its target.
    pub(super) fn unitary(&self, x: &State) -> Vec<State> {
        let fx = self.target(x);
        (0..self.stations())
            .filter(|&i| fx[i] != x[i])
            .map(|i| {
                let mut y = x.clone();
                y[i] = if fx[i] > x[i] { x[i] + 1 } else { x[i] - 1 };
                y
            })
            .collect()
    }

    /// The synchronous successor.
    fn synchronous(&self, x: &State) -> State {
        self.target(x).clone()
    }
}

/// Brute force: does some simple directed cycle of `arcs` inside `allowed` have the given
/// parity? Every station on the cycle must lie in `allowed`.
fn has_simple_cycle(arcs: &BTreeSet<Arc>, allowed: &BTreeSet<usize>, negative: bool) -> bool {
    fn walk(
        arcs: &BTreeSet<Arc>,
        allowed: &BTreeSet<usize>,
        start: usize,
        at: usize,
        path: &mut Vec<usize>,
        parity: bool,
        negative: bool,
    ) -> bool {
        for arc in arcs
            .iter()
            .filter(|a| a.from == at && allowed.contains(&a.to))
        {
            let parity = parity ^ arc.negative;
            if arc.to == start {
                if parity == negative {
                    return true;
                }
            } else if !path.contains(&arc.to) {
                path.push(arc.to);
                let found = walk(arcs, allowed, start, arc.to, path, parity, negative);
                let _ = path.pop();
                if found {
                    return true;
                }
            }
        }
        false
    }
    allowed.iter().any(|&start| {
        walk(
            arcs,
            allowed,
            start,
            start,
            &mut alloc::vec![start],
            false,
            negative,
        )
    })
}

/// The parity double cover: a negative cycle exists exactly when some station's two
/// parity copies reach each other.
fn has_negative_cycle_by_parity(arcs: &BTreeSet<Arc>, stations: usize) -> bool {
    let n = 2 * stations;
    let mut reach = alloc::vec![alloc::vec![false; n]; n];
    for (v, row) in reach.iter_mut().enumerate() {
        row[v] = true;
    }
    for arc in arcs {
        for parity in 0..2 {
            let flip = usize::from(arc.negative);
            reach[2 * arc.from + parity][2 * arc.to + (parity ^ flip)] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }
    (0..stations).any(|v| reach[2 * v][2 * v + 1] && reach[2 * v + 1][2 * v])
}

fn diff_support(p: &State, q: &State) -> BTreeSet<usize> {
    p.iter()
        .zip(q)
        .enumerate()
        .filter(|(_, (a, b))| a != b)
        .map(|(i, _)| i)
        .collect()
}

fn arb_net(inflationary: bool) -> impl Strategy<Value = Net> {
    (1usize..=3)
        .prop_flat_map(|n| proptest::collection::vec(1..=2u8, n))
        .prop_flat_map(move |heights| {
            let states = space(&heights);
            let cells: Vec<_> = states
                .iter()
                .flat_map(|x| {
                    x.iter()
                        .zip(&heights)
                        .map(|(&v, &h)| if inflationary { v..=h } else { 0..=h })
                        .collect::<Vec<_>>()
                })
                .collect();
            (Just(heights), cells)
        })
        .prop_map(|(heights, flat)| {
            let n = heights.len();
            let states = space(&heights);
            let index: BTreeMap<State, usize> = states.iter().cloned().zip(0..).collect();
            let table: Vec<State> = flat.chunks(n).map(<[u8]>::to_vec).collect();
            Net {
                heights,
                states,
                index,
                table,
            }
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// `exists_positive_circuit`, and the report's direct negative rule, on sampled
    /// networks over products of chains.
    #[test]
    fn prop_fixed_points_and_attractors_carry_their_cycles(net in arb_net(false)) {
        let arcs = net.arcs();
        let all: BTreeSet<usize> = (0..net.stations()).collect();
        let fixed = net.fixed_points();
        for p in &fixed {
            for q in &fixed {
                if p < q {
                    prop_assert!(
                        has_simple_cycle(&arcs, &diff_support(p, q), false),
                        "two fixed points force a positive cycle in their difference support"
                    );
                }
            }
        }
        let cyclic = attractors(&net.states, |x| net.direct(x)).into_iter().any(|a| a.len() > 1);
        let negative = has_simple_cycle(&arcs, &all, true);
        prop_assert!(!cyclic || negative, "a cyclic direct attractor forces a negative cycle");
        prop_assert_eq!(has_negative_cycle_by_parity(&arcs, net.stations()), negative, "parity cover");
    }

    /// Inflationary networks never cycle, whatever their signs, and a
    /// fork of the local family is exactly a failure of local confluence that forces a
    /// positive cycle in the difference support (`forkNet_not_determinate`,
    /// `exists_positive_circuit`).
    #[test]
    fn prop_inflationary_forks_are_confluence_failures_with_positive_cycles(net in arb_net(true)) {
        let arcs = net.arcs();
        let cyclic = attractors(&net.states, |x| net.direct(x)).into_iter().any(|a| a.len() > 1);
        prop_assert!(!cyclic, "an inflationary network has no cyclic attractor");
        let seed: State = alloc::vec![0; net.stations()];
        let cone = reach([seed], |x| net.direct(x));
        let forms: Vec<&State> = cone.iter().filter(|x| net.direct(x).is_empty()).collect();
        let confluent = cone.iter().all(|x| {
            let succ = net.direct(x);
            succ.iter().all(|y| {
                let from_y = reach([y.clone()], |z| net.direct(z));
                succ.iter().all(|z| reach([z.clone()], |w| net.direct(w)).iter().any(|q| from_y.contains(q)))
            })
        });
        prop_assert_eq!(confluent, forms.len() == 1, "local confluence is exactly one normal form");
        for p in &forms {
            for q in &forms {
                if p < q {
                    prop_assert!(has_simple_cycle(&arcs, &diff_support(p, q), false), "a fork forces a positive cycle");
                }
            }
        }
    }
}

/// The report's one-station reflection `f(x) = 3 - x` on `0 < 1 < 2 < 3`.
#[test]
fn test_the_reflection_separates_direct_from_unitary_update() {
    let net = Net::new(alloc::vec![3], |x| alloc::vec![3 - x[0]]);
    let direct: Vec<usize> = attractors(&net.states, |x| net.direct(x))
        .iter()
        .map(BTreeSet::len)
        .collect();
    assert_eq!(direct, alloc::vec![2, 2], "two direct cyclic attractors");
    let unitary = attractors(&net.states, |x| net.unitary(x));
    assert_eq!(unitary.len(), 1, "one unitary attractor");
    assert_eq!(
        unitary[0],
        [[1], [2]].iter().map(|r| r.to_vec()).collect(),
        "the middle pair"
    );
    assert_eq!(
        net.arcs(),
        BTreeSet::from([Arc {
            from: 0,
            to: 0,
            negative: true
        }]),
        "one negative self-loop"
    );
}

/// The report's carriers B and C: synchronous rules do not transfer.
#[test]
fn test_synchronous_cycles_and_attractors_do_not_transfer() {
    let swap = Net::new(alloc::vec![1, 1], |x| alloc::vec![x[1], x[0]]);
    assert!(
        swap.arcs().iter().all(|a| !a.negative),
        "only positive arcs"
    );
    assert_eq!(
        swap.synchronous(&alloc::vec![0, 1]),
        alloc::vec![1, 0],
        "a synchronous two-cycle"
    );
    let forks: BTreeSet<State> = swap.direct(&alloc::vec![0, 1]).into_iter().collect();
    assert_eq!(
        forks,
        [[0, 0], [1, 1]].iter().map(|r| r.to_vec()).collect(),
        "an asynchronous fork"
    );
    let negate = Net::new(alloc::vec![1, 1], |x| alloc::vec![1 - x[0], 1 - x[1]]);
    assert!(
        negate.arcs().iter().all(|a| a.negative && a.from == a.to),
        "only negative self-loops"
    );
    let sync_attractors = attractors(&negate.states, |x| alloc::vec![negate.synchronous(x)]);
    assert_eq!(sync_attractors.len(), 2, "two synchronous attractors");
    let async_attractors = attractors(&negate.states, |x| negate.direct(x));
    assert_eq!(async_attractors.len(), 1, "one asynchronous attractor");
    assert_eq!(async_attractors[0].len(), 4, "all four states");
}

/// The latching fork (`forkNet_fixed`, `forkNet_arcs`, `forkNet_positive_circuit`).
#[test]
fn test_the_latching_fork_is_a_positive_circuit_of_two_negative_arcs() {
    let fork = Net::new(alloc::vec![1, 1], |x| {
        alloc::vec![x[0].max(u8::from(x[1] == 0)), x[1].max(u8::from(x[0] == 0))]
    });
    let branches: BTreeSet<State> = fork.direct(&alloc::vec![0, 0]).into_iter().collect();
    assert_eq!(
        branches,
        [[1, 0], [0, 1]].iter().map(|r| r.to_vec()).collect()
    );
    assert!(
        branches.iter().all(|b| fork.direct(b).is_empty()),
        "both branches are parked"
    );
    let arcs = fork.arcs();
    assert!(arcs.contains(&Arc {
        from: 0,
        to: 1,
        negative: true
    }));
    assert!(arcs.contains(&Arc {
        from: 1,
        to: 0,
        negative: true
    }));
    assert!(arcs.contains(&Arc {
        from: 0,
        to: 0,
        negative: false
    }));
    assert!(arcs.contains(&Arc {
        from: 1,
        to: 1,
        negative: false
    }));
    assert!(
        has_simple_cycle(&arcs, &BTreeSet::from([0, 1]), false),
        "a positive circuit"
    );
    assert!(
        !has_simple_cycle(&arcs, &BTreeSet::from([0, 1]), true),
        "no negative circuit"
    );
    assert!(!has_negative_cycle_by_parity(&arcs, 2));
}

/// The parked bit: no window successor; an escape needs the reset relation
/// (`escape_starts_with_reset`), and no sign premise enters.
#[test]
fn test_the_parked_bit_escapes_only_by_reset() {
    let window = Net::new(alloc::vec![1], Clone::clone);
    assert!(window.direct(&alloc::vec![1]).is_empty(), "parked");
    assert!(
        window.arcs().iter().all(|a| !a.negative),
        "no negative arc anywhere"
    );
    let reset = |x: &State| {
        if x == &alloc::vec![1u8] {
            alloc::vec![alloc::vec![0u8]]
        } else {
            Vec::new()
        }
    };
    let union = |x: &State| {
        let mut out = window.direct(x);
        out.extend(reset(x));
        out
    };
    let out = reach([alloc::vec![1]], union);
    assert!(out.contains(&alloc::vec![0]), "the reset escapes");
    assert_eq!(
        union(&alloc::vec![1]),
        reset(&alloc::vec![1]),
        "every first step out is a reset"
    );
    let constant = Net::new(alloc::vec![1], |_| alloc::vec![1]);
    assert!(
        constant.arcs().is_empty() && !constant.direct(&alloc::vec![0]).is_empty(),
        "no arcs, yet an enabled step"
    );
}

/// Three latches whose antitone subgraph is acyclic still fork: `F1 = x1 ∨ ¬x3`,
/// `F2 = x2 ∨ ¬x1`, `F3 = x3 ∨ x2` reach `(1, 0, 0)`, `(0, 1, 1)`, and `(1, 1, 1)` from
/// the empty state, and the positive circuit `1 → 2 → 3 → 1` carries two negative arcs
/// that are not a mutual inhibition. The carrier refutes the antitone-acyclicity
/// admission rule and the mutual-inhibition premise prompt ( intake,
/// S830).
#[test]
fn acyclic_antitone_subgraph_still_forks() {
    let net = Net::new(alloc::vec![1, 1, 1], |x| {
        alloc::vec![x[0].max(1 - x[2]), x[1].max(1 - x[0]), x[2].max(x[1]),]
    });
    let seed: State = alloc::vec![0, 0, 0];
    let cone = reach([seed], |x| net.direct(x));
    let fixed: BTreeSet<State> = cone
        .iter()
        .filter(|x| net.direct(x).is_empty())
        .cloned()
        .collect();
    let expected: BTreeSet<State> = [
        alloc::vec![1, 0, 0],
        alloc::vec![0, 1, 1],
        alloc::vec![1, 1, 1],
    ]
    .into_iter()
    .collect();
    assert_eq!(
        fixed, expected,
        "three fixed points from the empty seed: 1 alone, 2 then 3, and 2 then 1 then 3"
    );
    let negative: BTreeSet<(usize, usize)> = net
        .arcs()
        .iter()
        .filter(|a| a.negative)
        .map(|a| (a.from, a.to))
        .collect();
    let expected_negative: BTreeSet<(usize, usize)> = [(2, 0), (0, 1)].into_iter().collect();
    assert_eq!(
        negative, expected_negative,
        "two negative arcs, no cycle among them"
    );
    let arcs = net.arcs();
    assert!(
        arcs.contains(&Arc {
            from: 1,
            to: 2,
            negative: false
        }),
        "the positive arc closes the circuit 1 → 2 → 3 → 1 with two negative arcs"
    );
    assert!(
        !arcs.contains(&Arc {
            from: 1,
            to: 0,
            negative: true
        }) && !arcs.contains(&Arc {
            from: 0,
            to: 2,
            negative: true
        }),
        "no mutual inhibition"
    );
}
