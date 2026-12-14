//! Fair-closure audit (S824 intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/FairClosure.lean` owns the theorems
//! at arbitrary size: with a potential on the reachable cone every fair
//! schedule of local actions stabilizes at a common fixed point; every
//! fair run reaches the least common fixed point above the seed exactly
//! when no action crosses a common fixed point above a reachable state;
//! every fair run reaches one state exactly when strict steps are
//! locally confluent on the cone; a potential bounded by `M` makes the
//! state common fixed after `M` coverage rounds; uniform join exchange
//! ends at the ancestor join, agrees for every seed exactly when the
//! influence graph is strongly connected, and agrees within diameter
//! many coverage rounds. This suite is the bounded audit over explicit
//! finite carriers:
//!
//! * sampled monotone inflationary families on products of short
//!   chains: one reachable normal form, equal to the least common fixed
//!   point above the seed, reached by every sampled round schedule
//!   within the unit potential;
//! * sampled inflationary families that are not monotone: local
//!   confluence holds exactly when the cone has one normal form, and
//!   barrier preservation holds exactly when that normal form is least;
//! * sampled Horn theories: every fair firing of heads reaches the
//!   worklist least model;
//! * join exchange over the shipped `VersionVector::merge` on sampled
//!   influence graphs: the endpoint is the merge of the ancestors' seeds,
//!   all seeds agree exactly when the graph is strongly connected, and
//!   the diagonal is reached within diameter many rounds;
//! * the report's carriers: the determinate noncommuting pair with no
//!   local swap, the width step from two to three, the copy divergence,
//!   the monotone cycle, the idle-delay tightness, the serial gate at
//!   full product height, and the diameter-tight path.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::spine::reach;
use crate::metis::VersionVector;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A global state: one small natural per station.
pub(super) type State = Vec<u8>;

/// A local action family: `fire(i, x)` returns the state after station `i`.
struct Family<F: Fn(usize, &State) -> State> {
    stations: usize,
    fire: F,
}

fn le(x: &State, y: &State) -> bool {
    x.iter().zip(y).all(|(a, b)| a <= b)
}

impl<F: Fn(usize, &State) -> State> Family<F> {
    fn fire(&self, i: usize, x: &State) -> State {
        (self.fire)(i, x)
    }

    fn word(&self, w: &[usize], x: &State) -> State {
        w.iter().fold(x.clone(), |y, &i| self.fire(i, &y))
    }

    fn common_fixed(&self, x: &State) -> bool {
        (0..self.stations).all(|i| self.fire(i, x) == *x)
    }

    /// The reachable cone from `seed`.
    fn cone(&self, origin: &State) -> BTreeSet<State> {
        reach([origin.clone()], |x| {
            (0..self.stations).map(|i| self.fire(i, x)).collect()
        })
    }

    fn inflationary_on(&self, cone: &BTreeSet<State>) -> bool {
        cone.iter()
            .all(|x| (0..self.stations).all(|i| le(x, &self.fire(i, x))))
    }

    /// Local confluence of strict steps on the cone (`LocalConfluentOn`).
    fn locally_confluent(&self, cone: &BTreeSet<State>) -> bool {
        cone.iter().all(|x| {
            let successors: Vec<State> = (0..self.stations)
                .map(|i| self.fire(i, x))
                .filter(|y| y != x)
                .collect();
            successors.iter().all(|y| {
                let from_y = self.cone(y);
                successors
                    .iter()
                    .all(|z| self.cone(z).iter().any(|q| from_y.contains(q)))
            })
        })
    }

    /// The common fixed points inside the cone.
    fn normal_forms(&self, cone: &BTreeSet<State>) -> Vec<State> {
        cone.iter()
            .filter(|x| self.common_fixed(x))
            .cloned()
            .collect()
    }

    /// Barrier preservation on the cone against every common fixed point of the
    /// whole state space (`CFPB`).
    fn cfpb(&self, cone: &BTreeSet<State>, space: &[State]) -> bool {
        let fixed: Vec<&State> = space.iter().filter(|y| self.common_fixed(y)).collect();
        cone.iter().all(|x| {
            fixed
                .iter()
                .filter(|y| le(x, y))
                .all(|y| (0..self.stations).all(|i| le(&self.fire(i, x), y)))
        })
    }

    /// The least common fixed point above `seed` in the whole space, if one exists.
    fn least_fixed_above(&self, seed: &State, space: &[State]) -> Option<State> {
        let above: Vec<&State> = space
            .iter()
            .filter(|y| le(seed, y) && self.common_fixed(y))
            .collect();
        above
            .iter()
            .find(|p| above.iter().all(|y| le(p, y)))
            .map(|p| (*p).clone())
    }

    /// Fire `rounds` coverage rounds, each a permutation drawn from `order`.
    fn rounds(&self, seed: &State, orders: &[Vec<usize>]) -> State {
        orders
            .iter()
            .fold(seed.clone(), |x, order| self.word(order, &x))
    }
}

/// Every state of the product of chains with heights `heights`.
pub(super) fn space(heights: &[u8]) -> Vec<State> {
    let mut out = alloc::vec![Vec::new()];
    for &h in heights {
        out = out
            .into_iter()
            .flat_map(|x| {
                (0..=h).map(move |v| {
                    let mut y = x.clone();
                    y.push(v);
                    y
                })
            })
            .collect();
    }
    out
}

fn unit_count(x: &State) -> u32 {
    x.iter().map(|&v| u32::from(v)).sum()
}

/// A monotone inflationary local operator: station `i` rises to the largest value
/// among rules whose threshold vector it dominates.
#[derive(Clone, Debug)]
struct Rule {
    threshold: State,
    value: u8,
}

fn monotone_family(
    stations: usize,
    rules: Vec<Vec<Rule>>,
    heights: Vec<u8>,
) -> Family<impl Fn(usize, &State) -> State> {
    Family {
        stations,
        fire: move |i, x: &State| {
            let mut y = x.clone();
            let target = rules[i]
                .iter()
                .filter(|r| le(&r.threshold, x))
                .map(|r| r.value)
                .max()
                .unwrap_or(0);
            y[i] = x[i].max(target).min(heights[i]);
            y
        },
    }
}

fn arb_rules(stations: usize, heights: &[u8]) -> impl Strategy<Value = Vec<Vec<Rule>>> + use<> {
    let thresholds: Vec<_> = heights.iter().map(|&h| 0..=h).collect();
    let rule = (thresholds, 0..=3u8).prop_map(|(threshold, value)| Rule { threshold, value });
    proptest::collection::vec(proptest::collection::vec(rule, 0..3), stations)
}

/// Round schedules: `count` permutations of the stations.
fn arb_rounds(stations: usize, count: usize) -> impl Strategy<Value = Vec<Vec<usize>>> {
    proptest::collection::vec(
        Just(()).prop_perturb(move |(), mut rng| {
            let mut order: Vec<usize> = (0..stations).collect();
            for k in (1..stations).rev() {
                let j = usize::try_from(rng.next_u32()).unwrap() % (k + 1);
                order.swap(k, j);
            }
            order
        }),
        count,
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// `leastClosure_of_monotone`, `determinate_iff_localConfluent`, and
    /// `IsPotential.fixed_of_factorization` on sampled monotone inflationary
    /// families over products of chains of height at most three.
    #[test]
    fn prop_monotone_families_close_within_the_unit_potential(
        (stations, rules, heights, orders) in (1usize..=3)
            .prop_flat_map(|n| (Just(n), proptest::collection::vec(1..=3u8, n)))
            .prop_flat_map(|(n, heights)| (Just(n), arb_rules(n, &heights), Just(heights), arb_rounds(n, 9))),
    ) {
        let family = monotone_family(stations, rules, heights.clone());
        let seed: State = alloc::vec![0; stations];
        let cone = family.cone(&seed);
        prop_assert!(family.inflationary_on(&cone), "inflationary on the cone");
        prop_assert!(family.locally_confluent(&cone), "locally confluent");
        let forms = family.normal_forms(&cone);
        prop_assert_eq!(forms.len(), 1, "one reachable normal form");
        let all = space(&heights);
        let least = family.least_fixed_above(&seed, &all).expect("a least common fixed point");
        prop_assert_eq!(&forms[0], &least, "the normal form is the least common fixed point");
        prop_assert!(family.cfpb(&cone, &all), "barrier preservation");
        let budget = usize::try_from(unit_count(&least)).unwrap();
        let after = family.rounds(&seed, &orders[..budget.min(orders.len())]);
        prop_assert!(budget > orders.len() || after == least, "fixed within the unit potential");
    }

    /// The exact conditions on sampled inflationary families that need not be
    /// monotone: `determinate_iff_localConfluent` and `cfpb_iff_leastClosure`.
    #[test]
    fn prop_exactness_on_inflationary_families(
        (stations, table, heights) in (1usize..=3)
            .prop_flat_map(|n| (Just(n), proptest::collection::vec(1..=2u8, n)))
            .prop_flat_map(|(n, heights)| {
                let all = space(&heights);
                let size = all.len();
                (Just(n), proptest::collection::vec(proptest::collection::vec(0..=2u8, size), n), Just(heights))
            }),
    ) {
        let all = space(&heights);
        let index: BTreeMap<State, usize> = all.iter().cloned().zip(0..).collect();
        let family = Family {
            stations,
            fire: |i: usize, x: &State| {
                let mut y = x.clone();
                let raise = table[i][index[x]];
                y[i] = (x[i].saturating_add(raise)).min(heights[i]);
                y
            },
        };
        let seed: State = alloc::vec![0; stations];
        let cone = family.cone(&seed);
        let forms = family.normal_forms(&cone);
        prop_assert_eq!(
            family.locally_confluent(&cone),
            forms.len() == 1,
            "local confluence is exactly one normal form"
        );
        let least = family.least_fixed_above(&seed, &all);
        prop_assert_eq!(
            family.cfpb(&cone, &all),
            forms.len() == 1 && least.as_ref() == forms.first(),
            "barrier preservation is exactly least closure"
        );
    }

    /// `horn_fair_closure`: chaotic firing of heads on sampled Horn theories
    /// reaches the worklist least model.
    #[test]
    fn prop_horn_heads_fire_to_the_least_model(
        (facts, rules, seed, orders) in (1usize..=5)
            .prop_flat_map(|n| (
                Just(n),
                proptest::collection::vec((0..(1u32 << n), 0..u32::try_from(n).unwrap()), 0..6),
                0..(1u32 << n),
                arb_rounds(n, 6),
            )),
    ) {
        let family = Family {
            stations: facts,
            fire: |p: usize, x: &State| {
                let mask: u32 = x.iter().enumerate().filter(|&(_, &v)| v == 1).map(|(k, _)| 1 << k).sum();
                let fires = rules.iter().any(|&(body, head)| usize::try_from(head).unwrap() == p && body & mask == body);
                let mut y = x.clone();
                if fires {
                    y[p] = 1;
                }
                y
            },
        };
        let seed_state: State = (0..facts).map(|k| u8::from(seed & (1 << k) != 0)).collect();
        let mut model = seed;
        loop {
            let next = rules.iter().fold(model, |m, &(body, head)| if body & m == body { m | (1 << head) } else { m });
            if next == model {
                break;
            }
            model = next;
        }
        let expected: State = (0..facts).map(|k| u8::from(model & (1 << k) != 0)).collect();
        prop_assert_eq!(family.rounds(&seed_state, &orders), expected, "the least Horn model");
    }
}

/// The report's separating pair on `{0, 1, 2}^2`.
fn separating_pair() -> Family<impl Fn(usize, &State) -> State> {
    Family {
        stations: 2,
        fire: |i, x: &State| match i {
            0 => alloc::vec![x[0].max(x[1]), x[1]],
            _ => alloc::vec![x[0], 2],
        },
    }
}

/// `sepPair_determinate`, `sepPair_not_commute`, and `sepPair_no_swap`.
#[test]
fn test_the_separating_pair_is_determinate_without_commutation() {
    let family = separating_pair();
    let seed = alloc::vec![0u8, 1];
    let cone = family.cone(&seed);
    let expected: BTreeSet<State> = [[0, 1], [1, 1], [0, 2], [1, 2], [2, 2]]
        .iter()
        .map(|r| r.to_vec())
        .collect();
    assert_eq!(cone, expected, "the five-state cone of the report");
    assert!(family.locally_confluent(&cone), "locally confluent");
    assert_eq!(
        family.normal_forms(&cone),
        alloc::vec![alloc::vec![2u8, 2]],
        "one normal form"
    );
    assert_ne!(
        family.word(&[0, 1], &seed),
        family.word(&[1, 0], &seed),
        "no commutation at the seed"
    );
    assert_eq!(family.word(&[0, 1, 0], &seed), alloc::vec![2u8, 2]);
    assert_eq!(family.word(&[1, 0, 0], &seed), alloc::vec![2u8, 2]);
    let after_a = family.fire(0, &seed);
    assert_ne!(
        family.word(&[1, 0], &after_a),
        family.word(&[0, 1], &after_a),
        "no local swap after A"
    );
}

/// `copyPair_diverges`, `swapPair_cycle`: monotone actions without inflationarity.
#[test]
fn test_copy_and_swap_refuse_without_inflationarity() {
    let copy = Family {
        stations: 2,
        fire: |i, x: &State| {
            if i == 0 {
                alloc::vec![x[1], x[1]]
            } else {
                alloc::vec![x[0], x[0]]
            }
        },
    };
    let seed = alloc::vec![0u8, 1];
    assert_eq!(
        copy.normal_forms(&copy.cone(&seed)).len(),
        2,
        "two schedule-selected fixed points"
    );
    let swap = Family {
        stations: 1,
        fire: |_, x: &State| alloc::vec![x[1], x[0]],
    };
    let a = alloc::vec![1u8, 0];
    assert_eq!(swap.word(&[0, 0], &a), a, "a monotone automorphism cycles");
    assert!(
        swap.normal_forms(&swap.cone(&a)).is_empty(),
        "no fixed point on the cycle"
    );
}

/// `width_increases`: one uniform join step on the path `0 - 1 - 2 - 3` over the
/// powerset of three atoms raises the width from two to three.
#[test]
fn test_one_join_step_raises_the_width() {
    fn width(values: &[u8]) -> usize {
        let incomparable = |a: u8, b: u8| a & b != a && a & b != b;
        let n = values.len();
        (1..=n)
            .rev()
            .find(|&k| {
                (0..1u32 << n)
                    .filter(|m| m.count_ones() as usize == k)
                    .any(|m| {
                        let chosen: Vec<u8> = (0..n)
                            .filter(|&i| m & (1 << i) != 0)
                            .map(|i| values[i])
                            .collect();
                        chosen
                            .iter()
                            .enumerate()
                            .all(|(p, &a)| chosen[p + 1..].iter().all(|&b| incomparable(a, b)))
                    })
            })
            .unwrap_or(0)
    }
    let neighbours: [&[usize]; 4] = [&[0, 1], &[0, 1, 2], &[1, 2, 3], &[2, 3]];
    let join = Family {
        stations: 4,
        fire: |i, x: &State| {
            let mut y = x.clone();
            y[i] = neighbours[i].iter().fold(0, |acc, &j| acc | x[j]);
            y
        },
    };
    let seed: State = alloc::vec![0b001, 0b010, 0b101, 0b110];
    assert_eq!(width(&seed), 2);
    assert_eq!(
        width(&join.fire(0, &seed)),
        3,
        "width rises on a uniform join step"
    );
}

/// `raw_delay` and the serial gate: rounds are the only clock.
#[test]
fn test_rounds_are_the_clock_and_the_serial_gate_attains_product_height() {
    let h = 4u8;
    let delay = Family {
        stations: 2,
        fire: move |i, x: &State| {
            if i == 0 {
                x.clone()
            } else {
                alloc::vec![x[0], (x[1] + 1).min(h)]
            }
        },
    };
    for idle in [0usize, 3, 17] {
        let round: Vec<usize> = core::iter::repeat_n(0, idle + 1).chain([1]).collect();
        let mut x = alloc::vec![0u8, 0];
        let mut rounds = 0;
        while !delay.common_fixed(&x) {
            x = delay.word(&round, &x);
            rounds += 1;
        }
        assert_eq!(
            rounds,
            usize::from(h),
            "exactly h rounds at any idle length"
        );
        assert_eq!(
            rounds * round.len(),
            usize::from(h) * (idle + 2),
            "raw length grows with the idle count"
        );
    }
    let (depth, height) = (3usize, 3u8);
    let gate = Family {
        stations: depth + 1,
        fire: move |i, x: &State| {
            let mut y = x.clone();
            if i == 0 || x[i - 1] == height {
                y[i] = (x[i] + 1).min(height);
            }
            y
        },
    };
    let reverse: Vec<usize> = (0..=depth).rev().collect();
    let mut x = alloc::vec![0u8; depth + 1];
    let mut rounds = 0;
    while !gate.common_fixed(&x) {
        x = gate.word(&reverse, &x);
        rounds += 1;
    }
    assert_eq!(
        rounds,
        (depth + 1) * usize::from(height),
        "full product height in reverse rounds"
    );
}

/// A directed influence graph with self-loops: `edges[i]` are the stations `i` reads.
#[derive(Debug)]
struct Graph {
    edges: Vec<Vec<usize>>,
}

impl Graph {
    fn ancestors(&self, i: usize) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::from([i]);
        while let Some(k) = queue.pop_front() {
            if !seen.insert(k) {
                continue;
            }
            queue.extend(self.edges[k].iter().copied());
        }
        seen
    }

    fn strongly_connected(&self) -> bool {
        let n = self.edges.len();
        (0..n).all(|i| self.ancestors(i).len() == n)
    }

    /// The directed diameter: the largest shortest-walk length from any station
    /// to any station, or `None` when not strongly connected.
    fn diameter(&self) -> Option<usize> {
        let n = self.edges.len();
        let mut worst = 0;
        for target in 0..n {
            let mut dist: BTreeMap<usize, usize> = BTreeMap::from([(target, 0)]);
            let mut queue = VecDeque::from([target]);
            while let Some(k) = queue.pop_front() {
                let d = dist[&k];
                for &j in &self.edges[k] {
                    if let alloc::collections::btree_map::Entry::Vacant(slot) = dist.entry(j) {
                        let _ = slot.insert(d + 1);
                        queue.push_back(j);
                    }
                }
            }
            if dist.len() < n {
                return None;
            }
            worst = worst.max(dist.values().copied().max().unwrap_or(0));
        }
        Some(worst)
    }
}

fn arb_graph(n: usize) -> impl Strategy<Value = Graph> {
    proptest::collection::vec(proptest::collection::vec(0..n, 0..n), n).prop_map(
        move |mut edges| {
            for (i, row) in edges.iter_mut().enumerate() {
                row.push(i);
                row.sort_unstable();
                row.dedup();
            }
            Graph { edges }
        },
    )
}

/// One station's seed: a vector that has observed `counter` of `station`.
fn seed_vector(station: u32, counter: u64) -> VersionVector {
    let mut v = VersionVector::new();
    v.observe(station, counter);
    v
}

fn merge_all<'a>(vectors: impl IntoIterator<Item = &'a VersionVector>) -> VersionVector {
    vectors
        .into_iter()
        .fold(VersionVector::new(), |acc, v| acc.merge(v))
}

/// Fire one join-exchange round over the shipped merge in the given order.
fn exchange_round(graph: &Graph, state: &mut [VersionVector], order: &[usize]) {
    for &i in order {
        state[i] = merge_all(graph.edges[i].iter().map(|&j| &state[j]));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// `joinExchange_endpoint`, `agree_iff_stronglyConnected`, and
    /// `joinExchange_diagonal_of_diameter` over the shipped `VersionVector::merge`
    /// on sampled influence graphs of at most five stations.
    #[test]
    fn prop_join_exchange_over_the_shipped_merge(
        (graph, counters, orders) in (2usize..=5)
            .prop_flat_map(|n| (arb_graph(n), proptest::collection::vec(1..=4u64, n), arb_rounds(n, 8))),
    ) {
        let n = graph.edges.len();
        let seeds: Vec<VersionVector> = counters
            .iter()
            .enumerate()
            .map(|(i, &c)| seed_vector(u32::try_from(i).unwrap() + 1, c))
            .collect();
        let mut state = seeds.clone();
        for order in &orders {
            exchange_round(&graph, &mut state, order);
        }
        let mut again = state.clone();
        exchange_round(&graph, &mut again, &(0..n).collect::<Vec<_>>());
        prop_assert_eq!(&again, &state, "fixed after enough rounds");
        for (i, held) in state.iter().enumerate() {
            let expected = merge_all(graph.ancestors(i).iter().map(|&j| &seeds[j]));
            prop_assert_eq!(held, &expected, "the endpoint is the ancestor merge");
        }
        let diagonal = state.iter().all(|v| *v == state[0]);
        if graph.strongly_connected() {
            prop_assert!(diagonal, "strong connectivity gives agreement");
            let d = graph.diameter().unwrap();
            let mut early = seeds;
            for order in orders.iter().take(d) {
                exchange_round(&graph, &mut early, order);
            }
            prop_assert!(d > orders.len() || early.iter().all(|v| *v == early[0]), "diagonal within diameter rounds");
        } else {
            let (j, i) = (0..n)
                .flat_map(|i| (0..n).map(move |j| (j, i)))
                .find(|&(j, i)| !graph.ancestors(i).contains(&j))
                .unwrap();
            let witness: Vec<VersionVector> = (0..n)
                .map(|k| seed_vector(1, if k == j { 2 } else { 1 }))
                .collect();
            let mut state = witness;
            for order in &orders {
                exchange_round(&graph, &mut state, order);
            }
            prop_assert!(state[i].get(1) == 1 && state[j].get(1) == 2, "a seed the graph cannot spread");
        }
    }
}

/// The bidirected path of length `D` with the marker at one end needs exactly `D`
/// reverse-order rounds over the shipped merge.
#[test]
fn test_the_path_attains_the_diameter_bound_over_merge() {
    let depth = 4usize;
    let edges: Vec<Vec<usize>> = (0..=depth)
        .map(|i| {
            let mut row = alloc::vec![i];
            if i > 0 {
                row.push(i - 1);
            }
            if i < depth {
                row.push(i + 1);
            }
            row
        })
        .collect();
    let graph = Graph { edges };
    assert_eq!(graph.diameter(), Some(depth));
    let mut state: Vec<VersionVector> = (0..=depth).map(|_| VersionVector::new()).collect();
    state[0] = seed_vector(7, 1);
    let reverse: Vec<usize> = (0..=depth).rev().collect();
    let mut rounds = 0;
    while state[depth].get(7) == 0 {
        exchange_round(&graph, &mut state, &reverse);
        rounds += 1;
    }
    assert_eq!(
        rounds, depth,
        "the marker crosses one edge per reverse round"
    );
}
