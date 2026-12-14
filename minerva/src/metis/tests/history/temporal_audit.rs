//! Temporal-exchange audit (S826 intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/TemporalExchange.lean` owns the
//! theorems at arbitrary size: over a sequence of reflexive influence
//! graphs, the endpoint of a schedule is the join map of the product of
//! its rounds' word relations; the one-hop product of the graphs is below
//! every covering schedule's relation and is exactly their pairwise
//! intersection, by the suppression schedule; every seed agrees after the
//! rounds for every coverage word exactly when the one-hop product is
//! complete; the exact worst-case time is the first complete prefix;
//! per-round strong connectivity completes within `n - 1` rounds and a
//! strongly connected union in every sliding window of `B` rounds within
//! `(n - 1) B`, both attained by fresh-centred stars; a firing word folds
//! exactly into masked graphs under any coverage sweep; and the meet
//! exchange is the order dual. This suite is the bounded audit over the
//! shipped [`Influence`] relation and the shipped `VersionVector::merge`
//! and `VersionVector::meet`:
//!
//! * sampled graph sequences and permutation words over the shipped merge:
//!   the endpoint at each station is the merge of the seeds the
//!   word-relation product relates to it, and the one-hop product is
//!   below it;
//! * exactness of the product: for every pair the product misses, the
//!   suppression schedule keeps the strict-pair seed apart, so the shipped
//!   horizon is exactly the first round after which every sampled seed
//!   agrees under every sampled schedule, and before it some seed does
//!   not;
//! * the bounds: sampled per-round strongly connected sequences complete
//!   within `n - 1` rounds, sampled sliding-window sequences within
//!   `(n - 1) B`, and the star families attain both;
//! * folding: a permutation word is one masked graph per firing, each
//!   swept by any coverage order;
//! * the meet dual over the shipped meet, with the strict pair reversed;
//! * the report's carriers: the three-cycle whose closure is complete but
//!   whose every sweep is not, the path under forward and reverse order,
//!   the wrong-order union that never agrees, the delayed pair with no
//!   uniform horizon, and the collector chain with its linear order gap.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use crate::metis::tests::history::influence_support::{arb_influence, arb_permutation, star};
use crate::metis::{Influence, VersionVector};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A marker station whose counter distinguishes a high seed from a low one.
const MARK: u32 = 99;

fn high() -> VersionVector {
    let mut v = VersionVector::new();
    v.observe(MARK, 1);
    v
}

/// The strict-pair seed: high at `u`, bottom elsewhere.
fn pair_seed(n: usize, u: usize) -> Vec<VersionVector> {
    (0..n)
        .map(|k| if k == u { high() } else { VersionVector::new() })
        .collect()
}

/// Distinct seeds: station `i` has observed its own counter once.
fn singleton_seeds(n: usize) -> Vec<VersionVector> {
    (0..n)
        .map(|i| {
            let mut v = VersionVector::new();
            v.observe(u32::try_from(i).expect("small"), 1);
            v
        })
        .collect()
}

fn merge_all<'a>(vectors: impl IntoIterator<Item = &'a VersionVector>) -> VersionVector {
    vectors
        .into_iter()
        .fold(VersionVector::new(), |acc, v| acc.merge(v))
}

/// One join-exchange round over the shipped merge: each station in `word`
/// replaces its vector by the merge of the vectors it reads.
fn fire_word(graph: &Influence, state: &mut [VersionVector], word: &[usize]) {
    for &i in word {
        let sources: Vec<&VersionVector> = (0..graph.stations())
            .filter(|&j| graph.reads(i, j))
            .map(|j| &state[j])
            .collect();
        state[i] = merge_all(sources);
    }
}

/// One meet-exchange round over the shipped meet.
fn fire_word_meet(graph: &Influence, state: &mut [VersionVector], word: &[usize]) {
    for &i in word {
        let sources: Vec<&VersionVector> = (0..graph.stations())
            .filter(|&j| graph.reads(i, j))
            .map(|j| &state[j])
            .collect();
        state[i] = sources
            .iter()
            .skip(1)
            .fold(sources[0].clone(), |acc, v| acc.meet(v));
    }
}

/// Run a schedule: one graph and one word per round.
fn run(schedule: &[(Influence, Vec<usize>)], seed: &[VersionVector]) -> Vec<VersionVector> {
    let mut state = seed.to_vec();
    for (graph, word) in schedule {
        fire_word(graph, &mut state, word);
    }
    state
}

/// The suppression word for the high set `high` under `graph`: every station
/// outside the image first, then every station inside it.
fn suppress_word(graph: &Influence, high: u64) -> Vec<usize> {
    let n = graph.stations();
    let image = (0..n)
        .filter(|&a| high & (1 << a) != 0)
        .fold(0u64, |m, a| m | graph.reach(a));
    let outside = (0..n).filter(|&v| image & (1 << v) == 0);
    let inside = (0..n).filter(|&v| image & (1 << v) != 0);
    outside.chain(inside).collect()
}

/// The suppression schedule from seed station `u` over `rounds`.
fn suppress(rounds: &[Influence], u: usize) -> Vec<(Influence, Vec<usize>)> {
    let mut high = 1u64 << u;
    rounds
        .iter()
        .map(|g| {
            let word = suppress_word(g, high);
            high = (0..g.stations())
                .filter(|&a| high & (1 << a) != 0)
                .fold(0u64, |m, a| m | g.reach(a));
            (*g, word)
        })
        .collect()
}

fn diagonal(state: &[VersionVector]) -> bool {
    state.iter().all(|v| *v == state[0])
}

fn arb_schedule(n: usize, rounds: usize) -> impl Strategy<Value = Vec<(Influence, Vec<usize>)>> {
    proptest::collection::vec((arb_influence(n), arb_permutation(n)), rounds)
}

/// Sparse rounds whose union over every window is strongly connected: one
/// strongly connected round every `period` rounds, identities between.
fn arb_windowed(n: usize, period: usize, active: usize) -> impl Strategy<Value = Vec<Influence>> {
    proptest::collection::vec(
        arb_influence(n).prop_filter("strongly connected", Influence::is_strongly_connected),
        active,
    )
    .prop_map(move |actives| {
        let mut out = Vec::new();
        for g in actives {
            out.extend(core::iter::repeat_n(
                Influence::identity(n).expect("in range"),
                period - 1,
            ));
            out.push(g);
        }
        out
    })
}

const N: usize = 5;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// `run_eq_joinMap`, `product_le_run`, `edge_le_wordRel`,
    /// `wordRel_le_anc`: the endpoint is the merge over the word-relation
    /// ancestors, and the graph-only product is below it.
    #[test]
    fn the_endpoint_is_the_word_relation_ancestor_merge(schedule in arb_schedule(N, 4)) {
        let seeds = singleton_seeds(N);
        let state = run(&schedule, &seeds);
        let traced: Vec<Influence> = schedule
            .iter()
            .map(|(g, w)| g.word(w).expect("stations in range"))
            .collect();
        let relation = Influence::product(N, &traced).expect("counts agree");
        let rounds: Vec<Influence> = schedule.iter().map(|(g, _)| *g).collect();
        let one_hop = Influence::product(N, &rounds).expect("counts agree");
        for (v, held) in state.iter().enumerate() {
            let expected = merge_all((0..N).filter(|&u| relation.reads(v, u)).map(|u| &seeds[u]));
            prop_assert_eq!(held, &expected, "the endpoint is the ancestor merge");
            for u in 0..N {
                prop_assert!(
                    !one_hop.reads(v, u) || held.get(u32::try_from(u).expect("small")) == 1,
                    "the one-hop product is below the endpoint"
                );
            }
        }
    }

    /// `product_iff_forall_schedules`, `agree_iff_complete`,
    /// `agreeBy_iff_complete_prefix`: the shipped horizon is exactly the
    /// first round after which every seed agrees under every schedule; one
    /// round earlier the suppression schedule keeps a strict pair apart.
    #[test]
    fn the_horizon_is_exact(
        rounds in proptest::collection::vec(arb_influence(N), 0..7),
        words in proptest::collection::vec(arb_permutation(N), 7),
    ) {
        let horizon = Influence::horizon(N, &rounds);
        for r in 0..=rounds.len() {
            let prefix = &rounds[..r];
            let product = Influence::product(N, prefix).expect("counts agree");
            let sampled: Vec<(Influence, Vec<usize>)> =
                prefix.iter().zip(&words).map(|(g, w)| (*g, w.clone())).collect();
            if product.is_complete() {
                prop_assert!(horizon.is_some_and(|h| h <= r), "complete prefixes are at or past the horizon");
                for u in 0..N {
                    prop_assert!(diagonal(&run(&sampled, &pair_seed(N, u))), "every seed agrees at a complete prefix");
                    prop_assert!(diagonal(&run(&suppress(prefix, u), &pair_seed(N, u))), "even the suppression schedule agrees");
                }
            } else {
                prop_assert!(horizon.is_none_or(|h| h > r), "incomplete prefixes are before the horizon");
                let (u, v) = (0..N)
                    .flat_map(|u| (0..N).map(move |v| (u, v)))
                    .find(|&(u, v)| !product.reads(v, u))
                    .expect("some pair is missing");
                let state = run(&suppress(prefix, u), &pair_seed(N, u));
                prop_assert_eq!(state[v].get(MARK), 0, "the suppression schedule keeps the pair apart");
                prop_assert!(!diagonal(&state), "so the strict-pair seed does not agree");
            }
        }
    }

    /// `complete_of_stronglyConnected`: per-round strong connectivity
    /// completes within `n - 1` rounds.
    #[test]
    fn strongly_connected_rounds_complete_within_n_minus_one(
        rounds in proptest::collection::vec(
            arb_influence(N).prop_filter("strongly connected", Influence::is_strongly_connected), N - 1),
    ) {
        prop_assert!(
            Influence::horizon(N, &rounds).is_some_and(|h| h < N),
            "n - 1 strongly connected rounds complete"
        );
    }

    /// `complete_of_window`: a strongly connected union in every sliding
    /// window of `B` rounds completes within `(n - 1) B` rounds.
    #[test]
    fn windowed_rounds_complete_within_the_linear_ceiling(
        rounds in arb_windowed(N, 3, N - 1),
    ) {
        for k in 0..=rounds.len() - 3 {
            prop_assert!(
                rounds[k..k + 3]
                    .iter()
                    .any(Influence::is_strongly_connected),
                "every window holds a strongly connected round"
            );
        }
        prop_assert!(
            Influence::horizon(N, &rounds).is_some_and(|h| h <= (N - 1) * 3),
            "the windowed sequence completes within (n - 1) B"
        );
    }

    /// `stepWord_eq_run_masked`, `stepWord_maskGraph`: a permutation word is
    /// one masked graph per firing, each swept by any coverage order.
    #[test]
    fn a_word_folds_into_masked_graphs(
        graph in arb_influence(N), word in arb_permutation(N), sweep in arb_permutation(N),
    ) {
        let seeds = singleton_seeds(N);
        let direct = run(&[(graph, word.clone())], &seeds);
        let folded: Vec<(Influence, Vec<usize>)> = word
            .iter()
            .map(|&i| (graph.masked(i).expect("in range"), sweep.clone()))
            .collect();
        prop_assert_eq!(run(&folded, &seeds), direct, "the fold is exact at firing granularity");
    }

    /// `meet_agree_iff_complete`: the meet exchange agrees at the global
    /// meet exactly when the product is complete, with the strict pair
    /// reversed: bottom at the missing source, high elsewhere.
    #[test]
    fn the_meet_dual_agrees_exactly_when_complete(
        rounds in proptest::collection::vec(arb_influence(N), 0..5),
        words in proptest::collection::vec(arb_permutation(N), 5),
    ) {
        let product = Influence::product(N, &rounds).expect("counts agree");
        for u in 0..N {
            let mut seed: Vec<VersionVector> = (0..N).map(|_| high()).collect();
            seed[u] = VersionVector::new();
            let mut state = seed.clone();
            for (g, w) in rounds.iter().zip(&words) {
                fire_word_meet(g, &mut state, w);
            }
            for (v, held) in state.iter().enumerate() {
                prop_assert!(
                    !product.reads(v, u) || *held == VersionVector::new(),
                    "a related target reaches the global meet"
                );
            }
            let suppressed = suppress(&rounds, u);
            let mut state = seed;
            for (g, w) in &suppressed {
                fire_word_meet(g, &mut state, w);
            }
            for (v, held) in state.iter().enumerate() {
                prop_assert_eq!(
                    *held == VersionVector::new(),
                    product.reads(v, u),
                    "under suppression the target holds the meet exactly when related"
                );
            }
        }
    }
}

/// `cycle3_closure`, `path3_forward_reverse`: static closure is not the
/// one-hop relation, and the order decides which relation a round realizes.
#[test]
fn test_the_three_cycle_and_the_path_separate_the_three_relations() {
    let mut cycle = Influence::identity(3).expect("in range");
    for (u, v) in [(0, 1), (1, 2), (2, 0)] {
        assert!(cycle.connect(v, u), "in range");
    }
    assert!(
        Influence::product(3, &[cycle, cycle])
            .expect("counts agree")
            .is_complete(),
        "the static closure is complete"
    );
    let seeds = singleton_seeds(3);
    let state = run(&[(cycle, alloc::vec![2, 1, 0])], &seeds);
    assert_eq!(
        state
            .iter()
            .map(|v| (v.get(0), v.get(1), v.get(2)))
            .collect::<Vec<_>>(),
        alloc::vec![(1, 1, 1), (1, 1, 0), (0, 1, 1)],
        "the reverse sweep leaves 2 without the seed of 0"
    );
    let mut path = Influence::identity(3).expect("in range");
    for (u, v) in [(0, 1), (1, 2)] {
        assert!(path.connect(v, u), "in range");
    }
    let forward = run(&[(path, alloc::vec![0, 1, 2])], &seeds);
    let reverse = run(&[(path, alloc::vec![2, 1, 0])], &seeds);
    assert_eq!(forward[2].get(0), 1, "the forward sweep cascades 0 into 2");
    assert_eq!(
        reverse[2].get(0),
        0,
        "the reverse sweep realizes one hop only"
    );
    assert_eq!(reverse[2].get(1), 1, "and the one hop arrives");
}

/// `union_no_bound`, `delayed_not_complete`, `prefixProduct_delayed_complete`:
/// a strongly connected static union bounds nothing, and tail connectivity
/// gives no uniform horizon.
#[test]
fn test_the_union_and_the_tail_give_no_bound() {
    let edge = |u: usize, v: usize| {
        let mut g = Influence::identity(3).expect("in range");
        assert!(g.connect(v, u), "in range");
        g
    };
    let rounds = [edge(1, 2), edge(0, 1), edge(2, 0)];
    assert!(
        !Influence::product(3, &rounds)
            .expect("counts agree")
            .is_complete(),
        "the temporal product of the wrong order is not complete"
    );
    assert!(
        Influence::product(3, &[rounds, rounds].concat())
            .expect("counts agree")
            .is_complete(),
        "the same rounds played twice complete"
    );
    let mut static_union = Influence::identity(3).expect("in range");
    for (u, v) in [(1, 2), (0, 1), (2, 0)] {
        assert!(static_union.connect(v, u), "in range");
    }
    assert!(
        Influence::product(3, &[static_union, static_union])
            .expect("counts agree")
            .is_complete(),
        "the static union is strongly connected"
    );
    let mut padded = rounds.to_vec();
    padded.extend(core::iter::repeat_n(
        Influence::identity(3).expect("in range"),
        4,
    ));
    assert_eq!(
        Influence::horizon(3, &padded),
        None,
        "no prefix of the padded sequence is complete"
    );
    let state = run(&suppress(&padded, 0), &pair_seed(3, 0));
    assert_eq!(state[2].get(MARK), 0, "the seed of 0 never reaches 2");

    for delay in [0usize, 1, 5] {
        let mut delayed = alloc::vec![Influence::identity(2).expect("in range"); delay];
        delayed.push(Influence::complete(2).expect("in range"));
        assert_eq!(
            Influence::horizon(2, &delayed),
            Some(delay + 1),
            "the delayed pair agrees exactly one round after the delay"
        );
    }
}

/// `collector_order_gap`: a favourable order agrees in one round; against
/// every order the fixed graph needs `n - 1`.
#[test]
fn test_the_collector_chain_has_a_linear_order_gap() {
    let n = 5;
    let mut collector = Influence::identity(n).expect("in range");
    for j in 1..n {
        assert!(collector.connect(0, j), "in range");
        assert!(collector.connect(j, j - 1), "in range");
    }
    let seeds = singleton_seeds(n);
    let forward: Vec<usize> = (0..n).collect();
    assert!(
        diagonal(&run(&[(collector, forward)], &seeds)),
        "the forward order agrees in one round"
    );
    assert_eq!(
        Influence::horizon(n, &alloc::vec![collector; n]),
        Some(n - 1),
        "against every order the collector chain needs n - 1 rounds"
    );
    let reverse: Vec<usize> = (0..n).rev().collect();
    let mut state = pair_seed(n, n - 1);
    for round in 1..n {
        fire_word(&collector, &mut state, &reverse);
        let high: Vec<usize> = (0..n).filter(|&v| state[v].get(MARK) == 1).collect();
        let expected: Vec<usize> = (0..round).chain(core::iter::once(n - 1)).collect();
        assert_eq!(
            high, expected,
            "the reverse order grows the high set by one station a round"
        );
    }
}

/// `stars_not_complete`, `interleave_stars_not_complete`, `star4_bounds`:
/// fresh-centred stars attain `n - 1` and, padded, `(n - 1) B`.
#[test]
fn test_stars_attain_the_ceilings() {
    for n in 2..=6 {
        let stars: Vec<Influence> = (1..n).map(|c| star(n, c)).collect();
        assert!(
            stars.iter().all(Influence::is_strongly_connected),
            "every star is strongly connected"
        );
        assert_eq!(
            Influence::horizon(n, &stars),
            Some(n - 1),
            "n - 1 stars complete, no fewer"
        );
        for period in 1..=3 {
            let mut padded = Vec::new();
            for s in &stars {
                padded.extend(core::iter::repeat_n(
                    Influence::identity(n).expect("in range"),
                    period - 1,
                ));
                padded.push(*s);
            }
            assert_eq!(
                Influence::horizon(n, &padded),
                Some((n - 1) * period),
                "padding multiplies the horizon by the period"
            );
            let seeds = pair_seed(n, 0);
            let state = run(&suppress(&padded[..padded.len() - 1], 0), &seeds);
            assert!(
                !diagonal(&state),
                "one round short, the centre-last order keeps a station low"
            );
        }
    }
}
