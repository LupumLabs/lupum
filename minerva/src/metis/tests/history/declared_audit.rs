//! Declared-set audit (S827).
//!
//! `proofs/MinervaOrder/MinervaOrder/DeclaredSet.lean` owns the theorems at
//! arbitrary size: over a finite labelled set of reflexive influence graphs,
//! some word has a complete product exactly when the static union is
//! strongly connected, and then a word of at most `2 n - 2` letters
//! completes, the one-arc cycle family attaining the bound; a uniform
//! horizon over every infinite word exists exactly when every member is
//! strongly connected, and its exact value is a one-player game on reach
//! sets, one set per source, with fuel `n - 1`; recurrence of every letter
//! in every window of `B` rounds with a strongly connected union completes
//! within `(n - 1) B`, and within `n B - 1` from an arbitrary phase of
//! aligned blocks; every fair word eventually completes exactly when the
//! union is strongly connected, with a uniform deadline exactly when every
//! member is; the set-cover carrier's exponent is the least cover plus one.
//! This suite is the bounded audit over the shipped [`Influence`]
//! operations `post`, `union_all`, and `is_strongly_connected`:
//!
//! * `post` iterated from a singleton is the column of the product, so the
//!   sequence horizon is the largest per-source fill time;
//! * `is_strongly_connected` is the closure test, and `union_all` folds the
//!   pairwise union;
//! * primitivity: a strongly connected union admits a complete word of at
//!   most `2 n - 2` letters, and no union that is not strongly connected
//!   admits any; the cycle-arc family's shortest complete word has exactly
//!   `2 n - 2` letters;
//! * arbitrary switching: with every member strongly connected, the
//!   reach-set game value bounds every word, some word attains it, and it is
//!   at most `n - 1`; a member that is not strongly connected never completes
//!   on its own;
//! * recurrence: periodic words over a strongly connected union complete
//!   within `(n - 1) B`, and for `B >= 2` the chain-and-return family
//!   attains `(n - 1) B` from a boundary and `n B - 1` from the worst phase,
//!   with no strongly connected member; reaching the boundary ceiling forces
//!   one source's reach rank to stay at `i + 1` throughout block `i`, with one
//!   fixed growth label and every other label fixing the proper prefixes;
//! * fair recurrence: the two-station carrier delays completion by any
//!   finite amount, and the singleton cycle keeps the uniform `n - 1`;
//! * the report's carriers: the singleton cycle below the window bound, the
//!   chain family at it, and set cover.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use crate::metis::Influence;
use crate::metis::tests::history::influence_support::{arb_influence, graph};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use proptest::prelude::*;

fn full(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// Every word of length `len` over `letters` letters, as index lists.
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

fn product_of(n: usize, set: &[Influence], word: &[usize]) -> Influence {
    let rounds: Vec<Influence> = word.iter().map(|&a| set[a]).collect();
    Influence::product(n, &rounds).expect("counts agree")
}

/// The least length of a complete word over `set`, searched up to `max`.
fn exponent(n: usize, set: &[Influence], max: usize) -> Option<usize> {
    (0..=max).find(|&len| words(set.len(), len).any(|w| product_of(n, set, &w).is_complete()))
}

/// The reach-set game: the worst first fill time from `sources`, memoized.
fn game(n: usize, set: &[Influence], sources: u64, memo: &mut BTreeMap<u64, usize>) -> usize {
    if sources == full(n) {
        return 0;
    }
    if let Some(&h) = memo.get(&sources) {
        return h;
    }
    let worst = set
        .iter()
        .map(|g| {
            let next = g.post(sources);
            assert_ne!(
                next, sources,
                "a strongly connected round grows a proper set"
            );
            game(n, set, next, memo)
        })
        .max()
        .expect("nonempty set");
    let _previous = memo.insert(sources, 1 + worst);
    1 + worst
}

/// The first prefix length after which `sources` fills under `rounds`.
fn fill_time(n: usize, rounds: &[Influence], mut sources: u64) -> Option<usize> {
    for (t, g) in rounds.iter().enumerate() {
        if sources == full(n) {
            return Some(t);
        }
        sources = g.post(sources);
    }
    (sources == full(n)).then_some(rounds.len())
}

fn cycle_arc(n: usize, i: usize) -> Influence {
    graph(n, &[(i, (i + 1) % n)])
}

fn chain(n: usize) -> Influence {
    let edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
    graph(n, &edges)
}

fn back(n: usize) -> Influence {
    graph(n, &[(n - 1, 0)])
}

/// `(G^{B-1} F)` repeated `blocks` times.
fn chain_word(n: usize, period: usize, blocks: usize) -> Vec<Influence> {
    let mut out = Vec::new();
    for _ in 0..blocks {
        out.extend(core::iter::repeat_n(back(n), period - 1));
        out.push(chain(n));
    }
    out
}

const N: usize = 5;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// `mem_iterImage`, `iSup_finset_sup_comm`: the reach set iterated by
    /// `post` from a singleton is the product's column, and the sequence
    /// horizon is the largest per-source fill time.
    #[test]
    fn post_iterates_the_column_and_the_horizon_is_the_largest_fill_time(
        rounds in proptest::collection::vec(arb_influence(N), 0..6),
    ) {
        for p in 0..N {
            let mut sources = 1u64 << p;
            for r in 0..=rounds.len() {
                let column = Influence::product(N, &rounds[..r]).expect("counts agree").reach(p);
                prop_assert_eq!(sources, column, "the iterated reach set is the column");
                if r < rounds.len() {
                    sources = rounds[r].post(sources);
                }
            }
        }
        let horizon = Influence::horizon(N, &rounds);
        let largest = (0..N)
            .map(|p| fill_time(N, &rounds, 1 << p))
            .try_fold(0, |acc, t| t.map(|b| acc.max(b)));
        prop_assert_eq!(horizon, largest, "the horizon is the largest fill time");
    }

    /// `primitive_iff_unionSC`, `exists_complete_word`,
    /// `not_complete_of_not_unionSC`: a strongly connected union admits a
    /// complete word of at most `2 n - 2` letters, and no other union admits
    /// any word at all.
    #[test]
    fn primitivity_is_strong_connectivity_of_the_union(
        set in proptest::collection::vec(arb_influence(4), 1..4),
    ) {
        let union = Influence::union_all(4, &set).expect("counts agree");
        let shortest = exponent(4, &set, 2 * 4 - 2);
        prop_assert_eq!(
            union.is_strongly_connected(),
            shortest.is_some(),
            "some word within 2 n - 2 completes exactly when the union is strongly connected"
        );
        if !union.is_strongly_connected() {
            for len in 0..=8 {
                prop_assert!(
                    words(set.len(), len).all(|w| !product_of(4, &set, &w).is_complete()),
                    "no word completes without a strongly connected union"
                );
            }
        }
    }

    /// `uniform_iff_all_sc`, `game_fills`, `game_attained`,
    /// `switchingHorizon_le`: with every member strongly connected, every
    /// word completes within the reach-set game value, some word does not
    /// complete one round earlier, and the value is at most `n - 1`.
    #[test]
    fn the_switching_horizon_is_the_reach_set_game_value(
        set in proptest::collection::vec(
            arb_influence(N).prop_filter("strongly connected", Influence::is_strongly_connected),
            1..4,
        ),
    ) {
        let mut memo = BTreeMap::new();
        let horizon = (0..N).map(|p| game(N, &set, 1 << p, &mut memo)).max().expect("stations");
        prop_assert!(horizon < N, "the game value is at most n - 1");
        prop_assert!(
            words(set.len(), horizon).all(|w| product_of(N, &set, &w).is_complete()),
            "every word of the horizon's length completes"
        );
        if horizon > 0 {
            prop_assert!(
                words(set.len(), horizon - 1).any(|w| !product_of(N, &set, &w).is_complete()),
                "some word one round short does not complete"
            );
        }
    }

    /// `uniform_iff_all_sc`: a member that is not strongly connected never
    /// completes on its own, however long the constant word.
    #[test]
    fn a_member_that_is_not_strongly_connected_delays_forever(
        set in proptest::collection::vec(arb_influence(N), 1..4),
    ) {
        for g in set.iter().filter(|g| !g.is_strongly_connected()) {
            prop_assert_eq!(
                Influence::horizon(N, &alloc::vec![*g; 2 * N]),
                None,
                "the constant word over the member never completes"
            );
        }
    }

    /// `sliding_complete`: a periodic word whose period carries every letter
    /// is sliding-recurrent; with a strongly connected union it completes
    /// within `(n - 1) B`.
    #[test]
    fn periodic_recurrence_completes_within_the_linear_ceiling(
        set in proptest::collection::vec(arb_influence(N), 1..4)
            .prop_filter("strongly connected union", |set| {
                Influence::union_all(N, set).expect("counts agree").is_strongly_connected()
            }),
        order in Just(()).prop_perturb(|(), mut rng| {
            let mut w: Vec<usize> = (0..3).collect();
            for k in (1..3).rev() {
                let j = usize::try_from(rng.next_u32()).expect("fits") % (k + 1);
                w.swap(k, j);
            }
            w
        }),
    ) {
        let period = 3;
        let block: Vec<Influence> = order.iter().map(|&k| set[k % set.len()]).collect();
        let mut rounds = Vec::new();
        for _ in 0..N {
            rounds.extend(block.iter().copied());
        }
        for k in 0..=rounds.len() - period {
            for g in &set {
                prop_assert!(rounds[k..k + period].contains(g), "every window carries every letter");
            }
        }
        prop_assert!(
            Influence::horizon(N, &rounds).is_some_and(|h| h <= (N - 1) * period),
            "the recurrent word completes within (n - 1) B"
        );
    }
}

/// `exponent_cycleArc`: the one-arc cycle family's shortest complete word
/// has exactly `2 n - 2` letters, at every station count checked.
#[test]
fn test_the_cycle_arc_family_attains_two_n_minus_two() {
    for n in 2..=5 {
        let set: Vec<Influence> = (0..n).map(|i| cycle_arc(n, i)).collect();
        assert!(
            Influence::union_all(n, &set)
                .expect("counts agree")
                .is_strongly_connected(),
            "the union is the cycle"
        );
        assert!(
            set.iter().all(|g| !g.is_strongly_connected()),
            "no single arc is strongly connected"
        );
        assert_eq!(
            exponent(n, &set, 2 * n - 2),
            Some(2 * n - 2),
            "the exponent is 2 n - 2"
        );
        let word: Vec<usize> = (0..n - 1)
            .chain(core::iter::once(n - 1))
            .chain(0..n - 2)
            .collect();
        assert!(
            product_of(n, &set, &word).is_complete(),
            "gather along the chain, then broadcast"
        );
    }
}

/// `cycle4_lowers_window_bound`, `chain4_attains_window_bound`,
/// `sliding_ceiling_rank`, `sliding_ceiling_chain`, `sliding_complete`,
/// `aligned_complete`: the singleton cycle sits at `n - 1`, below
/// `(n - 1) B`; the chain-and-return family attains `(n - 1) B` from a
/// boundary with the forced fixed-label chain and `n B - 1` from the worst
/// aligned phase, with no strongly connected member.
#[test]
fn test_the_set_can_lower_or_attain_the_window_bound() {
    for n in 2..=6 {
        let cycle = graph(n, &(0..n).map(|i| (i, (i + 1) % n)).collect::<Vec<_>>());
        assert!(
            cycle.is_strongly_connected(),
            "the cycle is strongly connected"
        );
        assert_eq!(
            Influence::horizon(n, &alloc::vec![cycle; n]),
            Some(n - 1),
            "the singleton cycle needs n - 1 rounds under its only word"
        );
        for period in 2..=3 {
            assert!(
                !chain(n).is_strongly_connected(),
                "the chain is not connected"
            );
            assert!(
                !back(n).is_strongly_connected(),
                "the return arc is not connected"
            );
            assert!(
                Influence::union_all(n, &[chain(n), back(n)])
                    .expect("counts agree")
                    .is_strongly_connected(),
                "chain and return union to the cycle"
            );
            let rounds = chain_word(n, period, n);
            let ceiling = (n - 1) * period;
            assert_eq!(
                Influence::horizon(n, &rounds),
                Some((n - 1) * period),
                "from a block boundary the chain word needs (n - 1) B rounds"
            );
            let source = (0..n)
                .find(|&p| fill_time(n, &rounds, 1 << p) == Some(ceiling))
                .expect("the horizon is attained by a source");
            for i in 0..n {
                let reach = rounds[..i * period]
                    .iter()
                    .fold(1 << source, |seen, graph| graph.post(seen));
                assert_eq!(
                    reach.count_ones() as usize,
                    i + 1,
                    "a ceiling witness gains exactly one station per block"
                );
            }
            for i in 0..n - 1 {
                let boundary = rounds[..i * period]
                    .iter()
                    .fold(1 << source, |seen, graph| graph.post(seen));
                let next_boundary = rounds[..(i + 1) * period]
                    .iter()
                    .fold(1 << source, |seen, graph| graph.post(seen));
                assert_eq!(
                    chain(n).post(boundary),
                    next_boundary,
                    "one fixed label advances every proper chain prefix"
                );
                assert_eq!(
                    back(n).post(boundary),
                    boundary,
                    "every other label fixes every proper chain prefix"
                );
                for j in 0..period {
                    let reach = rounds[..i * period + j]
                        .iter()
                        .fold(1 << source, |seen, graph| graph.post(seen));
                    assert_eq!(
                        reach.count_ones() as usize,
                        i + 1,
                        "a ceiling witness has the forced slow reach rank"
                    );
                }
            }
            let mut phased = Vec::new();
            phased.extend(core::iter::repeat_n(back(n), period - 1));
            phased.extend(chain_word(n, period, n));
            assert_eq!(
                Influence::horizon(n, &phased),
                Some(n * period - 1),
                "seeded after the block's chain, the word needs n B - 1 rounds"
            );
        }
    }
}

/// `fair_uniform_iff_all_sc`, `fair_horizon_exact`: the two-station carrier
/// completes exactly one round after any finite delay, so no uniform fair
/// deadline exists when a member is not strongly connected; the singleton
/// cycle keeps its deadline of `n - 1`.
#[test]
fn test_fair_recurrence_separates_eventuality_from_a_deadline() {
    let forward = graph(2, &[(0, 1)]);
    let backward = graph(2, &[(1, 0)]);
    assert!(
        !forward.is_strongly_connected() && !backward.is_strongly_connected(),
        "neither arc is connected"
    );
    assert!(
        Influence::union_all(2, &[forward, backward])
            .expect("counts agree")
            .is_strongly_connected(),
        "together they are the two-cycle"
    );
    for delay in 1..=6 {
        let mut word = alloc::vec![forward; delay];
        for _ in 0..3 {
            word.push(backward);
            word.push(forward);
        }
        assert_eq!(
            Influence::horizon(2, &word),
            Some(delay + 1),
            "the fair word completes one round after the delay"
        );
    }
    for n in 2..=6 {
        let cycle = graph(n, &(0..n).map(|i| (i, (i + 1) % n)).collect::<Vec<_>>());
        let mut memo = BTreeMap::new();
        assert_eq!(
            (0..n).map(|p| game(n, &[cycle], 1 << p, &mut memo)).max(),
            Some(n - 1),
            "the singleton cycle's game value is n - 1"
        );
    }
}

/// `setCover_exponent`: the set-cover carrier's exponent is the least cover
/// plus one.
#[test]
fn test_set_cover_prices_the_exponent() {
    let root = 3;
    let set = [
        graph(4, &[(0, root), (1, root)]),
        graph(4, &[(1, root), (2, root)]),
        graph(4, &[(2, root)]),
        graph(4, &[(root, 0), (root, 1), (root, 2)]),
    ];
    assert!(
        Influence::union_all(4, &set)
            .expect("counts agree")
            .is_strongly_connected(),
        "the union is strongly connected"
    );
    assert_eq!(
        exponent(4, &set, 6),
        Some(3),
        "two covering letters and the broadcast"
    );
    assert!(
        product_of(4, &set, &[0, 1, 3]).is_complete(),
        "the least cover then the broadcast completes"
    );
}
