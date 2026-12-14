//! Canonical-word audit (S823 intake; intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/CanonicalWords.lean` owns the
//! theorems at arbitrary size: between two basic words over one
//! executed set the least path length is the number of pairs they
//! order oppositely; the greedy word is the lexicographically least
//! basic word over its support; every non-target word has a
//! target-lowering step and every maximal lowering chain ends at the
//! target after exactly the pair count; classes of the swap relation
//! are supports, so committing to the canonical word is sound; and every
//! basic word other than the target has a universal pivot that closes
//! with each other lowering swap by one square or one hexagon, so the
//! square-hexagon complex of every spanned support is simply connected.
//! This suite is the bounded audit over explicit bitmask families:
//!
//! * exhaustive over every antimatroid on at most four elements and
//!   every feasible support: breadth-first distance equals the
//!   inversion count, the greedy word is the lexicographic minimum,
//!   lowering steps exist off the target, lowering chains price
//!   themselves, and classes are supports;
//! * exhaustive over the same families: the commuting squares and
//!   braid hexagons span the cycle space of the swap graph over the
//!   two-element field, and the four-element antichain has the
//!   vertex, edge, and face counts of a two-sphere;
//! * exhaustive over the same families, every support, and every
//!   ordered pair of basic words: the universal pivot is a legal
//!   lowering swap and closes with each other lowering swap by one
//!   admissible square or hexagon; 48 overlapping pairs of lowering
//!   swaps span no admissible hexagon, all on active carriers of width
//!   four;
//! * sampled partial orders on five elements: the same metric,
//!   canonical, chain, and cycle-space facts on their linear
//!   extensions;
//! * the countermodels beyond antimatroids: the exclusive-or
//!   guard splits one support into two components, the three-action
//!   endpoint filter forces a detour of four against a pair count of
//!   two, and the four-action endpoint filter is a chordless
//!   ten-cycle;
//! * the three-element antimatroid whose word set is isometric to the
//!   permutohedron and not convex in it;
//! * the four-letter family in which two lowering swaps out of `dcba`
//!   lie in no admissible hexagon, and each closes with the pivot;
//! * the poset "c before a", in which a lexical local-swap rule has two
//!   irreducible words, while target-first lowering reaches the
//!   canonical word.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::family_audit::{Family, arb_partial_order};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::vec::Vec;
use proptest::prelude::*;

type Word = Vec<u32>;

/// The indices set in `mask`.
fn bits(mask: u32) -> impl Iterator<Item = u32> {
    (0..u32::BITS).filter(move |&i| mask & (1 << i) != 0)
}

fn full(width: u32) -> u32 {
    (1u32 << width) - 1
}

/// Every antimatroid on `width` elements: rooted, accessible, union-closed.
fn antimatroids(width: u32) -> Vec<Family> {
    let masks = 1u32 << width;
    (0..1u64 << masks)
        .filter(|code| code & 1 == 1)
        .map(|code| Family::new(width, (0..masks).filter(|&m| code & (1u64 << m) != 0)))
        .filter(Family::is_antimatroid)
        .collect()
}

/// The basic words over a support: orderings whose every prefix set is
/// feasible (`FiberConnectivity.Basic`).
fn basic_words(family: &Family, support: u32) -> Vec<Word> {
    fn extend(family: &Family, support: u32, prefix: &mut Word, set: u32, out: &mut Vec<Word>) {
        if set == support {
            out.push(prefix.clone());
            return;
        }
        for x in bits(support & !set) {
            if family.contains(set | (1 << x)) {
                prefix.push(x);
                extend(family, support, prefix, set | (1 << x), out);
                let _ = prefix.pop();
            }
        }
    }
    let mut out = Vec::new();
    if support == 0 {
        out.push(Vec::new());
    } else {
        extend(family, support, &mut Vec::new(), 0, &mut out);
    }
    out
}

/// The pairs two words order oppositely (`CanonicalWords.inversions`).
fn inversions(u: &[u32], t: &[u32]) -> usize {
    let rank = |x: u32| t.iter().position(|&y| y == x).expect("the same support");
    (0..u.len())
        .flat_map(|i| (i + 1..u.len()).map(move |j| (i, j)))
        .filter(|&(i, j)| rank(u[i]) > rank(u[j]))
        .count()
}

/// The adjacent transpositions of a word (`CanonicalWords.adjSwaps`).
fn adj_swaps(w: &[u32]) -> Vec<Word> {
    (0..w.len().saturating_sub(1))
        .map(|i| {
            let mut v = w.to_vec();
            v.swap(i, i + 1);
            v
        })
        .collect()
}

/// The greedy word: the least feasible continuation at every step
/// (`CanonicalWords.canon`).
fn greedy(family: &Family, support: u32) -> Word {
    let mut set = 0;
    let mut out = Vec::new();
    while set != support {
        let x = bits(support & !set)
            .find(|&x| family.contains(set | (1 << x)))
            .expect("a spanned support has a continuation");
        out.push(x);
        set |= 1 << x;
    }
    out
}

/// The swap graph on a word set: indices, adjacency, and the edge list.
struct Graph {
    index: BTreeMap<Word, usize>,
    words: Vec<Word>,
    adjacent: Vec<Vec<usize>>,
}

impl Graph {
    fn new(words: Vec<Word>) -> Self {
        let index: BTreeMap<Word, usize> = words
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, w)| (w, i))
            .collect();
        let adjacent = words
            .iter()
            .map(|w| {
                adj_swaps(w)
                    .into_iter()
                    .filter_map(|v| index.get(&v).copied())
                    .collect()
            })
            .collect();
        Self {
            index,
            words,
            adjacent,
        }
    }

    fn distances(&self, source: usize) -> Vec<Option<usize>> {
        let mut dist = alloc::vec![None; self.words.len()];
        dist[source] = Some(0);
        let mut queue = VecDeque::from([source]);
        while let Some(u) = queue.pop_front() {
            let d = dist[u].expect("queued vertices are reached");
            for &v in &self.adjacent[u] {
                if dist[v].is_none() {
                    dist[v] = Some(d + 1);
                    queue.push_back(v);
                }
            }
        }
        dist
    }

    fn edges(&self) -> Vec<(usize, usize)> {
        (0..self.words.len())
            .flat_map(|u| {
                self.adjacent[u]
                    .iter()
                    .filter(move |&&v| u < v)
                    .map(move |&v| (u, v))
            })
            .collect()
    }

    /// Whether one lowering step toward `target` leaves `w`
    /// (`CanonicalWords.exists_dec_step`).
    fn lowering_step(&self, w: usize, target: &[u32]) -> Option<usize> {
        let d = inversions(&self.words[w], target);
        self.adjacent[w]
            .iter()
            .copied()
            .find(|&v| inversions(&self.words[v], target) + 1 == d)
    }
}

/// Bit rows over the two-element field.
#[derive(Clone, PartialEq, Eq)]
struct Row(Vec<u64>);

impl Row {
    fn zero(bits: usize) -> Self {
        Self(alloc::vec![0; bits.div_ceil(64)])
    }

    fn set(&mut self, i: usize) {
        self.0[i / 64] ^= 1 << (i % 64);
    }

    fn leading(&self) -> Option<usize> {
        self.0
            .iter()
            .enumerate()
            .find(|&(_, &w)| w != 0)
            .map(|(k, &w)| k * 64 + w.trailing_zeros() as usize)
    }

    fn add(&mut self, other: &Self) {
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a ^= b;
        }
    }
}

/// The rank of a family of rows over the two-element field.
fn rank(rows: &[Row]) -> usize {
    let mut basis: Vec<Row> = Vec::new();
    for row in rows {
        let mut r = row.clone();
        for b in &basis {
            if b.leading().is_some() && b.leading() == r.leading() {
                r.add(b);
            }
        }
        if r.leading().is_some() {
            basis.push(r);
            basis.sort_by_key(Row::leading);
        }
    }
    basis.len()
}

/// The six orders of a triple, as positions into it, in the cycle order of
/// its braid hexagon: consecutive orders differ by one adjacent swap.
const HEXAGON: [[usize; 3]; 6] = [
    [0, 1, 2],
    [1, 0, 2],
    [1, 2, 0],
    [2, 1, 0],
    [2, 0, 1],
    [0, 2, 1],
];

/// The declared cells of a swap graph as edge sets, each once: commuting
/// squares and braid hexagons whose every vertex is present, read from
/// their vertex with the pairs in increasing order (`CanonicalWords.Cell`).
fn cells(graph: &Graph) -> (Vec<Row>, usize, usize) {
    let edges = graph.edges();
    let edge_index: BTreeMap<(usize, usize), usize> =
        edges.iter().enumerate().map(|(k, &e)| (e, k)).collect();
    let edge = |u: usize, v: usize| edge_index[&(u.min(v), u.max(v))];
    let mut rows = Vec::new();
    let mut squares = 0;
    let mut hexagons = 0;
    for w in &graph.words {
        let n = w.len();
        for i in 0..n.saturating_sub(1) {
            for j in i + 2..n.saturating_sub(1) {
                let mut wi = w.clone();
                wi.swap(i, i + 1);
                let mut wj = w.clone();
                wj.swap(j, j + 1);
                let mut wij = wi.clone();
                wij.swap(j, j + 1);
                if w[i] > w[i + 1] || w[j] > w[j + 1] {
                    continue;
                }
                if let (Some(&a), Some(&b), Some(&c), Some(&d)) = (
                    graph.index.get(w),
                    graph.index.get(&wi),
                    graph.index.get(&wj),
                    graph.index.get(&wij),
                ) {
                    let mut row = Row::zero(edges.len());
                    for e in [edge(a, b), edge(b, d), edge(a, c), edge(c, d)] {
                        row.set(e);
                    }
                    rows.push(row);
                    squares += 1;
                }
            }
        }
        for i in 0..n.saturating_sub(2) {
            let block = [w[i], w[i + 1], w[i + 2]];
            let cycle: Vec<Option<usize>> = HEXAGON
                .iter()
                .map(|o| {
                    let mut v = w.clone();
                    for (k, &ok) in o.iter().enumerate() {
                        v[i + k] = block[ok];
                    }
                    graph.index.get(&v).copied()
                })
                .collect();
            if cycle.iter().all(Option::is_some) && block[0] < block[1] && block[1] < block[2] {
                let ids: Vec<usize> = cycle.into_iter().flatten().collect();
                let mut row = Row::zero(edges.len());
                for k in 0..6 {
                    row.set(edge(ids[k], ids[(k + 1) % 6]));
                }
                rows.push(row);
                hexagons += 1;
            }
        }
    }
    (rows, squares, hexagons)
}

/// The audit of one word set against one target: metric, lowering
/// steps, chains, and the cycle space.
fn audit_words(words: Vec<Word>, canonical: &[u32]) {
    let graph = Graph::new(words);
    assert!(graph.index.contains_key(canonical));
    let target = graph.index[canonical];
    for u in 0..graph.words.len() {
        let dist = graph.distances(u);
        for (v, d) in dist.iter().enumerate() {
            assert_eq!(
                *d,
                Some(inversions(&graph.words[u], &graph.words[v])),
                "distance is the inversion count"
            );
        }
        let mut w = u;
        let mut steps = 0;
        while let Some(v) = graph.lowering_step(w, canonical) {
            w = v;
            steps += 1;
        }
        assert_eq!(w, target, "a lowering-normal word is the target");
        assert_eq!(
            steps,
            inversions(&graph.words[u], canonical),
            "chains price themselves"
        );
    }
    let lex_min = graph.words.iter().min().expect("a nonempty word set");
    assert_eq!(
        lex_min, canonical,
        "the greedy word is the lexicographic minimum"
    );
    let (rows, _, _) = cells(&graph);
    let edges = graph.edges().len();
    assert_eq!(
        rank(&rows),
        edges + 1 - graph.words.len(),
        "squares and hexagons span the cycle space"
    );
}

const A: u32 = 0;
const B: u32 = 1;
const C: u32 = 2;
const D: u32 = 3;

/// `dist_eq_inversions`, `canon_lex_least`, `exists_dec_step`,
/// `DecPath.complete`, `connected_iff_canon_eq`, and the square-hexagon
/// cycle space, exhaustively over every antimatroid on at most four
/// elements.
#[test]
fn test_every_small_antimatroid_has_the_exact_metric_and_canonical_word() {
    let mut families = 0;
    for width in 1..=4 {
        for family in antimatroids(width) {
            families += 1;
            let mut all_words: Vec<Word> = Vec::new();
            for &support in &family.members {
                let words = basic_words(&family, support);
                assert!(
                    !words.is_empty(),
                    "every feasible set of an antimatroid is spanned"
                );
                audit_words(words.clone(), &greedy(&family, support));
                all_words.extend(words);
            }
            let graph = Graph::new(all_words);
            for u in 0..graph.words.len() {
                let dist = graph.distances(u);
                for (v, d) in dist.iter().enumerate() {
                    let su = graph.words[u].iter().fold(0, |acc, &x| acc | (1 << x));
                    let sv = graph.words[v].iter().fold(0, |acc, &x| acc | (1 << x));
                    assert_eq!(
                        d.is_some(),
                        greedy(&family, su) == greedy(&family, sv),
                        "joined exactly when the canonical words agree"
                    );
                }
            }
        }
    }
    assert!(
        families > 100,
        "the enumeration is not degenerate: {families}"
    );
}

/// The four-element antichain: 24 words, 36 edges, 6 squares, 8
/// hexagons, Euler characteristic 2, the boundary of the
/// three-dimensional permutohedron.
#[test]
fn test_the_four_antichain_is_a_sphere() {
    let family = Family::subsets(4, |_| true);
    let graph = Graph::new(basic_words(&family, full(4)));
    let (rows, squares, hexagons) = cells(&graph);
    assert_eq!(
        (graph.words.len(), graph.edges().len(), squares, hexagons),
        (24, 36, 6, 8)
    );
    assert_eq!(24 + squares + hexagons, 36 + 2, "Euler characteristic two");
    assert_eq!(rank(&rows), 36 + 1 - 24);
}

/// the countermodels beyond antimatroids: `xorGate_words` two
/// components, `detour_row` and `detour_length`, `decagon_row`.
#[test]
fn test_the_countermodels_beyond_antimatroids() {
    // Exclusive-or reception: `c` legal exactly when one of `a`, `b` ran.
    let legal = |w: &[u32]| {
        let mut done = 0u32;
        w.iter().all(|&x| {
            let ok = x != C || (done & (1 << A) != 0) != (done & (1 << B) != 0);
            done |= 1 << x;
            ok
        })
    };
    let xor: Vec<Word> = basic_words(&Family::subsets(3, |_| true), full(3))
        .into_iter()
        .filter(|w| legal(w))
        .collect();
    assert_eq!(xor, alloc::vec![alloc::vec![A, C, B], alloc::vec![B, C, A]]);
    let graph = Graph::new(xor);
    assert!(
        graph.distances(0)[1].is_none(),
        "two components on one support"
    );

    // The three-action endpoint filter accepting every word but `bac`.
    let detour = Graph::new(alloc::vec![
        alloc::vec![A, B, C],
        alloc::vec![A, C, B],
        alloc::vec![C, A, B],
        alloc::vec![C, B, A],
        alloc::vec![B, C, A],
    ]);
    let bca = detour.index[&alloc::vec![B, C, A]];
    let abc = detour.index[&alloc::vec![A, B, C]];
    assert_eq!(detour.distances(bca)[abc], Some(4));
    assert_eq!(inversions(&[B, C, A], &[A, B, C]), 2);
    assert_eq!(
        detour.adjacent[bca],
        alloc::vec![detour.index[&alloc::vec![C, B, A]]]
    );

    // The four-action endpoint filter on ten words.
    let d = 3;
    let decagon = Graph::new(alloc::vec![
        alloc::vec![C, d, B, A],
        alloc::vec![d, C, B, A],
        alloc::vec![d, B, C, A],
        alloc::vec![B, d, C, A],
        alloc::vec![B, C, d, A],
        alloc::vec![B, C, A, d],
        alloc::vec![C, B, A, d],
        alloc::vec![C, A, B, d],
        alloc::vec![C, A, d, B],
        alloc::vec![C, d, A, B],
    ]);
    assert!(decagon.adjacent.iter().all(|n| n.len() == 2), "two-regular");
    let dist = decagon.distances(0);
    assert!(dist.iter().all(Option::is_some), "connected");
    assert_eq!(
        dist.iter().flatten().max(),
        Some(&5),
        "one cycle of length ten"
    );
    let (rows, squares, hexagons) = cells(&decagon);
    assert_eq!(
        (rows.len(), squares, hexagons),
        (0, 0, 0),
        "no square, no hexagon"
    );
}

/// `three_row` and `three_path`: isometric, not convex.
#[test]
fn test_the_three_element_antimatroid_is_isometric_and_not_convex() {
    let family = Family::subsets(3, |s| s != 1 << B);
    assert!(family.is_antimatroid());
    let words = basic_words(&family, full(3));
    assert_eq!(words.len(), 4);
    let graph = Graph::new(words);
    let abc = graph.index[&alloc::vec![A, B, C]];
    let cba = graph.index[&alloc::vec![C, B, A]];
    assert_eq!(graph.distances(abc)[cba], Some(3));
    assert_eq!(inversions(&[A, B, C], &[C, B, A]), 3);
    assert!(
        adj_swaps(&[A, B, C]).contains(&alloc::vec![B, A, C])
            && !graph.index.contains_key(&alloc::vec![B, A, C]),
        "the other geodesic leaves at its first step"
    );
    audit_words(graph.words, &greedy(&family, full(3)));
}

/// The word with the letters at `i` and `i + 1` exchanged.
fn swap_at(w: &[u32], i: usize) -> Word {
    let mut v = w.to_vec();
    v.swap(i, i + 1);
    v
}

/// Whether no letter repeats and every prefix set is feasible
/// (`FiberConnectivity.Basic`).
fn is_basic(family: &Family, w: &[u32]) -> bool {
    w.iter()
        .try_fold(0u32, |set, &x| {
            let next = set | (1 << x);
            (next != set && family.contains(next)).then_some(next)
        })
        .is_some()
}

/// The position of the universal pivot of `w` toward `t`, the first of the
/// two swapped letters (`CanonicalWords.pivot`): past the longest common
/// prefix, the target's next letter trades places with its predecessor in
/// `w`. `None` when the words agree.
fn pivot_index(w: &[u32], t: &[u32]) -> Option<usize> {
    let k = w.iter().zip(t).position(|(x, y)| x != y)?;
    let next = w.iter().position(|&x| x == t[k]).expect("the same support");
    Some(next - 1)
}

/// The positions of the legal adjacent swaps out of `w` that lower the
/// inversion count against `t` (`CanonicalWords.Dec`).
fn lowering_swaps(family: &Family, w: &[u32], t: &[u32]) -> Vec<usize> {
    let rank = |x: u32| t.iter().position(|&y| y == x).expect("the same support");
    (0..w.len().saturating_sub(1))
        .filter(|&i| rank(w[i]) > rank(w[i + 1]) && is_basic(family, &swap_at(w, i)))
        .collect()
}

/// Whether all six orders of the triple at `i` are basic: the braid hexagon
/// there is admissible (`CanonicalWords.BasicWord.Cell.hexagon`).
fn hexagon_admissible(family: &Family, w: &[u32], i: usize) -> bool {
    HEXAGON.iter().all(|order| {
        let mut v = w.to_vec();
        for (k, &o) in order.iter().enumerate() {
            v[i + k] = w[i + o];
        }
        is_basic(family, &v)
    })
}

/// `word_pivot` at one word and one distinct target: the pivot is a legal
/// lowering swap, no lowering swap sits immediately right of it, one
/// immediately left closes with it by an admissible hexagon, and one two or
/// more positions away by a square. Returns the number of overlapping pairs
/// of lowering swaps that span no admissible hexagon.
fn audit_pivot(family: &Family, w: &[u32], t: &[u32]) -> usize {
    let lowering = lowering_swaps(family, w, t);
    let pivot = pivot_index(w, t).expect("distinct words");
    assert!(lowering.contains(&pivot), "the pivot is legal and lowers");
    for &i in &lowering {
        assert_ne!(i, pivot + 1, "no lowering swap sits right of the pivot");
        if i + 1 == pivot {
            assert!(
                hexagon_admissible(family, w, i),
                "a lowering swap left of the pivot closes by a hexagon"
            );
        } else if i.abs_diff(pivot) >= 2 {
            assert!(
                is_basic(family, &swap_at(&swap_at(w, i), pivot)),
                "a distant lowering swap closes by a square"
            );
        }
    }
    lowering
        .windows(2)
        .filter(|pair| pair[0] + 1 == pair[1] && !hexagon_admissible(family, w, pair[0]))
        .count()
}

/// The pivot counts over the antimatroids of one active carrier width.
#[derive(Debug, Default, PartialEq, Eq)]
struct PivotTally {
    families: usize,
    pairs: usize,
    distinct: usize,
    unlinked: usize,
}

/// `word_pivot` and `basic_word_coherent` at carrier size, exhaustively over
/// every antimatroid on at most four elements, every feasible support, and
/// every ordered pair of basic words: the target is any basic word, not
/// only the canonical one. Overlapping lowering swaps may span no admissible
/// hexagon; that happens 48 times, all on active carriers of width four.
/// The active-carrier rows reproduce the exhaustive count
/// report.
#[test]
fn test_every_small_antimatroid_has_a_universal_pivot() {
    let mut tallies: [PivotTally; 4] = Default::default();
    let mut unlinked = 0;
    for (row, width) in (1..=4).enumerate() {
        for family in antimatroids(width) {
            let mut tally = PivotTally::default();
            for &support in &family.members {
                let words = basic_words(&family, support);
                for t in &words {
                    for w in &words {
                        tally.pairs += 1;
                        if w != t {
                            tally.distinct += 1;
                            tally.unlinked += audit_pivot(&family, w, t);
                        }
                    }
                }
            }
            unlinked += tally.unlinked;
            if family.carrier() == full(width) {
                let active = &mut tallies[row];
                active.families += 1;
                active.pairs += tally.pairs;
                active.distinct += tally.distinct;
                active.unlinked += tally.unlinked;
            }
        }
    }
    let expected = [
        (1, 2, 0, 0),
        (3, 13, 2, 0),
        (22, 310, 144, 0),
        (485, 41_149, 31_596, 48),
    ];
    for (tally, (families, pairs, distinct, overlaps)) in tallies.iter().zip(expected) {
        assert_eq!(
            tally,
            &PivotTally {
                families,
                pairs,
                distinct,
                unlinked: overlaps,
            }
        );
    }
    assert_eq!(unlinked, 48, "no further overlap off the active carriers");
}

/// `peak4_row`: the four-letter family of every subset but `b` and `bc`.
/// Against the target `abcd`, the swaps of `dc` and `cb` out of `dcba` both
/// lower the count and are legal, but the hexagon they span is not
/// admissible. The pivot trades `b` and `a`. It closes with the `dc` swap by
/// the square `dcba, cdba, cdab, dcab` and with the `cb` swap by the hexagon
/// `dcba, dbca, dbac, dabc, dacb, dcab`.
#[test]
fn test_the_four_letter_peak_closes_through_the_pivot() {
    let family = Family::subsets(4, |s| s != 1 << B && s != (1 << B | 1 << C));
    assert!(family.is_antimatroid());
    let target = [A, B, C, D];
    let peak = [D, C, B, A];
    for (word, height) in [([D, C, B, A], 6), ([C, D, B, A], 5), ([D, B, C, A], 5)] {
        assert!(is_basic(&family, &word));
        assert_eq!(inversions(&word, &target), height);
    }
    for word in [[C, B, D, A], [B, D, C, A], [B, C, D, A]] {
        assert!(
            !is_basic(&family, &word),
            "the dc and cb hexagon is not admissible"
        );
    }
    assert_eq!(lowering_swaps(&family, &peak, &target), [0, 1, 2]);
    assert!(!hexagon_admissible(&family, &peak, 0));
    assert_eq!(pivot_index(&peak, &target), Some(2));
    assert_eq!(swap_at(&peak, 2), [D, C, A, B]);
    for word in [
        [D, C, A, B],
        [C, D, A, B],
        [D, B, A, C],
        [D, A, B, C],
        [D, A, C, B],
    ] {
        assert!(
            is_basic(&family, &word),
            "the square and the hexagon through the pivot are basic"
        );
    }
    assert_eq!(
        audit_pivot(&family, &peak, &target),
        1,
        "one overlapping pair spans no admissible hexagon"
    );
}

/// A lexical local-swap rule is not a normalizer; target-first lowering is
/// (`exists_dec_step`, `DecPath.complete`). In the poset "c before a" on
/// `a, b, c` the linear extensions are `bca`, `cba`, and `cab`. Both legal
/// swaps out of `cba` lower the word lexically, and both results are
/// lexically irreducible, but only `bca` is the canonical word. Lowering
/// against `bca` reaches it from `cab` through `cba`, a lexical rise.
#[test]
fn test_a_lexical_swap_rule_is_not_a_normalizer() {
    let family = Family::ideals(3, full(3), &[1 << A | 1 << C, 1 << B, 1 << C]);
    let graph = Graph::new(basic_words(&family, full(3)));
    assert_eq!(graph.words.len(), 3);
    let bca = graph.index[&alloc::vec![B, C, A]];
    let cba = graph.index[&alloc::vec![C, B, A]];
    let cab = graph.index[&alloc::vec![C, A, B]];
    let lexical_drops = |u: usize| -> Vec<usize> {
        graph.adjacent[u]
            .iter()
            .copied()
            .filter(|&v| graph.words[v] < graph.words[u])
            .collect()
    };
    let mut drops = lexical_drops(cba);
    drops.sort_unstable();
    let mut expected = alloc::vec![bca, cab];
    expected.sort_unstable();
    assert_eq!(
        drops, expected,
        "both legal swaps out of cba drop lexically"
    );
    assert!(lexical_drops(bca).is_empty() && lexical_drops(cab).is_empty());
    let canonical = greedy(&family, full(3));
    assert_eq!(canonical, [B, C, A]);
    assert_eq!(graph.lowering_step(cab, &canonical), Some(cba));
    assert!(
        graph.words[cba] > graph.words[cab],
        "the lowering step rises lexically"
    );
    assert_eq!(graph.lowering_step(cba, &canonical), Some(bca));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The metric, canonical, chain, and cycle-space facts on the linear
    /// extensions of sampled partial orders (`linext_coherent`).
    #[test]
    fn prop_linear_extensions_have_the_exact_metric_and_a_spanning_cell_basis(
        pred in arb_partial_order(5)
    ) {
        let family = Family::ideals(5, full(5), &pred);
        prop_assert!(family.is_antimatroid());
        let words = basic_words(&family, full(5));
        let canonical = greedy(&family, full(5));
        let graph = Graph::new(words.clone());
        let target = graph.index[&canonical];
        prop_assert_eq!(words.iter().min(), Some(&canonical));
        for u in 0..graph.words.len() {
            let dist = graph.distances(u);
            prop_assert_eq!(dist[target], Some(inversions(&graph.words[u], &canonical)));
            let mut w = u;
            let mut steps = 0;
            while let Some(v) = graph.lowering_step(w, &canonical) {
                w = v;
                steps += 1;
            }
            prop_assert_eq!((w, steps), (target, inversions(&graph.words[u], &canonical)));
        }
        let (rows, _, _) = cells(&graph);
        let edges = graph.edges().len();
        prop_assert_eq!(rank(&rows), edges + 1 - graph.words.len());
    }
}
