//! Influence relations over a bounded station set and their temporal product.
//!
//! Anti-entropy replaces a station's vector by the merge of the vectors it
//! reads. Over one fixed influence graph the endpoint is the merge of the
//! seeds that reach each station, and every seed agrees exactly when the
//! graph is strongly connected (`MinervaOrder.FairClosure`, S824). A deployed
//! topology is never fixed: peers wire it, partitions and heals change it
//! between rounds, and the firing order inside a round is not the caller's
//! to choose. The exact replacement (`MinervaOrder.TemporalExchange`, S826,
//!) is the *one-hop temporal product* of the rounds' influence
//! relations: every seed agrees after rounds `1..=r`, for every coverage
//! order inside the rounds, exactly when that product relates every pair.
//!
//! This module ships the product as a value. An [`Influence`] is a reflexive
//! relation over at most [`INFLUENCE_MAX_STATIONS`] stations, one `u64` row
//! per reader with one bit per source. [`Influence::compose`] is relation
//! composition, [`Influence::product`] folds a round sequence,
//! [`Influence::is_complete`] decides the agreement condition, and
//! [`Influence::horizon`] returns the exact worst-case number of coverage
//! rounds a declared sequence needs: the least prefix whose product is
//! complete. [`Influence::masked`] and [`Influence::word`] give the
//! schedule-specific relation of one round under a chosen firing word, the
//! exact ancestry of the endpoint when the order is known.
//!
//! A deployment cannot promise a sequence; it can promise a *set* of
//! admissible graphs, the links a fabric may present. The exact quantities
//! for a declared set (`MinervaOrder.DeclaredSet`, S827) are decided
//! by strong connectivity alone: some word over the set agrees exactly when
//! the static union is strongly connected, and then a word of at most
//! `2 n - 2` rounds agrees; every word agrees within a uniform bound exactly
//! when every member is strongly connected, and then `n - 1` rounds suffice;
//! under recurrence of every member in every window of `B` rounds, a
//! strongly connected union agrees within `(n - 1) B`. [`Influence::union`]
//! and [`Influence::union_all`] give the static union,
//! [`Influence::is_strongly_connected`] decides the condition, and
//! [`Influence::post`] is the one-round reach set of a set of stations, the
//! one-word state the adversarial horizon is computed over. The exact
//! adversarial value over a set is a game on reach sets that the semantic
//! layer states; the crate ships the decisions and the bounds, not a search.
//!
//! The station count is bounded so every operation is heap-free scalar
//! arithmetic over a fixed row array. The bound is the row width; a roster of
//! more stations needs a different representation, not a larger constant.
//!
//! Minerva does not wire the topology and does not run the exchange. A caller
//! declares the sequence it guarantees and reads the horizon; the round bound
//! it obtains is exact for that declaration and says nothing about rounds the
//! declaration does not cover. Union graphs bound nothing: a strongly
//! connected static union admits sequences that never agree.

/// The largest station count an [`Influence`] carries: the width of a row.
pub const INFLUENCE_MAX_STATIONS: usize = 64;

/// A reflexive influence relation over `stations` stations.
///
/// `rows[reader]` holds bit `source` exactly when `reader` reads `source`.
/// Every station reads itself, so no firing forgets its own value and a datum
/// may wait on its station across a round. Rows of stations at or beyond
/// `stations`, and bits at or beyond `stations` in any row, are clear.
///
/// The relation is oriented from source to reader: `reads(v, u)` is the edge
/// `u -> v`, the direction a value travels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Influence {
    stations: usize,
    rows: [u64; INFLUENCE_MAX_STATIONS],
}

impl Influence {
    /// The row mask for `stations` stations, or `None` when the count is zero
    /// or exceeds [`INFLUENCE_MAX_STATIONS`].
    const fn mask(stations: usize) -> Option<u64> {
        if stations == 0 || stations > INFLUENCE_MAX_STATIONS {
            None
        } else if stations == INFLUENCE_MAX_STATIONS {
            Some(u64::MAX)
        } else {
            Some((1u64 << stations) - 1)
        }
    }

    /// The identity relation: every station reads itself only.
    ///
    /// Returns `None` when `stations` is zero or exceeds
    /// [`INFLUENCE_MAX_STATIONS`].
    #[must_use]
    pub const fn identity(stations: usize) -> Option<Self> {
        if Self::mask(stations).is_none() {
            return None;
        }
        let mut rows = [0u64; INFLUENCE_MAX_STATIONS];
        let mut v = 0;
        while v < stations {
            rows[v] = 1u64 << v;
            v += 1;
        }
        Some(Self { stations, rows })
    }

    /// The complete relation: every station reads every station.
    ///
    /// Returns `None` when `stations` is zero or exceeds
    /// [`INFLUENCE_MAX_STATIONS`].
    #[must_use]
    pub const fn complete(stations: usize) -> Option<Self> {
        let Some(mask) = Self::mask(stations) else {
            return None;
        };
        let mut rows = [0u64; INFLUENCE_MAX_STATIONS];
        let mut v = 0;
        while v < stations {
            rows[v] = mask;
            v += 1;
        }
        Some(Self { stations, rows })
    }

    /// The number of stations the relation ranges over.
    #[must_use]
    pub const fn stations(&self) -> usize {
        self.stations
    }

    /// Whether `reader` reads `source`. Stations out of range read nothing.
    #[must_use]
    pub const fn reads(&self, reader: usize, source: usize) -> bool {
        reader < self.stations
            && source < self.stations
            && self.rows[reader] & (1u64 << source) != 0
    }

    /// Records that `reader` reads `source`, and reports whether both
    /// stations are in range. Out-of-range stations leave the relation
    /// unchanged.
    #[must_use]
    pub const fn connect(&mut self, reader: usize, source: usize) -> bool {
        if reader < self.stations && source < self.stations {
            self.rows[reader] |= 1u64 << source;
            true
        } else {
            false
        }
    }

    /// The set of stations that read `source`, as a row mask; the stations a
    /// datum at `source` reaches in one round against every covering firing
    /// order.
    #[must_use]
    pub const fn reach(&self, source: usize) -> u64 {
        if source >= self.stations {
            return 0;
        }
        self.post(1u64 << source)
    }

    /// The stations that read some station of `sources`, as a row mask: the
    /// one-round reach set of a set of stations against every covering
    /// firing order. Bits of `sources` at or beyond the station count are
    /// ignored. The reach set contains `sources` in range, since every
    /// station reads itself.
    #[must_use]
    pub const fn post(&self, sources: u64) -> u64 {
        let mut out = 0u64;
        let mut v = 0;
        while v < self.stations {
            if self.rows[v] & sources != 0 {
                out |= 1u64 << v;
            }
            v += 1;
        }
        out
    }

    /// The static union with `other`: `reader` reads `source` exactly when it
    /// does in either relation.
    ///
    /// Returns `None` when the station counts differ.
    #[must_use]
    pub const fn union(&self, other: &Self) -> Option<Self> {
        if self.stations != other.stations {
            return None;
        }
        let mut rows = [0u64; INFLUENCE_MAX_STATIONS];
        let mut v = 0;
        while v < self.stations {
            rows[v] = self.rows[v] | other.rows[v];
            v += 1;
        }
        Some(Self {
            stations: self.stations,
            rows,
        })
    }

    /// The static union of a declared set over `stations` stations: the
    /// identity joined with every member. A strongly connected static union
    /// is exactly the condition under which some word over the set agrees,
    /// under which recurrence of every member agrees, and under which every
    /// fair word eventually agrees.
    ///
    /// Returns `None` when `stations` is out of range or any member carries
    /// a different station count.
    #[must_use]
    pub const fn union_all(stations: usize, set: &[Self]) -> Option<Self> {
        let Some(mut acc) = Self::identity(stations) else {
            return None;
        };
        let mut k = 0;
        while k < set.len() {
            let Some(next) = acc.union(&set[k]) else {
                return None;
            };
            acc = next;
            k += 1;
        }
        Some(acc)
    }

    /// Whether every station reaches every station along the relation's
    /// edges: the composition of `stations - 1` copies is complete. A
    /// strongly connected round grows every proper reach set, so a set whose
    /// every member is strongly connected agrees within `stations - 1` rounds
    /// under every word.
    #[must_use]
    pub const fn is_strongly_connected(&self) -> bool {
        let Some(mut acc) = Self::identity(self.stations) else {
            return false;
        };
        let mut k = 1;
        while k < self.stations {
            let Some(next) = acc.compose(self) else {
                return false;
            };
            acc = next;
            k += 1;
        }
        acc.is_complete()
    }

    /// Whether every station reads every station: the exact condition under
    /// which every seed reaches the global merge after the rounds this
    /// relation is the product of, for every covering firing order inside
    /// them.
    #[must_use]
    pub const fn is_complete(&self) -> bool {
        let Some(mask) = Self::mask(self.stations) else {
            return false;
        };
        let mut v = 0;
        while v < self.stations {
            if self.rows[v] != mask {
                return false;
            }
            v += 1;
        }
        true
    }

    /// Relation composition, this round first and `then` second: `u` reaches
    /// `v` when some `z` reads `u` here and is read by `v` in `then`.
    ///
    /// Returns `None` when the station counts differ.
    #[must_use]
    pub const fn compose(&self, then: &Self) -> Option<Self> {
        if self.stations != then.stations {
            return None;
        }
        let n = self.stations;
        let mut rows = [0u64; INFLUENCE_MAX_STATIONS];
        let mut v = 0;
        while v < n {
            let readers = then.rows[v];
            let mut acc = 0u64;
            let mut z = 0;
            while z < n {
                if readers & (1u64 << z) != 0 {
                    acc |= self.rows[z];
                }
                z += 1;
            }
            rows[v] = acc;
            v += 1;
        }
        Some(Self { stations: n, rows })
    }

    /// The one-hop temporal product of a round sequence over `stations`
    /// stations: the identity composed with each round in order.
    ///
    /// Returns `None` when `stations` is out of range or any round carries a
    /// different station count.
    #[must_use]
    pub const fn product(stations: usize, rounds: &[Self]) -> Option<Self> {
        let Some(mut acc) = Self::identity(stations) else {
            return None;
        };
        let mut r = 0;
        while r < rounds.len() {
            let Some(next) = acc.compose(&rounds[r]) else {
                return None;
            };
            acc = next;
            r += 1;
        }
        Some(acc)
    }

    /// The exact worst-case number of coverage rounds to agreement over the
    /// declared sequence: the least `r` for which the product of the first
    /// `r` rounds is complete.
    ///
    /// `Some(0)` needs one station. `None` means that some round carries a
    /// different station count, or that no prefix of the declared sequence is
    /// complete, so some pair of stations is kept apart by an adversarial
    /// covering firing order for the whole declaration. Every round is
    /// checked before the search, so a stray round anywhere in the
    /// declaration is refused.
    #[must_use]
    pub const fn horizon(stations: usize, rounds: &[Self]) -> Option<usize> {
        let Some(mut acc) = Self::identity(stations) else {
            return None;
        };
        let mut r = 0;
        while r < rounds.len() {
            if rounds[r].stations != stations {
                return None;
            }
            r += 1;
        }
        r = 0;
        loop {
            if acc.is_complete() {
                return Some(r);
            }
            if r == rounds.len() {
                return None;
            }
            let Some(next) = acc.compose(&rounds[r]) else {
                return None;
            };
            acc = next;
            r += 1;
        }
    }

    /// The relation of one firing of `target` under this graph: `target`
    /// reads its neighbourhood, every other station reads itself only.
    ///
    /// Returns `None` when `target` is out of range.
    #[must_use]
    pub const fn masked(&self, target: usize) -> Option<Self> {
        if target >= self.stations {
            return None;
        }
        let Some(mut out) = Self::identity(self.stations) else {
            return None;
        };
        out.rows[target] = self.rows[target];
        Some(out)
    }

    /// The schedule-specific relation of one round fired in the order `word`:
    /// the composition of the masked relations of its firings. `u` reaches `v`
    /// exactly when the seed at `u` occurs in the value at `v` after the round.
    ///
    /// The one-hop relation is below this relation for every coverage word,
    /// and static reachability is above it. Returns `None` when a station in
    /// the word is out of range.
    #[must_use]
    pub const fn word(&self, word: &[usize]) -> Option<Self> {
        let Some(mut acc) = Self::identity(self.stations) else {
            return None;
        };
        let mut k = 0;
        while k < word.len() {
            let Some(step) = self.masked(word[k]) else {
                return None;
            };
            let Some(next) = acc.compose(&step) else {
                return None;
            };
            acc = next;
            k += 1;
        }
        Some(acc)
    }
}

// Private extraction roots for the influence assurance lane. Each calls the
// shipped operation rather than restating it, and ordinary builds eliminate
// them as unused. Keeping the roots free-standing lets Charon select the
// relation algebra without translating unrelated code.
#[allow(dead_code)]
pub(super) const fn influence_identity_extraction_root(stations: usize) -> Option<Influence> {
    Influence::identity(stations)
}

#[allow(dead_code)]
pub(super) const fn influence_compose_extraction_root(
    first: &Influence,
    then: &Influence,
) -> Option<Influence> {
    first.compose(then)
}

#[allow(dead_code)]
pub(super) const fn influence_is_complete_extraction_root(relation: &Influence) -> bool {
    relation.is_complete()
}

#[allow(dead_code)]
pub(super) const fn influence_product_extraction_root(
    stations: usize,
    rounds: &[Influence],
) -> Option<Influence> {
    Influence::product(stations, rounds)
}

#[allow(dead_code)]
pub(super) const fn influence_horizon_extraction_root(
    stations: usize,
    rounds: &[Influence],
) -> Option<usize> {
    Influence::horizon(stations, rounds)
}

#[allow(dead_code)]
pub(super) const fn influence_word_extraction_root(
    relation: &Influence,
    word: &[usize],
) -> Option<Influence> {
    relation.word(word)
}

#[allow(dead_code)]
pub(super) const fn influence_post_extraction_root(relation: &Influence, sources: u64) -> u64 {
    relation.post(sources)
}

#[allow(dead_code)]
pub(super) const fn influence_union_all_extraction_root(
    stations: usize,
    set: &[Influence],
) -> Option<Influence> {
    Influence::union_all(stations, set)
}

#[allow(dead_code)]
pub(super) const fn influence_is_strongly_connected_extraction_root(relation: &Influence) -> bool {
    relation.is_strongly_connected()
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::{INFLUENCE_MAX_STATIONS, Influence};
    use crate::metis::tests::history::influence_support::{arb_influence, graph, star};
    use alloc::vec::Vec;
    use proptest::prelude::*;

    #[test]
    fn identity_and_complete_respect_the_bounds() {
        assert!(Influence::identity(0).is_none(), "zero stations is refused");
        assert!(
            Influence::identity(INFLUENCE_MAX_STATIONS + 1).is_none(),
            "the row width bounds the station count"
        );
        let full = Influence::identity(INFLUENCE_MAX_STATIONS).expect("width is in range");
        assert!(full.reads(63, 63), "the last station reads itself");
        assert!(!full.reads(63, 62), "the identity has no other edge");
        assert!(!full.reads(64, 64), "an out-of-range station reads nothing");
        let complete = Influence::complete(INFLUENCE_MAX_STATIONS).expect("width is in range");
        assert!(complete.is_complete(), "the complete relation is complete");
        assert!(
            Influence::identity(1).expect("one station").is_complete(),
            "one station agrees at once"
        );
        assert!(
            !Influence::identity(2).expect("two stations").is_complete(),
            "two stations need an edge"
        );
    }

    #[test]
    fn the_three_cycle_needs_two_rounds_against_every_order() {
        // 0 -> 1 -> 2 -> 0: static reachability is complete, one round is not.
        let cycle = graph(3, &[(0, 1), (1, 2), (2, 0)]);
        assert_eq!(
            Influence::horizon(3, &[cycle, cycle]),
            Some(2),
            "diameter two"
        );
        assert!(!cycle.is_complete(), "one hop is not the closure");
        let reverse = cycle.word(&[2, 1, 0]).expect("stations in range");
        assert!(
            reverse.reads(0, 1),
            "the last firing reads a station that already cascaded"
        );
        assert!(
            !reverse.reads(2, 0),
            "station 2 keeps only its own seed and that of 1"
        );
        let sweeps = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        for sweep in sweeps {
            let traced = cycle.word(&sweep).expect("stations in range");
            assert!(!traced.is_complete(), "no single sweep of the cycle agrees");
            assert_ne!(traced, cycle, "every sweep adds a two-edge dependency");
        }
        let path = graph(3, &[(0, 1), (1, 2)]);
        assert_eq!(
            path.word(&[2, 1, 0]).expect("stations in range"),
            path,
            "the reverse sweep of the path realizes exactly the one-hop relation"
        );
        assert!(
            path.word(&[0, 1, 2])
                .expect("stations in range")
                .reads(2, 0),
            "the forward sweep of the path cascades 0 into 2"
        );
    }

    #[test]
    fn the_wrong_order_union_never_agrees() {
        // Edges 1 -> 2, then 0 -> 1, then 2 -> 0: the union is a strongly
        // connected cycle, the seed of 0 never reaches 2.
        let rounds = [
            graph(3, &[(1, 2)]),
            graph(3, &[(0, 1)]),
            graph(3, &[(2, 0)]),
        ];
        let mut padded = rounds.to_vec();
        padded.extend(core::iter::repeat_n(
            Influence::identity(3).expect("in range"),
            5,
        ));
        assert_eq!(
            Influence::horizon(3, &padded),
            None,
            "no prefix is complete"
        );
        let product = Influence::product(3, &padded).expect("counts agree");
        assert!(!product.reads(2, 0), "2 never reads the seed of 0");
        assert!(product.reads(1, 0), "1 reads the seed of 0 from round two");
    }

    #[test]
    fn stars_attain_the_linear_ceiling_with_and_without_padding() {
        let n = 6;
        let stars: Vec<Influence> = (1..n).map(|c| star(n, c)).collect();
        assert_eq!(
            Influence::horizon(n, &stars),
            Some(n - 1),
            "one new station per star"
        );
        let period = 3;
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
            "identity rounds change nothing"
        );
        for k in 0..=padded.len() - period {
            assert!(
                padded[k..k + period]
                    .iter()
                    .any(|g| Influence::product(n, &[*g, *g]).is_some_and(|p| p.is_complete())),
                "every window of the period holds a strongly connected round"
            );
        }
    }

    #[test]
    fn the_union_and_strong_connectivity_decide_the_set() {
        let path = graph(4, &[(0, 1), (1, 2), (2, 3)]);
        let back = graph(4, &[(3, 0)]);
        assert!(!path.is_strongly_connected(), "the chain has no return");
        assert!(
            !back.is_strongly_connected(),
            "the return arc alone connects nothing"
        );
        let union = Influence::union_all(4, &[path, back]).expect("counts agree");
        assert!(
            union.is_strongly_connected(),
            "the union of the chain and its return is the cycle"
        );
        assert_eq!(
            union,
            path.union(&back).expect("counts agree"),
            "the fold is the pairwise union"
        );
        assert_eq!(
            Influence::union_all(4, &[]).expect("in range"),
            Influence::identity(4).expect("in range"),
            "the empty set unions to the identity"
        );
        assert!(
            Influence::identity(1)
                .expect("in range")
                .is_strongly_connected(),
            "one station is connected"
        );
        assert!(
            Influence::complete(INFLUENCE_MAX_STATIONS)
                .expect("in range")
                .is_strongly_connected(),
            "the complete relation at full width is connected"
        );
        assert_eq!(path.post(0b1), 0b11, "station 0 reaches 1 in one round");
        assert_eq!(path.post(0b101), 0b1111, "stations 0 and 2 reach 1 and 3");
        assert_eq!(
            path.post(0b1 << 4),
            0,
            "an out-of-range source reaches nothing"
        );
    }

    #[test]
    fn mismatched_station_counts_are_refused() {
        let two = Influence::identity(2).expect("in range");
        let three = Influence::identity(3).expect("in range");
        assert!(
            two.compose(&three).is_none(),
            "composition needs one station count"
        );
        assert!(
            Influence::product(2, &[two, three]).is_none(),
            "the product refuses a stray round"
        );
        assert!(
            Influence::horizon(3, &[three, two]).is_none(),
            "the horizon refuses a stray round"
        );
        let complete = Influence::complete(2).expect("in range");
        assert!(
            Influence::horizon(2, &[complete, three]).is_none(),
            "a stray round after a complete prefix is refused before the search"
        );
        assert!(
            Influence::horizon(1, &[two]).is_none(),
            "a stray round is refused even when the identity is already complete"
        );
        assert_eq!(
            Influence::horizon(2, &[complete]),
            Some(1),
            "the same declaration without the stray round completes"
        );
        assert!(
            two.union(&three).is_none(),
            "the union needs one station count"
        );
        assert!(
            Influence::union_all(2, &[two, three]).is_none(),
            "the set union refuses a stray member"
        );
        assert!(
            three.masked(3).is_none(),
            "the mask refuses an out-of-range target"
        );
        assert!(
            three.word(&[0, 3]).is_none(),
            "the word refuses an out-of-range station"
        );
    }

    /// The relation semantics of a row array, spelled as a predicate.
    fn related(g: &Influence, source: usize, reader: usize) -> bool {
        g.reads(reader, source)
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        /// `compose` is relation composition, associative, with the identity
        /// as unit; `reach` is the column of the row array.
        #[test]
        fn compose_is_relation_composition(
            a in arb_influence(5), b in arb_influence(5), c in arb_influence(5),
        ) {
            let ab = a.compose(&b).expect("counts agree");
            for u in 0..5 {
                for v in 0..5 {
                    let expected = (0..5).any(|z| related(&a, u, z) && related(&b, z, v));
                    prop_assert_eq!(related(&ab, u, v), expected, "composition is the existential");
                }
                let column = (0..5).filter(|&v| related(&a, u, v)).fold(0u64, |m, v| m | (1 << v));
                prop_assert_eq!(a.reach(u), column, "reach is the column");
            }
            let left = ab.compose(&c).expect("counts agree");
            let right = a.compose(&b.compose(&c).expect("counts agree")).expect("counts agree");
            prop_assert_eq!(left, right, "composition is associative");
            let id = Influence::identity(5).expect("in range");
            prop_assert_eq!(id.compose(&a).expect("counts agree"), a, "left unit");
            prop_assert_eq!(a.compose(&id).expect("counts agree"), a, "right unit");
        }

        /// `post` is the union of the columns of its sources, `union` is the
        /// row-wise disjunction, and strong connectivity is completeness of
        /// the `n - 1`-fold composition, equal to completeness of any longer
        /// power.
        #[test]
        fn post_union_and_strong_connectivity(
            a in arb_influence(5), b in arb_influence(5), sources in 0..(1u64 << 5),
        ) {
            let columns = (0..5).filter(|&u| sources & (1 << u) != 0).fold(0u64, |m, u| m | a.reach(u));
            prop_assert_eq!(a.post(sources), columns, "post is the union of the columns");
            prop_assert_eq!(a.post(sources) & sources, sources, "post is extensive");
            let union = a.union(&b).expect("counts agree");
            for u in 0..5 {
                for v in 0..5 {
                    prop_assert_eq!(related(&union, u, v), related(&a, u, v) || related(&b, u, v), "union is disjunction");
                }
            }
            let power = Influence::product(5, &[a; 5]).expect("counts agree");
            prop_assert_eq!(a.is_strongly_connected(), power.is_complete(), "connectivity is the closure test");
        }

        /// The one-hop relation is below every coverage word's relation, a
        /// word never exceeds static reachability, and `horizon` is the least
        /// complete prefix of the product.
        #[test]
        fn words_and_horizons(
            rounds in proptest::collection::vec(arb_influence(4), 0..6),
            order in Just(()).prop_perturb(|(), mut rng| {
                let mut w: Vec<usize> = (0..4).collect();
                for k in (1..4).rev() {
                    let j = usize::try_from(rng.next_u32()).expect("fits") % (k + 1);
                    w.swap(k, j);
                }
                w
            }),
        ) {
            for g in &rounds {
                let traced = g.word(&order).expect("stations in range");
                let closure = Influence::product(4, &[*g, *g, *g]).expect("counts agree");
                for u in 0..4 {
                    for v in 0..4 {
                        prop_assert!(!related(g, u, v) || related(&traced, u, v), "one hop is below the word");
                        prop_assert!(!related(&traced, u, v) || related(&closure, u, v), "the word is below the closure");
                    }
                }
            }
            let horizon = Influence::horizon(4, &rounds);
            let first = (0..=rounds.len()).find(|&r| {
                Influence::product(4, &rounds[..r]).expect("counts agree").is_complete()
            });
            prop_assert_eq!(horizon, first, "the horizon is the least complete prefix");
        }
    }
}
