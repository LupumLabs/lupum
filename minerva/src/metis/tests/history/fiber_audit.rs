//! Observation-fiber connectivity carriers (S818 intake).
//!
//! A hidden schedule is a word over a finite occurrence set. A gate
//! enables an occurrence at the set already executed. Two legal words
//! over one executed set are adjacent when one adjacent transposition
//! turns one into the other and both are legal.
//! `proofs/MinervaOrder/MinervaOrder/FiberConnectivity.lean` proves at
//! arbitrary size that a gate monotone in the executed set, generating
//! its whole admissible language, has every fixed-skeleton slice
//! connected by such transpositions, with the path bounded by the pair
//! count. This suite enumerates every schedule of each gate it visits,
//! the fixed carriers below and gates sampled by proptest:
//!
//! * sampled monotone gates are union-closed and connected, with swap
//!   distance equal to the inversion count;
//! * the eager, lag, exclusive-or, and side-effect-lock carriers
//!   reproduce the report's counts, and each reads a non-monotone guard;
//! * the history-sensitive endpoint filter reproduces its count and lies
//!   outside the theorem's premise;
//! * the cross-cut correlation carrier separates two skeletons and
//!   belongs to the quotient obligation;
//! * a base-machine-shaped schedule with its observation fence read on
//!   the later receipt is monotone and connected.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A finite gate: occurrences `0..count`, enabling as a predicate on
/// the executed set (a bitmask), and an acceptance predicate on
/// complete executed sets.
pub(super) struct Gate<'a> {
    pub(super) count: u32,
    pub(super) enabled: &'a dyn Fn(u32, u32) -> bool,
    pub(super) accept: &'a dyn Fn(u32) -> bool,
}

impl Gate<'_> {
    /// Every legal word from the empty executed set whose final
    /// executed set is accepted and maximal (no occurrence remains
    /// enabled).
    fn complete_words(&self) -> Vec<Vec<u32>> {
        let mut words = Vec::new();
        let mut prefix = Vec::new();
        self.extend(0, &mut prefix, &mut words);
        words
    }

    fn extend(&self, executed: u32, prefix: &mut Vec<u32>, words: &mut Vec<Vec<u32>>) {
        let mut extended = false;
        for occurrence in 0..self.count {
            if executed & (1 << occurrence) == 0 && (self.enabled)(occurrence, executed) {
                extended = true;
                prefix.push(occurrence);
                self.extend(executed | (1 << occurrence), prefix, words);
                let _ = prefix.pop();
            }
        }
        if !extended && (self.accept)(executed) {
            words.push(prefix.clone());
        }
    }

    /// Whether enabling is monotone in the executed set over every
    /// pair of masks.
    fn is_monotone(&self) -> bool {
        let full = (1u32 << self.count) - 1;
        (0..=full).all(|s| {
            (0..=full).all(|t| {
                s & !t != 0
                    || (0..self.count).all(|occurrence| {
                        !(self.enabled)(occurrence, s) || (self.enabled)(occurrence, t)
                    })
            })
        })
    }

    /// The family of executed sets reachable by legal prefixes.
    pub(super) fn feasible_sets(&self) -> BTreeSet<u32> {
        let mut seen = BTreeSet::new();
        let mut work = alloc::vec![0u32];
        while let Some(executed) = work.pop() {
            if seen.insert(executed) {
                for occurrence in 0..self.count {
                    if executed & (1 << occurrence) == 0 && (self.enabled)(occurrence, executed) {
                        work.push(executed | (1 << occurrence));
                    }
                }
            }
        }
        seen
    }
}

fn mask(word: &[u32]) -> u32 {
    word.iter()
        .fold(0, |acc, &occurrence| acc | (1 << occurrence))
}

/// The adjacent-transposition neighbors of a word.
fn neighbors(word: &[u32]) -> Vec<Vec<u32>> {
    (0..word.len().saturating_sub(1))
        .map(|position| {
            let mut swapped = word.to_vec();
            swapped.swap(position, position + 1);
            swapped
        })
        .collect()
}

/// Breadth-first distances from `source` inside `words` under
/// adjacent transpositions.
fn distances(words: &BTreeSet<Vec<u32>>, source: &[u32]) -> BTreeMap<Vec<u32>, usize> {
    super::spine::distances(source.to_vec(), |word| {
        neighbors(word)
            .into_iter()
            .filter(|v| words.contains(v))
            .collect()
    })
}

/// The connected components of a word set under adjacent
/// transpositions.
fn components(words: &BTreeSet<Vec<u32>>) -> Vec<BTreeSet<Vec<u32>>> {
    super::spine::components(words, |word| neighbors(word))
}

/// The number of unordered pairs ordered oppositely by two words over
/// one occurrence set.
fn inversions(left: &[u32], right: &[u32]) -> usize {
    let position: BTreeMap<u32, usize> = right.iter().enumerate().map(|(i, &x)| (x, i)).collect();
    let mut count = 0;
    for (i, &x) in left.iter().enumerate() {
        for &y in &left[i + 1..] {
            if position[&x] > position[&y] {
                count += 1;
            }
        }
    }
    count
}

/// A monotone guard as a disjunction of conjunctions over other
/// occurrences: the empty disjunction never enables, the empty
/// conjunction always does.
#[derive(Clone, Debug)]
pub(super) struct Dnf(Vec<u32>);

impl Dnf {
    pub(super) fn holds(&self, executed: u32) -> bool {
        self.0.iter().any(|&clause| clause & !executed == 0)
    }
}

/// A random monotone gate on `count` occurrences.
pub(super) fn arb_monotone(count: u32) -> impl Strategy<Value = Vec<Dnf>> {
    let full = (1u32 << count) - 1;
    prop::collection::vec(prop::collection::vec(0u32..=full, 0..3), count as usize).prop_map(
        move |guards| {
            guards
                .into_iter()
                .enumerate()
                .map(|(occurrence, clauses)| {
                    let own = 1u32 << occurrence;
                    Dnf(clauses.into_iter().map(|clause| clause & !own).collect())
                })
                .collect()
        },
    )
}

proptest! {
    /// Random monotone gates on at most five occurrences: the reachable
    /// family is union-closed, every fixed-skeleton slice of complete
    /// words is connected by adjacent transpositions through legal
    /// words, and the swap distance is exactly the inversion count
    /// (`MonotoneGate.connected`, with the bound `n.choose 2`).
    #[test]
    fn prop_monotone_gates_are_fixed_skeleton_connected(guards in (1u32..=5).prop_flat_map(arb_monotone)) {
        let count = u32::try_from(guards.len()).expect("small roster");
        let enabled = |occurrence: u32, executed: u32| guards[occurrence as usize].holds(executed);
        let accept = |_: u32| true;
        let gate = Gate { count, enabled: &enabled, accept: &accept };
        prop_assert!(gate.is_monotone(), "a disjunction of conjunctions is monotone");
        let feasible = gate.feasible_sets();
        for &s in &feasible {
            for &t in &feasible {
                prop_assert!(feasible.contains(&(s | t)), "the reachable family is union-closed");
            }
        }
        let mut slices: BTreeMap<u32, BTreeSet<Vec<u32>>> = BTreeMap::new();
        for word in gate.complete_words() {
            let _ = slices.entry(mask(&word)).or_default().insert(word);
        }
        for slice in slices.values() {
            let source = slice.iter().next().expect("a slice is nonempty");
            let dist = distances(slice, source);
            prop_assert_eq!(dist.len(), slice.len(), "the slice is connected");
            let pairs = source.len() * source.len().saturating_sub(1) / 2;
            for (word, &d) in &dist {
                prop_assert_eq!(d, inversions(source, word), "distance is the inversion count");
                prop_assert!(d <= pairs, "the pair bound");
            }
        }
    }
}

/// Carrier B: eager application. After a receipt, the next hidden
/// occurrence must be its application. Occurrences: `rx, ax, ry, ay`.
/// Two complete words, no adjacent edge; the eager guard reads an
/// absence and is not monotone.
#[test]
fn test_eager_blocks_disconnect_the_slice() {
    const RX: u32 = 0;
    const AX: u32 = 1;
    const RY: u32 = 2;
    const AY: u32 = 3;
    let pending = |executed: u32| {
        (executed & (1 << RX) != 0 && executed & (1 << AX) == 0)
            || (executed & (1 << RY) != 0 && executed & (1 << AY) == 0)
    };
    let enabled = move |occurrence: u32, executed: u32| match occurrence {
        RX | RY => !pending(executed),
        AX => executed & (1 << RX) != 0,
        AY => executed & (1 << RY) != 0,
        _ => false,
    };
    let accept = move |executed: u32| executed == 0b1111 && !pending(executed);
    let gate = Gate {
        count: 4,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(!gate.is_monotone(), "the eager guard is not monotone");
    let words: BTreeSet<Vec<u32>> = gate.complete_words().into_iter().collect();
    let expected: BTreeSet<Vec<u32>> = [alloc::vec![RX, AX, RY, AY], alloc::vec![RY, AY, RX, AX]]
        .into_iter()
        .collect();
    assert_eq!(words, expected, "exactly the two block orders are legal");
    assert_eq!(components(&words).len(), 2, "no adjacent edge joins them");
}

/// Carrier B, lag variant: at most one received-but-unapplied message
/// at any prefix. Same two block orders, same disconnection.
#[test]
fn test_lag_bounds_disconnect_the_slice() {
    const RX: u32 = 0;
    const AX: u32 = 1;
    const RY: u32 = 2;
    const AY: u32 = 3;
    let lag = |executed: u32| {
        let received = u32::from(executed & (1 << RX) != 0) + u32::from(executed & (1 << RY) != 0);
        let applied = u32::from(executed & (1 << AX) != 0) + u32::from(executed & (1 << AY) != 0);
        received - applied
    };
    let enabled = move |occurrence: u32, executed: u32| match occurrence {
        RX | RY => lag(executed) == 0,
        AX => executed & (1 << RX) != 0,
        AY => executed & (1 << RY) != 0,
        _ => false,
    };
    let accept = move |executed: u32| executed == 0b1111 && lag(executed) == 0;
    let gate = Gate {
        count: 4,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(!gate.is_monotone(), "the lag guard is not monotone");
    let words: BTreeSet<Vec<u32>> = gate.complete_words().into_iter().collect();
    assert_eq!(words.len(), 2);
    assert_eq!(components(&words).len(), 2);
}

/// Carrier C: reception of `z` is legal exactly when one of the two
/// applications has run. Eight legal words in two components of four;
/// the exclusive-or guard is not monotone (`xorGate_words`).
#[test]
fn test_exclusive_or_reception_splits_the_slice_in_two() {
    const RX: u32 = 0;
    const AX: u32 = 1;
    const RY: u32 = 2;
    const AY: u32 = 3;
    const RZ: u32 = 4;
    let enabled = |occurrence: u32, executed: u32| match occurrence {
        RX | RY => true,
        AX => executed & (1 << RX) != 0,
        AY => executed & (1 << RY) != 0,
        RZ => (executed & (1 << AX) != 0) ^ (executed & (1 << AY) != 0),
        _ => false,
    };
    let accept = |executed: u32| executed == 0b1_1111;
    let gate = Gate {
        count: 5,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(!gate.is_monotone(), "exclusive-or is not monotone");
    let words: BTreeSet<Vec<u32>> = gate.complete_words().into_iter().collect();
    assert_eq!(words.len(), 8, "eight legal words");
    let parts = components(&words);
    assert_eq!(parts.len(), 2, "two components");
    assert!(parts.iter().all(|part| part.len() == 4), "of four each");
    let x_first = alloc::vec![RX, AX, RZ, RY, AY];
    let y_first = alloc::vec![RY, AY, RZ, RX, AX];
    assert!(
        !parts
            .iter()
            .any(|part| part.contains(&x_first) && part.contains(&y_first))
    );
}

/// Carrier D: applying a message takes a lock that a matching clear
/// releases; a second application waits for the lock. Occurrences:
/// `ax, cx, ay, cy` after both receipts. Two legal suffixes, no
/// adjacent edge; the lock guard is not monotone.
#[test]
fn test_side_effect_locks_disconnect_the_slice() {
    const AX: u32 = 0;
    const CX: u32 = 1;
    const AY: u32 = 2;
    const CY: u32 = 3;
    let idle = |executed: u32| {
        (executed & (1 << AX) != 0) == (executed & (1 << CX) != 0)
            && (executed & (1 << AY) != 0) == (executed & (1 << CY) != 0)
    };
    let enabled = move |occurrence: u32, executed: u32| match occurrence {
        AX | AY => idle(executed),
        CX => executed & (1 << AX) != 0 && executed & (1 << CX) == 0,
        CY => executed & (1 << AY) != 0 && executed & (1 << CY) == 0,
        _ => false,
    };
    let accept = move |executed: u32| executed == 0b1111 && idle(executed);
    let gate = Gate {
        count: 4,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(!gate.is_monotone(), "the lock guard is not monotone");
    let words: BTreeSet<Vec<u32>> = gate.complete_words().into_iter().collect();
    let expected: BTreeSet<Vec<u32>> = [alloc::vec![AX, CX, AY, CY], alloc::vec![AY, CY, AX, CX]]
        .into_iter()
        .collect();
    assert_eq!(words, expected);
    assert_eq!(components(&words).len(), 2);
}

/// Carrier F, an inter-skeleton case: two hidden choices on opposite
/// sides of an observer receipt, each read by an equality guard, and an
/// endpoint that requires them equal. Of the eight choice combinations
/// only the two correlated ones are legal, and they are different
/// skeletons, so the fixed-skeleton theorem says nothing about them: the
/// pair belongs to the quotient obligation, and a substitution confined
/// to one side of the visible receipt leaves the endpoint violated.
#[test]
fn test_correlated_choices_across_a_visible_cut() {
    const P0: u32 = 0;
    const P1: u32 = 1;
    const APPLY: u32 = 2;
    const AUTHOR_M: u32 = 3;
    const RECV_M: u32 = 4;
    const Q0: u32 = 5;
    const Q1: u32 = 6;
    const AUTHOR_Y: u32 = 7;
    let has = |executed: u32, occurrence: u32| executed & (1 << occurrence) != 0;
    let enabled = move |occurrence: u32, executed: u32| match occurrence {
        P0 => !has(executed, P1),
        P1 => !has(executed, P0),
        APPLY => has(executed, P1),
        AUTHOR_M => {
            (has(executed, P0) && !has(executed, APPLY))
                || (has(executed, P1) && has(executed, APPLY))
        }
        RECV_M => has(executed, AUTHOR_M),
        Q0 => has(executed, RECV_M) && !has(executed, Q1),
        Q1 => has(executed, RECV_M) && !has(executed, Q0),
        AUTHOR_Y => {
            (has(executed, Q0) && !has(executed, APPLY))
                || (has(executed, Q1) && has(executed, APPLY))
        }
        _ => false,
    };
    let accept = move |executed: u32| {
        has(executed, AUTHOR_Y)
            && ((has(executed, P0) && has(executed, Q0))
                || (has(executed, P1) && has(executed, Q1)))
    };
    let gate = Gate {
        count: 8,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(!gate.is_monotone(), "the equality guards are not monotone");
    let words = gate.complete_words();
    let grid: BTreeSet<(bool, bool, bool)> = words
        .iter()
        .map(|word| {
            let executed = mask(word);
            (has(executed, P1), has(executed, Q1), has(executed, APPLY))
        })
        .collect();
    let expected: BTreeSet<(bool, bool, bool)> = [(false, false, false), (true, true, true)]
        .into_iter()
        .collect();
    assert_eq!(grid, expected, "only the correlated branches are legal");
    let skeletons: BTreeSet<u32> = words.iter().map(|word| mask(word)).collect();
    assert_eq!(skeletons.len(), 2, "two skeletons, one per branch");
    let flipped_p = |executed: u32| executed ^ (1 << P0) ^ (1 << P1) ^ (1 << APPLY);
    for word in &words {
        assert!(
            !accept(flipped_p(mask(word))),
            "changing only the first choice breaks the endpoint"
        );
    }
}

/// Carrier G, outside the monotone premise: three inert hidden reports
/// under the trivial (monotone) gate, and an endpoint filter that
/// accepts exactly the orders `p q r` and `r q p`. The filter is not
/// generated by the gate, so the theorem does not apply, and every
/// adjacent transposition of either accepted order is rejected.
#[test]
fn test_history_sensitive_endpoints_carve_a_disconnected_pair() {
    let accepted: BTreeSet<Vec<u32>> = [alloc::vec![0, 1, 2], alloc::vec![2, 1, 0]]
        .into_iter()
        .collect();
    for word in &accepted {
        for neighbor in neighbors(word) {
            assert!(
                !accepted.contains(&neighbor),
                "no one-swap intermediate is accepted"
            );
        }
    }
    assert_eq!(components(&accepted).len(), 2);
}

/// A base-machine-shaped hidden schedule: two receipts, a report that
/// either receipt supports, a delivery that needs the first receipt,
/// and a hidden authoring with fixed testimony that the second receipt
/// must follow. Every guard is a monotone threshold once the fence is
/// read on the later occurrence, the family is union-closed, and the
/// slice is connected with distance equal to inversions
/// (`orGate_connected` is the kernel twin of the report guard).
#[test]
fn test_the_base_shaped_schedule_is_monotone_and_connected() {
    const R1: u32 = 0;
    const R2: u32 = 1;
    const REPORT: u32 = 2;
    const DELIVER: u32 = 3;
    const AUTHOR: u32 = 4;
    let has = |executed: u32, occurrence: u32| executed & (1 << occurrence) != 0;
    let enabled = move |occurrence: u32, executed: u32| match occurrence {
        R1 => true,
        AUTHOR | DELIVER => has(executed, R1),
        R2 => has(executed, AUTHOR),
        REPORT => has(executed, R1) || has(executed, R2),
        _ => false,
    };
    let accept = |executed: u32| executed == 0b1_1111;
    let gate = Gate {
        count: 5,
        enabled: &enabled,
        accept: &accept,
    };
    assert!(gate.is_monotone(), "thresholds and fences are monotone");
    let feasible = gate.feasible_sets();
    for &s in &feasible {
        for &t in &feasible {
            assert!(feasible.contains(&(s | t)), "union-closed");
        }
    }
    let words: BTreeSet<Vec<u32>> = gate.complete_words().into_iter().collect();
    assert!(words.len() > 2, "the report floats");
    let source = words.iter().next().expect("nonempty");
    let dist = distances(&words, source);
    assert_eq!(dist.len(), words.len(), "connected");
    for (word, &d) in &dist {
        assert_eq!(d, inversions(source, word));
    }
}
