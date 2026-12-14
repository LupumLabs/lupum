extern crate alloc;

use super::super::support::{Payload, arb_history, vv};
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The properties' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// Small histories keep exhaustive reads bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// Whether the retained occurrence `left` causally precedes `right`,
/// re-derived from testimony alone.
fn precedes(history: &CausalHistory<'_, Payload>, left: Dot, right: Dot) -> bool {
    let left = &history
        .event_of(left)
        .expect("a retained dot has an event")
        .deps;
    let right = &history
        .event_of(right)
        .expect("a retained dot has an event")
        .deps;
    left.happens_before(right)
}

/// The pairwise comparability of the retained occurrences, by position.
fn comparability(history: &CausalHistory<'_, Payload>) -> Vec<Vec<bool>> {
    let dots: Vec<Dot> = history.dots().collect();
    dots.iter()
        .map(|&left| {
            dots.iter()
                .map(|&right| {
                    left != right
                        && (precedes(history, left, right) || precedes(history, right, left))
                })
                .collect()
        })
        .collect()
}

/// The number of members in a subset mask.
fn popcount(mask: usize) -> usize {
    mask.count_ones() as usize
}

/// Whether every pair inside `mask` is comparable (`want` true, a chain)
/// or incomparable (`want` false, an antichain).
fn pairwise(comparable: &[Vec<bool>], mask: usize, want: bool) -> bool {
    (0..comparable.len()).all(|first| {
        mask & (1 << first) == 0
            || (first + 1..comparable.len())
                .all(|second| mask & (1 << second) == 0 || comparable[first][second] == want)
    })
}

/// The least number of chains (`want` true) or antichains (`want` false)
/// partitioning each subset, by subset dynamic program. A union of `k`
/// such blocks disjointifies into a partition, so "subset with cover at
/// most `k`" is exactly "union of at most `k` blocks".
fn least_blocks(comparable: &[Vec<bool>], want: bool) -> Vec<usize> {
    let full = 1usize << comparable.len();
    let related: Vec<bool> = (0..full)
        .map(|mask| pairwise(comparable, mask, want))
        .collect();
    let mut blocks = alloc::vec![usize::MAX; full];
    blocks[0] = 0;
    for mask in 1..full {
        let mut sub = mask;
        while sub != 0 {
            if related[sub] && blocks[mask & !sub] != usize::MAX {
                blocks[mask] = blocks[mask].min(blocks[mask & !sub] + 1);
            }
            sub = (sub - 1) & mask;
        }
    }
    blocks
}

/// The successive gains of the largest union of `k` blocks, `k` ascending:
/// the Greene partition for chains, its claimed conjugate for antichains.
/// Gains are strictly positive until the whole interval is covered, so
/// dropping non-gains truncates only the saturated tail.
fn gains(blocks: &[usize], members: usize) -> Vec<usize> {
    let mut parts = Vec::new();
    let mut covered = 0usize;
    for budget in 1..=members {
        let largest = (0..blocks.len())
            .filter(|&mask| blocks[mask] <= budget)
            .map(popcount)
            .max()
            .unwrap_or(0);
        if largest > covered {
            parts.push(largest - covered);
            covered = largest;
        }
    }
    parts
}

/// The Greene chain partition and the Greene--Kleitman antichain
/// partition of the interval, by direct enumeration over subsets.
fn greene_partitions(history: &CausalHistory<'_, Payload>) -> (Vec<usize>, Vec<usize>) {
    let comparable = comparability(history);
    let chain_gains = gains(&least_blocks(&comparable, true), history.len());
    let antichain_gains = gains(&least_blocks(&comparable, false), history.len());
    (chain_gains, antichain_gains)
}

/// The conjugate of a partition: column heights of its diagram.
fn conjugate(partition: &[usize]) -> Vec<usize> {
    let columns = partition.first().copied().unwrap_or(0);
    (1..=columns)
        .map(|column| partition.iter().filter(|&&part| part >= column).count())
        .collect()
}

/// The largest antichain size, read directly from the antichain partition's
/// first budget.
fn width_of(history: &CausalHistory<'_, Payload>) -> usize {
    greene_partitions(history).1.first().copied().unwrap_or(0)
}

/// A chain cover by greedy placement along the normal schedule: each
/// occurrence extends the first chain whose top precedes it.
fn greedy_chain_cover(history: &CausalHistory<'_, Payload>) -> Vec<usize> {
    let mut tops: Vec<Dot> = Vec::new();
    let mut lengths: Vec<usize> = Vec::new();
    for dot in history.normal_schedule() {
        if let Some(chain) = tops.iter().position(|&top| precedes(history, top, dot)) {
            tops[chain] = dot;
            lengths[chain] += 1;
        } else {
            tops.push(dot);
            lengths.push(1);
        }
    }
    lengths
}

proptest! {
    /// Greene--Kleitman conjugacy, re-derived over the shipped type: the
    /// successive gains of the largest unions of `k` chains and of `k`
    /// antichains are conjugate partitions of the event count. The
    /// projections the tree already reads are this one object's shadows:
    /// the first chain part is the layer count (height), the first
    /// antichain part bounds every layer's size (width), and the
    /// classical endpoints are the conjugacy's own first column read both
    /// ways (Dilworth and Mirsky). A failure here would refute a 1976
    /// theorem over our own representation, which is exactly what makes
    /// it a good tripwire.
    #[test]
    fn prop_the_greene_partitions_are_conjugate(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let (chain_parts, antichain_parts) = greene_partitions(&whole);

        prop_assert_eq!(chain_parts.iter().sum::<usize>(), whole.len());
        prop_assert_eq!(antichain_parts.iter().sum::<usize>(), whole.len());
        prop_assert!(chain_parts.windows(2).all(|pair| pair[0] >= pair[1]));
        prop_assert!(antichain_parts.windows(2).all(|pair| pair[0] >= pair[1]));

        let conjugated = conjugate(&chain_parts);
        prop_assert_eq!(&conjugated, &antichain_parts);

        prop_assert_eq!(chain_parts.first().copied().unwrap_or(0), whole.layers().len());
        let width = antichain_parts.first().copied().unwrap_or(0);
        for layer in whole.layers() {
            prop_assert!(layer.len() <= width);
        }
    }

    /// Any chain cover has at least width-many chains (the Dilworth lower
    /// bound), so the greedy cover the S386 cut-space bound uses can never
    /// beat the conjugate's first part; the conjugacy law says an optimal
    /// cover meets it.
    #[test]
    fn prop_the_greedy_chain_cover_respects_the_width_floor(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        prop_assert!(greedy_chain_cover(&whole).len() >= width_of(&whole));
    }
}

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// The two-round shape's whole concurrency profile in one object: three
/// two-station chains give the chain partition `(2, 2, 2)`, two
/// three-station rounds give the antichain partition `(3, 3)`, and the
/// two are conjugate diagrams of one shape whose projections (height 2,
/// width 3) the tree previously read separately.
#[test]
fn test_the_round_shape_has_the_conjugate_profile() {
    let mut events = Vec::new();
    let mut rank = 0u32;
    for round in 1u64..=2 {
        for station in 1u32..=3 {
            let deps: Vec<(u32, u64)> = (1u32..=3)
                .map(|other| (other, if other == station { round } else { round - 1 }))
                .collect();
            rank += 1;
            events.push(event(u64::from(rank), station, &deps, rank));
        }
    }
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(6))
        .expect("the round structure validates above bottom");
    let (chain_parts, antichain_parts) = greene_partitions(&whole);
    assert_eq!(chain_parts, alloc::vec![2, 2, 2]);
    assert_eq!(antichain_parts, alloc::vec![3, 3]);
}
