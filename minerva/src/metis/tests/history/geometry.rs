extern crate alloc;
extern crate std;

use super::super::support::{Payload, arb_history, vv};
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget, ScheduleRankRefusal};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The properties' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// The largest schedule family a property enumerates whole; the generator's
/// worst case is `8! / (2!)^4 = 2520`.
const MAX_SCHEDULES: u64 = 4096;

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

/// Whether two retained occurrences are concurrent.
fn concurrent(history: &CausalHistory<'_, Payload>, left: Dot, right: Dot) -> bool {
    !precedes(history, left, right) && !precedes(history, right, left)
}

/// Replays a delivered down-set through its own frontier, one lawful step
/// at a time.
fn replay<'h, 'a>(
    history: &'h CausalHistory<'a, Payload>,
    delivered: &BTreeSet<Dot>,
) -> crate::metis::HistoryWalk<'h, 'a, Payload> {
    let mut walk = history.walk();
    while walk.delivered_len() < delivered.len() {
        let next = walk
            .frontier()
            .find(|dot| delivered.contains(dot))
            .expect("a down-set residue has a frontier member");
        let _ = walk.deliver(next).expect("a frontier step is lawful");
    }
    walk
}

/// Counts the schedule family through the public walk alone: an
/// implementation-blind twin of the shipped preflight.
fn walked_count(history: &CausalHistory<'_, Payload>) -> u64 {
    fn count_above(
        history: &CausalHistory<'_, Payload>,
        delivered: &BTreeSet<Dot>,
        memo: &mut BTreeMap<BTreeSet<Dot>, u64>,
    ) -> u64 {
        if delivered.len() == history.len() {
            return 1;
        }
        if let Some(&count) = memo.get(delivered) {
            return count;
        }
        let walk = replay(history, delivered);
        let mut count = 0u64;
        for dot in walk.frontier() {
            let mut next = delivered.clone();
            let _ = next.insert(dot);
            count = count.saturating_add(count_above(history, &next, memo));
        }
        let _ = memo.insert(delivered.clone(), count);
        count
    }
    count_above(history, &BTreeSet::new(), &mut BTreeMap::new())
}

/// The number of discordant concurrent pairs: pairs the two schedules
/// order oppositely.
fn discordant_pairs(history: &CausalHistory<'_, Payload>, left: &[Dot], right: &[Dot]) -> usize {
    let rank: BTreeMap<Dot, usize> = right
        .iter()
        .enumerate()
        .map(|(position, &dot)| (dot, position))
        .collect();
    let mut discordant = 0;
    for (early, &first) in left.iter().enumerate() {
        for &second in &left[early + 1..] {
            if concurrent(history, first, second) && rank[&first] > rank[&second] {
                discordant += 1;
            }
        }
    }
    discordant
}

/// Shortest adjacent-swap distances from `start` over the whole family, by
/// breadth-first search on the concurrent-exchange graph.
fn swap_distances(
    history: &CausalHistory<'_, Payload>,
    family: &[Vec<Dot>],
    start: &[Dot],
) -> BTreeMap<Vec<Dot>, usize> {
    let members: BTreeSet<&[Dot]> = family.iter().map(Vec::as_slice).collect();
    let mut distances: BTreeMap<Vec<Dot>, usize> = BTreeMap::new();
    let _ = distances.insert(start.to_vec(), 0);
    let mut queue: Vec<Vec<Dot>> = alloc::vec![start.to_vec()];
    let mut cursor = 0;
    while cursor < queue.len() {
        let schedule = queue[cursor].clone();
        cursor += 1;
        let here = distances[&schedule];
        for position in 0..schedule.len().saturating_sub(1) {
            let (first, second) = (schedule[position], schedule[position + 1]);
            if !concurrent(history, first, second) {
                continue;
            }
            let mut neighbor = schedule.clone();
            neighbor.swap(position, position + 1);
            assert!(
                members.contains(neighbor.as_slice()),
                "a concurrent exchange stays inside the family"
            );
            if !distances.contains_key(&neighbor) {
                let _ = distances.insert(neighbor.clone(), here + 1);
                queue.push(neighbor);
            }
        }
    }
    distances
}

/// The greedy schedule that drains `station`'s coordinate first: at every
/// cut, deliver the frontier occurrence whose testimony claims the least of
/// that station, ties broken by identity.
fn station_drain(history: &CausalHistory<'_, Payload>, station: u32) -> Vec<Dot> {
    let mut walk = history.walk();
    let mut order = Vec::with_capacity(history.len());
    while !walk.is_complete() {
        let next = walk
            .frontier()
            .min_by_key(|&dot| {
                let deps = &history
                    .event_of(dot)
                    .expect("a frontier dot is retained")
                    .deps;
                (deps.get(station), dot)
            })
            .expect("a validated residue has a frontier");
        let _ = walk.deliver(next).expect("a frontier step is lawful");
        order.push(next);
    }
    order
}

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// Every station coordinate any retained testimony mentions.
fn testimony_stations(history: &CausalHistory<'_, Payload>) -> BTreeSet<u32> {
    history
        .events()
        .flat_map(|event| event.deps.iter().map(|(station, _)| station))
        .collect()
}

/// The reachable down-sets of the interval, counted through the walk.
fn reachable_cut_count(history: &CausalHistory<'_, Payload>) -> u128 {
    let mut seen: BTreeSet<BTreeSet<Dot>> = BTreeSet::new();
    let _ = seen.insert(BTreeSet::new());
    let mut queue: Vec<BTreeSet<Dot>> = alloc::vec![BTreeSet::new()];
    let mut cursor = 0;
    while cursor < queue.len() {
        let delivered = queue[cursor].clone();
        cursor += 1;
        let walk = replay(history, &delivered);
        for dot in walk.frontier() {
            let mut next = delivered.clone();
            let _ = next.insert(dot);
            if seen.insert(next.clone()) {
                queue.push(next);
            }
        }
    }
    seen.len() as u128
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
    /// The shipped count agrees with an implementation-blind count walked
    /// over the public cut lattice, so the series-parallel decomposition is
    /// observationally silent (ruling R-105).
    #[test]
    fn prop_the_count_agrees_with_the_walked_cut_lattice(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        prop_assert_eq!(whole.count_schedules(), walked_count(&whole));
    }

    /// The swap metric is exact: the least number of adjacent concurrent
    /// exchanges between the normal form and any member equals the number
    /// of concurrent pairs the two order oppositely. Distance from the
    /// canon is therefore a one-read forensic measure, never a search.
    #[test]
    fn prop_the_swap_distance_is_the_discordant_concurrent_pair_count(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("the generator's families stay within the enumeration budget");
        let canon = whole.normal_schedule();
        let distances = swap_distances(&whole, &family, &canon);
        prop_assert_eq!(distances.len(), family.len());
        for member in &family {
            prop_assert_eq!(
                distances[member],
                discordant_pairs(&whole, &canon, member)
            );
        }
    }

    /// The per-station drains form a realizer: one occurrence precedes
    /// another exactly when every drain delivers it earlier, so the causal
    /// order is reconstructible from one canonical replay per testimony
    /// station.
    #[test]
    fn prop_the_station_drains_form_a_realizer(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let drains: Vec<BTreeMap<Dot, usize>> = testimony_stations(&whole)
            .into_iter()
            .map(|station| {
                station_drain(&whole, station)
                    .into_iter()
                    .enumerate()
                    .map(|(position, dot)| (dot, position))
                    .collect()
            })
            .collect();
        for first in whole.dots() {
            for second in whole.dots() {
                if first == second {
                    continue;
                }
                let unanimous = drains.iter().all(|rank| rank[&first] < rank[&second]);
                prop_assert_eq!(precedes(&whole, first, second), unanimous);
            }
        }
    }

    /// The reachable cut space respects the chain-cover bound: at most the
    /// product of `chain length + 1` over any chain cover. Width sets the
    /// number of factors, so it governs the exponential component of the
    /// combinatorial reads; chain length enters each factor polynomially.
    #[test]
    fn prop_the_reachable_cuts_respect_the_chain_cover_bound(
        history in arb_small_history(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let bound: u128 = greedy_chain_cover(&whole)
            .into_iter()
            .map(|length| length as u128 + 1)
            .product();
        prop_assert!(reachable_cut_count(&whole) <= bound);
    }

    /// At every depth the prefix strata partition the family: each
    /// stratum's size is the product of its halves' counts (the S383
    /// factorization, `segmentation.rs`, quantified here over every
    /// stratum of one depth at once), and the products sum to the whole
    /// count. The normalizer of any weighted stratum draw is therefore
    /// the total itself, which is why conditioning cannot recover a
    /// global uniform draw once the total saturates (ruling R-115).
    #[test]
    fn prop_the_depth_strata_partition_the_family(
        history in arb_small_history(),
        steps in any::<prop::sample::Index>(),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("the generator's families stay within the enumeration budget");
        let depth = steps.index(whole.len() + 1);

        let mut strata: BTreeMap<BTreeSet<Dot>, u64> = BTreeMap::new();
        for schedule in &family {
            *strata
                .entry(schedule[..depth].iter().copied().collect())
                .or_insert(0) += 1;
        }

        let mut total = 0u64;
        for (delivered, &observed) in &strata {
            let middle = replay(&whole, delivered).cut();
            let front_events: Vec<&Event<Payload>> = history
                .iter()
                .filter(|event| delivered.contains(&event_dot(event)))
                .collect();
            let back_events: Vec<&Event<Payload>> = history
                .iter()
                .filter(|event| !delivered.contains(&event_dot(event)))
                .collect();
            let front = CausalHistory::try_new(ClosedCut::bottom(), front_events, BUDGET)
                .expect("a stratum's prefix set is closed above bottom");
            let back = CausalHistory::try_new(middle, back_events, BUDGET)
                .expect("a stratum's residue is closed above its cut");
            let product = front.count_schedules() * back.count_schedules();
            prop_assert_eq!(product, observed);
            total += product;
        }
        prop_assert_eq!(total, whole.count_schedules());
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

/// A round-structured interval is an ordinal sum of antichains, so its
/// count is the closed product of the rounds' factorials: three rounds of
/// three stations give `(3!)^3 = 216`.
#[test]
fn test_a_round_structured_interval_counts_by_closed_arithmetic() {
    let mut events = Vec::new();
    let mut rank = 0u32;
    for round in 1u64..=3 {
        for station in 1u32..=3 {
            let deps: Vec<(u32, u64)> = (1u32..=3)
                .map(|other| (other, if other == station { round } else { round - 1 }))
                .collect();
            rank += 1;
            events.push(event(u64::from(rank), station, &deps, rank));
        }
    }
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(9))
        .expect("the round structure validates above bottom");
    assert_eq!(whole.count_schedules(), 216);
}

/// Disjoint station chains interleave freely, so the count is the
/// multinomial: three chains of two give `6! / (2!)^3 = 90`.
#[test]
fn test_disjoint_chains_count_by_the_multinomial() {
    let mut events = Vec::new();
    let mut rank = 0u32;
    for station in 1u32..=3 {
        for counter in 1u64..=2 {
            rank += 1;
            events.push(event(u64::from(rank), station, &[(station, counter)], rank));
        }
    }
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(6))
        .expect("disjoint chains validate above bottom");
    assert_eq!(whole.count_schedules(), 90);
}

/// Sixteen disjoint chains of sixteen events: `17^16` reachable cuts and
/// a schedule family far beyond `u64::MAX`.
fn sixteen_disjoint_chains() -> Vec<Event<u32>> {
    let mut events = Vec::new();
    let mut rank = 0u32;
    for station in 1u32..=16 {
        for counter in 1u64..=16 {
            rank += 1;
            events.push(event(u64::from(rank), station, &[(station, counter)], rank));
        }
    }
    events
}

/// A wide interval whose cut space no dynamic program could visit still
/// counts, saturated, through the decomposition. This exhibit is the cost
/// pin for the shape path: it terminates only because no cut is ever
/// visited.
#[test]
fn test_a_wide_interval_counts_beyond_the_cut_space() {
    let events = sixteen_disjoint_chains();
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(256))
        .expect("disjoint chains validate above bottom");
    assert_eq!(whole.count_schedules(), u64::MAX);
}

/// A saturated count names a family at or beyond the ceiling, so the
/// enumeration refuses at every budget, the ceiling budget included,
/// before any schedule materializes.
#[test]
fn test_a_saturated_family_is_refused_before_enumeration() {
    let events = sixteen_disjoint_chains();
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(256))
        .expect("disjoint chains validate above bottom");
    let refusal = whole
        .schedules(u64::MAX)
        .expect_err("a saturated family refuses at every budget");
    assert_eq!(refusal.count, u64::MAX);
}

/// Sixty-four stacked concurrent pairs: `2^64` schedules saturate the
/// count while the reachable cut space stays tiny (four states per
/// stacked pair), so a mutation of the rank read's saturation arm dies
/// fast on the walk instead of hanging in the cut program.
fn sixty_four_stacked_pairs() -> Vec<Event<u32>> {
    let mut events = Vec::new();
    let mut rank = 0u64;
    for step in 1u64..=64 {
        for station in [1u32, 2] {
            rank += 1;
            let other = 3 - station;
            let mut deps = alloc::vec![(station, step)];
            if step > 1 {
                deps.push((other, step - 1));
            }
            events.push(event(rank, station, &deps, 0));
        }
    }
    events
}

/// A long chain unranks on a deliberately small call stack: a forced
/// step selects without counting, so a chain-shaped stretch prices no
/// dynamic program and no depth at all (ruling R-114; the spelling that
/// counted every forced step recursively aborts here). The
/// `count_from` depth cure has its own regression, the prime-topped
/// chain above.
#[test]
fn test_a_long_chain_unranks_on_a_small_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            let mut events = Vec::new();
            for counter in 1u64..=640 {
                events.push(event(counter, 1, &[(1, counter)], 0));
            }
            let whole =
                CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(640))
                    .expect("a chain validates above bottom");
            assert_eq!(whole.count_schedules(), 1);
            let only = whole
                .schedule_at(0)
                .expect("rank zero names the chain's one schedule");
            assert_eq!(only, whole.normal_schedule());
        })
        .expect("the small-stack thread spawns");
    handle.join().expect("the walk completes without the stack");
}

/// A deep alternating series-parallel interval decomposes on a
/// deliberately small call stack: each level nests one parallel singleton
/// under one series successor, so the decomposition tree is linear in the
/// events and the recursive spelling aborts where the worklist does not
/// (ruling R-114). Only the count runs here: this interval's concurrency
/// width makes its cut space astronomically large, which is exactly the
/// walk cost PRD 0008 prices and the shape shortcut avoids.
#[test]
fn test_a_deep_alternating_interval_decomposes_on_a_small_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            const LEVELS: u32 = 128;
            let mut events = Vec::new();
            events.push(event(1, 1, &[(1, 1)], 0));
            let mut spine = alloc::vec![(1u32, 1u64)];
            for level in 1..=LEVELS {
                // The parallel singleton, concurrent with everything so far.
                events.push(event(u64::from(level), level + 1, &[(level + 1, 1)], 0));
                // The series successor, above everything so far, the
                // singleton included.
                spine.push((level + 1, 1));
                let counter = u64::from(level) + 1;
                spine[0] = (1, counter);
                events.push(event(counter, 1, &spine, 0));
            }
            let whole = CausalHistory::try_new(
                ClosedCut::bottom(),
                &events,
                HistoryBudget::new(events.len()),
            )
            .expect("the alternating interval validates above bottom");
            assert_eq!(
                whole.count_schedules(),
                u64::MAX,
                "the interleaving factors saturate"
            );
        })
        .expect("the small-stack thread spawns");
    handle
        .join()
        .expect("the decomposition ran on the worklist");
}

/// A prime interval under a long forced chain counts on a deliberately
/// small call stack: the N shape defeats the series-parallel shortcut,
/// so the cut counting program itself must traverse the chain's full
/// depth, iteratively over its worklist (ruling R-114; the recursive
/// spelling aborts here). The cut space stays tiny --- the N's few cuts
/// plus one state per chain link --- so only depth is at stake.
#[test]
fn test_a_prime_topped_chain_counts_on_a_small_stack() {
    let mut events = alloc::vec![
        event(1, 1, &[(1, 1)], 0),
        event(2, 3, &[(3, 1)], 1),
        event(3, 3, &[(3, 2)], 2),
        event(4, 2, &[(1, 1), (2, 1), (3, 1)], 3),
    ];
    for counter in 1u64..=420 {
        events.push(event(
            4 + counter,
            4,
            &[(1, 1), (2, 1), (3, 2), (4, counter)],
            0,
        ));
    }
    // The enumeration twin runs on the ordinary stack: its depth-first
    // recursion is the enumeration's own, not the rank read's.
    let family = {
        let whole = CausalHistory::try_new(
            ClosedCut::bottom(),
            &events,
            HistoryBudget::new(events.len()),
        )
        .expect("the prime-topped chain validates above bottom");
        whole.schedules(5).expect("the family enumerates")
    };
    let handle = std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(move || {
            let whole = CausalHistory::try_new(
                ClosedCut::bottom(),
                &events,
                HistoryBudget::new(events.len()),
            )
            .expect("the prime-topped chain validates above bottom");
            assert_eq!(whole.count_schedules(), 5, "the N's five extensions");
            for (rank, member) in family.iter().enumerate() {
                assert_eq!(
                    &whole
                        .schedule_at(u64::try_from(rank).expect("bounded"))
                        .expect("an in-range rank selects"),
                    member
                );
            }
        })
        .expect("the small-stack thread spawns");
    handle.join().expect("the counting ran on the worklist");
}

/// A saturated count closes almost nothing: every below-ceiling rank of
/// the `2^64` family still selects exactly (a subtractable branch count
/// is exact by the saturating arithmetic, and a saturated branch always
/// admits the remaining rank), and only the ceiling rank itself is
/// undecidable (ruling R-114). What saturation forecloses is drawing
/// ranks uniformly, which is the re-armed gate's regime, not this
/// read's.
#[test]
fn test_a_saturated_family_selects_below_the_ceiling_and_refuses_at_it() {
    let events = sixty_four_stacked_pairs();
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(128))
        .expect("stacked pairs validate above bottom");
    assert_eq!(whole.count_schedules(), u64::MAX, "2^64 saturates");
    for rank in [0, 1, u64::MAX - 1] {
        let schedule = whole
            .schedule_at(rank)
            .expect("a below-ceiling rank selects exactly");
        assert_eq!(schedule.len(), events.len());
        let mut walk = whole.walk();
        for &dot in &schedule {
            let _ = walk.deliver(dot).expect("a selected schedule is lawful");
        }
        assert!(walk.is_complete());
    }
    assert_ne!(
        whole.schedule_at(0).expect("selects"),
        whole.schedule_at(1).expect("selects"),
        "distinct ranks select distinct schedules"
    );
    assert_eq!(
        whole
            .schedule_at(u64::MAX)
            .expect_err("the ceiling rank of a saturated count is undecidable"),
        ScheduleRankRefusal::CountSaturated { rank: u64::MAX },
    );
}

/// Global saturation does not close the conditioned regime: the
/// stacked-pair family splits at its middle cut into halves whose counts
/// are exact (`2^32` each), a half-rank pair replays as one lawful
/// member passing through the cut, and distinct pairs name distinct
/// members. This composes the S383 factorization (`segmentation.rs`,
/// enumeration-grade there) with the S395 rank read in the regime
/// neither reaches alone: the whole family is neither enumerable nor
/// exactly counted, yet the conditioned read stays exact. No product of
/// counts is ever formed, so nothing widens and nothing saturates: the
/// pair itself is the replayable name (ruling R-115). Weighting strata
/// against each other still needs the total, so global uniformity stays
/// behind the re-armed gate.
#[test]
fn test_a_saturated_family_conditions_exactly_at_a_cut() {
    let events = sixty_four_stacked_pairs();
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(128))
        .expect("stacked pairs validate above bottom");
    assert_eq!(whole.count_schedules(), u64::MAX, "the total saturates");

    let (front_events, back_events): (Vec<&Event<u32>>, Vec<&Event<u32>>) = events
        .iter()
        .partition(|event| event.deps.get(event.stamp.station_id()) <= 32);
    let front = CausalHistory::try_new(ClosedCut::bottom(), front_events, HistoryBudget::new(64))
        .expect("the first thirty-two pairs are closed above bottom");
    let back = CausalHistory::try_new(front.tip().clone(), back_events, HistoryBudget::new(64))
        .expect("the last thirty-two pairs are closed above the middle cut");
    assert_eq!(front.count_schedules(), 1_u64 << 32, "an exact half count");
    assert_eq!(back.count_schedules(), 1_u64 << 32, "an exact half count");

    let ceiling = (1_u64 << 32) - 1;
    let mut seen: BTreeSet<Vec<Dot>> = BTreeSet::new();
    for (below, above) in [(0, 0), (12_345, ceiling), (ceiling, 6_789)] {
        let mut joined = front
            .schedule_at(below)
            .expect("a rank below the exact half count selects");
        joined.extend(
            back.schedule_at(above)
                .expect("a rank below the exact half count selects"),
        );
        let mut walk = whole.walk();
        for &dot in &joined[..front.len()] {
            let _ = walk.deliver(dot).expect("the front half is lawful");
        }
        assert_eq!(
            &walk.cut(),
            front.tip(),
            "the member passes through the cut"
        );
        for &dot in &joined[front.len()..] {
            let _ = walk.deliver(dot).expect("the back half is lawful");
        }
        assert!(walk.is_complete());
        assert!(seen.insert(joined), "distinct pairs name distinct members");
    }
}

/// The N-shaped interval is prime, so the count pays the cut dynamic
/// program and still answers exactly: the N poset has five linear
/// extensions.
#[test]
fn test_an_n_shaped_interval_pays_the_cut_dynamic_program() {
    let events = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 3, &[(3, 1)], 1),
        event(3, 3, &[(3, 2)], 2),
        event(4, 2, &[(1, 1), (2, 1), (3, 1)], 3),
    ];
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &events, HistoryBudget::new(4))
        .expect("the N shape validates above bottom");
    assert_eq!(whole.count_schedules(), 5);
}
