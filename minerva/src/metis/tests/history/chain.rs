extern crate alloc;

use super::super::support::{Payload, arb_history};
use crate::metis::{CausalHistory, CausalIdeal, ClosedCut, Dot, Event, HistoryBudget};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// Exhaustive reads stay below `2^8` cut states.
const MAX_MODEL_EVENTS: usize = 8;

/// The laws' evidence budget: the model bound, caller-declared.
const BUDGET: HistoryBudget = HistoryBudget::new(MAX_MODEL_EVENTS);

/// The largest schedule family a law enumerates whole; the generator's
/// worst case is `8! / (2!)^4 = 2520`.
const MAX_SCHEDULES: u64 = 4096;

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// Small histories keep exhaustive walks bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// A bounded history plus one arrival mask selecting the base drive.
fn arb_history_with_mask() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>)> {
    arb_small_history().prop_flat_map(|history| {
        let len = history.len();
        (Just(history), prop::collection::vec(any::<bool>(), len))
    })
}

/// Drives the masked arrivals through a fresh buffer and returns the
/// delivered witness plus the suffix the witness does not summarize.
fn witness_and_suffix<'a>(
    history: &'a [Event<Payload>],
    mask: &[bool],
) -> (ClosedCut, Vec<&'a Event<Payload>>) {
    let mut buffer = CausalIdeal::new();
    for (event, &keep) in history.iter().zip(mask) {
        if keep {
            buffer.insert(event.clone());
        }
    }
    while buffer.pop_ready().is_some() {}
    let base = ClosedCut::delivered_by(&buffer);
    let suffix = history
        .iter()
        .filter(|event| {
            let dot = event_dot(event);
            dot.counter() > base.as_vector().get(dot.station())
        })
        .collect();
    (base, suffix)
}

/// `SplitMix64`: the deterministic test stream behind the seeded walks.
///
/// The model owns its stream so every law is reproducible from its seed. A
/// shipped sampler would take the stream from the caller instead: randomness
/// is deployment policy, never this crate's (the R-99 counterweight).
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// An unbiased draw from `0..bound` by rejection, so no law inherits a
    /// modulo skew.
    fn below(&mut self, bound: u64) -> u64 {
        let zone = u64::MAX - u64::MAX % bound;
        loop {
            let draw = self.next();
            if draw < zone {
                return draw % bound;
            }
        }
    }
}

/// One lazy swap step, the Karzanov--Khachiyan chain's kernel over the
/// schedule class.
///
/// `draw` selects one of the `2 * (len - 1)` equiprobable outcomes: an
/// adjacent position and the lazy coin. A heads coin exchanges the pair at
/// that position exactly when the pair is concurrent; every other draw
/// returns the schedule unchanged. The kernel consults only dependency
/// vectors through the validated interval, so a step needs no enumerated
/// family: this is what lets a walk run where enumeration is refused.
fn swap_step(history: &CausalHistory<'_, Payload>, schedule: &[Dot], draw: u64) -> Vec<Dot> {
    let mut next = schedule.to_vec();
    let position = usize::try_from(draw >> 1).expect("a position draw is bounded") + 1;
    if draw & 1 == 1 {
        let left = &history
            .event_of(next[position - 1])
            .expect("a schedule names retained identities")
            .deps;
        let right = &history
            .event_of(next[position])
            .expect("a schedule names retained identities")
            .deps;
        if left.concurrent(right) {
            next.swap(position - 1, position);
        }
    }
    next
}

/// The kernel's off-diagonal support at one schedule: every adjacent
/// concurrent exchange, each reached by exactly one heads draw.
fn neighbors(history: &CausalHistory<'_, Payload>, schedule: &[Dot]) -> Vec<Vec<Dot>> {
    (1..schedule.len())
        .filter_map(|position| {
            let left = &history
                .event_of(schedule[position - 1])
                .expect("a schedule names retained identities")
                .deps;
            let right = &history
                .event_of(schedule[position])
                .expect("a schedule names retained identities")
                .deps;
            left.concurrent(right).then(|| {
                let mut swapped = schedule.to_vec();
                swapped.swap(position - 1, position);
                swapped
            })
        })
        .collect()
}

/// Whether `schedule` replays as a frontier walk of the interval. The check
/// is family-blind: it prices one walk, never one enumeration, so it stays
/// affordable exactly where `schedules(budget)` refuses.
fn replays(history: &CausalHistory<'_, Payload>, schedule: &[Dot]) -> bool {
    let mut walk = history.walk();
    for &dot in schedule {
        if walk.deliver(dot).is_err() {
            return false;
        }
    }
    walk.is_complete()
}

proptest! {
    /// Every kernel outcome is lawful without consulting the family: each
    /// of the `2 * (len - 1)` draws yields the schedule itself or one
    /// adjacent concurrent exchange, every outcome replays as a frontier
    /// walk, and the outcomes are exactly the self-loop plus the neighbor
    /// set. At least half of all draws stay put, the lazy floor that makes
    /// the chain aperiodic.
    #[test]
    fn prop_every_kernel_outcome_is_lawful_family_blind(
        (history, mask) in arb_history_with_mask(),
        seed in any::<u64>(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        prop_assume!(whole.len() >= 2);

        let mut stream = SplitMix64(seed);
        let mut schedule = whole.normal_schedule();
        for _ in 0..16 {
            let draws = 2 * (u64::try_from(whole.len()).expect("bounded") - 1);
            let mut stays = 0u64;
            let mut moved: BTreeSet<Vec<Dot>> = BTreeSet::new();
            for draw in 0..draws {
                let outcome = swap_step(&whole, &schedule, draw);
                prop_assert!(replays(&whole, &outcome));
                if outcome == schedule {
                    stays += 1;
                } else {
                    let _ = moved.insert(outcome);
                }
            }
            let expected: BTreeSet<Vec<Dot>> =
                neighbors(&whole, &schedule).into_iter().collect();
            prop_assert_eq!(&moved, &expected);
            prop_assert!(2 * stays >= draws);

            schedule = swap_step(&whole, &schedule, stream.below(draws));
        }
    }

    /// On the enumerated family the kernel is symmetric and closed: every
    /// neighbor is a family member, and the neighbor relation is mutual.
    /// With the uniform draw this makes the transition matrix doubly
    /// stochastic, so the uniform distribution is stationary; with the
    /// S376 connectivity law (the neighbor graph is connected) and the
    /// lazy floor, uniform is the unique limit.
    #[test]
    fn prop_the_kernel_is_symmetric_and_closed_on_the_family(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family: BTreeSet<Vec<Dot>> = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling")
            .into_iter()
            .collect();

        for member in &family {
            for neighbor in neighbors(&whole, member) {
                prop_assert!(family.contains(&neighbor));
                prop_assert!(neighbors(&whole, &neighbor).contains(member));
            }
        }
    }

    /// The kernel's support graph reaches the whole family from the normal
    /// schedule: irreducibility, restated over the public type through the
    /// chain's own kernel rather than the S376 model's edge set.
    #[test]
    fn prop_the_kernel_support_reaches_the_whole_family(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let family: BTreeSet<Vec<Dot>> = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling")
            .into_iter()
            .collect();

        let start = whole.normal_schedule();
        let mut visited: BTreeSet<Vec<Dot>> = BTreeSet::from([start.clone()]);
        let mut queue: Vec<Vec<Dot>> = alloc::vec![start];
        while let Some(member) = queue.pop() {
            for neighbor in neighbors(&whole, &member) {
                if visited.insert(neighbor.clone()) {
                    queue.push(neighbor);
                }
            }
        }
        prop_assert_eq!(visited, family);
    }

    /// Sampling composes with the budget refusal: where `schedules(budget)`
    /// refuses with the exact count, the seeded walk still yields
    /// representatives, and each one is verified lawful by its own replay,
    /// never by the enumeration the budget priced out.
    #[test]
    fn prop_sampling_survives_the_budget_refusal(
        (history, mask) in arb_history_with_mask(),
        seed in any::<u64>(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let count = whole.count_schedules();
        prop_assume!(count > 1);

        let refused = whole.schedules(count - 1).unwrap_err();
        prop_assert_eq!(refused.count, count);

        let draws = 2 * (u64::try_from(whole.len()).expect("bounded") - 1);
        let mut stream = SplitMix64(seed);
        let mut schedule = whole.normal_schedule();
        let burn_in = 64 * whole.len();
        for _ in 0..burn_in {
            schedule = swap_step(&whole, &schedule, stream.below(draws));
        }
        let mut sampled: BTreeSet<Vec<Dot>> = BTreeSet::new();
        for _ in 0..8 {
            for _ in 0..whole.len() {
                schedule = swap_step(&whole, &schedule, stream.below(draws));
            }
            prop_assert!(replays(&whole, &schedule));
            let _ = sampled.insert(schedule.clone());
        }
        prop_assert!(!sampled.is_empty());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The iterated step distribution converges to uniform, numerically:
    /// deterministic `f64` iteration of the full distribution from the
    /// normal schedule, with the total-variation distance to uniform
    /// non-increasing (tolerance `10^-12`) and below `10^-3` within the
    /// horizon. The reach is stated honestly: sampled generated families
    /// of at most 256 schedules, 48 cases per run, floating-point
    /// arithmetic rather than exact. Beyond that bound the honest
    /// statement stays a mixing-time bound, never a guarantee (R-99).
    #[test]
    fn prop_the_iterated_distribution_converges_numerically(
        (history, mask) in arb_history_with_mask(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base, suffix, BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        prop_assume!(whole.len() >= 2);
        let family = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");
        prop_assume!(family.len() <= 256);

        let index: BTreeMap<Vec<Dot>, usize> = family
            .iter()
            .cloned()
            .zip(0..)
            .collect();
        let neighbor_indices: Vec<Vec<usize>> = family
            .iter()
            .map(|member| {
                neighbors(&whole, member)
                    .into_iter()
                    .map(|neighbor| index[&neighbor])
                    .collect()
            })
            .collect();

        let states = family.len();
        let draws = 2.0 * f64::from(u32::try_from(whole.len() - 1).expect("a bounded interval"));
        let uniform = 1.0 / f64::from(u32::try_from(states).expect("a bounded family"));
        let variation = |distribution: &[f64]| -> f64 {
            0.5 * distribution
                .iter()
                .map(|&mass| {
                    if mass > uniform { mass - uniform } else { uniform - mass }
                })
                .sum::<f64>()
        };

        let mut current = alloc::vec![0.0f64; states];
        current[index[&whole.normal_schedule()]] = 1.0;
        let mut distance = variation(&current);
        let mut converged = false;
        for _ in 0..4096 {
            let mut next = alloc::vec![0.0f64; states];
            for (state, &mass) in current.iter().enumerate() {
                let exits =
                    f64::from(u32::try_from(neighbor_indices[state].len()).expect("bounded"));
                next[state] += mass * (1.0 - exits / draws);
                for &neighbor in &neighbor_indices[state] {
                    next[neighbor] += mass / draws;
                }
            }
            current = next;
            let advanced = variation(&current);
            prop_assert!(advanced <= distance + 1e-12);
            distance = advanced;
            if distance < 1e-3 {
                converged = true;
                break;
            }
        }
        prop_assert!(converged);
    }
}

/// The seeded walk visits a fixed antichain family evenly: three pairwise
/// concurrent occurrences give six schedules, and one deterministic stream
/// spreads its visits across all of them. The bounds are loose by design;
/// the full-distribution law above carries the sharper claim.
#[test]
fn test_the_seeded_walk_spreads_over_the_antichain_family() {
    use super::super::support::build_history;

    let history = build_history(
        3,
        &[(0, alloc::vec![]), (1, alloc::vec![]), (2, alloc::vec![])],
    );
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
        .expect("an antichain is closed from bottom");
    assert_eq!(whole.count_schedules(), 6);

    let draws = 2 * (u64::try_from(whole.len()).expect("bounded") - 1);
    let mut stream = SplitMix64(0x5379_0001);
    let mut schedule = whole.normal_schedule();
    let mut visits: BTreeMap<Vec<Dot>, u64> = BTreeMap::new();
    for _ in 0..6_000 {
        schedule = swap_step(&whole, &schedule, stream.below(draws));
        *visits.entry(schedule.clone()).or_insert(0) += 1;
    }
    assert_eq!(visits.len(), 6, "every family member is visited");
    for &count in visits.values() {
        assert!((500..=2_000).contains(&count), "visits stay near uniform");
    }
}

/// Stepwise-uniform frontier choice is not the uniform family draw, and
/// the uniform family draw is not pairwise-neutral. One edge plus one
/// free rider gives three schedules; choosing uniformly among the
/// frontier at every step weights them `1/2, 1/4, 1/4` (the walk-tree
/// products, computed exactly), so no member receives the uniform
/// `1/3`, while the uniform draw itself places the rider after the
/// edge's foot with probability `2/3`, never a neutral `1/2`.
/// Uniformity comes from the caller's rank draw over the exact count
/// (ruling R-114) and is uniformity over schedules, never a per-step
/// tie-break rule and never a pairwise-precedence guarantee (ruling
/// R-116).
#[test]
fn test_stepwise_uniform_choice_is_not_the_uniform_family_draw() {
    use super::super::support::build_history;

    // Station 1 authors the edge (its first occurrence precedes its
    // second); station 2's rider is concurrent with both ends.
    let history = build_history(
        2,
        &[(0, alloc::vec![]), (0, alloc::vec![]), (1, alloc::vec![])],
    );
    let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
        .expect("the edge and its rider are closed from bottom");
    assert_eq!(whole.count_schedules(), 3);
    let family = whole.schedules(3).expect("three schedules enumerate");

    // The stepwise-uniform probability of a member is the product of one
    // over the frontier size at every step: exact as a denominator.
    let mut denominators = Vec::new();
    for schedule in &family {
        let mut walk = whole.walk();
        let mut denominator = 1u64;
        for &dot in schedule {
            denominator *= u64::try_from(walk.frontier().count()).expect("bounded");
            let _ = walk.deliver(dot).expect("a family member replays");
        }
        denominators.push(denominator);
    }
    denominators.sort_unstable();
    assert_eq!(
        denominators,
        [2, 4, 4],
        "the walk tree weights 1/2, 1/4, 1/4"
    );
    assert!(
        denominators.iter().all(|&denominator| denominator != 3),
        "no member receives the uniform third"
    );

    // Under the uniform family draw the rider leads the edge's foot in
    // exactly one member of three.
    let foot = Dot::from_parts(1, 1).expect("station one's first occurrence");
    let rider = Dot::from_parts(2, 1).expect("station two's first occurrence");
    let place = |schedule: &[Dot], target: Dot| -> usize {
        schedule
            .iter()
            .position(|&dot| dot == target)
            .expect("a family member delivers every occurrence")
    };
    let rider_leads = family
        .iter()
        .filter(|schedule| place(schedule, rider) < place(schedule, foot))
        .count();
    assert_eq!(rider_leads, 1, "pairwise precedence is 2/3, never 1/2");
}
