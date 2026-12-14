use super::*;

proptest! {
    /// An upward threshold holds at a reachable cut if and only if it holds
    /// at the tip.
    #[test]
    fn prop_threshold_reachability_collapses_to_the_tip(
        script in prop::collection::vec((any::<bool>(), any::<bool>()), 0..=6),
        (theta_one, theta_two) in (0u64..=4, 0u64..=4),
    ) {
        let events = scripted_events(&script);
        let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
            .expect("a scripted run validates above bottom");
        let mut cuts: BTreeSet<[u64; 2]> = BTreeSet::new();
        collect_cuts(&history.walk(), &mut cuts);
        let tip = tip_coordinates(&history);
        for cut in &cuts {
            prop_assert!(cut[0] <= tip[0] && cut[1] <= tip[1]);
        }
        prop_assert!(cuts.contains(&tip));
        prop_assert_eq!(
            cuts.iter().any(|cut| cut[0] >= theta_one && cut[1] >= theta_two),
            tip[0] >= theta_one && tip[1] >= theta_two
        );
    }
}

/// Returns each coordinate's shortfall from its threshold.
fn deficit(tip: [u64; 2]) -> [u64; 2] {
    [
        THETA[0].saturating_sub(tip[0]),
        THETA[1].saturating_sub(tip[1]),
    ]
}

/// Records acceptance for every gain through the threshold. Monotonicity
/// makes this finite probe window exhaustive.
fn threshold_signature(tip: [u64; 2]) -> Vec<bool> {
    let mut signature = Vec::new();
    for gain_one in 0..=THETA[0] {
        for gain_two in 0..=THETA[1] {
            signature.push(
                tip[0].saturating_add(gain_one) >= THETA[0]
                    && tip[1].saturating_add(gain_two) >= THETA[1],
            );
        }
    }
    signature
}

/// Deficits and residual signatures induce the same classes. The
/// exhaustive tips realize all `(theta_1 + 1) * (theta_2 + 1)` classes.
/// Station-local chains realize every probe gain, so realizability merges
/// no classes. Complemented polarity gives the safety monitor.
#[test]
fn test_the_deficit_interface_is_exact_with_one_class_per_deficit() {
    let mut tips: Vec<[u64; 2]> = Vec::new();
    for first in 0..=3u64 {
        for second in 0..=3u64 {
            let events = two_chain_events(first, second);
            let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
                .expect("two independent chains validate above bottom");
            assert_eq!(tip_coordinates(&history), [first, second]);
            tips.push([first, second]);
        }
    }
    let mut classes: BTreeSet<Vec<bool>> = BTreeSet::new();
    for &left in &tips {
        let _ = classes.insert(threshold_signature(left));
        for &right in &tips {
            assert_eq!(
                threshold_signature(left) == threshold_signature(right),
                deficit(left) == deficit(right)
            );
        }
    }
    // (theta_1 + 1) * (theta_2 + 1) at theta = (2, 2).
    assert_eq!(classes.len(), 9);
}

/// Checks that a gain stays within the counter domain.
fn applicable(tip: [u64; 2], gain: [u64; 2]) -> bool {
    tip[0].checked_add(gain[0]).is_some() && tip[1].checked_add(gain[1]).is_some()
}

/// The carrier leaves `GAIN_BOUND` headroom in every coordinate. This
/// makes the gain action total and class-uniform. Without that margin,
/// enabledness splits the zero-deficit class at the counter ceiling even
/// though defined residuals agree. Reaching the ceiling above a witnessed
/// base would require retaining `u64::MAX` occurrences.
#[test]
fn test_the_carrier_restriction_makes_the_gain_action_total() {
    const GAIN_BOUND: u64 = 4;
    let margin = u64::MAX - GAIN_BOUND;
    // The top corner accepts the largest label.
    assert!(applicable([margin, margin], [GAIN_BOUND, GAIN_BOUND]));

    // Outside the carrier, enabledness splits the zero-deficit class.
    let low = [THETA[0], THETA[1]];
    let high = [u64::MAX, THETA[1]];
    assert_eq!(deficit(low), [0, 0]);
    assert_eq!(deficit(high), [0, 0]);
    let gain = [1u64, 0];
    assert!(applicable(low, gain));
    assert!(!applicable(high, gain));

    // Defined transitions preserve the residual class.
    assert_eq!(threshold_signature(low), threshold_signature(high));
    assert_eq!(deficit([low[0] + gain[0], low[1] + gain[1]]), [0, 0]);
}

/// Materializes a base-relative gain above the history's tip. Each event
/// carries the full base-tip knowledge, so the result is a same-history
/// continuation for cross-dependent prefixes. Checked addition enforces
/// the carrier's counter margin.
fn extension_events(
    history: &CausalHistory<'_, u32>,
    gain_one: u64,
    gain_two: u64,
) -> Vec<Event<u32>> {
    let tip = history.tip().as_vector();
    let mut events = Vec::new();
    let mut rank = 300u64;
    for (station, gain) in [(STATIONS[0], gain_one), (STATIONS[1], gain_two)] {
        let start = tip.get(station);
        for step in 1..=gain {
            let counter = start
                .checked_add(step)
                .expect("the gain label stays below the counter ceiling");
            let mut deps = tip.clone();
            deps.observe(station, counter);
            rank += 1;
            events.push(Event {
                stamp: Kairos::new(rank, 0, station, 0u16),
                deps,
                payload: 0,
            });
        }
    }
    events
}

/// Builds a prefix whose station-1 events know the station-2 chain.
fn cross_dependent_events(first: u64, second: u64) -> Vec<Event<u32>> {
    let mut events = chain(STATIONS[1], 0, second, 200);
    for step in 1..=first {
        let deps: Vec<(u32, u64)> = if second == 0 {
            alloc::vec![(STATIONS[0], step)]
        } else {
            alloc::vec![(STATIONS[0], step), (STATIONS[1], second)]
        };
        events.push(event(100 + step, STATIONS[0], &deps, 0));
    }
    events
}

proptest! {
    /// The deficit kernel is a right congruence under common base-relative
    /// gain labels. The prefixes can have unequal tips and cross-station
    /// dependencies. Each gain is a same-history continuation, and each
    /// union revalidates.
    #[test]
    fn prop_the_deficit_kernel_is_a_right_congruence(
        (deficit_one, deficit_two) in (0u64..=2, 0u64..=2),
        (slack_a_one, slack_a_two) in (0u64..=2, 0u64..=2),
        (slack_b_one, slack_b_two) in (0u64..=2, 0u64..=2),
        (gain_one, gain_two) in (0u64..=3, 0u64..=3),
    ) {
        let coordinate = |shortfall: u64, theta: u64, slack: u64| {
            if shortfall > 0 { theta - shortfall } else { theta + slack }
        };
        let tip_a = [
            coordinate(deficit_one, THETA[0], slack_a_one),
            coordinate(deficit_two, THETA[1], slack_a_two),
        ];
        let tip_b = [
            coordinate(deficit_one, THETA[0], slack_b_one),
            coordinate(deficit_two, THETA[1], slack_b_two),
        ];
        prop_assert_eq!(deficit(tip_a), deficit(tip_b));

        let left_events = cross_dependent_events(tip_a[0], tip_a[1]);
        let left = CausalHistory::try_new(ClosedCut::bottom(), &left_events, BUDGET)
            .expect("a cross-dependent prefix validates above bottom");
        let right_events = cross_dependent_events(tip_b[0], tip_b[1]);
        let right = CausalHistory::try_new(ClosedCut::bottom(), &right_events, BUDGET)
            .expect("a cross-dependent prefix validates above bottom");

        let left_gain = extension_events(&left, gain_one, gain_two);
        let left_extended = CausalHistory::try_new(left.tip().clone(), &left_gain, BUDGET)
            .expect("full-knowledge gains validate above the witnessed cut");
        let right_gain = extension_events(&right, gain_one, gain_two);
        let right_extended = CausalHistory::try_new(right.tip().clone(), &right_gain, BUDGET)
            .expect("full-knowledge gains validate above the witnessed cut");

        // Revalidate each composite union and compare its tip.
        let roomy = HistoryBudget::new(16);
        let left_union: Vec<&Event<u32>> = left_events.iter().chain(left_gain.iter()).collect();
        let left_whole = CausalHistory::try_new(ClosedCut::bottom(), left_union, roomy)
            .expect("the composite union revalidates whole");
        prop_assert_eq!(
            tip_coordinates(&left_whole),
            tip_coordinates(&left_extended)
        );
        let right_union: Vec<&Event<u32>> = right_events.iter().chain(right_gain.iter()).collect();
        let right_whole = CausalHistory::try_new(ClosedCut::bottom(), right_union, roomy)
            .expect("the composite union revalidates whole");
        prop_assert_eq!(
            tip_coordinates(&right_whole),
            tip_coordinates(&right_extended)
        );

        prop_assert_eq!(
            deficit(tip_coordinates(&left_extended)),
            deficit(tip_coordinates(&right_extended))
        );
        prop_assert_eq!(
            threshold_signature(tip_coordinates(&left_extended)),
            threshold_signature(tip_coordinates(&right_extended))
        );
    }
}
