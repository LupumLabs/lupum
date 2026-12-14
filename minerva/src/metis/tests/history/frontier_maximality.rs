//! The frontier-maximality boundary (S426, ruling R-132).
//!
//! The combined testimony fold is the greatest common cut forced by the
//! explicit per-peer lower bounds. It is not a complete statistic for facts
//! over the peer-indexed profile. Fair extension of a legal prefix also does
//! not supply the evidence-equivalent prefix needed to turn that algebraic
//! statement into an epistemic maximality theorem. Aggregate completeness
//! needs only an all-peer counterexample; peer-indexed completeness needs a
//! counterexample for the named peer.

extern crate alloc;

use super::super::support::{arb_vv, vv};
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Event, HistoryBudget, VersionVector, WalkError};
use alloc::vec;
use core::cmp::Ordering;
use proptest::prelude::*;

fn at_most(left: &VersionVector, right: &VersionVector) -> bool {
    matches!(
        left.partial_cmp(right),
        Some(Ordering::Less | Ordering::Equal)
    )
}

fn combined_slots(
    reports: [&VersionVector; 2],
    witnesses: [&VersionVector; 2],
) -> [VersionVector; 2] {
    [
        reports[0].merge(witnesses[0]),
        reports[1].merge(witnesses[1]),
    ]
}

fn common_frontier(slots: &[VersionVector; 2]) -> VersionVector {
    slots[0].meet(&slots[1])
}

/// The combined fold has the exact algebraic universal property available
/// without assumptions about hidden states: every cut below each peer's
/// explicit lower bound is below their meet.
#[test]
fn test_the_combined_frontier_is_the_greatest_explicit_common_lower_bound() {
    let report_a = vv(&[(1, 2)]);
    let report_b = vv(&[(1, 1), (2, 2)]);
    let witness_a = vv(&[(1, 1), (2, 3)]);
    let witness_b = vv(&[(1, 3), (2, 1)]);
    let slots = combined_slots([&report_a, &report_b], [&witness_a, &witness_b]);
    let frontier = common_frontier(&slots);

    assert_eq!(frontier, vv(&[(1, 2), (2, 2)]));

    for station_one in 0..=3 {
        for station_two in 0..=3 {
            let candidate = vv(&[(1, station_one), (2, station_two)]);
            if slots.iter().all(|slot| at_most(&candidate, slot)) {
                assert!(
                    at_most(&candidate, &frontier),
                    "common lower bound escaped the meet: {candidate:?}"
                );
            }
        }
    }
}

proptest! {
    /// The example above is representation-facing; this property checks the
    /// universal law over arbitrary canonical report, witness, and candidate
    /// vectors from the shared generator.
    #[test]
    fn prop_the_combined_frontier_is_the_greatest_explicit_common_lower_bound(
        report_a in arb_vv(),
        report_b in arb_vv(),
        witness_a in arb_vv(),
        witness_b in arb_vv(),
        candidate in arb_vv(),
    ) {
        let slots = combined_slots([&report_a, &report_b], [&witness_a, &witness_b]);
        let frontier = common_frontier(&slots);

        prop_assert!(slots.iter().all(|slot| at_most(&frontier, slot)));
        prop_assert_eq!(
            slots.iter().all(|slot| at_most(&candidate, slot)),
            at_most(&candidate, &frontier),
        );
    }
}

/// Meeting the peer profile erases attribution. Equal aggregate frontiers can
/// therefore disagree on the future-invariant fact that one named peer has
/// witnessed a cut, even when every claim is honest.
#[test]
fn test_the_common_frontier_is_not_complete_for_peer_indexed_facts() {
    let bottom = VersionVector::new();
    let cut = vv(&[(1, 1)]);

    let first_profile = [cut.clone(), bottom.clone()];
    let second_profile = [bottom, cut.clone()];

    assert_eq!(
        common_frontier(&first_profile),
        common_frontier(&second_profile)
    );
    assert!(at_most(&cut, &first_profile[0]));
    assert!(!at_most(&cut, &second_profile[0]));
}

/// Tail fairness starts after a legal prefix. It cannot manufacture another
/// prefix with the same observation and less hidden knowledge. This one-state
/// stuttering system has a fair extension after every finite continuation,
/// yet its sole observation already forces a hidden witnessed fact that the
/// explicit lower bound omits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    observation: u8,
    explicit_lower_bound: bool,
    peer_has_witnessed: bool,
}

struct FairStutteringSystem {
    point: Point,
}

impl FairStutteringSystem {
    fn countermodel() -> Self {
        Self {
            point: Point {
                observation: 0,
                explicit_lower_bound: false,
                peer_has_witnessed: true,
            },
        }
    }

    fn finite_prefix(&self, len: usize) -> alloc::vec::Vec<Point> {
        vec![self.point; len]
    }

    fn embeds_in_fair_run(&self, prefix: &[Point]) -> bool {
        // The only enabled transition is the self-loop. Repeating it extends
        // every accepted prefix and takes the enabled transition forever.
        prefix.iter().all(|point| point == &self.point)
    }

    fn knows_peer_has_witnessed(&self, observation: u8) -> bool {
        // The system has one possible point. Its observation class is either
        // that singleton or empty; callers below use the reachable class.
        self.point.observation != observation || self.point.peer_has_witnessed
    }
}

#[test]
fn test_fair_extension_does_not_imply_evidence_class_realizability() {
    let system = FairStutteringSystem::countermodel();
    assert_eq!(
        system.point,
        Point {
            observation: 0,
            explicit_lower_bound: false,
            peer_has_witnessed: true,
        }
    );
    for len in [0, 1, 255] {
        assert!(system.embeds_in_fair_run(&system.finite_prefix(len)));
    }
    assert!(system.knows_peer_has_witnessed(system.point.observation));
    assert!(!system.point.explicit_lower_bound);
}

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)]) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload: 0,
    }
}

/// The raw combined fold is not dependency-closed, so it is not
/// evidence-complete even before the meet erases attribution (the
/// report's `N2` obligation). A report threshold that covers an event
/// forces that event's whole testimony at the reporter in every
/// admissible run: the shipped walk refuses the covered delivery until
/// its predecessor lands. The raw row omits the forced coordinate; one
/// closure pass over the retained testimony the observer already holds
/// recovers it; and a silent peer makes the roster meet erase the
/// difference, so the aggregate frontier cannot certify the per-peer
/// rows.
#[test]
fn test_the_raw_combined_fold_omits_dependency_forced_coordinates() {
    // Station 2 authors its opener; station 1 delivers it and then
    // authors, so the station-1 opener's testimony carries (2, 1).
    let ground_opener = event(1, 2, &[(2, 1)]);
    let wide_opener = event(2, 1, &[(1, 1), (2, 1)]);
    let history = CausalHistory::try_new(
        ClosedCut::bottom(),
        [&ground_opener, &wide_opener],
        HistoryBudget::new(8),
    )
    .expect("the pair validates");

    // The forced half, on the shipped door: covering the station-1
    // opener means delivering it, and the walk refuses that delivery
    // while its predecessor is undelivered.
    let wide_dot = history
        .dots()
        .find(|dot| dot.station() == 1)
        .expect("the wide opener is retained");
    let ground_dot = history
        .dots()
        .find(|dot| dot.station() == 2)
        .expect("the ground opener is retained");
    let mut walk = history.walk();
    match walk.deliver(wide_dot) {
        Err(WalkError::UndeliveredPredecessor { event, missing }) => {
            assert_eq!(event, wide_dot);
            assert_eq!(missing, ground_dot);
        }
        other => panic!("expected the predecessor refusal, got {other:?}"),
    }
    let _ = walk.deliver(ground_dot).expect("the predecessor delivers");
    let _ = walk.deliver(wide_dot).expect("the covered opener follows");
    assert_eq!(walk.cut().as_vector().get(2), 1, "the delivery is forced");

    // The fold half: the reporter claims the station-1 opener alone and
    // authored nothing, so its raw combined row omits coordinate 2.
    let report_row = vv(&[(1, 1)]);
    let witness_row = VersionVector::new();
    let raw_reporter = report_row.merge(&witness_row);
    assert_eq!(raw_reporter.get(2), 0, "the raw row omits the coordinate");

    // One closure pass over retained testimony repairs the row: the row
    // covers the station-1 opener, so its testimony joins in.
    let mut closed_reporter = raw_reporter.clone();
    if closed_reporter.get(1) >= 1 {
        closed_reporter = closed_reporter.merge(&wide_opener.deps);
    }
    assert_eq!(closed_reporter.get(2), 1, "closure recovers the coordinate");

    // The masking half: beside a silent peer, the roster meet of the raw
    // rows equals the meet of the repaired rows, so the aggregate
    // frontier erases exactly the defect the closure repaired.
    let silent = VersionVector::new();
    let raw_rows = [raw_reporter, silent.clone()];
    let closed_rows = [closed_reporter, silent];
    assert_eq!(common_frontier(&raw_rows), common_frontier(&closed_rows));
}

/// Aggregate realizability may hold even when the same evidence forces one
/// named peer's hidden witness. The meet theorem needs the former; a
/// peer-indexed completeness theorem needs the latter.
#[test]
fn test_frontier_class_realizability_is_weaker_than_peerwise_realizability() {
    let bottom = VersionVector::new();
    let cut = vv(&[(1, 1)]);
    let explicit_lower_bounds = [bottom.clone(), bottom.clone()];
    let same_evidence_points = [[cut.clone(), bottom]];

    let frontier = common_frontier(&explicit_lower_bounds);
    assert!(!at_most(&cut, &frontier));
    assert!(same_evidence_points.iter().all(|profile| {
        explicit_lower_bounds
            .iter()
            .zip(profile)
            .all(|(lower, witnessed)| at_most(lower, witnessed))
    }));

    let aggregate_counterexample = same_evidence_points
        .iter()
        .any(|profile| profile.iter().any(|witnessed| !at_most(&cut, witnessed)));
    assert!(aggregate_counterexample);

    let peer_zero_counterexample = same_evidence_points
        .iter()
        .any(|profile| !at_most(&cut, &profile[0]));
    assert!(!peer_zero_counterexample);
    assert!(!at_most(&cut, &explicit_lower_bounds[0]));
}
