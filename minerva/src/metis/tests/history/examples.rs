extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{
    CausalHistory, CausalIdeal, ClosedCut, Dot, Event, HistoryBudget, HistoryError, WalkError,
};

/// The examples' evidence budget: generous beside every directed interval.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// Builds an identity literal.
fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

/// Drives a fresh buffer through station 1's five-event chain and
/// witnesses the delivered cut `{1: 5}`.
fn witnessed_five_chain() -> ClosedCut {
    let mut buffer = CausalIdeal::new();
    for counter in 1..=5u64 {
        buffer.insert(event(counter, 1, &[(1, counter)], 0));
    }
    while buffer.pop_ready().is_some() {}
    ClosedCut::delivered_by(&buffer)
}

#[test]
fn test_the_empty_interval_tip_equals_its_base() {
    let bottom = CausalHistory::<u32>::try_new(ClosedCut::bottom(), [], BUDGET)
        .expect("the empty interval is closed over any base");
    assert!(bottom.is_empty());
    assert_eq!(bottom.tip(), bottom.base());

    let base = witnessed_five_chain();
    let resumed = CausalHistory::<u32>::try_new(base.clone(), [], BUDGET)
        .expect("the empty interval is closed over any base");
    assert_eq!(resumed.base(), &base);
    assert_eq!(resumed.tip(), &base);
}

#[test]
fn test_a_missing_self_coordinate_is_refused() {
    let orphan = event(1, 3, &[], 0);
    let result = CausalHistory::try_new(ClosedCut::bottom(), [&orphan], BUDGET);
    assert_eq!(
        result.unwrap_err(),
        HistoryError::MissingSelfCoordinate { station: 3 }
    );
}

#[test]
fn test_an_undominated_claim_is_refused() {
    // Two events on different stations claim each other with equal vectors.
    // Closure holds, but neither testimony proves precedence, and admitting
    // the pair would wedge layer decomposition on an empty frontier.
    let left = event(1, 1, &[(1, 1), (2, 1)], 0);
    let right = event(2, 2, &[(1, 1), (2, 1)], 1);
    let result = CausalHistory::try_new(ClosedCut::bottom(), [&left, &right], BUDGET);
    assert_eq!(
        result.unwrap_err(),
        HistoryError::UndominatedClaim {
            event: dot(1, 1),
            claimed: dot(2, 1),
        }
    );
}

#[test]
fn test_evidence_beyond_the_budget_is_refused() {
    // A valid three-event chain is refused under a two-event budget, before
    // any combinatorial read can walk an unpriced cut space.
    let chain: [Event<u32>; 3] = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 1, &[(1, 2)], 1),
        event(3, 1, &[(1, 3)], 2),
    ];
    let result = CausalHistory::try_new(ClosedCut::bottom(), &chain, HistoryBudget::new(2));
    assert_eq!(
        result.unwrap_err(),
        HistoryError::EvidenceBeyondBudget {
            retained: 3,
            max_events: 2,
        }
    );
}

#[test]
fn test_a_dependency_at_the_base_ceiling_is_summarized() {
    // A claim equal to the base at the counter ceiling is satisfied by the
    // base. A saturating successor would fabricate an above-base coordinate
    // at `u64::MAX` and misreport the interval as missing a predecessor.
    // No bounded drive reaches this base, so the test mints through the
    // crate-internal door.
    let base = ClosedCut::from_witnessed(vv(&[(1, u64::MAX)]));
    let claim = event(1, 2, &[(1, u64::MAX), (2, 1)], 0);
    let history = CausalHistory::try_new(base, [&claim], BUDGET)
        .expect("a ceiling claim is summarized by the base");
    assert_eq!(history.tip().as_vector().get(1), u64::MAX);
    assert_eq!(history.tip().as_vector().get(2), 1);
}

#[test]
fn test_a_missing_predecessor_is_named() {
    // The second chain event arrives without the first above a bottom base.
    let second = event(2, 1, &[(1, 2)], 1);
    let result = CausalHistory::try_new(ClosedCut::bottom(), [&second], BUDGET);
    assert_eq!(
        result.unwrap_err(),
        HistoryError::MissingPredecessor {
            event: dot(1, 2),
            missing: dot(1, 1),
        }
    );
}

#[test]
fn test_duplicate_and_conflicting_identities_are_distinct_refusals() {
    let original = event(1, 1, &[(1, 1)], 0);
    let doubled = CausalHistory::try_new(ClosedCut::bottom(), [&original, &original], BUDGET);
    assert_eq!(
        doubled.unwrap_err(),
        HistoryError::DuplicateOccurrence { dot: dot(1, 1) }
    );

    let fork = event(1, 1, &[(1, 1)], 9);
    let contested = CausalHistory::try_new(ClosedCut::bottom(), [&original, &fork], BUDGET);
    assert_eq!(
        contested.unwrap_err(),
        HistoryError::ConflictingOccurrence { dot: dot(1, 1) }
    );
}

#[test]
fn test_the_report_is_the_least_error_in_every_input_order() {
    // One occurrence below the base and one duplicated identity: every
    // input order reports the below-base occurrence, the least error.
    let base = witnessed_five_chain();
    let below = event(1, 1, &[(1, 1)], 0);
    let twin = event(2, 2, &[(2, 1)], 1);

    let expected = HistoryError::OccurrenceAtOrBelowBase { dot: dot(1, 1) };
    let forward = CausalHistory::try_new(base.clone(), [&below, &twin, &twin], BUDGET);
    assert_eq!(forward.unwrap_err(), expected);
    let backward = CausalHistory::try_new(base, [&twin, &twin, &below], BUDGET);
    assert_eq!(backward.unwrap_err(), expected);
}

#[test]
fn test_walk_refusals_name_their_coordinates() {
    let first = event(1, 1, &[(1, 1)], 0);
    let second = event(2, 2, &[(1, 1), (2, 1)], 1);
    let history = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second], BUDGET)
        .expect("a closed pair validates above bottom");
    let mut walk = history.walk();

    assert_eq!(
        walk.deliver(dot(3, 1)),
        Err(WalkError::UnretainedOccurrence { dot: dot(3, 1) })
    );
    assert_eq!(
        walk.deliver(dot(2, 1)),
        Err(WalkError::UndeliveredPredecessor {
            event: dot(2, 1),
            missing: dot(1, 1),
        })
    );
    assert_eq!(walk.deliver(dot(1, 1)).map(|event| event.payload), Ok(0));
    assert_eq!(
        walk.deliver(dot(1, 1)),
        Err(WalkError::AlreadyDelivered { dot: dot(1, 1) })
    );
    assert_eq!(walk.deliver(dot(2, 1)).map(|event| event.payload), Ok(1));
    assert!(walk.is_complete());
    assert_eq!(&walk.cut(), history.tip());
}

#[test]
fn test_a_walk_cut_composes_the_interval_without_replay() {
    let first = event(1, 1, &[(1, 1)], 0);
    let second = event(2, 2, &[(1, 1), (2, 1)], 1);
    let whole = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second], BUDGET)
        .expect("a closed pair validates above bottom");

    let mut walk = whole.walk();
    assert_eq!(walk.deliver(dot(1, 1)).map(|event| event.payload), Ok(0));
    let middle = walk.cut();
    assert_eq!(middle.as_vector(), &vv(&[(1, 1)]));
    assert_eq!(
        walk.undelivered().collect::<alloc::vec::Vec<_>>(),
        [dot(2, 1)]
    );

    // The suffix validates above the walked cut with no prefix evidence.
    let back = CausalHistory::try_new(middle, [&second], BUDGET)
        .expect("the undelivered suffix is closed above the walked cut");
    assert_eq!(back.tip(), whole.tip());
}

#[test]
fn test_schedules_and_the_normal_form() {
    // Two independent events; station 2's stamp is lower.
    let slow = event(20, 1, &[(1, 1)], 0);
    let fast = event(10, 2, &[(2, 1)], 1);
    let history = CausalHistory::try_new(ClosedCut::bottom(), [&slow, &fast], BUDGET)
        .expect("independent events validate above bottom");

    assert_eq!(history.count_schedules(), 2);
    assert_eq!(
        history.schedules(1).unwrap_err().count,
        2,
        "the refusal carries the exact preflight count"
    );
    let family = history.schedules(2).expect("the family fits its count");
    assert_eq!(family.len(), 2);
    assert!(family.contains(&alloc::vec![dot(1, 1), dot(2, 1)]));
    assert!(family.contains(&alloc::vec![dot(2, 1), dot(1, 1)]));

    // The normal form takes the stamp-minimal frontier event first.
    assert_eq!(history.normal_schedule(), [dot(2, 1), dot(1, 1)]);
    // One layer: the two events are concurrent.
    assert_eq!(history.layers(), [[dot(1, 1), dot(2, 1)]]);
}

/// Pure stamp lexicography over configurations is not an adequate cutoff
/// order: it can reverse strict inclusion even though it remains the lawful
/// normal-form order over equal-length complete schedules.
#[test]
fn test_stamp_lex_configuration_order_does_not_refine_inclusion() {
    let later = event(20, 1, &[(1, 1)], 0);
    let earlier = event(10, 2, &[(2, 1)], 1);
    let history = CausalHistory::try_new(ClosedCut::bottom(), [&later, &earlier], BUDGET)
        .expect("independent events validate above bottom");

    let mut walk = history.walk();
    let _ = walk
        .deliver(dot(1, 1))
        .expect("either concurrent event is a lawful first step");
    let smaller: alloc::vec::Vec<Dot> = walk.delivered().collect();
    let _ = walk
        .deliver(dot(2, 1))
        .expect("the remaining concurrent event is deliverable");
    let larger: alloc::vec::Vec<Dot> = walk.delivered().collect();

    assert!(smaller.len() < larger.len());
    assert!(smaller.iter().all(|dot| larger.contains(dot)));

    let stamp_word = |configuration: &[Dot]| -> alloc::vec::Vec<Kairos> {
        let mut stamps: alloc::vec::Vec<Kairos> = configuration
            .iter()
            .map(|&dot| {
                history
                    .event_of(dot)
                    .expect("a walked configuration names retained events")
                    .stamp
            })
            .collect();
        stamps.sort_unstable();
        stamps
    };

    assert!(stamp_word(&larger) < stamp_word(&smaller));
}

#[test]
fn test_the_reads_recover_the_retained_events() {
    let first = event(1, 1, &[(1, 1)], 7);
    let second = event(2, 2, &[(1, 1), (2, 1)], 9);
    let history = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second], BUDGET)
        .expect("a closed pair validates above bottom");

    assert_eq!(history.len(), 2);
    assert_eq!(
        history.dots().collect::<alloc::vec::Vec<_>>(),
        [dot(1, 1), dot(2, 1)]
    );
    assert_eq!(
        history.event_of(dot(2, 1)).map(|event| event.payload),
        Some(9)
    );
    assert_eq!(history.event_of(dot(3, 1)), None);
    assert_eq!(
        history
            .events()
            .map(|event| event.payload)
            .collect::<alloc::vec::Vec<_>>(),
        [7, 9]
    );
    assert_eq!(history.tip().as_vector(), &vv(&[(1, 1), (2, 1)]));
}
