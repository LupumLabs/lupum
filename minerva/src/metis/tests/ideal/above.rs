use crate::kairos::Kairos;
use crate::metis::{CausalIdeal, ClosedCut, Cut, Dot, DotSet, Event, VersionVector};

/// Drives a fresh buffer through a two-event chain on station 1 and
/// witnesses the delivered closed cut `{1: 2}`.
fn witnessed_two_chain() -> ClosedCut {
    let mut deps = VersionVector::new();
    let _ = deps.increment(1);
    let first = Event {
        stamp: Kairos::new(10, 0, 1, 0u16),
        deps: deps.clone(),
        payload: 0u32,
    };
    let _ = deps.increment(1);
    let second = Event {
        stamp: Kairos::new(11, 0, 1, 0u16),
        deps,
        payload: 1u32,
    };

    let mut prior = CausalIdeal::new();
    prior.insert(first);
    prior.insert(second);
    assert_eq!(prior.pop_ready(), Some(0));
    assert_eq!(prior.pop_ready(), Some(1));
    ClosedCut::delivered_by(&prior)
}

#[test]
fn test_above_bottom_matches_new() {
    let resumed: CausalIdeal<u32> = CausalIdeal::above(ClosedCut::bottom());
    assert_eq!(resumed.delivered(), &VersionVector::new());
    assert_eq!(resumed.pending_len(), 0);
}

#[test]
fn test_above_resumes_at_the_witnessed_cut() {
    let base = witnessed_two_chain();
    let resumed: CausalIdeal<u32> = CausalIdeal::above(base.clone());
    assert_eq!(resumed.delivered(), base.as_vector());
    assert_eq!(resumed.pending_len(), 0);
}

#[test]
fn test_delivered_by_round_trips_the_resume_door() {
    let base = witnessed_two_chain();
    let resumed: CausalIdeal<u32> = CausalIdeal::above(base.clone());
    assert_eq!(ClosedCut::delivered_by(&resumed), base);
}

#[test]
fn test_above_drops_events_at_or_below_the_cut() {
    // A replay of the summarized prefix is stale on arrival.
    let mut deps = VersionVector::new();
    let _ = deps.increment(1);
    let replay = Event {
        stamp: Kairos::new(10, 0, 1, 0u16),
        deps,
        payload: 0u32,
    };

    let mut resumed = CausalIdeal::above(witnessed_two_chain());
    resumed.insert(replay);
    assert_eq!(resumed.pending_len(), 0);
    assert_eq!(resumed.pop_ready(), None);
}

#[test]
fn test_above_delivers_the_first_event_past_the_cut() {
    // Station 1 continues at counter 3; counter 4 waits for the gap to fill.
    let base = witnessed_two_chain();
    let mut deps = base.as_vector().clone();
    let _ = deps.increment(1);
    let third = Event {
        stamp: Kairos::new(30, 0, 1, 0u16),
        deps: deps.clone(),
        payload: 3u32,
    };
    let _ = deps.increment(1);
    let fourth = Event {
        stamp: Kairos::new(31, 0, 1, 0u16),
        deps,
        payload: 4u32,
    };

    let mut resumed = CausalIdeal::above(base);
    resumed.insert(fourth);
    assert_eq!(resumed.pop_ready(), None);
    resumed.insert(third);
    assert_eq!(resumed.pop_ready(), Some(3));
    assert_eq!(resumed.pop_ready(), Some(4));
    assert_eq!(resumed.pop_ready(), None);
}

#[test]
fn test_the_unclosed_floor_never_comes_from_a_delivery() {
    // The hazard R-95 held the door against, restated at the door's new
    // type. A floor over a reordered have-set can contain an event and
    // omit the event's cross-station cause: it is a lawful `Cut` (a
    // value-shape fact) and resuming above it would drop the contained
    // event's replay forever while the omitted cause still delivers. The
    // door now demands a `ClosedCut`, whose constructor set has no floor
    // (pinned by `compile_fail` on the witness), so the unclosed base is
    // refused at the type. What stays runtime-checkable is the divergence
    // itself: no delivery of this history ever passes through the floored
    // coordinate, so the closure source cannot mint it.
    let mut cause_deps = VersionVector::new();
    let _ = cause_deps.increment(1);
    let cause = Event {
        stamp: Kairos::new(10, 0, 1, 0u16),
        deps: cause_deps.clone(),
        payload: 1u32,
    };
    let mut effect_deps = cause_deps;
    let _ = effect_deps.increment(2);
    let effect = Event {
        stamp: Kairos::new(20, 0, 2, 0u16),
        deps: effect_deps,
        payload: 2u32,
    };

    // The have-set received the effect's dot but never the cause's. Its
    // floor claims the effect while omitting the cause.
    let mut have = DotSet::new();
    let _ = have.insert(Dot::from_parts(2, 1).unwrap());
    let unclosed = Cut::floor_of(&have);
    assert_eq!(unclosed.as_vector().get(2), 1);
    assert_eq!(unclosed.as_vector().get(1), 0);

    // Every delivered coordinate of the real history skips that claim: the
    // buffer holds the effect back until its cause is delivered, so the
    // walk of delivered vectors is bottom, {1:1}, {1:1, 2:1} and never the
    // floored {2:1}.
    let mut buffer = CausalIdeal::new();
    buffer.insert(effect);
    assert_ne!(
        ClosedCut::delivered_by(&buffer).as_vector(),
        unclosed.as_vector()
    );
    assert_eq!(buffer.pop_ready(), None, "the effect waits for its cause");
    buffer.insert(cause);
    assert_eq!(buffer.pop_ready(), Some(1));
    assert_ne!(
        ClosedCut::delivered_by(&buffer).as_vector(),
        unclosed.as_vector()
    );
    assert_eq!(buffer.pop_ready(), Some(2));
    assert_ne!(
        ClosedCut::delivered_by(&buffer).as_vector(),
        unclosed.as_vector()
    );
    assert_eq!(buffer.pop_ready(), None);
}

#[test]
fn test_above_covers_cross_station_dependencies_from_the_base() {
    // A peer event depending only on summarized history is deliverable at once.
    let base = witnessed_two_chain();
    let mut deps = base.as_vector().clone();
    let _ = deps.increment(2);
    let peer = Event {
        stamp: Kairos::new(40, 0, 2, 0u16),
        deps,
        payload: 9u32,
    };

    let mut resumed = CausalIdeal::above(base);
    resumed.insert(peer);
    assert_eq!(resumed.pop_ready(), Some(9));
    assert_eq!(resumed.pop_ready(), None);
}
