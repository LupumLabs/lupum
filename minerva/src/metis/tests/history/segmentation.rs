extern crate alloc;

use super::super::support::{Payload, arb_history, perm_of, vv};
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, CausalIdeal, ClosedCut, Dot, Event, HistoryBudget};
use alloc::collections::BTreeSet;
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

/// Small histories keep exhaustive reads bounded.
fn arb_small_history() -> impl Strategy<Value = Vec<Event<Payload>>> {
    arb_history().prop_map(|mut history| {
        // `build_history` emits causes before effects, so every prefix stays closed.
        history.truncate(MAX_MODEL_EVENTS);
        history
    })
}

/// A bounded history, one arrival mask selecting the base drive, and a
/// step program driving the segmenting walk off the normal path.
fn arb_segmented_history()
-> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>, Vec<prop::sample::Index>)> {
    arb_small_history().prop_flat_map(|history| {
        let len = history.len();
        (
            Just(history),
            prop::collection::vec(any::<bool>(), len),
            prop::collection::vec(any::<prop::sample::Index>(), len + 1),
        )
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

/// Segments the interval at a walked cut chosen by `program`: the first
/// index picks the prefix length, the rest pick frontier steps, so the
/// sampled cuts leave the normal path.
fn segment_at<'a>(
    whole: &CausalHistory<'a, Payload>,
    program: &[prop::sample::Index],
) -> (ClosedCut, Vec<&'a Event<Payload>>, Vec<&'a Event<Payload>>) {
    let mut walk = whole.walk();
    let target = program[0].index(whole.len() + 1);
    for step in program.iter().skip(1).take(target) {
        let frontier: Vec<Dot> = walk.frontier().collect();
        let chosen = frontier[step.index(frontier.len())];
        let _ = walk.deliver(chosen).expect("a frontier step is lawful");
    }
    let middle = walk.cut();
    let delivered: BTreeSet<Dot> = walk.delivered().collect();
    let (front, back) = whole
        .events()
        .partition(|event| delivered.contains(&event_dot(event)));
    (middle, front, back)
}

/// Re-stamps a history with the ranks `ranks`, keeping stations, dependency
/// vectors, and payloads. A generated history's stamps extend its causal
/// order, so its normal schedule is the stamp order itself; a permuted rank
/// order makes the greedy choices of the normal schedule real.
fn restamp(history: &[Event<Payload>], ranks: &[usize]) -> Vec<Event<Payload>> {
    history
        .iter()
        .zip(ranks)
        .map(|(event, &rank)| Event {
            stamp: Kairos::new(
                u64::try_from(rank).expect("bounded") + 1,
                0,
                event.stamp.station_id(),
                0u16,
            ),
            deps: event.deps.clone(),
            payload: event.payload,
        })
        .collect()
}

/// A segmented history whose stamps are a random permutation of ranks.
fn arb_restamped_segmented_history()
-> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>, Vec<prop::sample::Index>)> {
    arb_segmented_history()
        .prop_flat_map(|(history, mask, program)| {
            let len = history.len();
            (Just(history), Just(mask), Just(program), perm_of(len))
        })
        .prop_map(|(history, mask, program, ranks)| (restamp(&history, &ranks), mask, program))
}

proptest! {
    /// Chaining `H[b, c] ; H[c, t]` at a walked cut is exact for the
    /// through-cut subfamily: the concatenations of the two segment
    /// families are precisely the whole interval's schedules whose
    /// prefix delivers the front segment, and the counts factor.
    #[test]
    fn prop_segment_families_factor_the_through_cut_schedules(
        (history, mask, program) in arb_segmented_history(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let (middle, front_events, back_events) = segment_at(&whole, &program);

        let front = CausalHistory::try_new(base, front_events, BUDGET)
            .expect("the delivered prefix is closed above the base");
        let back = CausalHistory::try_new(middle, back_events, BUDGET)
            .expect("the undelivered suffix is closed above the walked cut");

        let front_family = front
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");
        let back_family = back
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling");

        let mut chained: BTreeSet<Vec<Dot>> = BTreeSet::new();
        for prefix in &front_family {
            for tail in &back_family {
                let mut schedule = prefix.clone();
                schedule.extend(tail);
                prop_assert!(chained.insert(schedule));
            }
        }

        let front_dots: BTreeSet<Dot> = front.dots().collect();
        let through: BTreeSet<Vec<Dot>> = whole
            .schedules(MAX_SCHEDULES)
            .expect("generator families stay below the ceiling")
            .into_iter()
            .filter(|schedule| {
                schedule[..front.len()].iter().all(|dot| front_dots.contains(dot))
            })
            .collect();

        prop_assert_eq!(&chained, &through);
        prop_assert_eq!(
            front.count_schedules() * back.count_schedules(),
            u64::try_from(through.len()).expect("bounded")
        );
    }

    /// A chained schedule replays through the whole interval's walk:
    /// class membership survives segmentation, and the walk's cut at the
    /// joint is the segmenting witness.
    #[test]
    fn prop_a_chained_schedule_replays_through_the_whole_interval(
        (history, mask, program) in arb_segmented_history(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let (middle, front_events, back_events) = segment_at(&whole, &program);

        let front = CausalHistory::try_new(base, front_events, BUDGET)
            .expect("the delivered prefix is closed above the base");
        let back = CausalHistory::try_new(middle.clone(), back_events, BUDGET)
            .expect("the undelivered suffix is closed above the walked cut");

        let mut replay = whole.walk();
        for dot in front.normal_schedule() {
            let _ = replay.deliver(dot).expect("a chained prefix step is lawful");
        }
        prop_assert_eq!(&replay.cut(), &middle);
        for dot in back.normal_schedule() {
            let _ = replay.deliver(dot).expect("a chained suffix step is lawful");
        }
        prop_assert!(replay.is_complete());
        prop_assert_eq!(&replay.cut(), whole.tip());
    }

    /// The normal form projects onto the lower interval
    /// (`linext_canon_filter`): at a walked cut, the front segment's normal
    /// schedule is the whole normal schedule restricted to the front's
    /// occurrences, under any stamp order. The literal prefix need not be.
    #[test]
    fn prop_the_lower_normal_form_is_the_projection_of_the_whole(
        (history, mask, program) in arb_restamped_segmented_history(),
    ) {
        let (base, suffix) = witness_and_suffix(&history, &mask);
        let whole = CausalHistory::try_new(base.clone(), suffix.iter().copied(), BUDGET)
            .expect("the unsummarized suffix is closed above the delivered witness");
        let (_, front_events, _) = segment_at(&whole, &program);
        let front = CausalHistory::try_new(base, front_events, BUDGET)
            .expect("the delivered prefix is closed above the base");

        let front_dots: BTreeSet<Dot> = front.dots().collect();
        let projection: Vec<Dot> = whole
            .normal_schedule()
            .into_iter()
            .filter(|dot| front_dots.contains(dot))
            .collect();
        prop_assert_eq!(front.normal_schedule(), projection);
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

/// Builds an identity literal.
fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

/// The normal form is canonical per interval, never per segmentation:
/// chaining the segments' normal forms yields a member of the whole
/// class, not the whole interval's normal form. A consumer comparing
/// representatives from differently segmented explorations must compare
/// classes, not bytes.
#[test]
fn test_the_chained_normal_form_is_a_member_not_the_canon() {
    let early = event(1, 1, &[(1, 1)], 0);
    let late = event(2, 2, &[(2, 1)], 1);
    let whole = CausalHistory::try_new(ClosedCut::bottom(), [&early, &late], BUDGET)
        .expect("two concurrent events are closed from bottom");
    assert_eq!(whole.normal_schedule(), [dot(1, 1), dot(2, 1)]);

    // Segment after the stamp-later event, so the joint precedes the
    // stamp-earlier one.
    let mut walk = whole.walk();
    let _ = walk.deliver(dot(2, 1)).expect("a frontier step is lawful");
    let middle = walk.cut();
    assert_eq!(middle.as_vector(), &vv(&[(2, 1)]));

    let front = CausalHistory::try_new(ClosedCut::bottom(), [&late], BUDGET)
        .expect("the delivered prefix is closed above bottom");
    let back = CausalHistory::try_new(middle, [&early], BUDGET)
        .expect("the undelivered suffix is closed above the walked cut");

    let mut chained = front.normal_schedule();
    chained.extend(back.normal_schedule());
    assert_eq!(chained, [dot(2, 1), dot(1, 1)]);
    assert_ne!(chained, whole.normal_schedule());

    let family = whole.schedules(2).expect("the family holds two members");
    assert!(family.contains(&chained));
    assert!(family.contains(&whole.normal_schedule()));
}

/// Segmentation restricts: the whole family can be strictly larger than
/// the through-cut product, and the difference is every schedule that
/// does not pass through the chosen cut. A composed explorer that fixes
/// a cut explores the through-cut subfamily, nothing more.
#[test]
fn test_segmentation_restricts_to_the_through_cut_family() {
    let early = event(1, 1, &[(1, 1)], 0);
    let late = event(2, 2, &[(2, 1)], 1);
    let whole = CausalHistory::try_new(ClosedCut::bottom(), [&early, &late], BUDGET)
        .expect("two concurrent events are closed from bottom");
    assert_eq!(whole.count_schedules(), 2);

    let mut walk = whole.walk();
    let _ = walk.deliver(dot(2, 1)).expect("a frontier step is lawful");
    let middle = walk.cut();

    let front = CausalHistory::try_new(ClosedCut::bottom(), [&late], BUDGET)
        .expect("the delivered prefix is closed above bottom");
    let back = CausalHistory::try_new(middle, [&early], BUDGET)
        .expect("the undelivered suffix is closed above the walked cut");
    assert_eq!(front.count_schedules() * back.count_schedules(), 1);

    // The straddling schedule delivers the stamp-earlier event first, so
    // its one-event prefix never equals the front segment.
    let straddling = alloc::vec![dot(1, 1), dot(2, 1)];
    let family = whole.schedules(2).expect("the family holds two members");
    assert!(family.contains(&straddling));
    assert_ne!(straddling[..1], [dot(2, 1)]);
}

/// The lower interval's normal form is a projection of the whole normal
/// form, not a literal prefix of it. In a two-event antichain, cut after
/// the stamp-later event: the front's normal form is that event alone,
/// while the whole normal form starts with the stamp-earlier one.
#[test]
fn test_the_lower_normal_form_is_a_projection_not_a_prefix() {
    let early = event(1, 1, &[(1, 1)], 0);
    let late = event(2, 2, &[(2, 1)], 1);
    let whole = CausalHistory::try_new(ClosedCut::bottom(), [&early, &late], BUDGET)
        .expect("two concurrent events are closed from bottom");
    let normal = whole.normal_schedule();
    assert_eq!(normal, [dot(1, 1), dot(2, 1)]);

    let mut walk = whole.walk();
    let _ = walk.deliver(dot(2, 1)).expect("a frontier step is lawful");
    let delivered: BTreeSet<Dot> = walk.delivered().collect();
    let front = CausalHistory::try_new(ClosedCut::bottom(), [&late], BUDGET)
        .expect("the delivered prefix is closed above bottom");
    assert!(front.dots().eq(delivered.iter().copied()));

    let lower = front.normal_schedule();
    assert_eq!(lower, [dot(2, 1)]);
    assert_ne!(lower[..], normal[..front.len()], "the literal prefix fails");
    let projection: Vec<Dot> = normal
        .into_iter()
        .filter(|dot| delivered.contains(dot))
        .collect();
    assert_eq!(lower, projection, "the projection holds");
}
