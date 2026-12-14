//! The irrevocable-emission boundary (S416, ruling R-128).
//!
//! The brief identifies irrevocable emission with local knowledge
//! of a future-invariant fact and refutes the watermark's maximality
//! from inside the model: every produced event carries its author's
//! whole citation cut, so ordinary testimony can settle an event's
//! citation-level concurrency neighborhood before a durable delivery report does. The
//! pins below inscribe the boundary as exact deductions on the shipped
//! types. The producer law grounds the settlement argument (an event
//! authored after observing another dominates the observed event). The two
//! frontiers --- the report meet the `Stability` tracker holds and the
//! meet of latest witnessed event vectors --- are incomparable
//! lower bounds on the shipped channels, each strict somewhere. Their
//! arithmetic fold has no shipped semantic reading because the public API
//! establishes no delivery-to-citation bridge. `Stability` remains
//! delivered-and-durable only. This
//! sharpens the brief, whose model carried reports inside the log and
//! so saw only one direction. The settled neighborhood is a
//! constructor refusal, not an argument: once a station's witnessed
//! testimony covers an event, the validator refuses that station's
//! later events claiming ignorance of it. And the monotone floor
//! splits: a predicate of the evidence cut that is upward-closed emits
//! safely, while a persistent hidden run predicate is refused at
//! shared evidence, so temporal monotonicity alone rescues nothing.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::{Clock, Kairos, TickCounter};
use crate::metis::{
    CausalHistory, ClosedCut, Event, HistoryBudget, HistoryError, Producer, Stability,
};
use alloc::vec::Vec;

/// The exhibits' evidence budget: generous beside every interval here.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)]) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload: 0,
    }
}

/// A producer for `station` over a fresh auto-ticking counter.
fn producer(station: u32) -> Producer<Clock<TickCounter>> {
    let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
    Producer::new(clock)
}

/// Whether two events are concurrent by testimony alone.
fn concurrent(left: &Event<u32>, right: &Event<u32>) -> bool {
    !left.deps.happens_before(&right.deps) && !right.deps.happens_before(&left.deps)
}

/// The producer law behind every settlement argument: an event authored
/// after observation dominates the observed event, because `produce`
/// mints the author's whole merged knowledge as the new event's
/// testimony, while an event authored before observation is concurrent
/// with it. This is the brief's F4 re-derived on the shipped door
/// rather than assumed: the vector a produced event carries *is* the
/// author's citation cut at authoring time.
#[test]
fn test_a_produced_event_carries_the_citation_cut() {
    let mut alpha = producer(1);
    let e = alpha.produce(0u16, 0u32);

    let mut beta = producer(2);
    let early = beta.produce(0u16, 0u32);
    beta.observe(&e);
    let witness = beta.produce(0u16, 0u32);

    assert!(
        concurrent(&e, &early),
        "authored before observation: concurrent"
    );
    assert!(
        e.deps.happens_before(&witness.deps),
        "authored after observation: dominated, never again concurrent"
    );
}

/// The durable-delivery report meet and witnessed-event meet are
/// arithmetically incomparable, each strict somewhere. The brief's model carries
/// acknowledgments inside the log, so its event frontier dominates the
/// report frontier outright; on the shipped channels a report is a
/// separate claim (`Stability::report`), so each detector fires where
/// the other lags: a station that authored after its last report
/// settles by testimony first, and a station that reported after
/// durably applying silently advances the report first. The shipped API
/// establishes no bridge from a report to `Producer` citation knowledge,
/// so their fold is arithmetic only. Pinned: the fold covers the event in
/// both scenarios, and each single-channel read covers it in exactly one.
#[test]
fn test_the_two_replication_bounds_are_incomparable() {
    // The event whose stability is in question: station 1's opener.
    let opener = [(1u32, 1u64)];

    // Scenario one, the brief's direction: station 2's report predates
    // its delivery of the opener, but its latest witnessed event was
    // authored afterward and carries the knowledge.
    let mut tracker = Stability::new([1, 2]);
    tracker
        .report(crate::metis::Vouched::trust(1, &vv(&opener)))
        .expect("station 1 is on the roster");
    tracker
        .report(crate::metis::Vouched::trust(2, &vv(&[(2, 1)])))
        .expect("station 2 is on the roster");
    let witnessed_one = vv(&opener);
    let witnessed_two = vv(&[(1, 1), (2, 2)]);
    let reports = tracker.watermark();
    let witnesses = witnessed_one.meet(&witnessed_two);
    assert_eq!(reports.get(1), 0, "the report meet lags");
    assert_eq!(witnesses.get(1), 1, "the witnessed meet covers the opener");

    // The plane-blind arithmetic fold: per station, join both channels,
    // then meet across the roster. No shipped contract assigns it meaning.
    let combined = |tracker: &Stability, witnessed: [&crate::metis::VersionVector; 2]| {
        let mut slots = Vec::new();
        for (station, report) in tracker.reports() {
            let index = usize::from(station == 2);
            slots.push(report.merge(witnessed[index]));
        }
        let mut meet = slots[0].clone();
        for slot in &slots[1..] {
            meet = meet.meet(slot);
        }
        meet
    };
    assert_eq!(
        combined(&tracker, [&witnessed_one, &witnessed_two]).get(1),
        1
    );

    // Scenario two: station 2 durably applied the opener and reported so,
    // but its latest witnessed event predates that delivery.
    let mut tracker = Stability::new([1, 2]);
    tracker
        .report(crate::metis::Vouched::trust(1, &vv(&opener)))
        .expect("station 1 is on the roster");
    tracker
        .report(crate::metis::Vouched::trust(2, &vv(&[(1, 1), (2, 1)])))
        .expect("station 2 is on the roster");
    let witnessed_two = vv(&[(2, 1)]);
    let reports = tracker.watermark();
    let witnesses = witnessed_one.meet(&witnessed_two);
    assert_eq!(reports.get(1), 1, "the report meet covers the opener");
    assert_eq!(witnesses.get(1), 0, "the witnessed meet lags");
    assert_eq!(
        combined(&tracker, [&witnessed_one, &witnessed_two]).get(1),
        1
    );
}

/// The settled neighborhood is a constructor refusal. Once station 2's
/// witnessed testimony covers station 1's opener, a later station-2
/// event claiming ignorance of it is refused by the shipped validator
/// (`UndominatedClaim`: its own predecessor's testimony is not
/// dominated), and the lawful successor dominates the opener, so it is
/// ordered, never concurrent. "No future event concurrent with a
/// settled event" is therefore not an argument about well-behaved
/// authors: wherever the testimony is co-present, the crate's own
/// door enforces it, and the producer law above is why no honest
/// author ever minted the refused shape.
#[test]
fn test_the_settled_neighborhood_is_a_constructor_refusal() {
    let opener = event(1, 1, &[(1, 1)]);
    let witness = event(2, 2, &[(1, 1), (2, 1)]);
    let ignorant = event(3, 2, &[(2, 2)]);
    let lawful = event(3, 2, &[(1, 1), (2, 2)]);

    let refused =
        CausalHistory::try_new(ClosedCut::bottom(), [&opener, &witness, &ignorant], BUDGET);
    match refused {
        Err(HistoryError::UndominatedClaim { event, claimed }) => {
            assert_eq!((event.station(), event.counter()), (2, 2));
            assert_eq!((claimed.station(), claimed.counter()), (2, 1));
        }
        other => panic!("expected the undominated-claim refusal, got {other:?}"),
    }

    let accepted =
        CausalHistory::try_new(ClosedCut::bottom(), [&opener, &witness, &lawful], BUDGET)
            .expect("the knowing successor validates");
    assert_eq!(accepted.len(), 3);
    assert!(
        opener.deps.happens_before(&lawful.deps),
        "ordered, not concurrent"
    );
}

/// The settled predicate is non-monotone below the frontier. "No event
/// concurrent with the opener" holds at the cut that carries the
/// opener alone and fails after one concurrent delivery, so it is
/// outside R-127's certificate B under every order --- yet above the
/// witness it is invariant, by the refusal pinned above. Stabilized
/// knowledge enlarges the emittable class past monotonicity exactly as
/// the brief states, with one indexical caveat carried in prose: the
/// emitted claim must name the settled region it speaks of, because a
/// moving frontier re-scopes "below the watermark" silently.
#[test]
fn test_the_settled_predicate_is_non_monotone_below_the_frontier() {
    let opener = event(1, 1, &[(1, 1)]);
    let foreign = event(2, 2, &[(2, 1)]);

    let alone = CausalHistory::try_new(ClosedCut::bottom(), [&opener], BUDGET)
        .expect("the opener validates alone");
    let no_concurrent_alone = alone
        .events()
        .all(|other| !concurrent(&opener, other) || other.deps == opener.deps);
    assert!(no_concurrent_alone, "true at the smaller cut");

    let joined = CausalHistory::try_new(ClosedCut::bottom(), [&opener, &foreign], BUDGET)
        .expect("the concurrent pair validates");
    let no_concurrent_joined = joined
        .events()
        .all(|other| !concurrent(&opener, other) || other.deps == opener.deps);
    assert!(
        !no_concurrent_joined,
        "one concurrent delivery flips it: non-monotone under extension"
    );
}

/// A persistent hidden run predicate is refused at shared evidence, so
/// temporal monotonicity alone rescues nothing. "Station 2 has
/// observed the opener" never becomes false once true, yet the
/// evaluator's evidence cut after delivering the opener is one object
/// across two runs --- one where station 2 already authored a knowing
/// witness the evaluator has not yet received, one where station 2
/// never observed it --- and only testimony beyond the cut separates
/// them. R-127's wall pinned disagreement about the future; this pins
/// disagreement about the hidden present, which is why the exact floor
/// is upward closure of *evidence-determined* predicates over
/// admissible extensions, not persistence of run facts.
#[test]
fn test_a_persistent_hidden_predicate_is_refused_at_shared_evidence() {
    let opener = event(1, 1, &[(1, 1)]);
    let witness = event(2, 2, &[(1, 1), (2, 1)]);

    let bare = CausalHistory::try_new(ClosedCut::bottom(), [&opener], BUDGET)
        .expect("the opener validates alone");
    let knowing = CausalHistory::try_new(ClosedCut::bottom(), [&opener, &witness], BUDGET)
        .expect("the witnessed pair validates");

    // The shared evidence: deliver the opener alone in both runs.
    let mut walk = knowing.walk();
    let opener_dot = knowing
        .dots()
        .find(|dot| dot.station() == 1)
        .expect("the opener is retained");
    let _ = walk.deliver(opener_dot).expect("the opener is deliverable");
    assert_eq!(bare.tip(), &walk.cut(), "one evidence object, two runs");

    // The hidden predicate: station-2 testimony covering the opener
    // proves prior observation. Present in one run, absent in the other.
    let observed_in = |history: &CausalHistory<'_, u32>| {
        history
            .events()
            .any(|held| held.stamp.station_id() == 2 && held.deps.get(1) >= 1)
    };
    assert!(observed_in(&knowing));
    assert!(!observed_in(&bare));
}
