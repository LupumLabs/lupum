//! The replication-plane audit (S813 intake).
//!
//! The report settles the plane declaration the R-190 charter
//! owed. Event testimony carries `Producer::observe`'s citation coverage;
//! `Stability` accepts a caller-vouched, durably retained application-delivery
//! cut. The public door verifies neither delivery nor durability and establishes
//! no bridge to the reporter's citation knowledge. The pins below distinguish
//! those contracts, show the plane-blind fold's delivery overclaim at sampled
//! peer leads, and shadow the hypothetical plane-tagged report model mechanized in
//! `proofs/MinervaOrder/MinervaOrder/TwoPlaneRealizability.lean`; these
//! proofs do not transfer to the shipped untyped report source.

extern crate alloc;

use super::super::support::{dot, vv};
use crate::kairos::{Clock, TickCounter};
use crate::metis::{CausalIdeal, Cut, DotSet, Event, Producer, Stability, VersionVector, Vouched};
use core::cmp::Ordering;

/// Whether `left` is pointwise at most `right`.
fn at_most(left: &VersionVector, right: &VersionVector) -> bool {
    matches!(
        left.partial_cmp(right),
        Some(Ordering::Less | Ordering::Equal)
    )
}

/// A producer for `station` over a fresh auto-ticking counter.
fn producer(station: u32) -> Producer<Clock<TickCounter>> {
    let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
    Producer::new(clock)
}

/// The per-peer fold rows joined, then met across the roster.
fn common_frontier(slots: &[VersionVector]) -> VersionVector {
    let mut meet = slots[0].clone();
    for slot in &slots[1..] {
        meet = meet.meet(slot);
    }
    meet
}

/// Citation coverage and durably retained application delivery are distinct
/// caller contracts. The public provenance seam verifies neither.
#[test]
fn test_citation_and_durable_delivery_are_distinct_contracts() {
    let mut alpha = producer(1);
    let first: Event<u32> = alpha.produce(0u16, 0u32);
    let second: Event<u32> = alpha.produce(0u16, 0u32);
    let latest: Event<u32> = alpha.produce(0u16, 0u32);

    // Observing one tip advances citation coverage through the chain.
    let mut beta = producer(2);
    beta.observe(&latest);
    let citation_claim = beta.knowledge().clone();
    assert_eq!(citation_claim.get(1), 3, "citation advances at observe");

    // The first two objects are buffered but not yet application-delivered.
    let mut buffer: CausalIdeal<u32> = CausalIdeal::new();
    buffer.insert(first);
    buffer.insert(second);
    let delivery_cut = Cut::delivered_by(&buffer);
    assert_eq!(delivery_cut.as_vector().get(1), 0);

    // `Vouched::trust` is the public caller-asserted provenance seam. This
    // deliberate misuse supplies unauthenticated citation coverage as if it
    // were a durable delivery report; the tracker cannot detect the lie.
    let mut misused_tracker = Stability::new([2]);
    misused_tracker
        .report(Vouched::trust(2, &citation_claim))
        .expect("station 2 is on the roster");
    assert_eq!(misused_tracker.watermark().get(1), 3);

    // Application delivery advances only on release.
    assert!(buffer.pop_ready().is_some());
    assert!(buffer.pop_ready().is_some());
    assert_eq!(buffer.delivered().get(1), 2, "delivery catches up");

    // Model the independent durability fence required by the report contract.
    let mut durable_delivery = DotSet::new();
    assert!(durable_delivery.insert(dot(1, 1)));
    assert!(durable_delivery.insert(dot(1, 2)));
    let report_cut = Cut::floor_of(&durable_delivery);
    assert!(at_most(report_cut.as_vector(), buffer.delivered()));

    let mut tracker = Stability::new([2]);
    tracker
        .report_cut(Vouched::trust(2, &report_cut))
        .expect("station 2 is on the roster");
    assert_eq!(tracker.watermark().get(1), 2);
}

/// The fold read against the delivery plane overclaims at sampled chain lengths.
/// A peer authors `m` events; the observer receives only the latest
/// and authors its own citing event. Both fold rows are testimony
/// alone, their meet covers the peer's whole chain, and the observer
/// has delivered nothing: the meet's delivery reading is false in the
/// run at hand, with excess `m`. The same meet stays inside every
/// citation cut, so the fold's modeled receipt-plane reading survives unchanged.
#[test]
fn test_the_fold_read_against_delivery_overclaims_at_sampled_lengths() {
    for m in [1u64, 2, 4] {
        // Peer 2 authors m events without receiving anything.
        let mut peer = producer(2);
        let mut latest: Event<u32> = peer.produce(0u16, 0u32);
        for _ in 1..m {
            latest = peer.produce(0u16, 0u32);
        }
        assert_eq!(latest.deps.get(2), m);

        // The observer receives only the latest and authors once.
        let mut observer = producer(1);
        observer.observe(&latest);
        let own: Event<u32> = observer.produce(0u16, 0u32);

        // Its buffer holds the peer chain's tip; nothing is delivered yet.
        let mut buffer: CausalIdeal<u32> = CausalIdeal::new();
        let peer_deps = latest.deps.clone();
        buffer.insert(latest);
        if m > 1 {
            assert!(
                buffer.pop_ready().is_none(),
                "a chain tip above a hole is never deliverable"
            );
        }

        // The fold rows: witnessed testimony alone, no reports.
        let slots = [own.deps, peer_deps];
        let meet = common_frontier(&slots);
        assert_eq!(meet.get(2), m, "the meet covers the whole chain");

        // Receipt reading: sound at both stations.
        assert!(at_most(&meet, observer.knowledge()));
        assert!(at_most(&meet, peer.knowledge()));

        // Delivery reading: false at the observer, by exactly m.
        assert!(!at_most(&meet, buffer.delivered()));
        assert_eq!(meet.get(2) - buffer.delivered().get(2), m);
    }
}

/// The hypothetical delivery-tagged read: report rows closed under retained
/// testimony, the witness channel discarded. A delivery report covering an
/// event forces that event's whole cited vector through the causal
/// gate, so one closure pass over the testimony the observer already
/// holds recovers the forced coordinate the raw row omits, and the
/// closed row stays inside the reporter's delivered cut, which the
/// raw mixed row does not guarantee on this plane. The shipped untyped
/// `Stability` door does not establish the modeled bridge, so this is a
/// model shadow, not a theorem about its report fold.
#[test]
fn test_delivery_report_rows_close_under_retained_testimony() {
    // The observer's opener, cited by the author's opener.
    let mut alpha = producer(1);
    let opener: Event<u32> = alpha.produce(0u16, 0u32);
    let mut beta = producer(2);
    beta.observe(&opener);
    let citing: Event<u32> = beta.produce(0u16, 0u32);
    assert_eq!(citing.deps.get(1), 1, "the citation is real");

    // The reporter delivers both through the shipped gate.
    let mut reporter: CausalIdeal<u32> = CausalIdeal::new();
    let citing_deps = citing.deps.clone();
    reporter.insert(citing);
    assert!(
        reporter.pop_ready().is_none(),
        "the citing event waits for its dependency"
    );
    reporter.insert(opener);
    assert!(reporter.pop_ready().is_some());
    assert!(reporter.pop_ready().is_some());
    let delivered = reporter.delivered().clone();
    assert_eq!(delivered.get(1), 1);
    assert_eq!(delivered.get(2), 1);

    // The raw delivery-report row omits the forced coordinate.
    let report_row = vv(&[(2, 1)]);
    assert_eq!(report_row.get(1), 0, "the raw row omits the dependency");

    // One closure pass over retained testimony recovers it, soundly.
    let mut closed_row = report_row;
    if closed_row.get(2) >= 1 {
        closed_row = closed_row.merge(&citing_deps);
    }
    assert_eq!(closed_row.get(1), 1, "closure recovers the coordinate");
    assert!(at_most(&closed_row, &delivered), "and stays sound");
}
