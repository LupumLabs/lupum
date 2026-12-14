extern crate alloc;

use super::super::super::support::{Payload, arb_history};
use crate::metis::{CausalIdeal, ClosedCut, Dot, Event, VersionVector};
use alloc::vec::Vec;
use proptest::prelude::*;

/// The causal occurrence key carried by one generated event.
fn event_dot(event: &Event<Payload>) -> Dot {
    let station = event.stamp.station_id();
    Dot::from_parts(station, event.deps.get(station))
        .expect("a generated event carries a nonzero self-coordinate")
}

/// Whether `vector` is a down-set of the generated history: every covered
/// occurrence's dependency vector is covered whole. Independent of the
/// witness under test, so the property tests the spec rather than the
/// implementation against itself.
fn is_causally_closed(vector: &VersionVector, history: &[Event<Payload>]) -> bool {
    history.iter().all(|event| {
        let dot = event_dot(event);
        dot.counter() > vector.get(dot.station())
            || event
                .deps
                .iter()
                .all(|(station, count)| count <= vector.get(station))
    })
}

/// Inserts the masked subset of one shared history and drains fully: the
/// delivered set is the largest deliverable down-set of the arrivals.
fn witness_of(history: &[Event<Payload>], mask: &[bool]) -> ClosedCut {
    let mut buffer = CausalIdeal::new();
    for (event, &keep) in history.iter().zip(mask) {
        if keep {
            buffer.insert(event.clone());
        }
    }
    while buffer.pop_ready().is_some() {}
    ClosedCut::delivered_by(&buffer)
}

/// One shared history plus two independent arrival masks.
fn arb_history_with_masks() -> impl Strategy<Value = (Vec<Event<Payload>>, Vec<bool>, Vec<bool>)> {
    arb_history().prop_flat_map(|history| {
        let len = history.len();
        (
            Just(history),
            prop::collection::vec(any::<bool>(), len),
            prop::collection::vec(any::<bool>(), len),
        )
    })
}

proptest! {
    /// A buffer's delivered witness is causally closed for the history that
    /// flowed through it, at every arrival subset.
    #[test]
    fn prop_a_delivered_witness_is_causally_closed(
        (history, mask, _) in arb_history_with_masks(),
    ) {
        let witness = witness_of(&history, &mask);
        prop_assert!(is_causally_closed(witness.as_vector(), &history));
    }

    /// Meet and merge preserve closure over one shared history, and agree
    /// with the vector lattice on the witnessed coordinates.
    #[test]
    fn prop_meet_and_merge_preserve_closure_over_one_history(
        (history, left_mask, right_mask) in arb_history_with_masks(),
    ) {
        let left = witness_of(&history, &left_mask);
        let right = witness_of(&history, &right_mask);

        let meet = left.meet(&right);
        let merge = left.merge(&right);
        prop_assert!(is_causally_closed(meet.as_vector(), &history));
        prop_assert!(is_causally_closed(merge.as_vector(), &history));
        prop_assert_eq!(
            meet.as_vector(),
            &left.as_vector().meet(right.as_vector())
        );
        prop_assert_eq!(
            merge.as_vector(),
            &left.as_vector().merge(right.as_vector())
        );

        // Bottom is the merge identity and the meet absorber.
        let bottom = ClosedCut::bottom();
        prop_assert_eq!(&left.merge(&bottom), &left);
        prop_assert_eq!(left.meet(&bottom), bottom);
    }

    /// The witness order is the vector order read through the witness.
    #[test]
    fn prop_the_witness_order_is_the_vector_order(
        (history, left_mask, right_mask) in arb_history_with_masks(),
    ) {
        let left = witness_of(&history, &left_mask);
        let right = witness_of(&history, &right_mask);
        prop_assert_eq!(
            left.partial_cmp(&right),
            left.as_vector().partial_cmp(right.as_vector())
        );
    }
}
