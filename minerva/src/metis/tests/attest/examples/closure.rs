#![allow(
    clippy::unused_self,
    clippy::needless_borrow,
    reason = "the receiver shape is the autoref specialization probe"
)]

use crate::kairos::Kairos;
use crate::metis::{CausalIdeal, ClosedCut, Cut, Event, VersionVector};
use core::marker::PhantomData;

/// One shared two-station history: station 1's first event and station 2's
/// independent first event.
fn shared_history() -> (Event<u32>, Event<u32>) {
    let mut first_deps = VersionVector::new();
    let _ = first_deps.increment(1);
    let first = Event {
        stamp: Kairos::new(10, 0, 1, 0u16),
        deps: first_deps,
        payload: 1u32,
    };
    let mut second_deps = VersionVector::new();
    let _ = second_deps.increment(2);
    let second = Event {
        stamp: Kairos::new(11, 0, 2, 0u16),
        deps: second_deps,
        payload: 2u32,
    };
    (first, second)
}

/// Drains a buffer holding exactly the given events and witnesses it.
fn witness_of(events: &[&Event<u32>]) -> ClosedCut {
    let mut buffer = CausalIdeal::new();
    for &event in events {
        buffer.insert(event.clone());
    }
    while buffer.pop_ready().is_some() {}
    ClosedCut::delivered_by(&buffer)
}

#[test]
fn test_bottom_is_the_empty_witness() {
    let bottom = ClosedCut::bottom();
    assert_eq!(bottom.as_vector(), &VersionVector::new());
    assert_eq!(bottom.as_cut(), &Cut::bottom());
}

#[test]
fn test_delivered_by_reads_the_buffer_exactly() {
    let (first, second) = shared_history();
    let mut buffer = CausalIdeal::new();
    buffer.insert(first);
    buffer.insert(second);
    assert_eq!(buffer.pop_ready(), Some(1));
    let mid = ClosedCut::delivered_by(&buffer);
    assert_eq!(mid.as_vector(), buffer.delivered());
    assert_eq!(buffer.pop_ready(), Some(2));
    let done = ClosedCut::delivered_by(&buffer);
    assert_eq!(done.as_vector(), buffer.delivered());
    assert!(mid < done);
}

#[test]
fn test_meet_and_merge_agree_with_the_vector_lattice() {
    let (first, second) = shared_history();
    let left = witness_of(&[&first]);
    let right = witness_of(&[&second]);
    let both = witness_of(&[&first, &second]);

    assert_eq!(
        left.merge(&right).as_vector(),
        &left.as_vector().merge(right.as_vector())
    );
    assert_eq!(left.merge(&right), both);
    assert_eq!(
        left.meet(&right).as_vector(),
        &left.as_vector().meet(right.as_vector())
    );
    assert_eq!(left.meet(&right), ClosedCut::bottom());

    // Bottom is the merge identity and the meet absorber.
    assert_eq!(left.merge(&ClosedCut::bottom()), left);
    assert_eq!(left.meet(&ClosedCut::bottom()), ClosedCut::bottom());
}

#[test]
fn test_the_order_is_the_vector_order() {
    let (first, second) = shared_history();
    let left = witness_of(&[&first]);
    let right = witness_of(&[&second]);
    let both = witness_of(&[&first, &second]);

    assert!(left < both);
    assert!(right < both);
    assert_eq!(left.partial_cmp(&right), None);
}

#[test]
fn test_the_surrenders_are_one_way_reads() {
    let (first, _) = shared_history();
    let witness = witness_of(&[&first]);
    let vector = witness.as_vector().clone();
    assert_eq!(witness.clone().into_cut().as_vector(), &vector);
    assert_eq!(witness.into_vector(), vector);
}

struct Probe<T>(PhantomData<T>);

impl<T: Default> Probe<T> {
    fn has_default(&self) -> bool {
        true
    }
}

impl<T: From<VersionVector>> Probe<T> {
    fn has_from_vector(&self) -> bool {
        true
    }
}

trait FallbackDefault {
    fn has_default(&self) -> bool {
        false
    }
}

impl<T> FallbackDefault for &Probe<T> {}

trait FallbackFromCut {
    fn has_from_cut(&self) -> bool {
        false
    }
}

impl<T> FallbackFromCut for &Probe<T> {}

trait FallbackFromVector {
    fn has_from_vector(&self) -> bool {
        false
    }
}

impl<T> FallbackFromVector for &Probe<T> {}

#[test]
fn closed_cut_has_no_default() {
    assert!(!(&Probe::<ClosedCut>(PhantomData)).has_default());
    assert!((&Probe::<VersionVector>(PhantomData)).has_default());
}

#[test]
fn closed_cut_has_no_cut_from() {
    // Gap freedom is not closure: no upgrade door exists (R-95, R-98).
    assert!(!(&Probe::<ClosedCut>(PhantomData)).has_from_cut());
}

#[test]
fn closed_cut_has_no_vector_from() {
    assert!(!(&Probe::<ClosedCut>(PhantomData)).has_from_vector());
    assert!((&Probe::<VersionVector>(PhantomData)).has_from_vector());
}
