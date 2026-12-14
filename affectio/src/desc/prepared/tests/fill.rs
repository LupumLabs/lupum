use super::*;

fn check_fill<T: Copy + Eq + core::fmt::Debug>(before: &[T], source: &[T], padding: usize) {
    let mut values = Heap::vector(before.len() + source.len() + padding).unwrap();
    values.extend_from_slice(before);
    let address = values.as_ptr();
    let capacity = values.capacity();
    let mut returned = None;
    let usage = allocation_counter::measure(|| {
        returned = Some(black_box(append_copy(black_box(values), black_box(source))));
    });
    let after = returned.unwrap();
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    assert_eq!(after.as_ptr(), address);
    assert_eq!(after.capacity(), capacity);
    assert_eq!(after.len(), before.len() + source.len());
    assert_eq!(&after[..before.len()], before);
    assert_eq!(&after[before.len()..], source);
}

fn events() -> impl Strategy<Value = Event> {
    prop_oneof![
        (any::<usize>(), any::<bool>()).prop_map(|(key, bit)| Event::Write { key, bit }),
        Just(Event::RefuseAllowance),
        Just(Event::RefuseEpoch),
        Just(Event::RefuseDomain),
        Just(Event::Fault),
        (any::<usize>(), any::<usize>()).prop_map(|(key, written)| Event::Close { key, written }),
    ]
}

proptest! {
    #[test]
    fn boolean_fill_preserves_backing_and_exact_contents(
        before in prop::collection::vec(any::<bool>(), 0..65),
        source in prop::collection::vec(any::<bool>(), 0..129),
        padding in 0usize..33,
    ) {
        check_fill(&before, &source, padding);
    }

    #[test]
    fn event_fill_preserves_backing_and_exact_contents(
        before in prop::collection::vec(events(), 0..65),
        source in prop::collection::vec(events(), 0..129),
        padding in 0usize..33,
    ) {
        check_fill(&before, &source, padding);
    }
}

#[test]
fn fill_handles_empty_and_full_buffers() {
    for padding in [0, 7] {
        for (before, source) in [
            (&[][..], &[][..]),
            (&[true][..], &[][..]),
            (&[][..], &[false][..]),
        ] {
            check_fill(before, source, padding);
        }
        check_fill(&[Event::RefuseAllowance], &[Event::Fault], padding);
    }
}
