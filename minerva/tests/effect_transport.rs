//! Native delivery, projection and batch agreement controls.

use std::collections::BTreeMap;

use minerva::metis::{Dot, DotFun, DotSet, Dotted};
use proptest::prelude::*;

type Frame<V> = Dotted<DotFun<V>>;

// Missing, removed and present must remain distinct at every cut.
type Facts = BTreeMap<Dot, Option<u8>>;

fn frame(facts: &Facts) -> Frame<u8> {
    let mut payload = DotFun::new();
    let mut seen = DotSet::new();
    for (&dot, &value) in facts {
        assert!(seen.insert(dot));
        if let Some(value) = value {
            assert!(payload.insert(dot, value));
        }
    }
    Dotted::try_new(payload, seen).expect("every binding has a context entry")
}

fn project(source: &Frame<u8>) -> Frame<bool> {
    project_by(source, |_, byte| byte.is_multiple_of(2))
}

fn project_by(source: &Frame<u8>, flag: impl Fn(Dot, u8) -> bool) -> Frame<bool> {
    let mut payload = DotFun::new();
    for (dot, &value) in source.store().iter() {
        assert!(payload.insert(dot, flag(dot, value)));
    }
    Dotted::try_new(payload, source.context().clone()).expect("projection preserves dots")
}

fn facts() -> impl Strategy<Value = Facts> {
    let dot = (0u32..4, 1u64..=8).prop_map(|(station, counter)| {
        Dot::from_parts(station, counter).expect("positive counter")
    });
    prop::collection::btree_map(dot, prop::option::of(any::<u8>()), 0..=8)
}

mod agreement {
    use super::*;
    use minerva::metis::DotAgreement;

    fn summarize(frames: &[Frame<u8>]) -> DotAgreement<'_, u8> {
        let mut summary = DotAgreement::new();
        for input in frames {
            summary.observe(input.store());
        }
        summary
    }

    // Independent quadratic oracle over the inputs, before any merge.
    fn first(frames: &[Frame<u8>]) -> Option<Dot> {
        let mut least = None;
        for (i, left) in frames.iter().enumerate() {
            for right in &frames[..i] {
                for (dot, value) in left.store() {
                    if right.store().get(dot).is_some_and(|other| value != other) {
                        least = Some(least.map_or(dot, |seen: Dot| seen.min(dot)));
                    }
                }
            }
        }
        least
    }

    proptest! {
        #[test]
        fn batches_preserve_the_least_conflict_after_every_extension(
            sets in prop::collection::vec(facts(), 0..=12),
            cut in 0usize..=12,
            later in prop::collection::vec(facts(), 0..=4),
        ) {
            let mut frames: Vec<_> = sets.iter().map(frame).collect();
            let count = frames.len();
            frames.extend(later.iter().map(frame));
            let (a, b) = frames[..count].split_at(cut.min(count));
            let mut ab = summarize(a);
            let mut ba = summarize(b);
            ab.combine(&ba);
            ba.combine(&summarize(a));
            ab.combine(&summarize(a));
            for i in count..=frames.len() {
                let expected = first(&frames[..i]);
                prop_assert_eq!(ab.first_conflict(), expected);
                prop_assert_eq!(ba.first_conflict(), expected);
                if let Some(input) = frames.get(i) {
                    ab.observe(input.store());
                    ba.combine(&summarize(core::slice::from_ref(input)));
                }
            }
        }
    }

    #[test]
    fn an_earlier_cross_batch_conflict_beats_both_local_conflicts() {
        #[derive(PartialEq, Eq)]
        struct Payload(u8);

        let early = Dot::from_parts(0, u64::MAX).unwrap();
        let middle = Dot::from_parts(1, 1).unwrap();
        let late = Dot::from_parts(u32::MAX, u64::MAX).unwrap();
        let stores = [early, late, late, early, middle, middle]
            .into_iter()
            .zip([0, 1, 2, 3, 4, 5])
            .map(|(dot, v)| DotFun::singleton(dot, Payload(v)))
            .collect::<Vec<_>>();
        let mut left = DotAgreement::default();
        let mut right = DotAgreement::default();
        for input in &stores[..3] {
            left.observe(input);
        }
        for input in &stores[3..] {
            right.observe(input);
        }
        assert_eq!(left.first_conflict(), Some(late));
        assert_eq!(right.first_conflict(), Some(middle));
        left.combine(&right);
        assert_eq!(left.first_conflict(), Some(early));
    }

    #[test]
    fn a_removal_hides_a_disagreement_from_the_merged_state() {
        let d = Dot::from_parts(4, 1).unwrap();
        let a = frame(&Facts::from([(d, Some(1))]));
        let b = frame(&Facts::from([(d, Some(2))]));
        let deletion = frame(&Facts::from([(d, None)]));
        assert_ne!(a.merge(&b), b.merge(&a));
        assert_eq!(a.merge(&deletion).merge(&b), deletion);
        assert_eq!(b.merge(&deletion).merge(&a), deletion);
        let frames = [a, deletion, b];
        assert_eq!(summarize(&frames[..2]).first_conflict(), None);
        assert_eq!(summarize(&frames[1..]).first_conflict(), None);
        assert_eq!(summarize(&frames).first_conflict(), Some(d));
    }
}

proptest! {
    #[test]
    fn projection_commutes_at_every_read(
        mut expected in facts(),
        messages in prop::collection::vec(facts(), 1..=20),
    ) {
        let mut source = frame(&expected);
        let mut target = project(&source);
        for message in messages {
            let input = frame(&message);
            source.merge_from(&input);
            target.merge_from(&project(&input));

            // Independent per-dot semantics. Removal absorbs any offer. Even
            // on disagreeing offers the ordered call keeps the local binding.
            for (dot, value) in message {
                if value.is_none() {
                    expected.insert(dot, None);
                } else {
                    expected.entry(dot).or_insert(value);
                }
            }
            prop_assert_eq!(&source, &frame(&expected));
            prop_assert_eq!(&target, &project(&source));
        }
    }
}

#[test]
fn erased_predicate_requires_the_origin_selection() {
    let old = Dot::from_parts(0, u64::MAX).unwrap();
    let concurrent = Dot::from_parts(1, 1).unwrap();
    let selected = frame(&Facts::from([(old, Some(7))]));
    let spared = frame(&Facts::from([(old, Some(9))]));
    assert_eq!(project(&selected), project(&spared));

    let remove_sevens = |base: &Frame<u8>| {
        let mut targets = DotSet::new();
        for (dot, &value) in base.store().iter() {
            if value == 7 {
                assert!(targets.insert(dot));
            }
        }
        Frame::<bool>::from_context(targets)
    };
    // The delayed projected frame is legal in either history.
    let mut delayed = project(&selected);
    delayed.merge_from(&project(&frame(&Facts::from([(concurrent, Some(7))]))));
    let mut removed = remove_sevens(&selected);
    let mut retained = remove_sevens(&spared);
    assert_eq!(removed.store(), retained.store());
    removed.merge_from(&delayed);
    retained.merge_from(&delayed);
    assert_eq!(removed.store().get(old), None);
    assert_eq!(retained.store().get(old), Some(&false));
    assert_eq!(removed.store().get(concurrent), Some(&false));
    assert_eq!(retained.store().get(concurrent), Some(&false));
    // A later unconditional cover hides the differing intermediate read.
    let cover = Frame::from_context(selected.context().clone());
    removed.merge_from(&cover);
    retained.merge_from(&cover);
    assert_eq!(removed, retained);
}

mod audit {
    use super::*;
    use minerva::metis::DotAgreement;

    fn same_result<V: Clone + Eq>(left: &Frame<V>, right: &Frame<V>) -> bool {
        let mut forward = left.clone();
        let mut reverse = right.clone();
        forward.merge_from(right);
        reverse.merge_from(left);
        forward == reverse
    }

    // DeliveryAudit.protectedByte uses the four unit columns for
    // the high check bits and these eight non-unit columns for the data.
    fn protected_byte(byte: u8) -> u16 {
        let mut checks = 0;
        for (bit, label) in [3, 5, 6, 7, 9, 10, 11, 12].into_iter().enumerate() {
            if byte & (1 << bit) != 0 {
                checks ^= label;
            }
        }
        (checks << 8) | u16::from(byte)
    }

    fn failures(left: &Frame<u8>, right: &Frame<u8>) -> u16 {
        let mut failed = 0;
        for i in 0..12 {
            let flag = |_, byte| protected_byte(byte) & (1 << i) != 0;
            if !same_result(&project_by(left, flag), &project_by(right, flag)) {
                failed |= 1 << i;
            }
        }
        failed
    }

    fn first_in_batch<V: Eq>(batch: &[Frame<V>]) -> Option<Dot> {
        let mut audit = DotAgreement::new();
        for input in batch {
            audit.observe(input.store());
        }
        audit.first_conflict()
    }

    fn reports(batch: &[Frame<u8>]) -> [Option<Dot>; 12] {
        core::array::from_fn(|i| {
            let projected: Vec<_> = batch
                .iter()
                .map(|s| project_by(s, |_, byte| protected_byte(byte) & (1 << i) != 0))
                .collect();
            first_in_batch(&projected)
        })
    }

    fn second(reports: [Option<Dot>; 12]) -> Option<Dot> {
        // Absent reports sort last. Equal dots from distinct indices count separately.
        let mut present: Vec<_> = reports.into_iter().flatten().collect();
        present.sort_unstable();
        present.get(1).copied()
    }

    #[test]
    fn all_byte_pairs_survive_one_missed_failure_and_one_false_alarm() {
        for left in u8::MIN..=u8::MAX {
            for right in u8::MIN..=u8::MAX {
                let failed = protected_byte(left) ^ protected_byte(right);
                assert_eq!(failed & 0xff, u16::from(left ^ right));
                for miss in 0..12 {
                    let retained = failed & !(1 << miss);
                    assert_eq!(retained.count_ones() <= 1, left == right);
                    for alarm in 0..12 {
                        let reported = retained | (1 << alarm);
                        assert_eq!(reported.count_ones() <= 1, left == right);
                    }
                }
            }
        }
    }

    proptest! {
        #[test]
        fn one_faulty_report_still_locates_the_first_conflict(
            inputs in prop::collection::vec(facts(), 0..=10),
            station in 0u32..4,
            counter in 1u64..=8,
        ) {
            let batch: Vec<_> = inputs.iter().map(frame).collect();
            let expected = first_in_batch(&batch);
            let actual = reports(&batch);
            prop_assert_eq!(second(actual), expected);
            for i in 0..actual.len() {
                for replacement in [
                    None,
                    Dot::from_parts(0, 1).ok(),
                    Dot::from_parts(station, counter).ok(),
                    Dot::from_parts(u32::MAX, u64::MAX).ok(),
                ] {
                    let mut faulty = actual;
                    faulty[i] = replacement;
                    prop_assert_eq!(second(faulty), expected);
                }
            }
        }

        #[test]
        fn order_disagreements_accumulate_without_cancellation(a in facts(), b in facts()) {
            let (left, right) = (frame(&a), frame(&b));
            let mut expected = 0;
            for (dot, value) in a {
                if let (Some(x), Some(Some(y))) = (value, b.get(&dot)) {
                    expected |= protected_byte(x) ^ protected_byte(*y);
                }
            }
            let failed = failures(&left, &right);
            prop_assert_eq!(failed, expected);
            prop_assert_eq!(failed.count_ones() <= 1, same_result(&left, &right));
        }
    }

    #[test]
    fn mixing_checks_from_different_source_pairs_hides_both_conflicts() {
        let dot = Dot::from_parts(9, u64::MAX).unwrap();
        let singleton = |v| frame(&Facts::from([(dot, Some(v))]));
        let (zero, one, high) = (singleton(0), singleton(1), singleton(128));
        assert!(!same_result(&zero, &one));
        assert!(!same_result(&zero, &high));
        let low_failures = failures(&zero, &one);
        let high_failures = failures(&zero, &high);
        assert_eq!(low_failures.count_ones(), 3);
        assert_eq!(high_failures.count_ones(), 3);
        // At every index one of these two unrelated checks passes.
        assert_eq!(low_failures & high_failures, 0);
    }

    fn pair(a: u8, b: u8) -> Frame<u8> {
        frame(&Facts::from([
            (Dot::from_parts(1, 1).unwrap(), Some(a)),
            (Dot::from_parts(1, 2).unwrap(), Some(b)),
        ]))
    }

    fn halves_agree(a: &Frame<u8>, b: &Frame<u8>) -> bool {
        (0..4).all(|i| {
            let half = |dot: Dot, v: u8| {
                let bit = if dot.counter() == 1 { i } else { i + 4 };
                v & (1 << bit) != 0
            };
            same_result(&project_by(a, half), &project_by(b, half))
        })
    }

    proptest! {
        #[test]
        fn splitting_the_byte_across_dots_requires_exact_copies(x in any::<u8>(), y in any::<u8>()) {
            prop_assert_eq!(halves_agree(&pair(x, x), &pair(y, y)), x == y);

            // A mismatched row passes all four checks against a legal copy.
            let alias = (x & 0x0f) | (y & 0xf0);
            let (mixed, copy) = (pair(x, y), pair(alias, alias));
            prop_assert!(halves_agree(&mixed, &copy));
            prop_assert_eq!(same_result(&mixed, &copy), x == y);
        }
    }

    #[test]
    fn parity_of_payloads_cannot_be_replaced_by_parity_of_verdicts() {
        let base = pair(0, 0);
        let concentrated = pair(3, 0);
        let dispersed = pair(1, 2);
        assert_eq!(failures(&base, &concentrated) & 0xff, 3);
        assert_eq!(failures(&base, &dispersed) & 0xff, 3);
        let parity = |s| project_by(s, |_, v| v.count_ones() % 2 == 1);
        assert!(same_result(&parity(&base), &parity(&concentrated)));
        assert!(!same_result(&parity(&base), &parity(&dispersed)));
    }
}
