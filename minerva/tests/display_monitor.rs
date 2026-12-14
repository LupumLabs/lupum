//! Compare compiled decisions with actual dotted merges on both receivers.

use std::collections::BTreeSet;

use minerva::metis::{DisplayPolicy, DisplayPolicyError, DisplayRefusal, Dot, DotSet, Dotted};
use proptest::prelude::*;

type Frame = Dotted<DotSet>;

fn dot(i: usize) -> Dot {
    Dot::from_parts(u32::try_from(i).unwrap(), u64::MAX).unwrap()
}

fn frame(cells: &[u8]) -> Frame {
    let mut live = DotSet::new();
    let mut seen = DotSet::new();
    for (i, cell) in cells.iter().enumerate() {
        if *cell != 0 {
            assert!(seen.insert(dot(i)));
        }
        if *cell == 1 {
            assert!(live.insert(dot(i)));
        }
    }
    Frame::try_new(live, seen).unwrap()
}

fn present(s: &Frame) -> bool {
    s.store().dots().next().is_some()
}

#[test]
fn empty_domain_and_no_protected_pairs() {
    let empty = Frame::new();
    let policy = DisplayPolicy::compile(empty.context(), &[(&empty, &empty)], 1).unwrap();
    assert_eq!(policy.state_count(), 1);
    assert_eq!(policy.monitor().admit(&empty), Ok(()));
    let full = frame(&[1; 5]);
    let open = DisplayPolicy::compile(full.context(), &[], 243).unwrap();
    assert_eq!(open.state_count(), 1);
    assert_eq!(open.monitor().admit(&full), Ok(()));
}

#[test]
fn reject_oversize_and_unbudgeted_tables_before_materialization() {
    let wide = frame(&[2; DisplayPolicy::MAX_DOTS + 1]);
    assert!(matches!(
        DisplayPolicy::compile(wide.context(), &[], usize::MAX),
        Err(DisplayPolicyError::TooManyDots)
    ));
    assert!(matches!(
        DisplayPolicy::compile(frame(&[1; 4]).context(), &[], 80),
        Err(DisplayPolicyError::CutBudget {
            required: 81,
            budget: 80
        })
    ));
}

#[test]
fn refusal_is_atomic_even_for_a_context_only_foreign_dot() {
    let hidden = frame(&[0, 0]);
    let present = frame(&[1, 0]);
    let foreign = frame(&[2, 0, 2]);
    let domain = frame(&[2, 2]);
    assert!(matches!(
        DisplayPolicy::compile(domain.context(), &[(&hidden, &foreign)], 9),
        Err(DisplayPolicyError::OutsideDomain)
    ));
    let rule = DisplayPolicy::compile(domain.context(), &[(&hidden, &present)], 9).unwrap();
    let mut monitor = rule.monitor();
    assert_eq!(monitor.admit(&foreign), Err(DisplayRefusal::OutsideDomain));
    // An initial read distinguishes the pair. A denied proposal removing
    // the second dot must not suppress the next attempt to offer it.
    assert_eq!(monitor.admit(&hidden), Err(DisplayRefusal::Distinguishes));
    assert_eq!(
        monitor.admit(&frame(&[0, 2])),
        Err(DisplayRefusal::Distinguishes)
    );
    assert_eq!(monitor.admit(&frame(&[0, 1])), Ok(()));
    assert_eq!(monitor.admit(&hidden), Ok(()));
    assert_eq!(
        monitor.admit(&frame(&[0, 2])),
        Err(DisplayRefusal::Distinguishes)
    );
    assert_eq!(monitor.admit(&frame(&[2, 2])), Ok(()));
}

#[test]
fn safe_singletons_do_not_form_a_safe_whitelist() {
    let a = frame(&[1, 1, 0]);
    let b = frame(&[1, 1, 1]);
    let policy = DisplayPolicy::compile(b.context(), &[(&a, &b)], 27).unwrap();
    let mut left = policy.monitor();
    let mut right = policy.monitor();
    let x = frame(&[2, 0, 0]);
    let y = frame(&[0, 2, 0]);
    for _ in 0..8 {
        left.admit(&x).unwrap();
        right.admit(&y).unwrap();
    }
    assert_eq!(left.admit(&y), Err(DisplayRefusal::Distinguishes));
    assert_eq!(right.admit(&x), Err(DisplayRefusal::Distinguishes));
}

#[test]
fn the_sharp_policy_needs_every_state_except_isolated_offers() {
    for n in 1..=7 {
        let pairs: Vec<_> = (0..n)
            .map(|i| {
                let mut cells = vec![1; n];
                cells[i] = 0;
                let a = frame(&cells);
                cells[i] = 2;
                (a, frame(&cells))
            })
            .collect();
        let refs: Vec<_> = pairs.iter().map(|(a, b)| (a, b)).collect();
        let count = 3_usize.pow(u32::try_from(n).unwrap());
        let policy = DisplayPolicy::compile(frame(&vec![2; n]).context(), &refs, count).unwrap();
        assert_eq!(policy.state_count(), count - n);
    }
}

#[test]
fn one_and_two_pair_policies_have_exactly_the_reachable_decision_rows() {
    let frames: Vec<_> = (0..9).map(|i| frame(&[i % 3, i / 3])).collect();
    let merge: Vec<Vec<_>> = frames
        .iter()
        .map(|a| {
            frames
                .iter()
                .map(|b| {
                    let out = a.merge(b);
                    frames.iter().position(|x| *x == out).unwrap()
                })
                .collect()
        })
        .collect();
    let pairs: Vec<_> = (0..9).flat_map(|a| (0..a).map(move |b| (a, b))).collect();
    for (i, &(a, b)) in pairs.iter().enumerate() {
        for &(c, d) in &pairs[..=i] {
            let relation = [(&frames[a], &frames[b]), (&frames[c], &frames[d])];
            let policy = DisplayPolicy::compile(frames[8].context(), &relation, 9).unwrap();
            let harmless = |q: usize| {
                let shows = |s: usize| present(&frames[merge[s][q]]);
                shows(a) == shows(b) && shows(c) == shows(d)
            };
            let mut rows = BTreeSet::new();
            for (q, cut) in frames.iter().enumerate() {
                if q != 0 && !harmless(q) {
                    continue;
                }
                let mut row = Vec::new();
                for (m, proposal) in frames.iter().enumerate() {
                    let mut monitor = policy.monitor();
                    if q != 0 {
                        monitor.admit(cut).unwrap();
                    }
                    let expected = harmless(merge[q][m]);
                    assert_eq!(monitor.admit(proposal).is_ok(), expected);
                    row.push(expected);
                }
                rows.insert(row);
            }
            assert_eq!(policy.state_count(), rows.len());
        }
    }
}

proptest! {
    #[test]
    fn accepted_prefixes_match_real_delivery_and_denials_leave_both_inputs_unchanged(
        left in prop::array::uniform4(0u8..3),
        right in prop::array::uniform4(0u8..3),
        messages in prop::collection::vec(prop::array::uniform4(0u8..3), 0..=24),
    ) {
        let (mut a, mut b) = (frame(&left), frame(&right));
        let policy = DisplayPolicy::compile(frame(&[2;4]).context(), &[(&a,&b)], 81).unwrap();
        let mut monitor = policy.monitor();
        for cells in messages {
            let m = frame(&cells);
            let (next_a,next_b) = (a.merge(&m), b.merge(&m));
            if present(&next_a) == present(&next_b) {
                prop_assert_eq!(monitor.admit(&m), Ok(()));
                a.merge_from(&m);
                b.merge_from(&m);
                prop_assert_eq!((&a,&b), (&next_a,&next_b));
            } else {
                prop_assert_eq!(monitor.admit(&m), Err(DisplayRefusal::Distinguishes));
            }
        }
    }
}
