//! Independent wide-integer oracles for the extracted transitions.

use crate::kernel::{clock_grid, scene_budget, score_gate, step_fsm, work_meter};
use alloc::vec::Vec;
use proptest::prelude::*;

#[test]
fn exhausted_attempt_cannot_refund_or_spend_again() {
    let (left, poison) = work_meter::charge(7, false, 8);
    assert_eq!((left, poison), (7, true));
    assert_eq!(work_meter::charge(left, poison, 0), (7, true));
    assert_eq!(work_meter::settle(left, poison, 4, 0), (7, true));
    assert_eq!(work_meter::settle(u64::MAX, false, 1, 0), (u64::MAX, true));
}

#[test]
fn only_closed_unpoisoned_plugins_may_seal() {
    assert!(step_fsm::can_seal(false, 0));
    for depth in [0, 1, u16::MAX] {
        assert!(!step_fsm::can_seal(true, depth));
        if depth > 0 {
            assert!(!step_fsm::can_seal(false, depth));
        }
    }
}

#[test]
fn no_publication_on_refusal_or_missing_required_evidence() {
    for required in [false, true] {
        for presented in [false, true] {
            for verified in [false, true] {
                let ready = step_fsm::evidence_ready(required, presented, verified);
                assert_eq!(ready, verified && (presented || !required));
                assert_eq!(step_fsm::publish(false, ready, true), (false, false));
                assert_eq!(step_fsm::publish(true, ready, true), (ready, ready));
                assert_eq!(step_fsm::publish(true, ready, false), (ready, false));
            }
        }
    }
}

#[test]
fn failed_hard_checks_and_cost_overflow_block_verdict() {
    assert!(!step_fsm::valid_verdict(true, 1 << 63, 10, 2, 12));
    assert!(step_fsm::valid_verdict(false, 1 << 63, 10, 2, 12));
    assert!(!step_fsm::valid_verdict(false, 0, u64::MAX, 1, 0));
    assert!(!step_fsm::valid_verdict(true, 0, 7, 8, 14));
    assert_eq!(step_fsm::record(u64::MAX, 0, true), None);
    assert_eq!(step_fsm::record(1, 2, true), None);
}

#[test]
fn last_sample_and_first_out_of_block_coordinate() {
    let shape = (128, 129, 129);
    let (row, plane, end) = scene_budget::block(5, shape, 3).unwrap();
    assert_eq!((row, plane), (384, 384 * 129));
    let sample = |xyz, c| scene_budget::index(5, shape, xyz, 3, c);
    assert_eq!(sample((127, 128, 128), 2), Some(end - 1));
    for outside in [(128, 0, 0), (0, 129, 0), (0, 0, 129)] {
        assert_eq!(sample(outside, 0), None);
    }
    assert_eq!(sample((0, 0, 0), 3), None);
    assert_eq!(scene_budget::block(0, (u32::MAX, 2, 2), 1), None);
    assert_eq!(scene_budget::block(u32::MAX, (1, 1, 1), 1), None);
    assert_eq!(scene_budget::block(0, (1, 1, 0), 1), None);
    assert_eq!(scene_budget::block(0, (1, 1, 1), 0), None);
}

#[test]
fn crop_rim_and_padded_pitch_at_texture_boundaries() {
    assert!(scene_budget::crop(128, 121, 7, 3));
    assert!(!scene_budget::crop(128, 121, 6, 3));
    assert!(!scene_budget::crop(u32::MAX, u32::MAX, 1, 0));
    assert_eq!(scene_budget::padded_row(125, 4, 256), Some(512));
    assert_eq!(scene_budget::padded_row(u32::MAX, 1, 1), Some(u32::MAX));
    assert_eq!(scene_budget::padded_row(u32::MAX, 1, 2), None);
    assert_eq!(scene_budget::padded_row(1, 4, 0), None);
    assert_eq!(scene_budget::padded_row(u32::MAX, u32::MAX, u32::MAX), None);
}

#[test]
fn compare_only_common_final_audio_samples() {
    let short = clock_grid::finalized(-192, 48_000, 384).unwrap();
    let long = clock_grid::finalized(0, 48_000, 8).unwrap();
    assert_eq!(clock_grid::common(short, long), Some((0, 47_616)));
    assert_eq!(clock_grid::common(short, (47_616, 49_000)), None);
    assert_eq!(clock_grid::finalized(i64::MIN, i64::MIN, 1), None);
    assert_eq!(
        clock_grid::finalized(i64::MIN, i64::MAX, u32::MAX),
        Some((i64::MIN, i64::MAX - i64::from(u32::MAX)))
    );
    assert!(clock_grid::same_period((1, 48_000), (2, 96_000)));
    assert!(clock_grid::same_period(
        (u64::MAX, u64::MAX),
        (u64::MAX, u64::MAX)
    ));
    assert!(!clock_grid::same_period((1, 0), (1, 0)));
    assert!(!clock_grid::same_period((0, 1), (0, 1)));
}

fn shaped(group: &[(bool, i32, u64)], unit: u64) -> Vec<i32> {
    let mut fail = i32::MIN;
    let mut pass = i32::MAX;
    let mut scores = Vec::new();
    for &(passed, score, work) in group {
        let net = score_gate::adjust(score, work, unit);
        assert!(score_gate::valid(net));
        if passed {
            pass = pass.min(net);
        } else {
            fail = fail.max(net);
        }
        scores.push(net);
    }
    let floor = score_gate::floor(fail, pass);
    assert_eq!(floor.is_some(), fail >= pass);
    if let Some(boundary) = floor {
        assert_eq!(boundary, (pass + fail + 1).div_euclid(2).max(-9_999));
        for (score, &(passed, ..)) in scores.iter_mut().zip(group) {
            *score = score_gate::clip(passed, *score, boundary);
            assert!(score_gate::valid(*score));
            assert_eq!(*score >= boundary, passed);
        }
    }
    scores
}

#[test]
fn even_maximum_work_cannot_invert_a_hard_gate() {
    assert_eq!(
        shaped(&[(true, -10_000, u64::MAX), (false, 10_000, 0)], 1),
        [0, -1]
    );
    assert_eq!(
        shaped(&[(true, -10_000, 0), (false, -10_000, 0)], 0),
        [-9_999, -10_000]
    );
    assert_eq!(shaped(&[(false, 9, 0), (true, 10, 0)], 1), [9, 10]);
    assert!(!score_gate::valid(i32::MIN));
    assert!(!score_gate::valid(i32::MAX));
}

proptest! {
    #[test]
    fn settlement_conserves_or_forfeits(
        initial: u64, reserved: u64, actual: u64, next: u64,
    ) {
        let (left, poison) = work_meter::charge(initial, false, reserved);
        let (after, failed) = work_meter::settle(left, poison, reserved, actual);
        let expected = if reserved > initial {
            initial
        } else if actual > reserved {
            initial - reserved
        } else {
            initial - actual
        };
        prop_assert_eq!(failed, reserved > initial || actual > reserved);
        prop_assert_eq!(after, expected);
        if failed {
            prop_assert_eq!(work_meter::charge(after, failed, next), (after, true));
        }
    }

    #[test]
    fn attenuation_is_a_meet(
        a: (u64,u64,usize), b: (u64,u64,usize), c: (u64,u64,usize),
    ) {
        use work_meter::intersect;
        let x = intersect(a, b);
        prop_assert_eq!(x, (a.0.min(b.0), a.1.min(b.1), a.2.min(b.2)));
        prop_assert_eq!(x, intersect(b, a));
        prop_assert_eq!(a, intersect(a, a));
        prop_assert_eq!(intersect(x,c), intersect(a,intersect(b,c)));
    }

    #[test]
    fn terminal_or_empty_budgets_never_start(steps: u64, work: u64, terminal: bool) {
        let debited = steps.checked_sub(1).zip(work.checked_sub(1));
        prop_assert_eq!(step_fsm::begin(terminal,steps,work), if terminal {None} else {debited});
    }

    #[test]
    fn a_later_success_cannot_erase_an_earlier_failure(
        outcomes in prop::collection::vec(any::<bool>(), 0..128)
    ) {
        let (mut steps, mut failed) = (0,0);
        prop_assert!(!step_fsm::all_passed(steps,failed));
        for (i, &passed) in outcomes.iter().enumerate() {
            (steps, failed) = step_fsm::record(steps, failed, passed).unwrap();
            prop_assert_eq!(steps, i as u64 + 1);
            prop_assert_eq!(step_fsm::all_passed(steps,failed), outcomes[..=i].iter().all(|&x| x));
        }
    }

    #[test]
    fn more_work_cannot_raise_an_exact_advantage(
        mut group in prop::collection::vec((any::<bool>(), -10_000..=10_000i32, 0..60_000u64), 1..17),
        lane in 0..16usize, extra in prop_oneof![0..60_000u64, Just(u64::MAX)],
        unit in prop_oneof![0..50u64, any::<u64>()],
    ) {
        let i = lane % group.len();
        let before = shaped(&group, unit);
        group[i].2 = group[i].2.saturating_add(extra);
        let after = shaped(&group, unit);
        let numerator = |v: &[i32]| v[i] * v.len() as i32 - v.iter().sum::<i32>();
        prop_assert!(after[i] <= before[i]);
        prop_assert!(numerator(&after) <= numerator(&before));
    }

    #[test]
    fn payload_never_wraps(used: u64, n: u64, width: u64, limit: u64) {
        let expected = n.checked_mul(width).and_then(|v| used.checked_add(v)).filter(|&v| v <= limit);
        prop_assert_eq!(scene_budget::charge(used, n, width, limit), expected);
    }

    #[test]
    fn packing_is_gapless_and_injective(
        offset in 0..1_000_000u32, nx in 1..9u32, ny in 1..9u32, nz in 1..9u32,
        width in 1..=3u8,
    ) {
        let mut next = offset;
        for dims in [(nx,ny+1,nz+1),(nx+1,ny,nz+1),(nx+1,ny+1,nz)] {
            let start = next;
            let (_,_,end) = scene_budget::block(start,dims,width).unwrap();
            for z in 0..dims.2 {
                for y in 0..dims.1 {
                    for x in 0..dims.0 {
                        for c in 0..width {
                            prop_assert_eq!(scene_budget::index(start,dims,(x,y,z),width,c),Some(next));
                            next += 1;
                        }
                    }
                }
            }
            prop_assert_eq!(next,end);
        }
    }

    #[test]
    fn local_channels_cannot_escape_their_lane(start: u8, end: u8, local: u8) {
        let expected = start.checked_add(local).filter(|&index| index < end);
        prop_assert_eq!(scene_budget::rebase(start,end,local), expected);
    }

    #[test]
    fn pitch_is_the_least_admissible_multiple(
        width: u32, pixel in prop_oneof![Just(1u32),Just(4),any::<u32>()], align: u32,
    ) {
        let expected = if align == 0 || width == 0 || pixel == 0 {
            None
        } else {
            let bytes = u128::from(width) * u128::from(pixel);
            let align = u128::from(align);
            u32::try_from(bytes.div_ceil(align) * align).ok()
        };
        prop_assert_eq!(scene_budget::padded_row(width,pixel,align), expected);
    }

    #[test]
    fn only_finalized_ticks_survive(start: i64, end: i64, held: u32) {
        let stop = end.checked_sub(i64::from(held)).filter(|&s| s > start);
        prop_assert_eq!(clock_grid::finalized(start,end,held),stop.map(|s| (start,s)));
    }

    #[test]
    fn rescaling_a_positive_clock_does_not_change_it(n in 1..=u32::MAX, d in 1..=u32::MAX, scale in 1..=u32::MAX) {
        let (n,d,k) = (u64::from(n),u64::from(d),u64::from(scale));
        prop_assert!(clock_grid::same_period((n,d),(n*k,d*k)));
        prop_assert!(!clock_grid::same_period((n,d),(n*k+1,d*k)));
    }
}

#[test]
fn costs_truncate_by_complete_units_and_never_wrap() {
    assert_eq!(score_gate::adjust(300, 27, 10), 298);
    assert_eq!(score_gate::adjust(300, 9, 10), 300);
    assert_eq!(score_gate::adjust(300, u64::MAX, 0), 300);
    assert_eq!(score_gate::adjust(10_000, 19_999, 1), -9_999);
    assert_eq!(score_gate::adjust(10_000, 20_000, 1), -10_000);
    assert_eq!(score_gate::adjust(300, u64::MAX, 1), -10_000);
    // Extreme i32 inputs stay total and panic-free across adjust, floor, and clip.
    assert_eq!(score_gate::adjust(i32::MIN, 0, 0), i32::MIN);
    assert_eq!(score_gate::adjust(i32::MIN, 1, 1), -10_000);
    assert_eq!(score_gate::adjust(i32::MAX, 0, 1), i32::MAX);
    assert_eq!(score_gate::floor(i32::MAX, i32::MAX), Some(10_000));
    assert_eq!(score_gate::floor(i32::MIN, i32::MIN), Some(-9_999));
    assert_eq!(score_gate::floor(i32::MAX, i32::MIN), Some(0));
    assert_eq!(score_gate::clip(false, i32::MIN, i32::MIN), i32::MIN);
    assert_eq!(score_gate::clip(true, i32::MIN, i32::MAX), i32::MAX);
}

#[test]
fn both_budgets_must_cover_the_fee() {
    assert_eq!(step_fsm::begin(false, 1, 0), None);
    assert_eq!(step_fsm::begin(false, 0, 1), None);
    assert_eq!(step_fsm::begin(false, 1, 1), Some((0, 0)));
    assert_eq!(step_fsm::begin(true, 1, 1), None);
}

proptest! {
    #[test]
    fn exact_payload_is_admitted_but_one_extra_byte_is_not(used: u32, n: u32, width: u32) {
        let (used, n, width) = (u64::from(used), u64::from(n), u64::from(width));
        let limit = used + n * width;
        prop_assert_eq!(scene_budget::charge(used,n,width,limit), Some(limit));
        prop_assert_eq!(scene_budget::charge(used+1,n,width,limit), None);
    }
}
