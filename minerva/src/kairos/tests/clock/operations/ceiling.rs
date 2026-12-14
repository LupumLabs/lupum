extern crate alloc;

use crate::kairos::{Clock, Kairos, VirtualTimeSource};

#[test]
fn test_first_after_rolls_logical_ceiling() {
    // S86 regression, found by the Kani harness `after_dominates_previous_on_fresh_clock`:
    // a fresh clock's first receive of a stamp at the logical ceiling must roll into
    // physical exactly as the initialized fold does, or the mint ties the remote on
    // `(physical, logical)` and the kairotic/station tiebreak can order it *below*.
    let clock = Clock::with_default_config(VirtualTimeSource::new(5), 1).unwrap();
    let remote = Kairos::new(9, u16::MAX, 2, u16::MAX);
    let minted = clock.after(remote, 0u16);
    assert!(
        minted > remote,
        "after must dominate its input even at the remote's logical ceiling"
    );
    assert_eq!(minted.physical(), 10, "the ceiling rolls into physical");
    assert_eq!(minted.logical(), 0, "logical restarts after the roll");
}

#[test]
fn test_physical_ceiling_reading_is_not_uninitialized() {
    // Regression guard for S5: u64::MAX is an ordinary physical reading.
    let clock = Clock::with_default_config(VirtualTimeSource::new(u64::MAX), 1).unwrap();
    let t1 = clock.now(0u16);
    let t2 = clock.now(0u16);

    assert_eq!(t1.physical(), u64::MAX);
    assert_eq!(t2.physical(), u64::MAX);
    assert_eq!(t1.logical(), 0);
    assert_eq!(
        t2.logical(),
        1,
        "second stamp must advance logically, not reset to a fresh clock"
    );
    assert!(
        t2 > t1,
        "logical headroom still permits a second stamp at the physical ceiling"
    );
}

#[test]
fn physical_ceiling_carry_exposes_the_shared_finite_horizon() {
    use crate::kairos::{LocalClock, LockableClock};
    use core::num::NonZeroU32;

    // This is the greatest representable full stamp: no strict successor exists.
    // Exercise public doors with real sources, including bounded receipt with
    // zero physical skew; a skew bound does not certify logical headroom.
    let remote = Kairos::new(u64::MAX, u16::MAX, u32::MAX, u16::MAX);
    macro_rules! check {
        ($new:expr) => {{
            for initialized in [false, true] {
                let clock = $new;
                if initialized {
                    let _ = clock.now(0u16);
                }
                let minted = clock.after(remote, 0u16);
                assert_eq!((minted.physical(), minted.logical()), (u64::MAX, 0));
                assert!(minted < remote);
                let next = clock.now(0u16);
                assert_eq!((next.physical(), next.logical()), (u64::MAX, 1));
                assert!(next < remote);
            }
            for bounded in [false, true] {
                let clock = $new;
                if bounded {
                    clock.try_observe(remote, 0).unwrap();
                } else {
                    clock.observe(remote);
                }
                let next = clock.now(0u16);
                assert_eq!((next.physical(), next.logical()), (u64::MAX, 1));
                assert!(next < remote);
            }
            let clock = $new;
            let prior = clock.after(Kairos::new(u64::MAX, u16::MAX - 2, 2, 0u16), 0u16);
            let run = clock.now_run(NonZeroU32::new(2).unwrap(), 0u16);
            assert_eq!(
                (run.first().physical(), run.first().logical()),
                (u64::MAX, 0)
            );
            assert_eq!((run.last().physical(), run.last().logical()), (u64::MAX, 1));
            assert!(run.first() < prior);
            assert!(run.last() < prior);

            let clock = $new;
            let run = clock.now_run(NonZeroU32::new(u32::from(u16::MAX) + 1).unwrap(), 0u16);
            let before_carry = run.get(u32::from(u16::MAX) - 1).unwrap();
            let after_carry = run.get(u32::from(u16::MAX)).unwrap();
            assert_eq!(after_carry, run.first());
            assert!(after_carry < before_carry);
        }};
    }
    check!(Clock::with_default_config(VirtualTimeSource::new(u64::MAX), 1).unwrap());
    check!(LocalClock::new(VirtualTimeSource::new(u64::MAX), 1).unwrap());
    check!(LockableClock::with_default_config(VirtualTimeSource::new(u64::MAX), 1).unwrap());
}
