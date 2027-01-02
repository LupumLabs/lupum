use super::{Exhausted, Work};
use proptest::prelude::*;

fn attempt(remaining: &mut u64) -> Work<'_> {
    Work {
        remaining,
        exhausted: false,
    }
}

#[test]
fn eight_native_solver_steps_cross_the_u32_boundary() {
    let mut credits = 8 * 592_000_000;
    let mut work = attempt(&mut credits);
    for _ in 0..8 {
        work.charge(592_000_000).unwrap();
    }
    assert_eq!(work.remaining(), 0);
    assert_eq!(work.charge(1), Err(Exhausted));
    assert_eq!(work.charge(0), Err(Exhausted));
}

#[test]
fn unused_reservation_can_be_returned_once_even_at_the_ceiling() {
    let mut credits = u64::MAX;
    let mut work = attempt(&mut credits);
    work.reserve(u64::MAX).unwrap().settle(0).unwrap();
    work.reserve(u64::MAX)
        .unwrap()
        .settle(u64::MAX - 3)
        .unwrap();
    assert_eq!(work.remaining(), 3);
    work.reserve(0).unwrap().settle(0).unwrap();
    work.charge(3).unwrap();
}

#[test]
fn an_excess_settlement_cannot_draw_on_other_credits() {
    let mut credits = 100;
    let mut work = attempt(&mut credits);
    assert_eq!(work.reserve(10).unwrap().settle(11), Err(Exhausted));
    assert!(work.reserve(0).is_err());
    assert_eq!(work.charge(1), Err(Exhausted));
    assert_eq!(work.remaining(), 90);
    attempt(&mut credits).charge(90).unwrap();
}

proptest! {
    #[test]
    fn reservation_conserves_credits_or_forfeits_the_bound(
        initial in any::<u64>(),
        maximum in any::<u64>(),
        actual in prop::option::of(any::<u64>()),
    ) {
        let mut remaining = initial;
        let mut work = attempt(&mut remaining);
        let result = match work.reserve(maximum) {
            Ok(lease) => match actual {
                Some(cost) => lease.settle(cost),
                None => Ok(()),
            },
            Err(err) => Err(err),
        };
        let valid = maximum <= initial && actual.is_none_or(|n| n <= maximum);
        let debit = match actual {
            _ if maximum > initial => 0,
            Some(cost) if valid => cost,
            _ => maximum,
        };
        prop_assert_eq!(result.is_ok(), valid);
        prop_assert_eq!(work.remaining(), initial - debit);
        prop_assert_eq!(work.charge(0).is_ok(), valid);
    }
}

#[test]
fn a_scoped_worker_observes_the_callers_probe_while_work_is_reserved() {
    extern crate std;
    use crate::{CancelSignal, StepContext, StepError};
    use core::sync::atomic::{AtomicBool, Ordering};

    let stop = AtomicBool::new(false);
    let probe = || stop.load(Ordering::Acquire);
    let mut credits = 12;
    let outcome = StepContext::run(&mut credits, CancelSignal::new(&probe), |ctx| {
        let signal = ctx.cancel();
        let lease = ctx.work().reserve(10).unwrap();
        stop.store(true, Ordering::Release);
        std::thread::scope(|pool| {
            pool.spawn(move || assert!(signal.requested()))
                .join()
                .unwrap();
        });
        lease.settle(3).unwrap();
        Ok::<_, StepError<()>>(())
    });
    assert_eq!(outcome, Err(StepError::Cancelled));
    assert_eq!(credits, 9);
}
