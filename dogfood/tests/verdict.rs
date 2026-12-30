//! What is held, what is broken, and what is neither.

use dogfood::Verdict::{self, Broke, Held};

/// Also without `alloc`.
#[test]
fn a_verdict_is_judged_at_compile_time() {
    const JUDGED: [Verdict; 2] = [Verdict::held_if(true), Verdict::held_if(false)];
    assert_eq!(JUDGED, [Held, Broke]);
}

#[cfg(feature = "alloc")]
mod drivers {
    use super::*;
    use dogfood::Verdict::Undecided;
    use dogfood::service::{Failure, Service, Survey, replay, sweep};

    #[test]
    fn only_a_confirmed_break_is_broke() {
        let body = |ways: u32| move |s: &mut Service| s.fault(ways).map_or(Ok(()), Err);
        let Err(Failure::Broke { ticket, .. }) = sweep(1, 9, body(1)) else {
            panic!("any fault breaks it");
        };
        let mut runs = 0;
        let flaky = sweep(1, 9, |_| {
            runs += 1;
            if runs == 1 { Err(()) } else { Ok(()) }
        });
        assert!(matches!(flaky, Err(Failure::Flaky { .. })));
        assert_eq!(Verdict::from(flaky), Undecided);
        for (result, verdict) in [
            (
                replay(&ticket, |s| s.fault(1).map_or(Ok(()), |_| Ok(()))),
                Held,
            ),
            (sweep(1, 9, body(1)), Broke),
            (Err(Failure::Drift(ticket.marks()[0])), Undecided),
            (Err(Failure::Astray), Undecided),
            (Err(Failure::Vacuous), Undecided),
            (Err(Failure::Unfinished), Undecided),
            (Err(Failure::Overrun), Undecided),
        ] {
            assert_eq!(Verdict::from(result), verdict);
        }
    }

    /// Through these a lost fixture once counted as a catch.
    #[test]
    fn no_bool_and_no_plain_result_is_a_verdict() {
        /// It has one `is_from` where `Verdict: From<T>` is not so, and two where it is.
        trait Ask<How> {
            fn is_from() {}
        }
        struct Any;
        impl<T> Ask<()> for (T,) {}
        impl<T> Ask<Any> for (T,) where Verdict: From<T> {}
        <(bool,) as Ask<_>>::is_from();
        <(Result<(), String>,) as Ask<_>>::is_from();
        // And this one converts.
        <(Result<Survey, Failure<String>>,) as Ask<Any>>::is_from();
    }
}
