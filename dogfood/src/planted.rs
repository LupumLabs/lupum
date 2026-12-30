//! Bugs that live in the drivers and in a tasting under `cfg(test)` alone, and the checks
//! that catch them.
//!
//! Each seam is one statement in the shipped code, and most shadow a value there.
//! `Seed::below` has none, since a `const fn` cannot ask a probe: tests/seed.rs holds it to
//! a model.

use crate::Verdict;
use crate::inspect::{Fault, Probe, Suite};
use crate::service::{Failure, Seed, Service, Survey, Ticket, explore, replay, sweep};
use crate::tasting::{Claim, Tasting};
use alloc::{collections::BTreeSet, string::ToString};
use core::cmp::Ordering::{Equal, Greater, Less};
use core::num::{NonZeroU32, NonZeroU64};
use std::cell::RefCell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bug {
    /// A sweep never takes the first site, nor two neighbours.
    SiteSkipped,
    /// A sweep never takes the last way of a site with two faults or more.
    WaySkipped,
    /// A sweep runs the largest sets first.
    PairsFirst,
    /// A replay takes a mark at its step whatever the ways there.
    WaysIgnored,
    /// A replay passes although the steps before its last mark are others.
    SealIgnored,
    /// A break that does not come again is reported as one that does.
    BelievedAtOnce,
    /// A search that took no fault passes.
    VacuousPasses,
    /// A shrink goes on from any break, also from a larger one.
    ShrinkGrows,
    /// An explore draws the same luck for every run.
    SameLuck,
    /// The parser takes a number with zeros in front.
    TwoTexts,
    /// A tasting does not count a pair that could not be compared.
    SkipForgotten,
    /// Evidence speaks for any subject.
    SubjectIgnored,
    /// Every other pair lost is free.
    HalfPrice,
    /// The better of two bets is taken without the bit that the choice costs.
    FreeChoice,
    /// Any number of pairs will do for [`Claim::Same`], also none.
    NoMinimum,
}

std::thread_local! {
    /// The probe of the check that runs on this thread. One left behind answers no.
    static PROBE: RefCell<Option<Probe<Bug>>> = const { RefCell::new(None) };
}

pub(crate) fn is(bug: Bug) -> bool {
    PROBE.with_borrow(|probe| probe.as_ref().is_some_and(|probe| probe.is(bug)))
}

/// `right`, or `wrong` where `bug` is planted.
pub(crate) fn or<T>(right: T, bug: Bug, wrong: T) -> T {
    if is(bug) { wrong } else { right }
}

/// A check that plants its bug in the shipped code it calls.
fn on(check: fn() -> Verdict) -> impl Fn(&Probe<Bug>) -> Verdict {
    move |probe| {
        PROBE.set(Some(probe.clone()));
        check()
    }
}

/// Judges the break of a search. Without one the check has lost its fixture, and cannot tell.
fn judge<E>(
    result: Result<Survey, Failure<E>>,
    is_kept: impl FnOnce(Ticket, E) -> bool,
) -> Verdict {
    match result {
        Err(Failure::Broke { ticket, error }) => Verdict::held_if(is_kept(ticket, error)),
        _ => Verdict::Undecided,
    }
}

/// Four sites of three ways: the clean world, 8 single faults, 24 pairs.
fn a_sweep_takes_every_set() -> Verdict {
    let mut sets = BTreeSet::new();
    let survey = sweep(2, 99, |s| {
        let _ = sets.insert([(); 4].map(|()| s.fault(2)));
        Ok::<_, ()>(())
    });
    Verdict::held_if(survey.is_ok() && sets.len() == 1 + 8 + 24)
}

/// The last site breaks it alone, and so do any two.
fn a_sweep_takes_small_sets_first() -> Verdict {
    let body = |s: &mut Service| {
        let taken = [(); 3].map(|()| s.fault(1).is_some());
        let faults = taken.iter().filter(|is| **is).count();
        if faults > 1 || taken[2] {
            Err(faults)
        } else {
            Ok(())
        }
    };
    judge(sweep(2, 99, body), |_, faults| faults == 1)
}

/// Any fault breaks the body, which offers one more than it did when the ticket was cut.
fn a_replay_minds_the_ways() -> Verdict {
    let body = |ways| move |s: &mut Service| s.fault(ways).map_or(Ok(()), Err);
    judge(sweep(1, 9, body(1)), |ticket, _| {
        matches!(replay(&ticket, body(2)), Err(Failure::Drift(_)))
    })
}

/// The mark lands, but the step before it was a fault site and is a pick now.
fn a_replay_minds_the_seal() -> Verdict {
    let body = |s: &mut Service| match (s.fault(1), s.fault(1)) {
        (None, Some(_)) => Err(()),
        _ => Ok(()),
    };
    let edited = |s: &mut Service| {
        let _ = (s.pick(2), s.fault(1));
        Ok::<_, ()>(())
    };
    judge(sweep(1, 9, body), |ticket, ()| {
        matches!(replay(&ticket, edited), Err(Failure::Drift(_)))
    })
}

/// Only the first run of the body breaks.
fn a_break_must_come_again() -> Verdict {
    let mut runs = 0;
    let result = sweep(1, 9, |_| {
        runs += 1;
        if runs == 1 { Err(()) } else { Ok(()) }
    });
    Verdict::held_if(matches!(result, Err(Failure::Flaky { .. })))
}

fn a_search_must_take_a_fault() -> Verdict {
    let idle = |_: &mut Service| Ok::<_, ()>(());
    let results = [sweep(1, 9, idle), explore(Seed::new(1), 9, idle)];
    Verdict::held_if(
        results
            .iter()
            .all(|result| matches!(result, Err(Failure::Vacuous))),
    )
}

/// The first fault breaks it, and the earlier it comes the longer the run.
fn a_shrink_never_grows() -> Verdict {
    let mut is_kept = true;
    for raw in 0..40 {
        let mut first = None;
        let result = explore(Seed::new(raw), 999, |s| {
            let Some(at) = (0..20).find(|_| s.fault(1).is_some()) else {
                return Ok(());
            };
            let after = 2 * (20 - at);
            let marks = 1 + (0..after).filter(|_| s.fault(1).is_some()).count();
            // Every way is 1, so this is what a shrink goes by.
            let size = (marks, at + 1 + after);
            let _ = first.get_or_insert(size);
            Err(size)
        });
        match judge(result, |_, size| Some(size) <= first) {
            Verdict::Undecided => return Verdict::Undecided,
            verdict => is_kept &= verdict == Verdict::Held,
        }
    }
    Verdict::held_if(is_kept)
}

fn every_run_has_its_own_luck() -> Verdict {
    let mut paths = BTreeSet::new();
    let survey = explore(Seed::new(1), 50, |s| {
        let _ = paths.insert([(); 8].map(|()| s.pick(256)));
        Ok::<_, ()>(())
    });
    Verdict::held_if(survey.is_ok() && paths.len() == 50)
}

fn a_ticket_has_one_text() -> Verdict {
    let texts = ["1.1/2", "01.1/2", "1.01/2", "1.1/02"];
    let read = texts.map(|mark| {
        let text = alloc::format!("dogfood1:{mark}#9f3c01ab");
        text.parse()
            .map(|ticket: Ticket| ticket.to_string() == text)
    });
    Verdict::held_if(read[0] == Ok(true) && read[1..].iter().all(Result::is_err))
}

/// Eleven pairs won are five bits, and ten are four.
const FIVE: Claim = Claim::Better {
    bits: NonZeroU32::new(5).unwrap(),
};
const TWO_PAIRS: Claim = Claim::Same {
    pairs: NonZeroU64::new(2).unwrap(),
    skips: 0,
};

/// Whether the claim holds until one more pair, which could not be compared.
fn a_skip_counts_against_a_claim() -> Verdict {
    let mut is_kept = true;
    for (pair, claim) in [(Greater, FIVE), (Equal, TWO_PAIRS)] {
        let mut tasting = Tasting::new(());
        for _ in 0..11 {
            tasting.record(Some(pair));
        }
        is_kept &= tasting.clone().finish().evaluate(&(), claim) == Verdict::Held;
        tasting.record(None);
        is_kept &= tasting.finish().evaluate(&(), claim) == Verdict::Undecided;
    }
    Verdict::held_if(is_kept)
}

fn evidence_is_for_one_subject() -> Verdict {
    let mut tasting = Tasting::new("0.1");
    for _ in 0..11 {
        tasting.record(Some(Greater));
    }
    let evidence = tasting.finish();
    let verdicts = ["0.1", "0.2"].map(|subject| evidence.evaluate(&subject, FIVE));
    Verdict::held_if(verdicts == [Verdict::Held, Verdict::Undecided])
}

/// Eleven won and one lost are four bits, and would be five.
fn a_loss_costs_a_whole_bit() -> Verdict {
    let mut tasting = Tasting::new(());
    for _ in 0..11 {
        tasting.record(Some(Greater));
    }
    tasting.record(Some(Less));
    let evidence = tasting.finish();
    Verdict::held_if(evidence.bits() == 4 && evidence.evaluate(&(), FIVE) == Verdict::Undecided)
}

/// Ten won are 5.8 bits on the bold bet, so four, and would be five.
fn the_choice_of_a_bet_costs_a_bit() -> Verdict {
    let mut tasting = Tasting::new(());
    for _ in 0..10 {
        tasting.record(Some(Greater));
    }
    let evidence = tasting.finish();
    Verdict::held_if(evidence.bits() == 4 && evidence.evaluate(&(), FIVE) == Verdict::Undecided)
}

fn one_pair_is_not_two() -> Verdict {
    let mut tasting = Tasting::new(());
    let _ = tasting.agree("a", "a");
    Verdict::held_if(tasting.finish().evaluate(&(), TWO_PAIRS) == Verdict::Undecided)
}

#[test]
fn every_planted_bug_is_caught_and_every_check_catches_one() {
    let report = Suite::new()
        .check("a sweep takes every set", on(a_sweep_takes_every_set))
        .check(
            "a sweep takes small sets first",
            on(a_sweep_takes_small_sets_first),
        )
        .check("a replay minds the ways", on(a_replay_minds_the_ways))
        .check("a replay minds the seal", on(a_replay_minds_the_seal))
        .check("a break must come again", on(a_break_must_come_again))
        .check("a search must take a fault", on(a_search_must_take_a_fault))
        .check("a shrink never grows", on(a_shrink_never_grows))
        .check("every run has its own luck", on(every_run_has_its_own_luck))
        .check("a ticket has one text", on(a_ticket_has_one_text))
        .check("a skip counts against", on(a_skip_counts_against_a_claim))
        .check("evidence has one subject", on(evidence_is_for_one_subject))
        .check("a loss costs a whole bit", on(a_loss_costs_a_whole_bit))
        .check(
            "the choice costs a bit",
            on(the_choice_of_a_bet_costs_a_bit),
        )
        .check("one pair is not two", on(one_pair_is_not_two))
        .run(&[
            Fault::new(Bug::SiteSkipped, "a sweep takes every set"),
            Fault::new(Bug::WaySkipped, "a sweep takes every set"),
            Fault::new(Bug::PairsFirst, "a sweep takes small sets first"),
            Fault::new(Bug::WaysIgnored, "a replay minds the ways"),
            Fault::new(Bug::SealIgnored, "a replay minds the seal"),
            Fault::new(Bug::BelievedAtOnce, "a break must come again"),
            Fault::new(Bug::VacuousPasses, "a search must take a fault"),
            Fault::new(Bug::ShrinkGrows, "a shrink never grows"),
            Fault::new(Bug::SameLuck, "every run has its own luck"),
            Fault::new(Bug::TwoTexts, "a ticket has one text"),
            Fault::new(Bug::SkipForgotten, "a skip counts against"),
            Fault::new(Bug::SubjectIgnored, "evidence has one subject"),
            Fault::new(Bug::HalfPrice, "a loss costs a whole bit"),
            Fault::new(Bug::FreeChoice, "the choice costs a bit"),
            Fault::new(Bug::NoMinimum, "one pair is not two"),
        ]);
    assert_eq!(report.verdict(), Verdict::Held, "{report}");
}
