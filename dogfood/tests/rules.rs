//! The rules of the drivers, one test or more for each.
#![cfg(feature = "alloc")]

use dogfood::service::{Failure, STEP_LIMIT, Service, Survey, explore, fuzz, replay, sweep};
use dogfood::{Seed, Ticket};
use proptest::prelude::*;
use std::{iter, mem};

type Verdict<E> = Result<Survey, Failure<E>>;

#[track_caller]
fn broke<E>(result: Verdict<E>) -> (Ticket, E) {
    match result {
        Err(Failure::Broke { ticket, error }) => (ticket, error),
        other => panic!("{other:?}"),
    }
}

fn ticket(text: &str) -> Ticket {
    text.parse().unwrap()
}

/// A pick or a fault, of so many ways with way 0.
#[derive(Clone, Copy)]
enum Step {
    Pick(u32),
    Fault(u32),
}
use Step::{Fault, Pick};

/// A ticket sealed by hand, from the steps up to its last mark.
fn sealed(marks: &str, steps: impl IntoIterator<Item = Step>) -> Ticket {
    let fold = steps.into_iter().fold(0, |fold, step| {
        let word = match step {
            Pick(ways) => u64::from(ways) * 2,
            Fault(ways) => u64::from(ways) * 2 + 1,
        };
        Seed::new(fold ^ word).draw()
    });
    ticket(&format!("dogfood1:{marks}#{:08x}", fold >> 32))
}

/// Marks, sum of ways.
fn size(ticket: &Ticket) -> (usize, u64) {
    let ways = ticket.marks().iter().map(|mark| u64::from(mark.way()));
    (ticket.marks().len(), ways.sum())
}

// The service.

#[test]
fn an_inert_service_behaves_and_counts_nothing() {
    static IDLE: std::sync::Mutex<Service> = std::sync::Mutex::new(Service::inert());
    let mut s = IDLE.lock().unwrap();
    assert_eq!((s.pick(9), s.fault(9)), (0, None));
    assert_eq!(format!("{s:?}"), "Service { steps: 0, marks: 0 }");
}

#[test]
fn a_choice_without_ways_is_no_step() {
    let body = |s: &mut Service| {
        assert_eq!((s.pick(0), s.pick(1), s.fault(0)), (0, 0, None));
        assert_eq!(format!("{s:?}"), "Service { steps: 0, marks: 0 }");
        assert_eq!((s.fault(1), s.pick(2)), (Some(0), 0));
        assert_eq!(format!("{s:?}"), "Service { steps: 2, marks: 1 }");
        Ok::<_, ()>(())
    };
    assert_eq!(
        replay(&sealed("0.1/2", [Fault(2)]), body).unwrap().steps(),
        2
    );
}

#[test]
fn a_fault_is_the_way_after_its_number() {
    for (path, fault) in [
        (sealed("0.1/4", [Fault(4)]), Some(0)),
        (sealed("0.3/4", [Fault(4)]), Some(2)),
        (ticket("dogfood1:"), None),
    ] {
        let survey = replay(&path, |s| {
            assert_eq!(s.fault(3), fault);
            Ok::<_, ()>(())
        });
        assert_eq!(survey.unwrap().faults(), u64::from(fault.is_some()));
    }
    // `u32::MAX` faults and the world behaving are one way too many.
    let last = ticket("dogfood1:0.4294967294/4294967295#b0caed0a");
    let body = |s: &mut Service| {
        assert_eq!(s.fault(u32::MAX), Some(u32::MAX - 2));
        Ok::<_, ()>(())
    };
    assert!(replay(&last, body).is_ok());
}

// Rule 1; tests/sweep.rs has the rest.

#[test]
fn a_sweep_departs_only_at_fault_sites() {
    let survey = sweep(2, 99, |s| {
        assert_eq!((s.pick(7), s.pick(2)), (0, 0));
        let _ = s.fault(1);
        assert_eq!(s.pick(3), 0);
        Ok::<_, ()>(())
    });
    assert_eq!(survey.unwrap().steps(), 4);
}

// Rule 2.

#[test]
fn an_explore_picks_evenly_and_faults_at_odds_drawn_afresh() {
    let (mut picks, mut kinds, mut storms) = ([0u32; 4], [0u32; 3], Vec::new());
    let survey = explore(Seed::new(7), 500, |s| {
        let mut faults = 0;
        for _ in 0..200 {
            picks[s.pick(4) as usize] += 1;
            if let Some(kind) = s.fault(3) {
                kinds[kind as usize] += 1;
                faults += 1;
            }
        }
        storms.push(faults);
        Ok::<_, ()>(())
    })
    .unwrap();
    // 100_000 picks: five standard deviations are 685.
    assert!(picks.iter().all(|n| n.abs_diff(25_000) < 685), "{picks:?}");
    let faults: u32 = kinds.iter().sum();
    assert_eq!(survey.faults(), u64::from(faults));
    assert!(
        kinds.iter().all(|n| n.abs_diff(faults / 3) < faults / 30),
        "{kinds:?}"
    );
    assert!(
        (5_000..20_000).contains(&faults),
        "rare: {faults} of 100_000"
    );
    let clean = storms.iter().filter(|n| **n <= 2).count();
    let stormy = storms.iter().filter(|n| **n >= 40).count();
    assert!(clean > 50 && stormy > 50, "{clean} clean, {stormy} stormy");
}

#[test]
fn a_seed_repeats_its_explore() {
    let paths = |raw| {
        let mut paths = Vec::new();
        let _ = explore(Seed::new(raw), 20, |s| {
            paths.push([(); 9].map(|()| (s.pick(9), s.fault(2))));
            Ok::<_, ()>(())
        });
        paths
    };
    assert_eq!(paths(1), paths(1));
    assert_ne!(paths(1), paths(2));
}

#[test]
fn picks_and_faults_both_go_on_the_ticket() {
    let result = explore(Seed::new(1), 10_000, |s| {
        let (pick, fault) = (s.pick(5), s.fault(2));
        if (pick, fault) == (3, Some(1)) {
            Err(())
        } else {
            Ok(())
        }
    });
    assert_eq!(broke(result).0.to_string(), "dogfood1:0.3/5,1.2/3#c938d84a");
}

// Rule 3.

/// Any fault breaks it at once. Mended, it goes on to the end.
fn early(is_mended: bool) -> impl FnMut(&mut Service) -> Result<(), u32> {
    move |s| {
        for step in 0..5 {
            if s.fault(1).is_some() && !is_mended {
                return Err(step);
            }
        }
        Ok(())
    }
}

#[test]
fn a_mended_bug_replays_green() {
    let (found, step) = broke(sweep(1, 99, early(false)));
    assert_eq!((&found, step), (&sealed("0.1/2", [Fault(2)]), 0));
    assert_eq!(broke(replay(&found, early(false))), (found.clone(), 0));
    let survey = replay(&found, early(true)).unwrap();
    assert_eq!((survey.runs(), survey.steps(), survey.faults()), (1, 5, 1));
}

#[test]
fn a_replay_drifts_at_the_first_mark_that_does_not_land() {
    for (marks, first) in [
        ("1.1/3", "1.1/3"),             // other ways
        ("5.1/2", "5.1/2"),             // no such step
        ("0.1/2,2.1/3,3.1/2", "2.1/3"), // it holds up the next
    ] {
        match replay(&sealed(marks, []), early(true)) {
            Err(Failure::Drift(mark)) => assert_eq!(mark.to_string(), first),
            other => panic!("{marks}: {other:?}"),
        }
    }
}

#[test]
fn a_replay_that_breaks_early_tells_the_marks_it_took() {
    let (taken, step) = broke(replay(&sealed("2.1/2,4.1/2", []), early(false)));
    assert_eq!((taken, step), (sealed("2.1/2", [Fault(2); 3]), 2));
}

/// Takes its steps in order, and breaks when `bad` leaves way 0.
fn takes(steps: &[Step], bad: Option<usize>) -> impl FnMut(&mut Service) -> Result<(), ()> {
    move |s| {
        for (index, step) in steps.iter().enumerate() {
            let is_taken = match *step {
                Pick(ways) => s.pick(ways) > 0,
                Fault(ways) => s.fault(ways - 1).is_some(),
            };
            if is_taken && bad == Some(index) {
                return Err(());
            }
        }
        Ok(())
    }
}

#[test]
fn the_seal_of_a_ticket_is_golden() {
    let steps = [Pick(4), Fault(3), Pick(7), Fault(2)];
    let (found, ()) = broke(sweep(1, 99, takes(&steps, Some(3))));
    assert_eq!(found.to_string(), "dogfood1:3.1/2#3f59f2ba");
    assert_eq!(found, sealed("3.1/2", steps));
}

/// In each of these the mark lands on a step with its ways and breaks nothing, so the
/// marks alone would replay green.
#[test]
fn a_ticket_drifts_when_the_steps_before_its_last_mark_change() {
    let steps = [Pick(3), Pick(5), Fault(2), Fault(2)];
    let (found, ()) = broke(sweep(1, 99, takes(&steps, Some(3))));
    for (what, steps, bad) in [
        (
            "a step comes first, a neighbour takes the mark, and the bug is still there",
            [Fault(2), Pick(3), Pick(5), Fault(2), Fault(2)].as_slice(),
            Some(4),
        ),
        (
            "a step before it goes, and the bug is still there",
            &[Pick(3), Fault(2), Fault(2), Fault(2)],
            Some(2),
        ),
        (
            "it is a pick now",
            &[Pick(3), Pick(5), Fault(2), Pick(2)],
            None,
        ),
        (
            "one before is a pick now",
            &[Pick(3), Pick(5), Pick(2), Fault(2)],
            None,
        ),
        (
            "two before it change places",
            &[Pick(5), Pick(3), Fault(2), Fault(2)],
            None,
        ),
        (
            "one before has other ways",
            &[Pick(4), Pick(5), Fault(2), Fault(2)],
            None,
        ),
    ] {
        match replay(&found, takes(steps, bad)) {
            Err(Failure::Drift(mark)) => assert_eq!(mark.to_string(), "3.1/2", "{what}"),
            other => panic!("{what}: {other:?}"),
        }
    }
    // Mended, with other steps behind the last mark.
    let mended = [Pick(3), Pick(5), Fault(2), Fault(2), Pick(9), Fault(3)];
    assert!(replay(&found, takes(&mended, None)).is_ok());
}

/// The limit of the seal: up to the mark both bodies ask the very same choices, so the
/// ticket tests the twin and is green, although the bug is still there. A sweep finds it.
#[test]
fn a_twin_right_before_the_mark_goes_unseen() {
    let (found, ()) = broke(sweep(1, 99, takes(&[Pick(3), Fault(2)], Some(1))));
    let edited = [Pick(3), Fault(2), Fault(2)];
    assert!(replay(&found, takes(&edited, Some(2))).is_ok());
    assert!(sweep(1, 99, takes(&edited, Some(2))).is_err());
}

// Rule 4.

#[test]
fn a_break_that_does_not_come_again_is_flaky() {
    let once = |after: u32| {
        let mut runs = 0;
        move |s: &mut Service| {
            runs += 1;
            let _ = (s.pick(2), s.fault(1));
            if runs == after { Err(runs) } else { Ok(()) }
        }
    };
    let results = [
        sweep(1, 99, once(2)),
        explore(Seed::new(1), 99, once(1)),
        replay(&sealed("1.1/2", [Pick(2), Fault(2)]), once(1)),
        fuzz(&[1, 1], once(1)),
    ];
    for (result, runs) in results.into_iter().zip([2, 1, 1, 1]) {
        match result {
            Err(Failure::Flaky { ticket, error }) => {
                assert!(error == runs && ticket.marks().len() <= 2);
            }
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn a_break_on_another_path_is_flaky() {
    // The second run breaks as well, but takes more steps, or meets other ways.
    for (steps, ways) in [([1, 2], [1, 1]), ([1, 1], [1, 2])] {
        let mut runs = 0;
        let result = replay(&sealed("0.1/2", [Fault(2)]), |s| {
            let _ = s.fault(ways[runs]);
            (0..steps[runs]).for_each(|_| assert_eq!(s.pick(2), 0));
            runs += 1;
            Err::<(), _>(runs)
        });
        match result {
            Err(Failure::Flaky { ticket, error: 1 }) => assert_eq!(ticket.marks().len(), 1),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn a_break_is_run_once_more_and_no_more() {
    let mut runs = 0;
    let _ = broke(sweep(1, 99, |s| {
        runs += 1;
        if s.fault(1).is_some() {
            Err(())
        } else {
            Ok(())
        }
    }));
    assert_eq!(runs, 3);
}

/// The first fault is noise, which moves the one that matters by three steps, to
/// later or to earlier ones.
#[test]
fn a_shrink_aims_later_marks_anew() {
    for (raw, is_longer) in (0..200).map(|raw| (raw, raw % 2 == 0)) {
        let result = explore(Seed::new(raw), 1000, |s| {
            if s.fault(1).is_some() == is_longer {
                (0..3).for_each(|_| assert!(s.pick(2) < 2));
            }
            let mut is_ok = true;
            for step in 0..20 {
                is_ok &= !(s.fault(1).is_some() && step == 10);
            }
            if is_ok { Ok(()) } else { Err(()) }
        });
        let least = if is_longer {
            sealed("11.1/2", [Fault(2); 12])
        } else {
            let steps = [Fault(2), Pick(2), Pick(2), Pick(2)];
            sealed("14.1/2", steps.into_iter().chain([Fault(2); 11]))
        };
        assert_eq!(broke(result).0, least, "seed {raw}");
    }
}

/// A body whose steps hang on its answers, and which breaks on a sum.
fn winding(limit: u32) -> impl FnMut(&mut Service) -> Result<(), u32> {
    move |s| {
        let (mut sum, mut step) = (0, 0);
        while step < 30 {
            sum += s.pick(9) + s.fault(5).map_or(0, |way| way + 1);
            step += 1 + sum % 3;
        }
        if sum > limit { Err(sum) } else { Ok(()) }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// It ends in a bounded number of runs, at a break no larger than the first, and
    /// the ticket and the error are of one run.
    #[test]
    fn a_shrink_ends_and_never_grows(raw: u64, limit in 0..70u32) {
        let mut body = winding(limit);
        let mut runs = 0u32;
        let mut first = None;
        let result = explore(Seed::new(raw), 300, |s| {
            let result = body(s);
            runs += 1;
            if result.is_err() && first.is_none() {
                // Read the size of this run off its own debug text.
                first = Some((runs, format!("{s:?}")));
            }
            result
        });
        if let Some((before, first)) = first {
            let (small, error) = broke(result);
            let marks: usize = first.split("marks: ").nth(1).unwrap().trim_end_matches(" }").parse().unwrap();
            prop_assert!(small.marks().len() <= marks);
            prop_assert!(runs - before <= (1 << 11) + 1);
            prop_assert_eq!(broke(replay(&small, winding(limit))), (small, error));
        }
    }

    /// What a fuzzer finds is shrunk and replays as well.
    #[test]
    fn a_fuzz_breaks_on_a_ticket_that_replays(bytes: Vec<u8>) {
        match fuzz(&bytes, winding(20)) {
            Ok(survey) => prop_assert_eq!(survey.runs(), 1),
            result => {
                let (small, error) = broke(result);
                prop_assert!(error > 20);
                prop_assert_eq!(broke(replay(&small, winding(20))), (small, error));
            }
        }
    }
}

#[test]
fn a_shrink_lowers_marks_then_ways_then_steps() {
    // Two faults anywhere, one of way 300 or more: a run that breaks ends there.
    let body = |s: &mut Service| {
        let (mut faults, mut is_high) = (0, false);
        for _ in 0..200 {
            if let Some(way) = s.fault(1000) {
                faults += 1;
                is_high |= way >= 300;
            }
            if faults >= 2 && is_high {
                return Err(());
            }
        }
        Ok(())
    };
    for raw in 0..20 {
        let (small, ()) = broke(explore(Seed::new(raw), 999, body));
        assert_eq!(size(&small), (2, 302), "{small}");
        assert!(small.marks()[1].at() == 1, "{small}");
    }
}

// Rule 5.

#[test]
fn a_search_that_tests_nothing_is_vacuous() {
    let vacuous = |result| assert!(matches!(result, Err(Failure::Vacuous)), "{result:?}");
    let idle = |_: &mut Service| Ok::<_, u32>(());
    vacuous(sweep(2, 9, idle));
    vacuous(explore(Seed::new(1), 9, idle));
    // A sweep has no workload but one, and at depth 0 no faults.
    vacuous(sweep(2, 9, |s| if s.pick(9) < 9 { Ok(()) } else { Err(0) }));
    vacuous(sweep(0, 9, early(true)));
    vacuous(explore(Seed::new(1), 0, early(true)));
}

#[test]
fn an_explore_over_picks_alone_is_a_workload() {
    let survey = explore(Seed::new(1), 9, |s| {
        assert!(s.pick(9) < 9);
        Ok::<_, ()>(())
    });
    assert_eq!(survey.unwrap().faults(), 0);
}

/// One run each, so that all cases come up: way 0 only, or not; a fault offered, or taken.
#[test]
fn an_explore_that_is_offered_faults_must_take_one() {
    let mut cases = [[0; 3]; 2];
    for raw in 0..300 {
        let (mut has_left, mut world) = (false, 0);
        let result = explore(Seed::new(raw), 1, |s| {
            has_left = s.pick(2) > 0;
            let is_offered = s.pick(2) > 0;
            has_left |= is_offered;
            if is_offered {
                world = 1 + usize::from(s.fault(1).is_some());
            }
            Ok::<_, ()>(())
        });
        let is_vacuous = !has_left || world == 1;
        assert_eq!(
            matches!(result, Err(Failure::Vacuous)),
            is_vacuous,
            "seed {raw}"
        );
        assert_eq!(result.is_ok(), !is_vacuous, "seed {raw}");
        cases[usize::from(has_left)][world] += 1;
    }
    assert!(
        cases[0][0] > 0 && cases[1].iter().all(|n| *n > 0),
        "{cases:?}"
    );
}

#[test]
fn a_single_run_is_never_vacuous() {
    assert_eq!(fuzz(&[], early(false)).unwrap().faults(), 0);
    assert_eq!(
        replay(&ticket("dogfood1:"), early(false)).unwrap().steps(),
        5
    );
    assert!(fuzz(&[1, 2], |_| Ok::<_, ()>(())).is_ok());
}

#[test]
fn a_clean_world_that_breaks_has_the_empty_ticket() {
    let body = |s: &mut Service| Err::<(), _>(s.fault(1).is_some());
    for result in [
        sweep(1, 9, body),
        explore(Seed::new(1), 9, body),
        replay(&ticket("dogfood1:"), body),
        fuzz(&[1], body),
    ] {
        let (ticket, is_faulty) = broke(result);
        assert_eq!(
            (ticket.to_string().as_str(), is_faulty),
            ("dogfood1:", false)
        );
    }
}

// Rule 6.

#[test]
fn a_body_that_keeps_or_swaps_its_service_is_astray() {
    let astray = |result: Verdict<()>| {
        assert!(matches!(result, Err(Failure::Astray)), "{result:?}");
    };
    // Lost, also when the body has an error to tell.
    for result in [Ok(()), Err(())] {
        astray(replay(&ticket("dogfood1:"), |s| {
            *s = Service::inert();
            result
        }));
    }
    // One of an earlier sweep, which kept it.
    let mut kept = Service::inert();
    for _ in 0..2 {
        astray(sweep(1, 9, |s| {
            mem::swap(s, &mut kept);
            Ok(())
        }));
    }
    // One of a sweep within this one, which has run as many times.
    astray(sweep(1, 9, |outer| {
        let mut inner = Service::inert();
        let _ = sweep(1, 9, |s| {
            mem::swap(s, &mut inner);
            Ok::<_, ()>(())
        });
        *outer = inner;
        Ok(())
    }));
}

// Rule 7.

#[test]
fn a_run_beyond_the_step_limit_is_an_overrun() {
    let body = |steps: u32| {
        move |s: &mut Service| {
            for _ in 0..steps {
                let _ = s.pick(2);
            }
            // Beyond the limit even a planned fault does not come.
            assert!(s.fault(1).is_none() || steps < STEP_LIMIT);
            Ok::<_, ()>(())
        }
    };
    assert_eq!(STEP_LIMIT, 1 << 20);
    let steps = iter::repeat_n(Pick(2), STEP_LIMIT as usize - 1).chain([Fault(2)]);
    let survey = replay(&sealed("1048575.1/2", steps), body(STEP_LIMIT - 1));
    assert_eq!(survey.unwrap().steps(), STEP_LIMIT);
    let beyond = replay(&sealed("1048576.1/2", []), body(STEP_LIMIT));
    assert!(matches!(beyond, Err(Failure::Overrun)), "{beyond:?}");
}

#[test]
fn a_break_beyond_the_step_limit_is_a_break() {
    let body = |s: &mut Service| {
        let has_left = (0..STEP_LIMIT + 9).filter(|_| s.pick(2) > 0).count();
        Err::<(), _>(has_left)
    };
    for (path, error) in [(ticket("dogfood1:"), 0), (sealed("5.1/2", [Pick(2); 6]), 1)] {
        assert_eq!(broke(replay(&path, body)), (path, error));
    }
    assert_eq!(broke(sweep(1, 9, body)), (ticket("dogfood1:"), 0));
}

// Beyond the rules: a sweep cannot vouch for a body that depends on more than its answers.

#[test]
fn a_sweep_of_an_unsteady_body_drifts() {
    let mut runs = 0;
    let result = sweep(1, 99, |s| {
        runs += 1;
        let _ = s.fault(2 + runs);
        Ok::<_, ()>(())
    });
    match result {
        // The second run took way 1 of 5, and the third offers 6.
        Err(Failure::Drift(mark)) => assert_eq!(mark.to_string(), "0.2/5"),
        other => panic!("{other:?}"),
    }
}

// Rule 10.

#[test]
fn a_failure_shows_its_ticket_and_never_the_error() {
    /// It has no `Debug` and no `Display`, so nothing can show it.
    struct Secret;
    let path = || ticket("dogfood1:3.1/2#3002aedf");
    let mark = path().marks()[0];
    for (failure, text) in [
        (
            Failure::Broke {
                ticket: path(),
                error: Secret,
            },
            "broke on dogfood1:3.1/2#3002aedf",
        ),
        (
            Failure::Flaky {
                ticket: path(),
                error: Secret,
            },
            "broke on dogfood1:3.1/2#3002aedf, but not again",
        ),
        (
            Failure::Drift(mark),
            "mark 3.1/2 did not land on its own step",
        ),
        (Failure::Astray, "the body did not hand back its service"),
        (Failure::Vacuous, "no run took a fault"),
        (
            Failure::Unfinished,
            "out of runs before the sweep was complete",
        ),
        (Failure::Overrun, "a run took more than 1048576 steps"),
    ] {
        assert_eq!(format!("{failure:?}"), text);
        let error: &dyn std::error::Error = &failure;
        assert_eq!(error.to_string(), text);
        assert!(error.source().is_none());
    }
}

#[test]
fn a_longer_path_beyond_the_step_limit_is_flaky() {
    for first in [STEP_LIMIT, STEP_LIMIT + 1] {
        let mut runs = 0;
        let result = replay(&ticket("dogfood1:"), |s| {
            assert!((0..first + runs).all(|_| s.pick(2) == 0));
            runs += 1;
            Err::<(), _>(runs)
        });
        assert!(matches!(result, Err(Failure::Flaky { error: 1, .. })));
    }
}

#[test]
fn a_break_takes_one_more_run_and_a_pass_takes_none() {
    let mut runs = 0;
    let mut count = |result: Result<(), ()>| {
        let before = runs;
        let _ = replay(&ticket("dogfood1:"), |_| {
            runs += 1;
            result
        });
        runs - before
    };
    assert_eq!((count(Ok(())), count(Err(()))), (1, 2));
    // The clean world and three faults pass, the next fault breaks and is confirmed.
    let mut runs = 0;
    let result = sweep(1, 9, |s| {
        runs += 1;
        let is_broken = (0..4).filter(|_| s.fault(1).is_some()).count() > 0 && runs >= 5;
        if is_broken { Err(()) } else { Ok(()) }
    });
    assert_eq!((broke(result).0.marks()[0].at(), runs), (3, 6));
}

#[test]
fn a_service_lost_while_a_break_is_shrunk_is_astray() {
    let mut runs = 0;
    let result = fuzz(&[1], |s| {
        runs += 1;
        if s.pick(2) == 1 {
            return Err(());
        }
        *s = Service::inert();
        Ok(())
    });
    assert!(matches!(result, Err(Failure::Astray)));
    // The break, and the one run that lost the service.
    assert_eq!(runs, 2);
}

#[test]
fn a_service_lost_while_a_break_is_confirmed_is_astray() {
    let mut runs = 0;
    let result = replay(&ticket("dogfood1:"), |s| {
        runs += 1;
        if runs == 2 {
            *s = Service::inert();
        }
        Err::<(), _>(())
    });
    assert!(matches!(result, Err(Failure::Astray)));
}

#[test]
fn a_fuzz_reads_as_many_bytes_as_the_ways_need() {
    let read = |bytes: &[u8]| {
        let mut seen = Vec::new();
        let result = fuzz(bytes, |s| {
            seen = [256, 257, 1 << 16, (1 << 16) + 1]
                .map(|ways| s.pick(ways))
                .to_vec();
            Ok::<_, ()>(())
        });
        assert!(result.is_ok());
        seen
    };
    // One byte, two, two, and three, the high ones first.
    assert_eq!(read(&[255, 1, 0, 2, 3, 0, 4, 5]), [255, 256, 0x203, 0x405]);
    // A word cut short ends in zeros, and so does all that follows.
    assert_eq!(read(&[7, 1]), [7, 256, 0, 0]);
    assert_eq!(read(&[]), [0; 4]);
}
