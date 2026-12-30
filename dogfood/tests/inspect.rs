//! The rules of a suite, one test or more for each.
#![cfg(feature = "alloc")]

use Finding::{
    Baseline, Caught, Escaped, Idle, NoSuchCheck, Repeated, SameName, Undeclared, Unreached,
};
use Verdict::{Broke, Held, Undecided};
use dogfood::Verdict;
use dogfood::inspect::{Fault, Finding, Probe, Report, Suite};
use dogfood::service::{Service, sweep};
use std::cell::{Cell, RefCell};
use std::sync::{
    Arc, Barrier,
    atomic::{AtomicBool, Ordering::Relaxed},
};
use std::thread;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bug {
    A,
    B,
    C,
    /// Never declared.
    D,
}
use Bug::{A, B, C, D};

/// A check that catches `bug`, and asks about no other.
fn catches<F: Copy + Eq>(bug: F) -> impl Fn(&Probe<F>) -> Verdict {
    move |probe| Verdict::held_if(!probe.is(bug))
}

fn caught<F>(bug: F, by: &[&'static str]) -> Finding<F> {
    let by = by.to_vec();
    Caught { bug, by }
}

/// What a check says in one run, and whether it asks about the bugs first.
type Said = (Verdict, bool);

/// A check that says these in turn, over and over: clean, on A, on B, and clean. Where
/// it does not hold at first, only the clean ones.
fn plays(script: &[Said; 4]) -> impl Fn(&Probe<Bug>) -> Verdict {
    let turns = if script[0].0 == Held {
        vec![0, 1, 2, 3]
    } else {
        vec![0, 3]
    };
    let runs = Cell::new(0);
    move |probe| {
        let run = runs.replace(runs.get() + 1);
        let (verdict, asks) = script[turns[run % turns.len()]];
        if asks {
            let _ = [A, B].map(|bug| probe.is(bug));
        }
        verdict
    }
}

/// The findings on one check, "it", that says these on A and on B, and names both.
fn findings(on_a: Said, on_b: Said) -> Vec<Finding<Bug>> {
    let faults = [Fault::new(A, "it"), Fault::new(B, "it")];
    let script = [(Held, true), on_a, on_b, (Held, true)];
    let report = Suite::new().check("it", plays(&script)).run(&faults);
    report.findings().to_vec()
}

// The probe.

#[test]
fn a_probe_goes_where_a_hook_goes() {
    trait Hook: Send + Sync {
        fn is_sane(&self) -> bool;
    }
    impl Hook for Probe<Bug> {
        fn is_sane(&self) -> bool {
            !self.is(A)
        }
    }
    let report = Suite::new()
        .check("on a thread", |probe| {
            let hook: Arc<dyn Hook> = Arc::new(probe.clone());
            Verdict::held_if(thread::spawn(move || hook.is_sane()).join().unwrap())
        })
        .run(&[Fault::new(A, "on a thread")]);
    assert_eq!(report.findings(), [caught(A, &["on a thread"])]);
}

// Rule 1.

#[test]
fn every_check_runs_clean_before_the_bugs_and_after_them() {
    let log = RefCell::new(Vec::new());
    let logged = |name: &'static str, bug| {
        let log = &log;
        move |probe: &Probe<Bug>| {
            log.borrow_mut()
                .push((name, [A, B].map(|bug| probe.is(bug))));
            catches(bug)(probe)
        }
    };
    let suite = Suite::new()
        .check("a", logged("a", A))
        .check("b", logged("b", B));
    let report = suite.run(&[Fault::new(A, "a"), Fault::new(B, "b")]);
    assert_eq!(report.verdict(), Held, "{report}");
    let both = |is| [("a", is), ("b", is)];
    let [clean, a, b] = [[false, false], [true, false], [false, true]].map(both);
    assert_eq!(*log.borrow(), [clean, a, b, clean].concat());
}

/// B is harmless, and seems to be caught, since A has spoilt the static for good.
#[test]
fn a_bug_that_spoils_a_static_is_noticed() {
    static IS_SPOILT: AtomicBool = AtomicBool::new(false);
    let report = Suite::new()
        .check("it", |probe| {
            let [is_spoilt, _] = [A, B].map(|bug| probe.is(bug));
            IS_SPOILT.fetch_or(is_spoilt, Relaxed);
            Verdict::held_if(!IS_SPOILT.load(Relaxed))
        })
        .run(&[Fault::new(A, "it"), Fault::new(B, "it")]);
    assert_eq!(
        report.findings(),
        [caught(A, &["it"]), caught(B, &["it"]), Baseline("it")]
    );
    assert_eq!(report.verdict(), Undecided);
}

// Rule 2.

#[test]
fn a_break_that_did_not_reach_the_bug_is_no_catch() {
    let (catch, noise) = ((Broke, true), (Broke, false));
    assert_eq!(findings(catch, noise), [caught(A, &["it"]), Unreached(B)]);
    // Reached in one run and broken in another.
    assert_eq!(findings((Held, true), noise), [Escaped(A), Unreached(B)]);
    // Nor is it among the checks that caught the bug.
    let script = [(Held, true), noise, noise, (Held, true)];
    let report = Suite::new()
        .check("it", catches(A))
        .check("noise", plays(&script))
        .run(&[Fault::new(A, "it"), Fault::new(B, "it")]);
    assert_eq!(
        report.findings(),
        [caught(A, &["it"]), Unreached(B), Idle("noise")]
    );
    // It broke twice, so the report does not say that it never did.
    let text = report.to_string();
    assert!(
        text.ends_with(r#""noise": caught no planted bug"#),
        "{text}"
    );
}

#[test]
fn a_bug_that_is_never_asked_about_is_unreached_whatever_the_check_says() {
    for verdict in [Held, Broke, Undecided] {
        assert_eq!(
            findings((Broke, true), (verdict, false)),
            [caught(A, &["it"]), Unreached(B)]
        );
    }
}

// Rule 3.

#[test]
fn a_check_that_does_not_hold_clean_is_not_run_on_bugs() {
    for verdict in [Broke, Undecided] {
        let runs = Cell::new(0);
        let report = Suite::new()
            .check("it", |probe| {
                assert!(!probe.is(A));
                if runs.replace(runs.get() + 1) == 0 {
                    verdict
                } else {
                    Held
                }
            })
            .run(&[Fault::new(A, "it")]);
        assert_eq!(report.findings(), [Finding::Undecided(A), Baseline("it")]);
        assert_eq!((report.verdict(), runs.get()), (Undecided, 2));
    }
}

// Rule 4.

/// It breaks on both bugs, and asks no probe but those of its earlier runs.
#[test]
fn a_probe_kept_from_an_earlier_run_does_nothing_to_a_later_one() {
    let kept = RefCell::new(Vec::<Probe<Bug>>::new());
    let report = Suite::new()
        .check("it", |probe| {
            let mut kept = kept.borrow_mut();
            for old in kept.iter() {
                assert_eq!([A, B, D].map(|bug| old.is(bug)), [false; 3]);
            }
            kept.push(probe.clone());
            Verdict::held_if(kept.len() == 1 || kept.len() == 4)
        })
        .run(&[Fault::new(A, "it"), Fault::new(B, "it")]);
    assert_eq!(report.findings(), [Unreached(A), Unreached(B)]);
}

#[test]
fn a_panic_ends_the_run_of_its_probe() {
    let kept = RefCell::new(None);
    let suite = Suite::new().check("it", |probe: &Probe<Bug>| {
        *kept.borrow_mut() = Some(probe.clone());
        assert!(!probe.is(A));
        Held
    });
    let run = || suite.run(&[Fault::new(A, "it")]);
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).is_err());
    assert!(!kept.borrow().as_ref().unwrap().is(A));
}

// Rule 5.

#[test]
fn an_empty_suite_is_undecided() {
    let none = Suite::<Bug>::new().run(&[]);
    assert_eq!((none.findings(), none.verdict()), (&[][..], Undecided));
    let without_checks = Suite::new().run(&[Fault::new(A, "it")]);
    assert_eq!(without_checks.findings(), [NoSuchCheck(A)]);
    assert_eq!(without_checks.verdict(), Undecided);
    let without_faults = Suite::new().check("it", |_: &Probe<Bug>| Held).run(&[]);
    assert_eq!(without_faults.findings(), []);
    assert_eq!(without_faults.verdict(), Undecided);
}

#[test]
fn an_escape_or_an_idle_check_is_broke() {
    let escaped = [Fault::new(A, "it"), Fault::new(B, "it")];
    let suite = Suite::new().check("it", |probe| {
        let _ = probe.is(B);
        catches(A)(probe)
    });
    let report = suite.run(&escaped);
    assert_eq!(report.findings(), [caught(A, &["it"]), Escaped(B)]);
    assert_eq!(report.verdict(), Broke);
    // It holds whatever comes.
    let report = Suite::new()
        .check("it", catches(A))
        .check("idle", |_| Held)
        .run(&[Fault::new(A, "it")]);
    assert_eq!(report.findings(), [caught(A, &["it"]), Idle("idle")]);
    assert_eq!(report.verdict(), Broke);
    // An idle check outweighs what is undecided.
    let report = Suite::new()
        .check("idle", |_| Held)
        .run(&[Fault::new(A, "?")]);
    assert_eq!(report.findings(), [NoSuchCheck(A), Idle("idle")]);
    assert_eq!(report.verdict(), Broke);
}

/// All that two checks can say of two bugs, and all ways to name them: a report holds
/// just where each bug is caught by its own check, and each check catches a bug.
#[test]
fn a_report_holds_just_where_every_bug_is_caught_and_every_check_catches() {
    const CATCH: Said = (Broke, true);
    let all = [Held, Broke, Undecided].map(|verdict| [(verdict, true), (verdict, false)]);
    let clean = [(Held, true), (Undecided, true)];
    let mut scripts = Vec::new();
    for on_a in all.concat() {
        for on_b in all.concat() {
            for before in clean {
                scripts.extend(clean.map(|after| [before, on_a, on_b, after]));
            }
        }
    }
    let mut held = 0;
    for (one, two) in scripts
        .iter()
        .flat_map(|one| scripts.iter().map(move |two| (one, two)))
    {
        let suite = Suite::new()
            .check("one", plays(one))
            .check("two", plays(two));
        let is_clean = [one, two]
            .iter()
            .all(|script| script[0] == script[3] && script[0].0 == Held);
        let all_catch = [one, two]
            .iter()
            .all(|script| script[1..3].contains(&CATCH));
        for (names, are_caught) in [
            (["one", "one"], one[1] == CATCH && one[2] == CATCH),
            (["one", "two"], one[1] == CATCH && two[2] == CATCH),
            (["two", "one"], two[1] == CATCH && one[2] == CATCH),
            (["two", "two"], two[1] == CATCH && two[2] == CATCH),
            (["one", "none"], false),
        ] {
            let report = suite.run(&[Fault::new(A, names[0]), Fault::new(B, names[1])]);
            let is_held = is_clean && all_catch && are_caught;
            assert_eq!(
                report.verdict() == Held,
                is_held,
                "{one:?} {two:?} {names:?}\n{report}"
            );
            held += usize::from(is_held);
        }
    }
    // One check catches both and the other 1 or 2 of them, or each its own and maybe the other.
    assert_eq!(held, 2 * 11 + 2 * 6 * 6);
}

// Rule 6.

/// Bugs in another order than their names and their checks, and checks at odds.
fn mixed() -> Report<Bug> {
    Suite::new()
        .check("unsound", |_| Undecided)
        .check("sound", catches(A))
        .check("too", catches(A))
        .check("sound", |probe| Verdict::held_if(!probe.is(D)))
        .run(&[
            Fault::new(C, "no such check"),
            Fault::new(B, "sound"),
            Fault::new(A, "sound"),
            Fault::new(B, "sound"),
        ])
}

#[test]
fn findings_come_by_fault_then_by_check() {
    let report = mixed();
    let expected = [
        NoSuchCheck(C),
        Unreached(B),
        caught(A, &["sound", "too"]),
        Repeated(B),
        Baseline("unsound"),
        SameName("sound"),
        Undeclared("sound"),
        Idle("sound"),
    ];
    assert_eq!(report.findings(), expected);
    assert_eq!(report, mixed());
}

/// The same suite, so that nothing of the first run is left in it.
#[test]
fn a_suite_runs_twice_alike() {
    let body = |probe: &Probe<Bug>| {
        let probe = probe.clone();
        move |s: &mut Service| match (s.fault(2), probe.is(A)) {
            (Some(1), true) => Err(()),
            _ => Ok(()),
        }
    };
    let suite = Suite::new()
        .check("swept", |probe| sweep(1, 9, body(probe)).into())
        .check("short", |probe| sweep(1, 2, body(probe)).into());
    let faults = [Fault::new(A, "swept"), Fault::new(B, "short")];
    let report = suite.run(&faults);
    let expected = [
        caught(A, &["swept"]),
        Finding::Undecided(B),
        Baseline("short"),
    ];
    assert_eq!(report.findings(), expected);
    assert_eq!(report, suite.run(&faults));
}

// The faults.

#[test]
fn a_bug_that_is_not_declared_is_told_of_each_check_that_asks() {
    let asks_when = |when: usize| {
        let runs = Cell::new(0);
        move |probe: &Probe<Bug>| {
            if runs.replace(runs.get() + 1) == when {
                assert!(!probe.is(D));
            }
            catches(A)(probe)
        }
    };
    for (when, is_told) in [(0, true), (1, true), (2, true), (3, false)] {
        let report = Suite::new()
            .check("it", catches(A))
            .check("asks", asks_when(when))
            .run(&[Fault::new(A, "it")]);
        let mut expected = vec![caught(A, &["it", "asks"])];
        expected.extend(is_told.then_some(Undeclared("asks")));
        assert_eq!(report.findings(), expected);
    }
}

#[test]
fn a_repeated_bug_is_planted_once_and_the_first_fault_counts() {
    let runs = Cell::new(0);
    let report = Suite::new()
        .check("it", |probe| {
            runs.set(runs.get() + 1);
            catches(A)(probe)
        })
        .run(&["it", "other", "it"].map(|name| Fault::new(A, name)));
    assert_eq!(
        report.findings(),
        [caught(A, &["it"]), Repeated(A), Repeated(A)]
    );
    assert_eq!((report.verdict(), runs.get()), (Undecided, 3));
}

#[test]
fn a_fault_tells_its_bug_and_its_catcher() {
    let fault = Fault::new(A, "it");
    assert_eq!((fault.bug(), fault.caught_by()), (&A, "it"));
}

// Rule 7.

#[test]
fn a_report_shows_bugs_and_names_and_nothing_else() {
    let report = mixed().to_string();
    let lines = [
        "C: names no check of the suite",
        "B: its check never reached it",
        r#"A: caught by ["sound", "too"]"#,
        "B: declared twice",
        r#""unsound": does not hold on clean code"#,
        r#""sound": two checks have this name"#,
        r#""sound": asks about an undeclared bug"#,
        r#""sound": caught no planted bug"#,
    ];
    assert_eq!(report, lines.join("\n"));
    for (finding, line) in [
        (Escaped(A), "A: escaped, since its check held"),
        (Finding::Undecided(A), "A: its check could not tell"),
        (
            Undeclared("a\nb"),
            r#""a\nb": asks about an undeclared bug"#,
        ),
    ] {
        assert_eq!(finding.to_string(), line);
    }
    let report = Suite::new()
        .check("it", |_| Held)
        .run(&[Fault::new(A, "?")]);
    let debug = format!("{report:?}");
    assert_eq!(
        debug,
        r#"Report { findings: [NoSuchCheck(A), Idle("it")] }"#
    );
}

/// Only showing it takes `Debug`.
#[test]
fn a_bug_without_debug_is_planted_and_judged() {
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Mute;
    let report = Suite::new()
        .check("it", catches(Mute))
        .run(&[Fault::new(Mute, "it")]);
    assert!(report.verdict() == Held);
    assert!(report.findings() == [caught(Mute, &["it"])]);
}

#[test]
fn a_bug_declared_again_names_no_check() {
    let run = |faults: &[Fault<Bug>]| {
        Suite::new()
            .check("one", |probe| Verdict::held_if(!probe.is(A)))
            .check("two", |probe| if probe.is(A) { Undecided } else { Held })
            .run(faults)
    };
    let once = run(&[Fault::new(A, "one")]);
    assert_eq!(once.findings(), [caught(A, &["one"]), Idle("two")]);
    let again = run(&[Fault::new(A, "one"), Fault::new(A, "two")]);
    let findings = [caught(A, &["one"]), Repeated(A), Idle("two")];
    assert_eq!(again.findings(), findings);
    assert_eq!((once.verdict(), again.verdict()), (Broke, Broke));
}

/// A bug that keeps a thread waiting in the middle of its question, once.
#[derive(Clone, Copy)]
struct Slow(u8);

static ASKED: Barrier = Barrier::new(2);
static RESUMED: Barrier = Barrier::new(2);
std::thread_local!(static WAITS: Cell<bool> = const { Cell::new(false) });

impl PartialEq for Slow {
    fn eq(&self, other: &Self) -> bool {
        if WAITS.replace(false) {
            let _ = (ASKED.wait(), RESUMED.wait());
        }
        self.0 == other.0
    }
}
impl Eq for Slow {}

#[test]
fn a_probe_ends_with_its_run_while_a_thread_still_asks() {
    let bug = Slow(0);
    let (left, worker) = (RefCell::new(None::<Probe<Slow>>), RefCell::new(None));
    let is_late = Cell::new(false);
    let report = Suite::new()
        .check("it", |probe| {
            if let Some(left) = left.borrow().as_ref() {
                is_late.set(left.is(bug));
            }
            if !probe.is(bug) {
                return Held;
            }
            let asked = probe.clone();
            let thread = thread::spawn(move || {
                WAITS.set(true);
                asked.is(bug)
            });
            let _ = (worker.replace(Some(thread)), ASKED.wait());
            let _ = left.replace(Some(probe.clone()));
            Broke
        })
        .run(&[Fault::new(bug, "it")]);
    if worker.borrow().is_some() {
        let _ = RESUMED.wait();
    }
    let answer = worker.take().map(|thread| thread.join().unwrap());
    // Neither the clone in a later run, nor the question that the run has not waited for.
    assert_eq!((is_late.get(), answer), (false, Some(false)));
    assert_eq!(report.verdict(), Held);
}
