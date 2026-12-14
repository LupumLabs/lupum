//! Joined phases retain the same outcomes as an independently written sequence.

use vav::surface::{Phase, Sequence};
use vave::{
    continuation::{sequence, two_phase},
    desc::{
        self, Kind, Refusal, Step, Term,
        prepared::{Limits, PrepareError},
    },
};

const ROOM: Limits = Limits {
    prefix: 16,
    trace: 32,
};

const FIRST: &str = "
fn prepare(entry: ::vav::owned::Owner, a: ::core::primitive::bool, b: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let x = entry.append(a);
    let y = x.append(x.cursor_is_odd() && b);
    y
}";

const SECOND: &str = "
fn finish(prior: ::vav::owned::Owner, a: ::core::primitive::bool, b: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let x = prior.append(b);
    let y = x.refuse_after_append({
        let odd = x.cursor_is_odd();
        match [if is_first() { odd } else { a }; if odd { 2 } else { 0 }] {
            [] => false,
            [first, .., last] => first && !last,
        }
    });
    y
}";

const WHOLE: &str = "
fn whole(entry: ::vav::owned::Owner, a: ::core::primitive::bool, b: ::core::primitive::bool)
    -> ::vav::owned::Owner
{
    let w0 = entry.append(a);
    let w1 = w0.append(w0.cursor_is_odd() && b);
    let w2 = w1.append(b);
    let w3 = w2.refuse_after_append({
        let odd = w2.cursor_is_odd();
        match [if is_first() { odd } else { a }; if odd { 2 } else { 0 }] {
            [] => false,
            [first, .., last] => first && !last,
        }
    });
    w3
}";

fn parse(text: &str) -> Sequence {
    Sequence::parse(text.parse().unwrap()).unwrap()
}

fn joined(first: &str, second: &str, inputs: Vec<bool>) -> two_phase::Prepared {
    let first = parse(first).admit_named(2).unwrap();
    let second = parse(second).admit_named(2).unwrap();
    let joined = first.then(second, 4).unwrap();
    two_phase::Prepared::new(joined.capture(inputs).unwrap()).unwrap()
}

fn whole(text: &str, inputs: Vec<bool>) -> sequence::Prepared {
    let admitted = parse(text).admit(4).unwrap();
    sequence::Prepared::new(admitted.capture(inputs).unwrap()).unwrap()
}

fn seeded(initial: &[bool], available: u64) -> (desc::Store, desc::Handle) {
    let mut store = desc::Store::new().unwrap();
    let mut owner = store.allocate(initial.len() as u64 + available);
    for &bit in initial {
        let seed = desc::Program::new(0, vec![Step::append(Term::Constant(bit))]).unwrap();
        owner = store.run(&seed, owner, &[]).unwrap().1.unwrap();
    }
    (store, owner)
}

fn stopped(progress: two_phase::Progress<'_>) -> two_phase::Execution<'_> {
    match progress {
        two_phase::Progress::Stopped(execution) => execution,
        _ => panic!("expected entered stop"),
    }
}

fn whole_run<'p>(
    plan: &'p sequence::Prepared,
    store: &mut desc::Store,
    owner: desc::Handle,
) -> sequence::Execution<'p> {
    match plan.start(store, owner, ROOM).unwrap() {
        sequence::Progress::Stopped(execution) => execution,
        _ => panic!("the handwritten program fits the operational limits"),
    }
}

fn assert_same_run(
    actual: &sequence::Execution<'_>,
    store: &desc::Store,
    expected: &sequence::Execution<'_>,
    baseline: &desc::Store,
) {
    assert_eq!(actual.stop(), expected.stop());
    assert_eq!(actual.stage(), expected.stage());
    assert_eq!(actual.receipt_count(), expected.receipt_count());
    assert!(actual.receipt(actual.receipt_count()).is_none());
    for index in 0..expected.receipt_count() {
        let left = actual.receipt(index).unwrap();
        let right = expected.receipt(index).unwrap();
        assert_eq!(left.outcome(), right.outcome(), "receipt {index}");
        assert_eq!(
            left.owner().map(|owner| store.view(owner)),
            right.owner().map(|owner| baseline.view(owner))
        );
    }
    assert_eq!(store.trace(), baseline.trace());
    assert_eq!(
        actual.owner().map(|owner| store.view(owner)),
        expected.owner().map(|owner| baseline.view(owner))
    );
}

#[test]
fn the_exact_join_resumes_as_the_handwritten_sequence() {
    for initial in [&[][..], &[true][..]] {
        for a in [false, true] {
            for b in [false, true] {
                let inputs = vec![a, b];
                let captures = inputs.as_ptr();
                let plan = joined(FIRST, SECOND, inputs);
                let whole = whole(WHOLE, vec![a, b]);
                assert_eq!(plan.source().captures().as_ptr(), captures);
                assert_eq!(plan.names().join(), 2);

                let (mut store, owner) = seeded(initial, 4);
                let (mut baseline, baseline_owner) = seeded(initial, 4);
                let expected = whole_run(&whole, &mut baseline, baseline_owner);
                let prefix = initial.len() + plan.names().join();
                let limits = Limits { prefix, ..ROOM };
                let two_phase::Progress::Paused {
                    error: PrepareError::PrefixLimit,
                    residual,
                } = plan.start(&mut store, owner, limits).unwrap()
                else {
                    panic!("the join must pause before it writes");
                };
                let at = residual.stage();
                assert_eq!((at.phase(), at.invocation()), (Phase::Second, 0));
                assert_eq!(
                    (at.function().as_str(), at.owner().as_str()),
                    ("finish", "x")
                );
                assert!(std::ptr::eq(residual.prepared(), &plan));
                assert!(std::ptr::eq(
                    residual.sequence().prepared().source(),
                    plan.source()
                ));
                assert_eq!(residual.sequence().stage(), 2);
                assert_eq!(residual.sequence().receipt_count(), 2);
                assert!(residual.sequence().receipt(2).is_none());
                let current = residual.sequence().attempted();
                assert_eq!(
                    residual.sequence().receipt(1).unwrap().owner(),
                    Some(current)
                );
                assert_eq!(
                    store.view(current).unwrap(),
                    expected
                        .receipt(1)
                        .unwrap()
                        .outcome()
                        .resource
                        .as_ref()
                        .unwrap()
                );
                assert_eq!(store.trace(), &baseline.trace()[..prefix]);

                let pending = residual.sequence().pending();
                assert_eq!(pending.arity(), 0);
                assert_eq!(pending.steps(), &[Step::append(Term::Constant(b))]);
                let two_phase::Progress::Paused {
                    error: PrepareError::PrefixLimit,
                    residual,
                } = residual.resume(&mut store, limits)
                else {
                    panic!("the same limit must preserve the cut");
                };
                assert_eq!(residual.stage(), at);
                assert!(std::ptr::eq(residual.sequence().pending(), pending));
                assert_eq!(residual.sequence().attempted(), current);
                assert_eq!(residual.sequence().receipt_count(), 2);
                for index in 0..2 {
                    assert_eq!(
                        residual.sequence().receipt(index).unwrap().outcome(),
                        expected.receipt(index).unwrap().outcome()
                    );
                }
                assert_eq!(store.trace(), &baseline.trace()[..prefix]);

                let execution = stopped(residual.resume(&mut store, ROOM));
                let at = execution.stage();
                assert_eq!((at.phase(), at.invocation()), (Phase::Second, 1));
                assert_eq!(
                    (at.function().as_str(), at.owner().as_str()),
                    ("finish", "y")
                );
                assert!(std::ptr::eq(execution.prepared(), &plan));
                assert_eq!(execution.sequence().stop(), sequence::Stop::Refused);
                assert_eq!(execution.sequence().receipt_count(), 4);
                assert_eq!(store.view(current), Err(Refusal::Stale));
                assert_same_run(execution.sequence(), &store, &expected, &baseline);
            }
        }
    }
}

#[test]
fn unequal_phases_complete_with_the_second_phase_name_and_live_owner() {
    let first = parse(
        "fn prepare(input: ::vav::owned::Owner) -> ::vav::owned::Owner {
            let x = input.append(false);
            x
        }",
    )
    .admit_named(1)
    .unwrap();
    let second = parse(
        "fn finish(input: ::vav::owned::Owner) -> ::vav::owned::Owner {
            let x = input.append(true);
            let y = x.append(x.cursor_is_odd());
            y
        }",
    )
    .admit_named(2)
    .unwrap();
    let joined = first.then(second, 3).unwrap();
    let plan = two_phase::Prepared::new(joined.capture(vec![]).unwrap()).unwrap();
    assert_eq!(plan.names().join(), 1);
    let (mut store, owner) = seeded(&[], 3);
    let two_phase::Progress::Paused {
        error: PrepareError::PrefixLimit,
        residual,
    } = plan
        .start(&mut store, owner, Limits { prefix: 1, ..ROOM })
        .unwrap()
    else {
        panic!("the join must pause after the first append");
    };
    assert_eq!(residual.sequence().receipt_count(), 1);
    let at = residual.stage();
    assert_eq!((at.phase(), at.invocation()), (Phase::Second, 0));
    assert_eq!(
        (at.function().as_str(), at.owner().as_str()),
        ("finish", "x")
    );
    let current = residual.sequence().attempted();
    let execution = stopped(residual.resume(&mut store, ROOM));
    let stage = execution.stage();
    assert_eq!((stage.phase(), stage.invocation()), (Phase::Second, 1));
    assert_eq!(
        (stage.function().as_str(), stage.owner().as_str()),
        ("finish", "y")
    );

    let completed = execution.sequence();
    assert_eq!(completed.stop(), sequence::Stop::Completed);
    assert_eq!(completed.receipt_count(), 3);
    assert_eq!(store.view(current), Err(Refusal::Stale));
    assert_eq!(
        store.view(completed.owner().unwrap()).unwrap().prefix,
        [false, true, false]
    );
    assert_eq!(
        store.trace(),
        &[
            desc::Event::Write { key: 0, bit: false },
            desc::Event::Write { key: 0, bit: true },
            desc::Event::Write { key: 0, bit: false },
        ]
    );
}

#[test]
fn an_entered_stop_in_the_first_phase_leaves_the_join_unentered() {
    for (operation, stop, terminal_event) in [
        (
            "refuse_after_append",
            sequence::Stop::Refused,
            desc::Event::RefuseDomain,
        ),
        (
            "fault_after_append",
            sequence::Stop::Faulted,
            desc::Event::Fault,
        ),
    ] {
        let first = FIRST.replace("x.append", &format!("x.{operation}"));
        let baseline_text = WHOLE.replace("w0.append", &format!("w0.{operation}"));
        let plan = joined(&first, SECOND, vec![false, true]);
        let whole = whole(&baseline_text, vec![false, true]);
        let (mut store, owner) = seeded(&[], 4);
        let (mut baseline, baseline_owner) = seeded(&[], 4);
        let expected = whole_run(&whole, &mut baseline, baseline_owner);
        let actual = stopped(plan.start(&mut store, owner, ROOM).unwrap());
        let at = actual.stage();
        assert_eq!((at.phase(), at.invocation()), (Phase::First, 1));
        assert_eq!(
            (at.function().as_str(), at.owner().as_str()),
            ("prepare", "y")
        );
        assert_eq!(actual.sequence().receipt_count(), 2);
        assert_eq!(actual.sequence().stop(), stop);
        assert_eq!(
            actual.sequence().last().outcome().trace.last(),
            Some(&terminal_event)
        );
        assert_same_run(actual.sequence(), &store, &expected, &baseline);
    }
}

#[test]
fn exhausted_allowance_commits_a_refusal_at_the_join() {
    let plan = joined(FIRST, SECOND, vec![false, true]);
    let whole = whole(WHOLE, vec![false, true]);
    let (mut store, owner) = seeded(&[false], 2);
    let (mut baseline, baseline_owner) = seeded(&[false], 2);
    let expected = whole_run(&whole, &mut baseline, baseline_owner);
    let actual = stopped(
        plan.start(&mut store, owner, Limits { prefix: 3, ..ROOM })
            .unwrap(),
    );

    let at = actual.stage();
    assert_eq!((at.phase(), at.invocation()), (Phase::Second, 0));
    assert_eq!(
        (at.function().as_str(), at.owner().as_str()),
        ("finish", "x")
    );
    let entered = actual.sequence();
    assert_eq!(entered.stop(), sequence::Stop::Refused);
    assert_eq!(entered.receipt_count(), 3);
    let outcome = entered.last().outcome();
    assert_eq!(outcome.trace, [desc::Event::RefuseAllowance]);
    assert!(outcome.history[0].value);
    assert!(outcome.history[0].witness.bit);
    assert_eq!(
        outcome.history[0].witness.before,
        outcome.history[0].witness.after
    );
    assert_eq!(
        store.view(entered.owner().unwrap()).unwrap().prefix,
        [false, false, false]
    );
    assert_same_run(entered, &store, &expected, &baseline);
}

#[test]
fn a_faulting_literal_at_the_join_remains_the_exact_pending_call() {
    let second = SECOND.replace("prior.append(b)", "prior.fault_after_append(true)");
    let baseline_text = WHOLE.replace("w1.append(b)", "w1.fault_after_append(true)");
    let plan = joined(FIRST, &second, vec![false, false]);
    let whole = whole(&baseline_text, vec![false, false]);
    let (mut store, owner) = seeded(&[], 4);
    let (mut baseline, baseline_owner) = seeded(&[], 4);
    let expected = whole_run(&whole, &mut baseline, baseline_owner);
    let two_phase::Progress::Paused {
        error: PrepareError::PrefixLimit,
        residual,
    } = plan
        .start(&mut store, owner, Limits { prefix: 2, ..ROOM })
        .unwrap()
    else {
        panic!("the faulting invocation must pause before writing");
    };
    let at = residual.stage();
    assert_eq!((at.phase(), at.invocation()), (Phase::Second, 0));
    assert_eq!(
        residual.sequence().pending().steps(),
        &[Step {
            kind: Kind::FaultAfterAppend,
            term: Term::Constant(true),
            tag: false,
        }]
    );
    let actual = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(actual.stage(), at);
    assert_eq!(actual.sequence().stop(), sequence::Stop::Faulted);
    assert_eq!(actual.sequence().receipt_count(), 3);
    assert_eq!(actual.sequence().owner(), None);
    assert_eq!(store.trace().last(), Some(&desc::Event::Fault));
    assert_same_run(actual.sequence(), &store, &expected, &baseline);
}

#[test]
fn a_stale_boundary_handle_repauses_with_the_same_name_and_pending_primitive() {
    let plan = joined(FIRST, SECOND, vec![false, true]);
    let (mut store, owner) = seeded(&[], 4);
    let two_phase::Progress::Paused {
        error: PrepareError::PrefixLimit,
        residual,
    } = plan
        .start(&mut store, owner, Limits { prefix: 2, ..ROOM })
        .unwrap()
    else {
        panic!("expected a pause before the second phase");
    };
    let at = residual.stage();
    let attempted = residual.sequence().attempted();
    let pending = residual.sequence().pending();
    let live = store.advance(attempted).unwrap();
    let trace = store.trace().to_vec();
    let two_phase::Progress::Paused {
        error: PrepareError::Refused(Refusal::Stale),
        residual,
    } = residual.resume(&mut store, ROOM)
    else {
        panic!("a stale handle cannot enter the second phase");
    };
    assert_eq!(residual.stage(), at);
    assert_eq!(at.phase(), Phase::Second);
    assert_eq!(residual.sequence().attempted(), attempted);
    assert!(std::ptr::eq(residual.sequence().pending(), pending));
    assert_eq!(residual.sequence().pending().steps()[0].kind, Kind::Append);
    assert_eq!(residual.sequence().receipt_count(), 2);
    assert_eq!(store.trace(), trace);
    assert_eq!(
        store.view(live).unwrap(),
        residual
            .sequence()
            .receipt(1)
            .unwrap()
            .outcome()
            .resource
            .as_ref()
            .unwrap()
    );
}
