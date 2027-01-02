//! Observable state, cancellation and accounting at the publication boundary.

use core::{
    mem,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering},
};
use dogfood::service::sweep;
use lupum::{
    CancelSignal, EnvApp, EnvAppBuilder, Environment, Limits, Proposal, Reset, StepContext,
    StepError, StepOutcome,
};
use proptest::prelude::*;

const RUN: CancelSignal<'static> = CancelSignal::NEVER;

struct Heat;
struct Field(Box<[u64; 8]>);

#[derive(Clone, Copy, Debug)]
enum Command {
    Advance,
    End,
    Refuse,
    Fail,
    Exhaust,
    Overrun,
}

impl Environment for Heat {
    type State = Field;
    type Scratch = Field;
    type Action = Command;
    type Delta = ();
    type Observation = u64;
    type Certificate = u64;
    type Refusal = &'static str;
    type Error = &'static str;

    fn step(
        current: &Field,
        action: &Command,
        scratch: &mut Field,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        let (work, mut check) = ctx.split();
        let lease = work.reserve(10).map_err(|_| "insufficient work")?;
        for (next, old) in scratch.0.iter_mut().zip(current.0.iter()) {
            *next = old + 1;
            // Simulate a solver ignoring a transient cancellation.
            let _ = check();
        }
        match action {
            Command::Fail => return Err("private failure"),
            Command::Overrun => {
                let _ = lease.settle(11);
            }
            _ => lease.settle(8).unwrap(),
        }
        if matches!(action, Command::Exhaust) {
            let _ = work.charge(u64::MAX);
        }
        if matches!(action, Command::Refuse) {
            return Ok(Proposal::Refused {
                reason: "unstable",
                observation: current.0[0],
            });
        }
        Ok(Proposal::Accepted {
            delta: (),
            observation: scratch.0[0],
            certificate: current.0[0],
            terminal: matches!(action, Command::End),
        })
    }

    fn commit(state: &mut Field, scratch: &mut Field, (): ()) {
        mem::swap(state, scratch);
    }
}

impl Reset for Heat {
    fn reset(
        seed: u64,
        _: &mut Field,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Field, u64), Self::Error> {
        ctx.work().charge(2).map_err(|_| "allocation")?;
        if seed > 100 {
            return Err("bad seed");
        }
        Ok((Field(Box::new([seed; 8])), seed))
    }
}

fn app(steps: u64, credits: u64) -> EnvApp<Heat> {
    EnvAppBuilder::new(
        Field(Box::new([0; 8])),
        Field(Box::new([99; 8])),
        Limits::new(steps, credits, 1).unwrap(),
        0,
    )
    .build()
    .unwrap()
}

#[test]
fn successful_steps_swap_buffers_and_never_retain_a_cancelled_proposal() {
    let mut app = app(3, 30);
    let original = app.state().0.as_ptr();
    let pending = app.prepare(&Command::End, RUN).unwrap();
    assert!(matches!(
        pending.proposal(),
        Proposal::Accepted { terminal: true, .. }
    ));
    drop(pending);
    assert_eq!(app.state().0.as_ptr(), original);
    assert!(!app.is_terminal());
    assert_eq!(
        app.step(&Command::Advance, RUN),
        Ok(StepOutcome::Accepted {
            observation: 1,
            certificate: 0,
            terminal: false,
            spent_work: 8,
        })
    );
    assert_ne!(app.state().0.as_ptr(), original);
    app.step(&Command::Advance, RUN).unwrap();
    assert_eq!(app.state().0.as_ptr(), original);
    assert_eq!(*app.state().0, [2; 8]);
    assert_eq!(app.work_left(), 3);
    assert_eq!(app.step(&Command::Advance, RUN), Err(StepError::Budget));
}

#[test]
fn failed_seed_and_terminal_action_preserve_the_last_observation() {
    let (builder, initial) = EnvAppBuilder::<Heat>::from_seed(
        7,
        Field(Box::new([0; 8])),
        Limits::new(4, 100, 1).unwrap(),
        0,
        RUN,
    )
    .unwrap();
    let mut app = builder.build().unwrap();
    assert_eq!(initial, 7);
    app.step(&Command::End, RUN).unwrap();
    assert_eq!(app.step(&Command::Advance, RUN), Err(StepError::Terminal));
    assert_eq!(app.reset(101, RUN), Err(StepError::Environment("bad seed")));
    assert_eq!(*app.state().0, [8; 8]);
    assert!(app.is_terminal());
    assert_eq!(app.reset(5, RUN), Ok(5));
    assert!(!app.is_terminal());
    assert_eq!((app.steps_left(), app.work_left()), (0, 82));
    assert_eq!(app.reset(0, RUN), Err(StepError::Budget));
    assert_eq!(*app.state().0, [5; 8]);
}

#[test]
fn reset_publishes_state_and_terminal_flag_before_retiring_old_state() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct Reactor(bool);
    impl Drop for Reactor {
        fn drop(&mut self) {
            assert!(!self.0, "old state destructor");
        }
    }
    impl Environment for Reactor {
        type State = Self;
        type Scratch = ();
        type Action = ();
        type Delta = ();
        type Observation = ();
        type Certificate = ();
        type Refusal = ();
        type Error = ();

        fn step(
            _: &Self,
            _: &(),
            _: &mut (),
            _: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            Ok(Proposal::Accepted {
                delta: (),
                observation: (),
                certificate: (),
                terminal: true,
            })
        }

        fn commit(_: &mut Self, _: &mut (), _: ()) {}
    }
    impl Reset for Reactor {
        fn reset(_: u64, _: &mut (), _: &mut StepContext<'_>) -> Result<(Self, ()), ()> {
            Ok((Self(false), ()))
        }
    }

    let mut app =
        EnvAppBuilder::<Reactor>::new(Reactor(true), (), Limits::new(3, 3, 1).unwrap(), 0)
            .build()
            .unwrap();
    app.step(&(), RUN).unwrap();
    assert!(app.is_terminal());
    assert!(catch_unwind(AssertUnwindSafe(|| app.reset(0, RUN))).is_err());
    assert!(!app.state().0);
    assert!(!app.is_terminal());
    app.step(&(), RUN).unwrap();
}

#[test]
fn reset_cancelled_after_seed_preparation_preserves_terminal_state_and_debits() {
    let mut app = app(3, 20);
    app.step(&Command::End, RUN).unwrap();
    let seen = AtomicBool::new(false);
    let stop = || seen.swap(true, Ordering::Relaxed);
    assert_eq!(
        app.reset(42, CancelSignal::new(&stop)),
        Err(StepError::Cancelled)
    );
    assert_eq!(*app.state().0, [1; 8]);
    assert!(app.is_terminal());
    assert_eq!((app.steps_left(), app.work_left()), (1, 8));
    assert_eq!(app.reset(42, RUN), Ok(42));
}

#[test]
fn cancellation_is_sticky_before_during_and_after_a_reservation() {
    for stop in 0..10 {
        let mut app = app(2, 25);
        let calls = AtomicUsize::new(0);
        let probe = || calls.fetch_add(1, Ordering::Relaxed) == stop;
        assert_eq!(
            app.step(&Command::End, CancelSignal::new(&probe)),
            Err(StepError::Cancelled)
        );
        assert!(!app.is_terminal());
        assert_eq!(*app.state().0, [0; 8]);
        assert_eq!(app.work_left(), if stop == 0 { 24 } else { 16 });
        app.step(&Command::Advance, RUN).unwrap();
        assert_eq!(*app.state().0, [1; 8]);
    }
}

#[test]
fn dogfood_refusal_exhaustion_and_retry_never_publish_dirty_scratch() {
    let survey = sweep(2, 1024, |faults| {
        let mut app = app(5, 64);
        let mut committed = 0;
        for _ in 0..5 {
            let action = match faults.fault(4) {
                Some(0) => Command::Refuse,
                Some(1) => Command::Exhaust,
                Some(2) => Command::Fail,
                Some(_) => Command::Overrun,
                None => Command::Advance,
            };
            let before = app.work_left();
            let result = app.step(&action, RUN);
            let debit = match (action, result) {
                (Command::Advance, Ok(StepOutcome::Accepted { observation, .. }))
                    if observation == committed + 1 =>
                {
                    committed += 1;
                    9
                }
                (
                    Command::Refuse,
                    Ok(StepOutcome::Refused {
                        reason: "unstable",
                        observation,
                        spent_work: 8,
                    }),
                ) if observation == committed => 9,
                (Command::Exhaust, Err(StepError::Budget)) => 9,
                (Command::Overrun, Err(StepError::Budget)) => 11,
                (Command::Fail, Err(StepError::Environment(_))) => 11,
                _ => return Err("unexpected outcome"),
            };
            if *app.state().0 != [committed; 8] || app.work_left() != before - debit {
                return Err("partial commit or refund");
            }
        }
        Ok(())
    })
    .unwrap();
    assert!(survey.faults() > 0);
    println!(
        "dogfood: {} runs, {} injected faults",
        survey.runs(),
        survey.faults()
    );
}

proptest! {
    #[test]
    fn a_failed_attempt_cannot_buy_work_or_move_the_boundary(
        credits in 1u64..=500, commands in prop::collection::vec(0u8..6, 1..70),
    ) {
        let mut app = app(100, credits);
        let (mut left, mut state) = (credits, 0);
        for index in commands {
            let action = [Command::Advance, Command::Fail, Command::Overrun,
                          Command::Exhaust, Command::Refuse, Command::Advance][index as usize];
            let result = app.step(&action, RUN);
            if left < 11 {
                left = left.saturating_sub(1);
                prop_assert_eq!(result, Err(StepError::Budget));
            } else {
                left -= if matches!(action, Command::Fail | Command::Overrun) { 11 } else { 9 };
                if matches!(action, Command::Advance) { state += 1; }
            }
            prop_assert_eq!(*app.state().0, [state; 8]);
            prop_assert_eq!(app.work_left(), left);
        }
    }
}
