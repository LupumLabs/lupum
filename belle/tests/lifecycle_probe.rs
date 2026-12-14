//! Runtime candidate regressions; no production Issy API is introduced.

#[path = "../../proofs/Issy/lifecycle/delivery.rs"]
mod delivery;
#[path = "../../proofs/Issy/lifecycle/lease.rs"]
mod lease;
#[path = "../../proofs/Issy/lifecycle/protocol.rs"]
mod protocol;
#[path = "../../proofs/Issy/lifecycle/recording.rs"]
mod recording;
#[path = "../../proofs/Issy/lifecycle/release.rs"]
mod release;
#[path = "../../proofs/Issy/lifecycle/retry.rs"]
mod retry;
#[path = "../../proofs/Issy/lifecycle/runtime.rs"]
mod runtime;
#[path = "../../proofs/Issy/lifecycle/scheduled_retry.rs"]
mod scheduled_retry;

use core::cell::{Cell, RefCell};
use proptest::prelude::*;
use protocol::{Decision, EnqueueRefusal, Event, Pending, Slot};
use release::borrowed::field::{self, Pair};
use release::borrowed::{self, Borrowed, ReleaseResource};
use release::{Attempt, Release, Then};
use runtime::{AdmissionError, EnqueueError, Finish, Poll, with_runtime};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReleaseOutcome {
    Released,
    Retryable,
    Uncertain,
}

struct RetirementScript<'a> {
    observations: &'a Cell<[Option<u32>; 2]>,
    steps: [(ReleaseOutcome, u32); 2],
    next: usize,
}

impl ReleaseResource<u32> for RetirementScript<'_> {
    fn try_release(mut self, resource: &mut u32) -> Attempt<Self> {
        let mut observations = self.observations.get();
        observations[self.next] = Some(*resource);
        self.observations.set(observations);
        let (outcome, replacement) = self.steps[self.next];
        self.next += 1;
        *resource = replacement;
        match outcome {
            ReleaseOutcome::Released => Attempt::Released,
            ReleaseOutcome::Retryable => Attempt::Retryable(self),
            ReleaseOutcome::Uncertain => Attempt::uncertain(self),
        }
    }
}

struct ScheduleScript<'a> {
    observations: &'a RefCell<Vec<u32>>,
    steps: &'a [(ReleaseOutcome, u32)],
    next: usize,
}

impl ReleaseResource<u32> for ScheduleScript<'_> {
    fn try_release(mut self, resource: &mut u32) -> Attempt<Self> {
        self.observations.borrow_mut().push(*resource);
        let (outcome, after) = self.steps[self.next];
        self.next += 1;
        *resource = after;
        match outcome {
            ReleaseOutcome::Released => Attempt::Released,
            ReleaseOutcome::Retryable => Attempt::Retryable(self),
            ReleaseOutcome::Uncertain => Attempt::uncertain(self),
        }
    }
}

fn check_schedule(
    initial: u32,
    state: u32,
    first: (ReleaseOutcome, u32),
    retries: &[(u32, ReleaseOutcome, u32)],
    sibling: u32,
    later: u32,
) -> proptest::test_runner::TestCaseResult {
    let steps: Vec<_> = core::iter::once(first)
        .chain(retries.iter().map(|&(_, outcome, after)| (outcome, after)))
        .collect();
    let replacements: Vec<_> = retries
        .iter()
        .map(|&(replacement, _, _)| replacement)
        .collect();
    let last = steps
        .iter()
        .position(|&(outcome, _)| outcome != ReleaseOutcome::Retryable)
        .unwrap_or(steps.len() - 1);
    let (expected_outcome, after) = steps[last];
    let observations = RefCell::new(Vec::new());
    let mut pair = Pair {
        left: initial,
        right: initial,
    };
    with_runtime(|runtime| {
        let (_, owner) = runtime
            .with_group(
                state,
                |_: &mut u32, _| {},
                Borrowed::new(
                    &mut pair.left,
                    ScheduleScript {
                        observations: &observations,
                        steps: &steps,
                        next: 0,
                    },
                ),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let result = scheduled_retry::finish_scheduled(owner, runtime, &replacements);
        pair.right = sibling;
        let expected_value = match result {
            Finish::Released(returned) => {
                prop_assert!(expected_outcome == ReleaseOutcome::Released);
                prop_assert_eq!(returned, state);
                after
            }
            Finish::Retryable(mut pending) => {
                prop_assert!(expected_outcome == ReleaseOutcome::Retryable);
                prop_assert_eq!(last, replacements.len());
                prop_assert_eq!(*pending.state(), state);
                prop_assert_eq!(*pending.resource_mut(), after);
                *pending.resource_mut() = later;
                drop(pending);
                later
            }
            Finish::Uncertain(pending) => {
                prop_assert!(expected_outcome == ReleaseOutcome::Uncertain);
                prop_assert_eq!(*pending.state(), state);
                drop(pending);
                after
            }
            Finish::ReservationMismatch(_) => {
                return Err(TestCaseError::fail("matching reservation refused"));
            }
        };
        prop_assert_eq!((pair.left, pair.right), (expected_value, sibling));
        let expected_inputs: Vec<_> = core::iter::once(initial)
            .chain(replacements.iter().take(last).copied())
            .collect();
        prop_assert_eq!(&*observations.borrow(), &expected_inputs);
        prop_assert_eq!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_ok(),
            expected_outcome == ReleaseOutcome::Released
        );
        Ok(())
    })
}

#[test]
fn empty_retry_schedule_returns_the_first_pending_owner() {
    check_schedule(7, 11, (ReleaseOutcome::Retryable, 13), &[], 17, 19).unwrap();
}

#[test]
fn exhausted_retry_schedule_retains_the_last_resource() {
    let retries: Vec<_> = (0..32)
        .map(|index| (100 + index, ReleaseOutcome::Retryable, 200 + index))
        .collect();
    check_schedule(7, 11, (ReleaseOutcome::Retryable, 13), &retries, 17, 19).unwrap();
}

#[test]
fn uncertain_retry_schedule_stops_with_unused_replacements() {
    check_schedule(
        7,
        11,
        (ReleaseOutcome::Retryable, 13),
        &[
            (17, ReleaseOutcome::Uncertain, 19),
            (23, ReleaseOutcome::Released, 29),
        ],
        31,
        37,
    )
    .unwrap();
}

proptest! {
    #[test]
    fn scheduled_retries_preserve_the_actual_owner_and_stop_at_the_bound(
        initial: u32, state: u32, first_kind in 0_usize..3, first: u32,
        retries in prop::collection::vec((any::<u32>(), 0_usize..3, any::<u32>()), 0..33),
        sibling: u32, later: u32,
    ) {
        let outcomes = [ReleaseOutcome::Released, ReleaseOutcome::Retryable, ReleaseOutcome::Uncertain];
        let retries: Vec<_> = retries.into_iter()
            .map(|(replacement, kind, after)| (replacement, outcomes[kind], after)).collect();
        check_schedule(initial, state, (outcomes[first_kind], first), &retries, sibling, later)?;
    }

    #[test]
    fn branded_retry_uses_replacement_and_preserves_remaining_ownership(
        initial: u32, first: u32, replacement: u32, second: u32, later: u32,
        state: u32, sibling: u32, first_kind in 0_usize..3, second_kind in 0_usize..3,
    ) {
        let outcomes = [ReleaseOutcome::Released, ReleaseOutcome::Retryable, ReleaseOutcome::Uncertain];
        let first_outcome = outcomes[first_kind];
        let expected_outcome = if first_outcome == ReleaseOutcome::Retryable {
            outcomes[second_kind]
        } else {
            first_outcome
        };
        let observations = Cell::new([None, None]);
        let mut pair = Pair { left: initial, right: initial };
        with_runtime(|runtime| {
            let (_, owner) = runtime.with_group(
                state, |_: &mut u32, _| {},
                Borrowed::new(&mut pair.left, RetirementScript {
                    observations: &observations,
                    steps: [(first_outcome, first), (outcomes[second_kind], second)],
                    next: 0,
                }), |_| (),
            ).unwrap_or_else(|_| panic!("initial slot unavailable"));
            let result = retry::finish_twice(owner, runtime, replacement);
            pair.right = sibling;
            let after = if first_outcome == ReleaseOutcome::Retryable { second } else { first };
            let expected_value = match result {
                Finish::Released(returned) => {
                    prop_assert!(expected_outcome == ReleaseOutcome::Released);
                    prop_assert_eq!(returned, state);
                    after
                }
                Finish::Retryable(mut pending) => {
                    prop_assert!(expected_outcome == ReleaseOutcome::Retryable);
                    prop_assert_eq!(*pending.state(), state);
                    prop_assert_eq!(pending.replace_resource(replacement), after);
                    prop_assert_eq!(*pending.resource_mut(), replacement);
                    *pending.resource_mut() = later;
                    drop(pending);
                    later
                }
                Finish::Uncertain(pending) => {
                    prop_assert!(expected_outcome == ReleaseOutcome::Uncertain);
                    prop_assert_eq!(*pending.state(), state);
                    drop(pending);
                    after
                }
                Finish::ReservationMismatch(_) => return Err(TestCaseError::fail("matching reservation refused")),
            };
            prop_assert_eq!((pair.left, pair.right), (expected_value, sibling));
            prop_assert_eq!(observations.get(), [Some(initial),
                if first_outcome == ReleaseOutcome::Retryable { Some(replacement) } else { None }]);
            prop_assert_eq!(runtime.with_group((), |_: &mut (), _| {}, (), |_| ()).is_ok(),
                expected_outcome == ReleaseOutcome::Released);
            Ok(())
        })?;
    }
}

struct Close<'a> {
    attempts: &'a Cell<u32>,
    outcome: ReleaseOutcome,
    _capture: Option<Capture<'a>>,
}

impl Release for Close<'_> {
    fn try_release(mut self) -> Attempt<Self> {
        self.attempts.set(self.attempts.get() + 1);
        let outcome = self.outcome;
        self.outcome = ReleaseOutcome::Released;
        match outcome {
            ReleaseOutcome::Released => Attempt::Released,
            ReleaseOutcome::Retryable => Attempt::Retryable(self),
            ReleaseOutcome::Uncertain => Attempt::uncertain(self),
        }
    }
}

impl ReleaseResource<u32> for Close<'_> {
    fn try_release(self, resource: &mut u32) -> Attempt<Self> {
        *resource = resource.wrapping_add(1);
        Release::try_release(self)
    }
}

struct Capture<'a>(&'a Cell<u32>);

impl Drop for Capture<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

struct WriteStep<'a> {
    seen: &'a Cell<Option<u32>>,
    attempts: &'a Cell<u32>,
    replacement: u32,
    outcome: ReleaseOutcome,
    _capture: Capture<'a>,
}

impl ReleaseResource<u32> for WriteStep<'_> {
    fn try_release(mut self, resource: &mut u32) -> Attempt<Self> {
        self.seen.set(Some(*resource));
        self.attempts.set(self.attempts.get() + 1);
        *resource = self.replacement;
        let outcome = self.outcome;
        self.outcome = ReleaseOutcome::Released;
        match outcome {
            ReleaseOutcome::Released => Attempt::Released,
            ReleaseOutcome::Retryable => Attempt::Retryable(self),
            ReleaseOutcome::Uncertain => Attempt::uncertain(self),
        }
    }
}

proptest! {
    #[test]
    fn field_restoration_preserves_latest_owner_and_sibling_writes(
        left: u32, right: u32, owner: u32, first: u32, later: u32, sibling: u32,
    ) {
        let mut pair = Pair { left, right };
        let mut slot = Slot::Retiring(owner);
        prop_assert!(field::finish_left(&mut pair, &mut slot, owner, first, later, sibling));
        prop_assert_eq!((pair.left, pair.right), (later, sibling));
        prop_assert_eq!(slot, owner.checked_add(1).map_or(Slot::Exhausted, Slot::Free));
    }

    #[test]
    fn field_reservation_mismatch_preserves_both_cells(
        left: u32, right: u32, owner: u32, first: u32, later: u32, sibling: u32,
        shape in 0_u8..4,
    ) {
        let mut pair = Pair { left, right };
        let mut slot = match shape {
            0 => Slot::Free(owner),
            1 => Slot::Active(owner),
            2 => Slot::Retiring(owner ^ 1),
            _ => Slot::Exhausted,
        };
        let before = slot;
        prop_assert!(!field::finish_left(&mut pair, &mut slot, owner, first, later, sibling));
        prop_assert_eq!((pair.left, pair.right), (left, right));
        prop_assert_eq!(slot, before);
    }

    #[test]
    fn resource_sequence_preserves_writes_and_retries_only_pending_steps(
        initial in any::<u32>(), first_write in any::<u32>(), second_write in any::<u32>(),
        first_retries in any::<bool>(),
    ) {
        let seen = [Cell::new(None), Cell::new(None)];
        let attempts = [Cell::new(0), Cell::new(0)];
        let drops = [Cell::new(0), Cell::new(0)];
        let mut target = initial;
        let pair = Then::new(
            WriteStep {
                seen: &seen[0], attempts: &attempts[0], replacement: first_write,
                outcome: if first_retries { ReleaseOutcome::Retryable } else { ReleaseOutcome::Released },
                _capture: Capture(&drops[0]),
            },
            WriteStep {
                seen: &seen[1], attempts: &attempts[1], replacement: second_write,
                outcome: ReleaseOutcome::Retryable, _capture: Capture(&drops[1]),
            },
        );
        let Attempt::Retryable(mut remaining) = ReleaseResource::try_release(pair, &mut target) else {
            panic!("a pending stage must return its capability");
        };
        prop_assert_eq!(seen[0].get(), Some(initial));
        if first_retries {
            prop_assert_eq!(target, first_write);
            prop_assert_eq!(seen[1].get(), None);
            prop_assert_eq!((attempts[0].get(), attempts[1].get()), (1, 0));
            prop_assert_eq!((drops[0].get(), drops[1].get()), (0, 0));
            let Attempt::Retryable(pending) = ReleaseResource::try_release(remaining, &mut target) else {
                panic!("the second stage must return its pending capability");
            };
            remaining = pending;
        }
        let first_count = 1 + u32::from(first_retries);
        prop_assert_eq!(target, second_write);
        prop_assert_eq!(seen[1].get(), Some(first_write));
        prop_assert_eq!((attempts[0].get(), attempts[1].get()), (first_count, 1));
        prop_assert_eq!((drops[0].get(), drops[1].get()), (1, 0));
        prop_assert!(matches!(ReleaseResource::try_release(remaining, &mut target), Attempt::Released));
        prop_assert_eq!(target, second_write);
        prop_assert_eq!(seen[1].get(), Some(second_write));
        prop_assert_eq!((attempts[0].get(), attempts[1].get()), (first_count, 2));
        prop_assert_eq!((drops[0].get(), drops[1].get()), (1, 1));
    }

    #[test]
    fn uncertain_resource_sequence_retains_only_unfinished_stages(
        initial in any::<u32>(), first_write in any::<u32>(), second_write in any::<u32>(),
        first_uncertain in any::<bool>(),
    ) {
        let seen = [Cell::new(None), Cell::new(None)];
        let attempts = [Cell::new(0), Cell::new(0)];
        let drops = [Cell::new(0), Cell::new(0)];
        let mut target = initial;
        with_runtime(|runtime| {
            let pair = Then::new(
                WriteStep {
                    seen: &seen[0], attempts: &attempts[0], replacement: first_write,
                    outcome: if first_uncertain { ReleaseOutcome::Uncertain } else { ReleaseOutcome::Released },
                    _capture: Capture(&drops[0]),
                },
                WriteStep {
                    seen: &seen[1], attempts: &attempts[1], replacement: second_write,
                    outcome: ReleaseOutcome::Uncertain, _capture: Capture(&drops[1]),
                },
            );
            let (_, retiring) = runtime.with_group(
                17, |_: &mut u32, _| {}, Borrowed::new(&mut target, pair), |_| (),
            ).unwrap_or_else(|_| panic!("initial slot unavailable"));
            let Finish::Uncertain(remaining) = retiring.try_finish_resource(runtime) else {
                panic!("uncertainty must retain the unfinished stages");
            };
            prop_assert_eq!(*remaining.state(), 17);
            prop_assert_eq!(seen[0].get(), Some(initial));
            prop_assert_eq!(seen[1].get(), if first_uncertain { None } else { Some(first_write) });
            prop_assert_eq!((attempts[0].get(), attempts[1].get()), (1, u32::from(!first_uncertain)));
            prop_assert_eq!((drops[0].get(), drops[1].get()), (u32::from(!first_uncertain), 0));
            prop_assert!(runtime.with_group((), |_: &mut (), _| {}, (), |_| ()).is_err(), "uncertain retirement must reserve the slot");
            drop(remaining);
            prop_assert_eq!(target, if first_uncertain { first_write } else { second_write });
            prop_assert_eq!((drops[0].get(), drops[1].get()), (1, 1));
            prop_assert!(runtime.with_group((), |_: &mut (), _| {}, (), |_| ()).is_err(), "dropping uncertainty must not reclaim the slot");
            Ok(())
        })?;
    }
}

#[test]
fn equal_fields_remain_distinct_through_retained_writes() {
    for (owner, expected_slot) in [(7, Slot::Free(8)), (u32::MAX, Slot::Exhausted)] {
        let mut pair = Pair { left: 5, right: 5 };
        let mut slot = Slot::Retiring(owner);
        assert!(field::finish_left(&mut pair, &mut slot, owner, 6, 9, 12));
        assert_eq!((pair.left, pair.right), (9, 12));
        assert_eq!(slot, expected_slot);
    }
}

#[test]
fn resource_sequence_retirement_resumes_then_reclaims() {
    let seen = [Cell::new(None), Cell::new(None)];
    let attempts = [Cell::new(0), Cell::new(0)];
    let drops = [Cell::new(0), Cell::new(0)];
    let mut target = 7;
    with_runtime(|runtime| {
        let pair = Then::new(
            WriteStep {
                seen: &seen[0],
                attempts: &attempts[0],
                replacement: 41,
                outcome: ReleaseOutcome::Released,
                _capture: Capture(&drops[0]),
            },
            WriteStep {
                seen: &seen[1],
                attempts: &attempts[1],
                replacement: 73,
                outcome: ReleaseOutcome::Retryable,
                _capture: Capture(&drops[1]),
            },
        );
        let (_, retiring) = runtime
            .with_group(
                17,
                |_: &mut u32, _| {},
                Borrowed::new(&mut target, pair),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let Finish::Retryable(remaining) = retiring.try_finish_resource(runtime) else {
            panic!("the second stage must retain retirement");
        };
        assert_eq!((seen[0].get(), seen[1].get()), (Some(7), Some(41)));
        assert_eq!((attempts[0].get(), attempts[1].get()), (1, 1));
        assert_eq!((drops[0].get(), drops[1].get()), (1, 0));
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
        assert!(matches!(
            remaining.try_finish_resource(runtime),
            Finish::Released(17)
        ));
        assert_eq!(target, 73);
        assert_eq!(seen[1].get(), Some(73));
        assert_eq!((attempts[0].get(), attempts[1].get()), (1, 2));
        assert_eq!((drops[0].get(), drops[1].get()), (1, 1));
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_ok()
        );
    });
}

#[test]
fn second_resource_panic_preserves_order_writes_and_reservation() {
    struct Panicking<'a> {
        seen: &'a Cell<Option<u32>>,
        _capture: Capture<'a>,
    }
    impl ReleaseResource<u32> for Panicking<'_> {
        fn try_release(self, resource: &mut u32) -> Attempt<Self> {
            self.seen.set(Some(*resource));
            *resource = 73;
            panic!("interrupted second release");
        }
    }
    let seen = [Cell::new(None), Cell::new(None)];
    let attempts = Cell::new(0);
    let drops = [Cell::new(0), Cell::new(0)];
    let mut target = 7;
    with_runtime(|runtime| {
        let pair = Then::new(
            WriteStep {
                seen: &seen[0],
                attempts: &attempts,
                replacement: 41,
                outcome: ReleaseOutcome::Released,
                _capture: Capture(&drops[0]),
            },
            Panicking {
                seen: &seen[1],
                _capture: Capture(&drops[1]),
            },
        );
        let (_, retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, pair),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            retiring.try_finish_resource(runtime)
        }));
        assert!(failed.is_err());
        drop(failed);
        assert_eq!(target, 73);
        assert_eq!((seen[0].get(), seen[1].get()), (Some(7), Some(41)));
        assert_eq!(attempts.get(), 1);
        assert_eq!((drops[0].get(), drops[1].get()), (1, 1));
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn uncertain_resource_retains_capability_until_quarantine_is_dropped() {
    let attempts = Cell::new(0);
    let drops = Cell::new(0);
    let mut target = 7;
    let owner = Borrowed::new(
        &mut target,
        Close {
            attempts: &attempts,
            outcome: ReleaseOutcome::Uncertain,
            _capture: Some(Capture(&drops)),
        },
    );
    let Attempt::Uncertain(remaining) = owner.try_release() else {
        panic!("uncertainty must retain the resource owner");
    };
    assert_eq!((attempts.get(), drops.get()), (1, 0));
    drop(remaining);
    assert_eq!((attempts.get(), drops.get()), (1, 1));
    assert_eq!(target, 8);
}

#[test]
fn resource_retirement_retries_after_detachment_then_reuses_the_slot() {
    let mut target = 7;
    let mut captured = 0;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                17,
                |state: &mut u32, value| {
                    captured += value;
                    *state += 1;
                },
                Borrowed::new(&mut target, borrowed::Readiness { ready: false }),
                |session| {
                    session.enqueue(session.notification(3)).unwrap();
                    assert_eq!(session.dispatch(), Poll::Delivered);
                },
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        assert_eq!(captured, 3);
        let Finish::Retryable(remaining) = retiring.try_finish_resource(runtime) else {
            panic!("first attempt should retain retirement");
        };
        assert_eq!(*remaining.state(), 18);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
        assert!(matches!(
            remaining.try_finish_resource(runtime),
            Finish::Released(18)
        ));
        assert_eq!(target, 0);
        let (_, replacement) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                Borrowed::new(&mut target, borrowed::Readiness { ready: true }),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("completed retirement did not reclaim the slot"));
        assert!(matches!(
            replacement.try_finish_resource(runtime),
            Finish::Released(())
        ));
    });
    assert_eq!(target, 0);
}

#[test]
fn uncertain_resource_retirement_keeps_state_capability_and_reservation() {
    let attempts = Cell::new(0);
    let drops = Cell::new(0);
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                17,
                |_: &mut u32, _| {},
                Borrowed::new(
                    &mut target,
                    Close {
                        attempts: &attempts,
                        outcome: ReleaseOutcome::Uncertain,
                        _capture: Some(Capture(&drops)),
                    },
                ),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let Finish::Uncertain(remaining) = retiring.try_finish_resource(runtime) else {
            panic!("uncertainty must retain retirement");
        };
        assert_eq!(*remaining.state(), 17);
        assert_eq!((attempts.get(), drops.get()), (1, 0));
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
        drop(remaining);
        assert_eq!((attempts.get(), drops.get()), (1, 1));
        assert_eq!(target, 8);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn resource_retirement_panic_preserves_partial_write_and_reservation() {
    struct Panicking<'a> {
        _capture: Capture<'a>,
    }
    impl ReleaseResource<u32> for Panicking<'_> {
        fn try_release(self, resource: &mut u32) -> Attempt<Self> {
            *resource = 9;
            panic!("interrupted resource release");
        }
    }
    let state_drops = Cell::new(0);
    let capability_drops = Cell::new(0);
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                Capture(&state_drops),
                |_: &mut Capture<'_>, _| {},
                Borrowed::new(
                    &mut target,
                    Panicking {
                        _capture: Capture(&capability_drops),
                    },
                ),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            retiring.try_finish_resource(runtime)
        }));
        assert!(failed.is_err());
        assert_eq!((state_drops.get(), capability_drops.get()), (1, 1));
        assert_eq!(target, 9);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn borrowed_cell_release_composes_with_native_retirement() {
    let mut target = 7;
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                (),
                |_: &mut (), _| {},
                lease::CellLease::new(&mut target, false),
                |_| {},
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let Finish::Retryable(remaining) = retiring.try_finish(runtime) else {
            panic!("first attempt should retain the borrowed lease");
        };
        assert!(matches!(
            remaining.try_finish(runtime),
            Finish::Released(())
        ));
    });
    assert_eq!(target, 0);
}

#[test]
fn sequential_release_drops_completed_steps_and_retries_only_the_remainder() {
    let first_attempts = Cell::new(0);
    let second_attempts = Cell::new(0);
    let first_drops = Cell::new(0);
    let second_drops = Cell::new(0);
    let release = Then::new(
        Close {
            attempts: &first_attempts,
            outcome: ReleaseOutcome::Released,
            _capture: Some(Capture(&first_drops)),
        },
        Close {
            attempts: &second_attempts,
            outcome: ReleaseOutcome::Retryable,
            _capture: Some(Capture(&second_drops)),
        },
    );
    let Attempt::Retryable(remaining) = Release::try_release(release) else {
        panic!("second release should retain ownership");
    };
    assert_eq!((first_attempts.get(), second_attempts.get()), (1, 1));
    assert_eq!((first_drops.get(), second_drops.get()), (1, 0));
    assert!(matches!(Release::try_release(remaining), Attempt::Released));
    assert_eq!((first_attempts.get(), second_attempts.get()), (1, 2));
    assert_eq!((first_drops.get(), second_drops.get()), (1, 1));
}

#[test]
fn first_release_retry_defers_and_retains_the_second_step() {
    let first_attempts = Cell::new(0);
    let second_attempts = Cell::new(0);
    let first_drops = Cell::new(0);
    let second_drops = Cell::new(0);
    let release = Then::new(
        Close {
            attempts: &first_attempts,
            outcome: ReleaseOutcome::Retryable,
            _capture: Some(Capture(&first_drops)),
        },
        Close {
            attempts: &second_attempts,
            outcome: ReleaseOutcome::Released,
            _capture: Some(Capture(&second_drops)),
        },
    );
    let Attempt::Retryable(remaining) = Release::try_release(release) else {
        panic!("first release should retain both steps");
    };
    assert_eq!((first_attempts.get(), second_attempts.get()), (1, 0));
    assert_eq!((first_drops.get(), second_drops.get()), (0, 0));
    assert!(matches!(Release::try_release(remaining), Attempt::Released));
    assert_eq!((first_attempts.get(), second_attempts.get()), (2, 1));
    assert_eq!((first_drops.get(), second_drops.get()), (1, 1));
}

#[test]
fn release_panic_keeps_the_retirement_reserved() {
    struct PanickingClose<'a> {
        _capture: Capture<'a>,
    }
    impl Release for PanickingClose<'_> {
        fn try_release(self) -> Attempt<Self> {
            panic!("interrupted release");
        }
    }
    let state_drops = Cell::new(0);
    let release_drops = Cell::new(0);
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                Capture(&state_drops),
                |_: &mut Capture<'_>, _| {},
                PanickingClose {
                    _capture: Capture(&release_drops),
                },
                |session| session.enqueue(session.notification(7)).unwrap(),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            retiring.try_finish(runtime)
        }));
        assert!(failed.is_err());
        assert_eq!((state_drops.get(), release_drops.get()), (1, 1));
        assert_eq!(runtime.poll(), Poll::DiscardedStale);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn uncertainty_retains_exactly_the_unfinished_release_steps() {
    for first_uncertain in [true, false] {
        let first_attempts = Cell::new(0);
        let second_attempts = Cell::new(0);
        let first_drops = Cell::new(0);
        let second_drops = Cell::new(0);
        with_runtime(|runtime| {
            let release = Then::new(
                Close {
                    attempts: &first_attempts,
                    outcome: if first_uncertain {
                        ReleaseOutcome::Uncertain
                    } else {
                        ReleaseOutcome::Released
                    },
                    _capture: Some(Capture(&first_drops)),
                },
                Close {
                    attempts: &second_attempts,
                    outcome: ReleaseOutcome::Uncertain,
                    _capture: Some(Capture(&second_drops)),
                },
            );
            let (_, retiring) = runtime
                .with_group(17_u32, |_: &mut u32, _| {}, release, |_| ())
                .unwrap_or_else(|_| panic!("initial slot unavailable"));
            let Finish::Uncertain(uncertain) = retiring.try_finish(runtime) else {
                panic!("uncertainty must retain the reservation");
            };
            assert_eq!(*uncertain.state(), 17);
            assert_eq!(first_attempts.get(), 1);
            assert_eq!(second_attempts.get(), u32::from(!first_uncertain));
            assert_eq!(first_drops.get(), u32::from(!first_uncertain));
            assert_eq!(second_drops.get(), 0);
            assert!(
                runtime
                    .with_group((), |_: &mut (), _| {}, (), |_| ())
                    .is_err()
            );
            drop(uncertain);
            assert_eq!((first_drops.get(), second_drops.get()), (1, 1));
            assert!(
                runtime
                    .with_group((), |_: &mut (), _| {}, (), |_| ())
                    .is_err()
            );
        });
    }
}

proptest! {
    #[test]
    fn resource_finish_mismatch_returns_state_and_owner_without_calling_provider(
        owner: u32, state: u32, target: u32, shape in 0_u8..4,
    ) {
        let mut slot = match shape {
            0 => Slot::Free(owner),
            1 => Slot::Active(owner),
            2 => Slot::Retiring(owner ^ 1),
            _ => Slot::Exhausted,
        };
        let before = slot;
        let attempts = Cell::new(0);
        let drops = Cell::new(0);
        let mut value = target;
        let close = Borrowed::new(&mut value, Close {
            attempts: &attempts,
            outcome: ReleaseOutcome::Released,
            _capture: Some(Capture(&drops)),
        });
        let release::Finish::ReservationMismatch(returned, remaining) =
            borrowed::finish(&mut slot, owner, state, close)
        else {
            panic!("mismatched reservation accepted");
        };
        prop_assert_eq!((returned, slot), (state, before));
        prop_assert_eq!((attempts.get(), drops.get()), (0, 0));
        prop_assert!(matches!(remaining.try_release(), Attempt::Released));
        prop_assert_eq!((attempts.get(), drops.get()), (1, 1));
        prop_assert_eq!(value, target.wrapping_add(1));
    }

    #[test]
    fn resource_finish_cell_preserves_refusals_and_reclaims_only_completion(
        owner: u32, target: u32, ready: bool, shape in 0_u8..5,
    ) {
        let mut slot = match shape {
            0 => Slot::Free(owner),
            1 => Slot::Active(owner),
            2 => Slot::Retiring(owner ^ 1),
            3 => Slot::Exhausted,
            _ => Slot::Retiring(owner),
        };
        let before = slot;
        let mut value = target;
        prop_assert_eq!(borrowed::finish_cell(&mut slot, owner, &mut value, ready), shape == 4);
        let expected = owner.checked_add(1).map_or(Slot::Exhausted, Slot::Free);
        prop_assert_eq!(slot, if shape == 4 { expected } else { before });
        prop_assert_eq!(value, if shape == 4 { 0 } else { target });
    }

    #[test]
    fn resource_owner_retries_the_same_cell(target: u32, other: u32) {
        let attempts = Cell::new(0);
        let drops = Cell::new(0);
        let mut pair = (target, other);
        let owner = Borrowed::new(&mut pair.0, Close {
            attempts: &attempts,
            outcome: ReleaseOutcome::Retryable,
            _capture: Some(Capture(&drops)),
        });
        let Attempt::Retryable(remaining) = owner.try_release() else {
            panic!("retry must retain the resource owner");
        };
        prop_assert_eq!((attempts.get(), drops.get()), (1, 0));
        prop_assert!(matches!(remaining.try_release(), Attempt::Released));
        prop_assert_eq!((attempts.get(), drops.get()), (2, 1));
        prop_assert_eq!(pair, (target.wrapping_add(2), other));
    }

    #[test]
    fn resource_caller_matches_concrete_lease(target: u32, ready: bool) {
        let mut owned = target;
        let mut concrete = target;
        let result = borrowed::release_cell(&mut owned, ready);
        prop_assert!(result);
        prop_assert_eq!(owned, 0);
        prop_assert_eq!(result, lease::release_with_retry(&mut concrete, ready));
        prop_assert_eq!(owned, concrete);
    }

    #[test]
    fn borrowed_release_preserves_refusal_and_completes_on_retry(target: u32, ready: bool) {
        let mut once = target;
        prop_assert_eq!(lease::release_once(&mut once, ready), ready);
        prop_assert_eq!(once, if ready { 0 } else { target });
        let mut retried = target;
        prop_assert!(lease::release_with_retry(&mut retried, ready));
        prop_assert_eq!(retried, 0);
    }

    #[test]
    fn refused_lease_transfers_retained_writes(target: u32, replacement: u32) {
        let mut value = target;
        lease::write_after_refusal(&mut value, replacement);
        prop_assert_eq!(value, replacement);
    }

    #[test]
    fn mismatched_reservation_preserves_inputs_without_attempting_release(
        owner in any::<u32>(), state in any::<u32>(), shape in 0_u8..4,
    ) {
        let mut slot = match shape {
            0 => Slot::Free(owner),
            1 => Slot::Active(owner),
            2 => Slot::Retiring(owner ^ 1),
            _ => Slot::Exhausted,
        };
        let before = slot;
        let attempts = Cell::new(0);
        let drops = Cell::new(0);
        let close = Close {
            attempts: &attempts,
            outcome: ReleaseOutcome::Released,
            _capture: Some(Capture(&drops)),
        };
        let release::Finish::ReservationMismatch(returned, remaining) =
            release::finish(&mut slot, owner, state, close)
        else {
            panic!("mismatched reservation accepted");
        };
        prop_assert_eq!(returned, state);
        prop_assert_eq!(slot, before);
        prop_assert_eq!((attempts.get(), drops.get()), (0, 0));
        drop(remaining);
        prop_assert_eq!(drops.get(), 1);
    }
}

#[test]
fn detached_borrow_ends_before_release_and_stale_notification() {
    let mut audit = 0_u32;
    let capture_drops = Cell::new(0);
    let attempts = Cell::new(0);
    with_runtime(|runtime| {
        let capture = Capture(&capture_drops);
        let audit_ref = &mut audit;
        let (old, retiring) = runtime
            .with_group(
                0_u32,
                move |state: &mut u32, value| {
                    let _keep = &capture;
                    *state = value;
                    *audit_ref = value;
                },
                Close {
                    attempts: &attempts,
                    outcome: ReleaseOutcome::Retryable,
                    _capture: None,
                },
                |session| {
                    session.enqueue(session.notification(7)).unwrap();
                    assert_eq!(session.dispatch(), Poll::Delivered);
                    let old = session.notification(99);
                    session.enqueue(old).unwrap();
                    old
                },
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        audit += 1;
        assert_eq!(audit, 8);
        assert_eq!(capture_drops.get(), 1);
        assert_eq!(*retiring.state(), 7);
        assert_eq!(attempts.get(), 0);
        assert_eq!(runtime.enqueue(old), Err(EnqueueError::Stale(old)));
        let Finish::Retryable(retiring) = retiring.try_finish(runtime) else {
            panic!("retryable close lost its ownership");
        };
        assert_eq!(attempts.get(), 1);
        assert_eq!(*retiring.state(), 7);
        let Finish::Released(state) = retiring.try_finish(runtime) else {
            panic!("second close should complete");
        };
        assert_eq!(state, 7);
        assert_eq!(attempts.get(), 2);
        let replacement_calls = Cell::new(0);
        let (_, replacement) = runtime
            .with_group(
                123_u32,
                |state: &mut u32, value| {
                    replacement_calls.set(replacement_calls.get() + 1);
                    *state = value;
                },
                Close {
                    attempts: &attempts,
                    outcome: ReleaseOutcome::Released,
                    _capture: None,
                },
                |session| {
                    assert_eq!(session.dispatch(), Poll::DiscardedStale);
                    assert_eq!(replacement_calls.get(), 0);
                    assert_eq!(session.dispatch(), Poll::Empty);
                    session.enqueue(session.notification(456)).unwrap();
                    assert_eq!(session.dispatch(), Poll::Delivered);
                    assert_eq!(replacement_calls.get(), 1);
                },
            )
            .unwrap_or_else(|_| panic!("released slot unavailable"));
        assert_eq!(*replacement.state(), 456);
        assert!(matches!(
            replacement.try_finish(runtime),
            Finish::Released(456)
        ));
    });
}

#[test]
fn capacity_refusal_returns_exact_event_and_detach_needs_no_queue_space() {
    with_runtime(|runtime| {
        let (queued, retiring) = runtime
            .with_group(
                0_u32,
                |state: &mut u32, value| *state = value,
                (),
                |session| {
                    let first = session.notification(1);
                    let second = session.notification(2);
                    session.enqueue(first).unwrap();
                    assert_eq!(session.enqueue(second), Err(EnqueueError::Full(second)));
                    assert_eq!(session.dispatch(), Poll::Delivered);
                    session.enqueue(first).unwrap();
                    first
                },
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        assert_eq!(runtime.enqueue(queued), Err(EnqueueError::Stale(queued)));
        assert_eq!(runtime.poll(), Poll::DiscardedStale);
        assert_eq!(runtime.poll(), Poll::Empty);
        assert_eq!(*retiring.state(), 1);
    });
}

#[test]
fn unresolved_release_keeps_slot_reserved_and_admission_returns_owned_inputs() {
    let attempts = Cell::new(0);
    let capture_drops = Cell::new(0);
    with_runtime(|runtime| {
        let (_, retiring) = runtime
            .with_group(
                17_u32,
                |_: &mut u32, _| {},
                Close {
                    attempts: &attempts,
                    outcome: ReleaseOutcome::Uncertain,
                    _capture: None,
                },
                |_| (),
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        let Finish::Uncertain(uncertain) = retiring.try_finish(runtime) else {
            panic!("uncertain close was made retryable");
        };
        assert_eq!(*uncertain.state(), 17);
        assert_eq!(attempts.get(), 1);
        let capture = Capture(&capture_drops);
        let failure = runtime.with_group(
            23_u32,
            move |_: &mut u32, _| {
                let _keep = &capture;
            },
            42_u32,
            |_| -> () { panic!("occupied slot admitted another owner") },
        );
        assert_eq!(capture_drops.get(), 0);
        let Err(AdmissionError::Unavailable {
            state,
            callback,
            release,
        }) = failure
        else {
            panic!("missing ownership-preserving refusal");
        };
        assert_eq!((state, release), (23, 42));
        drop(callback);
        assert_eq!(capture_drops.get(), 1);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn forgotten_retirement_leaks_capacity_without_reopening_admission() {
    let drops = Cell::new(0);
    with_runtime(|runtime| {
        let (old, retiring) = runtime
            .with_group(
                Capture(&drops),
                |_: &mut Capture<'_>, _| {},
                (),
                |session| {
                    let old = session.notification(1);
                    session.enqueue(old).unwrap();
                    old
                },
            )
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        core::mem::forget(retiring);
        assert_eq!(drops.get(), 0);
        assert_eq!(runtime.enqueue(old), Err(EnqueueError::Stale(old)));
        assert_eq!(runtime.poll(), Poll::DiscardedStale);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn unwinding_closes_admission_and_keeps_the_slot_reserved() {
    with_runtime(|runtime| {
        let mut notification = None;
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = runtime.with_group(
                (),
                |_: &mut (), _| {},
                (),
                |session| {
                    let event = session.notification(1);
                    notification = Some(event);
                    session.enqueue(event).unwrap();
                    panic!("interrupted scope");
                },
            );
        }));
        assert!(failure.is_err());
        let event = notification.unwrap();
        assert_eq!(runtime.enqueue(event), Err(EnqueueError::Stale(event)));
        assert_eq!(runtime.poll(), Poll::DiscardedStale);
        assert_eq!(runtime.poll(), Poll::Empty);
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn exhaustion_never_reissues_the_last_incarnation() {
    let mut slot = Slot::Retiring(u32::MAX);
    assert!(protocol::reclaim(&mut slot, u32::MAX));
    assert_eq!(slot, Slot::Exhausted);
    assert!(!protocol::reclaim(&mut slot, u32::MAX));
    assert_eq!(
        protocol::dispatch(slot, u32::MAX, Some(u32::MAX)),
        Decision::Stale
    );
}

#[test]
fn callback_panic_consumes_the_event_and_closes_admission() {
    let calls = Cell::new(0);
    with_runtime(|runtime| {
        let mut notification = None;
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = runtime.with_group(
                (),
                |_: &mut (), _| {
                    calls.set(calls.get() + 1);
                    panic!("interrupted callback");
                },
                (),
                |session| {
                    let event = session.notification(1);
                    notification = Some(event);
                    session.enqueue(event).unwrap();
                    session.dispatch();
                },
            );
        }));
        assert!(failure.is_err());
        assert_eq!(calls.get(), 1);
        assert_eq!(runtime.poll(), Poll::Empty);
        let event = notification.unwrap();
        assert_eq!(runtime.enqueue(event), Err(EnqueueError::Stale(event)));
        assert!(
            runtime
                .with_group((), |_: &mut (), _| {}, (), |_| ())
                .is_err()
        );
    });
}

#[test]
fn structured_scope_accepts_a_concrete_callback() {
    with_runtime(|runtime| {
        let recorder = recording::Recorder {
            allowed: true,
            previous: 5,
            latest: 7,
        };
        let (_, retiring) = runtime
            .with_group(11_u32, recorder, (), |session| {
                session.enqueue(session.notification(13)).unwrap();
                assert_eq!(session.dispatch(), Poll::Delivered);
                assert_eq!(session.dispatch(), Poll::Empty);
            })
            .unwrap_or_else(|_| panic!("initial slot unavailable"));
        assert_eq!(*retiring.state(), 13);
    });
}

proptest! {
    #[test]
    fn delivery_composes_admission_with_callback_state(
        incarnation: u32, state: u32, previous: u32, latest: u32, value: u32, allowed: bool,
    ) {
        let event = Event { incarnation, value };
        let mut queued = Some(event);
        let mut owner_state = state;
        let before = recording::Recorder { allowed, previous, latest };
        let mut recorder = before;
        let slot = Slot::Active(incarnation);
        prop_assert_eq!(recording::record_next(slot, &mut queued, incarnation ^ 1,
            &mut owner_state, &mut recorder), Err(Pending::NeedsOwner));
        prop_assert_eq!((owner_state, recorder, queued), (state, before, Some(event)));
        prop_assert_eq!(recording::record_next(slot, &mut queued, incarnation,
            &mut owner_state, &mut recorder), Ok(()));
        let after = recording::Recorder { allowed, previous: latest, latest: value };
        prop_assert_eq!(recorder, after);
        prop_assert_eq!(owner_state, if allowed { value } else { state });
        prop_assert_eq!(queued, None);
        let retained_state = owner_state;
        prop_assert_eq!(recording::record_next(slot, &mut queued, incarnation,
            &mut owner_state, &mut recorder), Err(Pending::Empty));
        prop_assert_eq!((owner_state, recorder, queued), (retained_state, after, None));
    }

    #[test]
    fn deferred_delivery_preserves_payload_until_the_owner_arrives(
        incarnation: u32, value: u32, refused: u32,
    ) {
        let slot = Slot::Active(incarnation);
        let event = Event { incarnation, value };
        let mut queued = None;
        prop_assert_eq!(protocol::enqueue(slot, &mut queued, event), Ok(()));
        prop_assert_eq!(protocol::poll(slot, &mut queued), Pending::NeedsOwner);
        prop_assert_eq!(queued, Some(event));
        let other = Event { incarnation, value: refused };
        prop_assert_eq!(protocol::enqueue(slot, &mut queued, other), Err(EnqueueRefusal::Full));
        prop_assert_eq!(queued, Some(event));
        let wrong_owner = incarnation ^ 1;
        prop_assert_eq!(protocol::take(slot, &mut queued, wrong_owner), Err(Pending::NeedsOwner));
        prop_assert_eq!(queued, Some(event));
        prop_assert_eq!(protocol::take(slot, &mut queued, incarnation), Ok(event));
        prop_assert_eq!(queued, None);
        prop_assert_eq!(protocol::take(slot, &mut queued, incarnation), Err(Pending::Empty));
    }

    #[test]
    fn stale_refusal_precedes_capacity_and_preserves_the_live_head(
        incarnation: u32, value: u32, stale_value: u32,
    ) {
        let slot = Slot::Active(incarnation);
        let event = Event { incarnation, value };
        let stale = Event { incarnation: incarnation ^ 1, value: stale_value };
        let mut queued = Some(event);
        prop_assert_eq!(protocol::enqueue(slot, &mut queued, stale), Err(EnqueueRefusal::Stale));
        prop_assert_eq!(queued, Some(event));
        prop_assert_eq!(protocol::take(slot, &mut queued, incarnation), Ok(event));
    }

    #[test]
    fn dispatch_requires_both_live_identity_and_actual_owner(
        current: u32, notification: u32, owner: Option<u32>,
    ) {
        let result = protocol::dispatch(Slot::Active(current), notification, owner);
        prop_assert_eq!(result == Decision::Ready,
            current == notification && owner == Some(current));
        prop_assert_eq!(protocol::dispatch(Slot::Retiring(current), notification, owner),
            Decision::Stale);
    }

    #[test]
    fn retirement_preserves_mismatched_owners(current: u32, presented: u32) {
        let before = Slot::Active(current);
        let mut slot = before;
        prop_assert_eq!(protocol::retire(&mut slot, presented), current == presented);
        if current != presented {
            prop_assert_eq!(slot, before);
        } else {
            prop_assert_eq!(protocol::dispatch(slot, current, Some(current)), Decision::Stale);
        }
    }

    #[test]
    fn reclamation_advances_or_exhausts_without_wrapping(current: u32) {
        let mut slot = Slot::Retiring(current);
        prop_assert!(protocol::reclaim(&mut slot, current));
        match slot {
            Slot::Free(next) => {
                prop_assert!(next > current);
                prop_assert_eq!(protocol::dispatch(Slot::Active(next), current, Some(next)),
                    Decision::Stale);
            }
            Slot::Exhausted => prop_assert_eq!(current, u32::MAX),
            _ => prop_assert!(false, "reclaim retained a live incarnation"),
        }
    }
}
