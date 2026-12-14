//! Continue through fresh checks of the actual returned observation state.

#[path = "support/continuation.rs"]
pub mod continuation;
#[path = "support/runtime.rs"]
pub mod runtime;

use continuation::{
    Continuation, ObservationOutcome, PreparationError, PreparationUsage, PrepareOutcome,
    ProbeOutcome, RoundLimits,
};
use intuit::{Error, LimitKind, Limits, Refusal};
use intuitif::{CatalogLimits, SearchUsage, SelectionError};
use runtime::{Observation, Owner, RuntimeRefusal};

const LIMITS: Limits = Limits {
    worlds: 1,
    atoms: 2,
    nodes: 3,
    cells: 4,
    work: 64,
};
const ROUND: RoundLimits = RoundLimits {
    construction: LIMITS,
    evaluation: LIMITS,
    admission: CatalogLimits { probes: 2, work: 2 },
    checker: Limits { work: 8, ..LIMITS },
    search_work: 18,
};

/// Caller accounting across fresh preparations, search retries, and runtime calls.
#[derive(Default, Debug, PartialEq, Eq)]
struct Ledger {
    construction_work: usize,
    evaluation_work: usize,
    admission_work: usize,
    search_attempts: usize,
    search_work: usize,
    runtime_calls: usize,
}

impl Ledger {
    fn preparation(&mut self, usage: PreparationUsage) {
        let work = usage
            .construction_calls()
            .checked_mul(usage.construction_work())
            .expect("fixed example construction reservations fit usize");
        self.construction_work = self.construction_work.checked_add(work).unwrap();
        self.evaluation_work = self
            .evaluation_work
            .checked_add(usage.evaluation_work().unwrap_or(0))
            .unwrap();
        self.admission_work = self
            .admission_work
            .checked_add(usage.admission_work().unwrap_or(0))
            .unwrap();
    }

    // A terminal search report includes its prior attempts: charge it once.
    fn search(&mut self, usage: SearchUsage) {
        self.search_attempts = self.search_attempts.checked_add(usage.attempts()).unwrap();
        self.search_work = self.search_work.checked_add(usage.reserved_work()).unwrap();
    }

    fn runtime(&mut self) {
        self.runtime_calls = self.runtime_calls.checked_add(1).unwrap();
    }
}

fn main() {
    let mut ledger = Ledger::default();
    let continuation = Continuation::new(Owner::new([true, false], true));
    let initial = continuation.snapshot();
    let mut initial_closure = [false];
    let mut scratch = [true; 4];
    let scratch_pointer = scratch.as_ptr();
    let PrepareOutcome::Failed {
        continuation,
        error,
        usage,
    } = continuation.prepare(
        &initial,
        &mut initial_closure,
        &mut scratch,
        RoundLimits {
            evaluation: Limits { work: 2, ..LIMITS },
            ..ROUND
        },
    )
    else {
        panic!("two evaluation units leave a partially written table");
    };
    assert_eq!(
        error,
        PreparationError::Evaluation(Refusal::Budget(LimitKind::Work))
    );
    assert_eq!(scratch, [false, true, true, true]);
    ledger.preparation(usage);

    // Each retry prepares afresh from the retained owner and the actual buffers.
    let PrepareOutcome::Ready(prepared) = continuation.prepare(
        &initial,
        &mut initial_closure,
        &mut scratch,
        RoundLimits {
            checker: Limits { work: 4, ..LIMITS },
            search_work: 5,
            ..ROUND
        },
    ) else {
        panic!("initial observation has two eligible actions");
    };
    ledger.preparation(prepared.preparation_usage());
    let ProbeOutcome::Failed {
        continuation,
        error,
        ..
    } = prepared.step(&mut scratch)
    else {
        panic!("four checker units refuse after a partial write");
    };
    let SelectionError::Checker {
        index,
        error,
        usage,
    } = error
    else {
        panic!("checker was invoked");
    };
    assert_eq!(index, 0);
    assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
    assert_eq!(scratch, [true, false, false, true]);
    ledger.search(usage);

    let PrepareOutcome::Ready(prepared) =
        continuation.prepare(&initial, &mut initial_closure, &mut scratch, ROUND)
    else {
        panic!("fresh checker allowance");
    };
    ledger.preparation(prepared.preparation_usage());
    let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("primary proposal");
    };
    ledger.search(pending.selection().usage());
    assert_eq!(scratch.as_ptr(), scratch_pointer);
    assert_eq!(pending.action(), Observation::Primary);
    let mut output = [false, false, true];
    let output_pointer = output.as_ptr();
    ledger.runtime();
    let ObservationOutcome::Refused { pending, reason } = pending.observe(&mut output[..1]) else {
        panic!("primary requires two output cells");
    };
    assert_eq!(
        reason,
        RuntimeRefusal::Storage {
            required: 2,
            available: 1
        }
    );
    assert_eq!(output, [false, false, true]);
    ledger.runtime();
    let ObservationOutcome::Observed {
        continuation,
        receipt,
        history,
    } = pending.observe(&mut output[..2])
    else {
        panic!("primary storage");
    };
    assert!(receipt.validate(continuation.state()));
    assert_eq!(output.as_ptr(), output_pointer);
    assert_eq!(output, [true, false, true]);
    assert_eq!(continuation.state().primary, Some(false));
    let actual = continuation.snapshot();
    assert_eq!(initial.values(), actual.values());
    let mut actual_closure = [false];
    let PrepareOutcome::Ready(prepared) =
        continuation.prepare(&actual, &mut actual_closure, &mut scratch, ROUND)
    else {
        panic!("replica remains eligible");
    };
    ledger.preparation(prepared.preparation_usage());
    let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("fresh replica proposal");
    };
    ledger.search(pending.selection().usage());
    assert_eq!(pending.action(), Observation::Replica);
    assert_eq!(
        pending
            .selection()
            .witness()
            .subject()
            .query()
            .model()
            .valuation(),
        actual.values()
    );
    assert_eq!(
        history
            .selection()
            .witness()
            .subject()
            .query()
            .model()
            .valuation(),
        initial.values()
    );
    ledger.runtime();
    let ObservationOutcome::Observed {
        continuation,
        receipt,
        ..
    } = pending.observe(&mut output[..1])
    else {
        panic!("replica storage");
    };
    assert!(receipt.validate(continuation.state()));
    let final_snapshot = continuation.snapshot();
    let mut final_closure = [false];
    let PrepareOutcome::Forced {
        continuation,
        judgement,
        usage,
    } = continuation.prepare(&final_snapshot, &mut final_closure, &mut scratch, ROUND)
    else {
        panic!("actual replica is true");
    };
    ledger.preparation(usage);
    assert!(judgement.is_forced());
    assert_eq!(
        judgement.query().model().valuation(),
        final_snapshot.values()
    );
    assert_eq!(continuation.state().replica, Some(true));
    assert_eq!(
        ledger,
        Ledger {
            construction_work: 1280,
            evaluation_work: 258,
            admission_work: 6,
            search_attempts: 3,
            search_work: 23,
            runtime_calls: 3
        }
    );
    println!("actual primary false -> fresh replica check -> actual goal forced");
    println!("caller reservations across refusals and fresh retries: {ledger:?}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use continuation::{Pending, Prepared};
    use intuit::Truth;
    use runtime::State;

    fn select<'m>(prepared: Prepared<'m>, scratch: &mut [bool]) -> Pending<'m> {
        let ProbeOutcome::Selected(pending) = prepared.step(scratch) else {
            panic!("the admitted fixed profile supplies a witness with sufficient work");
        };
        pending
    }

    fn unobserved(state: State) -> usize {
        usize::from(state.primary.is_none()) + usize::from(state.replica.is_none())
    }

    #[test]
    fn all_eight_record_assignments_use_actual_returns_and_finish_locally() {
        for availability in [false, true] {
            for freshness in [false, true] {
                for replica in [false, true] {
                    let continuation =
                        Continuation::new(Owner::new([availability, freshness], replica));
                    let initial = continuation.snapshot();
                    let mut closure = [false];
                    let mut scratch = [true; 4];
                    let PrepareOutcome::Ready(prepared) =
                        continuation.prepare(&initial, &mut closure, &mut scratch, ROUND)
                    else {
                        panic!("initial observations are unknown");
                    };
                    assert_eq!(prepared.judgement().truth(), Truth::NegationForced);
                    let pending = select(prepared, &mut scratch);
                    assert_eq!(pending.action(), Observation::Primary);
                    assert_eq!(pending.selection().witness().values(), &[true, false]);
                    assert!(
                        !pending
                            .selection()
                            .witness()
                            .subject()
                            .observation()
                            .reachability()
                            .rows()
                            .prefixes()[0]
                            .exhausted
                    );
                    let mut output = [false, false, true];
                    let ObservationOutcome::Observed {
                        continuation,
                        receipt,
                        history,
                    } = pending.observe(&mut output[..2])
                    else {
                        panic!("primary capacity is available");
                    };
                    let primary = availability && freshness;
                    assert_eq!(
                        continuation.state(),
                        State {
                            primary: Some(primary),
                            replica: None
                        }
                    );
                    assert_eq!(output, [availability, freshness, true]);
                    assert!(receipt.validate(continuation.state()));
                    assert_eq!(history.returned_state(), continuation.state());
                    assert_eq!(
                        unobserved(history.snapshot().state()),
                        unobserved(continuation.state()) + 1
                    );
                    assert!(core::ptr::eq(
                        history.judgement().query().model().valuation(),
                        initial.values()
                    ));
                    let actual = continuation.snapshot();
                    let mut actual_closure = [false];
                    let next =
                        continuation.prepare(&actual, &mut actual_closure, &mut scratch, ROUND);
                    if primary {
                        let PrepareOutcome::Forced {
                            continuation,
                            judgement,
                            ..
                        } = next
                        else {
                            panic!("true primary stops before another runtime call");
                        };
                        assert!(judgement.is_forced());
                        assert_eq!(continuation.state().replica, None);
                        assert!(core::ptr::eq(
                            judgement.query().model().valuation(),
                            actual.values()
                        ));
                        continue;
                    }
                    assert_eq!(initial.values(), actual.values());
                    assert_ne!(initial.state(), actual.state());
                    let PrepareOutcome::Ready(prepared) = next else {
                        panic!("false primary leaves replica eligible");
                    };
                    let pending = select(prepared, &mut scratch);
                    assert_eq!(pending.action(), Observation::Replica);
                    assert_eq!(pending.selection().index(), 0);
                    assert_eq!(pending.selection().probe().offset, 2);
                    assert_eq!(pending.selection().catalog().probes().len(), 1);
                    assert_eq!(pending.selection().witness().values(), &[false, true]);
                    assert!(core::ptr::eq(
                        pending
                            .selection()
                            .witness()
                            .subject()
                            .query()
                            .model()
                            .valuation(),
                        actual.values()
                    ));
                    // The original witness remains tied to its original immutable snapshot.
                    assert!(core::ptr::eq(
                        history
                            .selection()
                            .witness()
                            .subject()
                            .query()
                            .model()
                            .valuation(),
                        initial.values()
                    ));
                    let ObservationOutcome::Observed {
                        continuation,
                        receipt,
                        history,
                    } = pending.observe(&mut output[..1])
                    else {
                        panic!("replica capacity is available");
                    };
                    assert_eq!(
                        continuation.state(),
                        State {
                            primary: Some(false),
                            replica: Some(replica)
                        }
                    );
                    assert!(receipt.validate(continuation.state()));
                    assert_eq!(
                        unobserved(history.snapshot().state()),
                        unobserved(continuation.state()) + 1
                    );
                    let final_snapshot = continuation.snapshot();
                    let mut final_closure = [false];
                    let terminal = continuation.prepare(
                        &final_snapshot,
                        &mut final_closure,
                        &mut scratch,
                        ROUND,
                    );
                    if replica {
                        let PrepareOutcome::Forced {
                            continuation,
                            judgement,
                            usage,
                        } = terminal
                        else {
                            panic!("actual replica truth forces the goal");
                        };
                        assert!(judgement.is_forced());
                        assert_eq!(usage.admission_work(), None);
                        assert_eq!(continuation.state().replica, Some(true));
                    } else {
                        let PrepareOutcome::NoOffers {
                            continuation,
                            judgement,
                            usage,
                        } = terminal
                        else {
                            panic!("both false is locally unresolved");
                        };
                        assert_eq!(judgement.truth(), Truth::NegationForced);
                        assert_eq!(judgement.query().model().frame().worlds(), 1);
                        assert_eq!(judgement.query().model().frame().accessibility(), &[true]);
                        assert!(core::ptr::eq(
                            judgement.query().model().valuation(),
                            final_snapshot.values()
                        ));
                        assert_eq!(usage.admission_work(), None);
                        // Local policy exhaustion does not disable the owner's primitive.
                        let runtime::Transition::Observed { owner, receipt } = continuation
                            .into_owner()
                            .observe(Observation::Primary, &mut output[..2])
                        else {
                            panic!("the independent owner still permits repeated observation");
                        };
                        assert!(receipt.validate(owner.state()));
                    }
                }
            }
        }
    }

    #[test]
    fn equal_valuation_does_not_admit_a_stale_observation_record() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let initial = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [true; 4];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&initial, &mut closure, &mut scratch, ROUND)
        else {
            panic!("initial preparation");
        };
        let ObservationOutcome::Observed {
            continuation,
            history,
            ..
        } = select(prepared, &mut scratch).observe(&mut [false; 2])
        else {
            panic!("primary read");
        };
        let actual = continuation.snapshot();
        assert_eq!(initial.values(), actual.values());
        assert_ne!(initial.state(), actual.state());
        let mut stale_closure = [false, true];
        let before = scratch;
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(&initial, &mut stale_closure[..1], &mut scratch, ROUND)
        else {
            panic!("the old full record must be rejected");
        };
        assert_eq!(error, PreparationError::StaleSnapshot);
        assert_eq!(usage.construction_calls(), 0);
        assert_eq!(usage.evaluation_work(), None);
        assert_eq!(usage.admission_work(), None);
        assert_eq!(scratch, before);
        assert_eq!(stale_closure, [false, true]);
        assert_eq!(continuation.state(), actual.state());
        assert_eq!(history.snapshot().state(), initial.state());
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&actual, &mut stale_closure[..1], &mut scratch, ROUND)
        else {
            panic!("actual snapshot supports fresh admission");
        };
        assert_eq!(
            select(prepared, &mut scratch).action(),
            Observation::Replica
        );
    }

    #[test]
    fn construction_and_admission_refusals_return_owner_and_phase_usage() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let snapshot = continuation.snapshot();
        let mut closure = [false, true];
        let pointer = closure.as_ptr();
        let mut scratch = [true; 4];
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(&snapshot, &mut closure[..0], &mut scratch, ROUND)
        else {
            panic!("closure capacity refusal");
        };
        assert_eq!(
            error,
            PreparationError::Reachability(Refusal::Storage {
                required: 1,
                available: 0
            })
        );
        assert_eq!(usage.construction_calls(), 2);
        assert_eq!(usage.evaluation_work(), None);
        assert_eq!(closure, [false, true]);
        assert_eq!(scratch, [true; 4]);
        assert_eq!(continuation.state(), snapshot.state());
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(
            &snapshot,
            &mut closure[..1],
            &mut scratch,
            RoundLimits {
                admission: CatalogLimits { probes: 2, work: 1 },
                ..ROUND
            },
        )
        else {
            panic!("whole-catalog admission refusal");
        };
        assert_eq!(
            error,
            PreparationError::Admission(intuitif::CatalogError::Refused(Refusal::Budget(
                LimitKind::Work
            )))
        );
        assert_eq!(usage.construction_calls(), 4);
        assert_eq!(usage.evaluation_work(), Some(64));
        assert_eq!(usage.admission_work(), Some(1));
        assert_eq!(closure.as_ptr(), pointer);
        assert_eq!(closure, [true, true]);
        assert_eq!(continuation.state(), snapshot.state());
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure[..1], &mut scratch, ROUND)
        else {
            panic!("explicit fresh admission allowance");
        };
        assert_eq!(
            select(prepared, &mut scratch).action(),
            Observation::Primary
        );
    }

    #[test]
    fn selection_reservation_refusal_never_invokes_the_next_checker() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let snapshot = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [true; 4];
        let PrepareOutcome::Ready(prepared) = continuation.prepare(
            &snapshot,
            &mut closure,
            &mut scratch,
            RoundLimits {
                search_work: 8,
                ..ROUND
            },
        ) else {
            panic!("actual preparation succeeds");
        };
        let before = scratch;
        let ProbeOutcome::Failed {
            continuation,
            error,
            ..
        } = prepared.step(&mut scratch)
        else {
            panic!("one checker needs nine reserved units");
        };
        let SelectionError::Refused { next, cause, usage } = error else {
            panic!("reservation refusal precedes the checker");
        };
        assert_eq!(next, 0);
        assert_eq!(cause, Refusal::Budget(LimitKind::Work));
        assert_eq!((usage.attempts(), usage.reserved_work()), (0, 0));
        assert_eq!(scratch, before);
        assert_eq!(continuation.state(), snapshot.state());
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("fresh paid allowances");
        };
        let pending = select(prepared, &mut scratch);
        assert_eq!(
            (
                pending.selection().usage().attempts(),
                pending.selection().usage().reserved_work()
            ),
            (1, 9)
        );
    }

    #[test]
    fn runnable_refusal_retry_trace_keeps_actual_buffers_and_cumulative_charges() {
        main();
    }

    #[test]
    fn capacity_refusal_recovers_paid_proposal_and_owner_for_replica() {
        let continuation = Continuation::new(Owner::new([true, true], true));
        let snapshot = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [false; 4];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("initial preparation");
        };
        let pending = select(prepared, &mut scratch);
        let mut output = [false, true];
        let pointer = output.as_ptr();
        let ObservationOutcome::Refused { pending, reason } = pending.observe(&mut output[..1])
        else {
            panic!("one cell refuses the selected primary");
        };
        assert_eq!(
            reason,
            RuntimeRefusal::Storage {
                required: 2,
                available: 1
            }
        );
        assert_eq!(pending.action(), Observation::Primary);
        let (continuation, preparation, historical) = pending.into_continuation();
        assert_eq!(continuation.state(), snapshot.state());
        assert_eq!(preparation.construction_calls(), 4);
        assert_eq!(preparation.evaluation_work(), Some(64));
        assert_eq!(preparation.admission_work(), Some(2));
        assert_eq!(
            (
                historical.usage().attempts(),
                historical.usage().reserved_work()
            ),
            (1, 9)
        );
        assert_eq!(historical.witness().values(), &[true, false]);
        assert!(core::ptr::eq(
            historical.witness().subject().query().model().valuation(),
            snapshot.values()
        ));
        assert_eq!(output, [false, true]);
        let runtime::Transition::Observed { owner, receipt } = continuation
            .into_owner()
            .observe(Observation::Replica, &mut output[..1])
        else {
            panic!("the recovered actual owner admits replica with one cell");
        };
        assert_eq!(output.as_ptr(), pointer);
        assert_eq!(output, [true, true]);
        assert_eq!(
            owner.state(),
            State {
                primary: None,
                replica: Some(true)
            }
        );
        assert!(receipt.validate(owner.state()));
        assert_eq!(
            historical.witness().subject().query().model().valuation(),
            &[false, false]
        );
    }

    #[test]
    fn prepared_search_can_stop_with_actual_owner_and_unspent_search_report() {
        let continuation = Continuation::new(Owner::new([false, false], true));
        let snapshot = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [false; 4];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("initial preparation");
        };
        let (continuation, preparation, search) = prepared.into_continuation();
        assert_eq!(preparation.construction_calls(), 4);
        assert_eq!(preparation.evaluation_work(), Some(64));
        assert_eq!(preparation.admission_work(), Some(2));
        assert_eq!((search.attempts(), search.reserved_work()), (0, 0));
        assert_eq!(continuation.state(), snapshot.state());
        let runtime::Transition::Observed { owner, receipt } = continuation
            .into_owner()
            .observe(Observation::Replica, &mut [false])
        else {
            panic!("stopping does not consume the owner");
        };
        assert_eq!(owner.state().primary, None);
        assert_eq!(owner.state().replica, Some(true));
        assert!(receipt.validate(owner.state()));
    }
}
