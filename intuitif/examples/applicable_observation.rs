//! Reuse actual false-Primary classification with a fresh current Replica check.

#[path = "support/continuation.rs"]
pub mod continuation;
#[path = "support/runtime.rs"]
pub mod runtime;

use continuation::{
    ApplicableObservationOutcome, ApplicablePrepareOutcome, ApplicableProbeOutcome, Continuation,
    PrepareOutcome, ProbeOutcome, RoundLimits, Settled, SettlementOutcome, Snapshot,
};
use intuit::{Limits, Truth};
use intuitif::CatalogLimits;
use runtime::Owner;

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
const CURRENT: RoundLimits = RoundLimits {
    evaluation: Limits { work: 0, ..LIMITS },
    admission: CatalogLimits { probes: 1, work: 1 },
    search_work: 9,
    ..ROUND
};

fn settle_primary<'old>(
    continuation: Continuation,
    snapshot: &'old Snapshot,
    closure: &'old mut [bool],
    scratch: &mut [bool],
    output: &mut [bool],
) -> Settled<'old> {
    let PrepareOutcome::Ready(prepared) = continuation.prepare(snapshot, closure, scratch, ROUND)
    else {
        panic!("the initial finite query and Primary offer are ready");
    };
    let ProbeOutcome::Selected(pending) = prepared.step(scratch) else {
        panic!("the actual first check selects Primary");
    };
    let SettlementOutcome::Observed(settled) = pending.observe_settled(output) else {
        panic!("two cells hold the actual Primary record");
    };
    settled
}

fn main() {
    let continuation = Continuation::new(Owner::new([true, false], true));
    let initial = continuation.snapshot();
    let mut origin_closure = [false];
    let mut scratch = [true; 4];
    let mut output = [false; 3];
    let settled = settle_primary(
        continuation,
        &initial,
        &mut origin_closure,
        &mut scratch,
        &mut output[..2],
    );
    assert_eq!(output, [true, false, false]);
    let current = settled.snapshot();
    let mut current_closure = [false];
    let ApplicablePrepareOutcome::Ready(prepared) =
        settled.prepare_applicable(&current, &mut current_closure, CURRENT, 7)
    else {
        panic!("actual false Primary licenses the bounded current route");
    };
    assert_eq!(prepared.origin_judgement().work(), 7);
    assert_eq!(prepared.preparation_usage().evaluation_work(), None);
    assert_eq!(prepared.transport_usage().checks(), 7);
    assert_eq!(prepared.truth(), Truth::NegationForced);
    let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("a fresh current checker selects the Replica entry");
    };
    assert_eq!(pending.selection().index(), 0);
    assert_eq!(pending.selection().probe().offset, 2);
    assert_eq!(pending.selection().witness().values(), &[false, true]);
    let ApplicableObservationOutcome::Observed {
        continuation,
        receipt,
        history,
    } = pending.observe(&mut output[..1])
    else {
        panic!("one cell holds the actual Replica record");
    };
    assert!(receipt.validate(continuation.state()));
    assert_eq!(continuation.state().replica, Some(true));
    assert_eq!(history.origin().judgement().work(), 7);
    assert_eq!(history.preparation_usage().evaluation_work(), None);
    assert_eq!(output, [true, false, false]);
    println!(
        "Actual false Primary → fresh Replica check → actual true Replica; \
         origin evaluator work {}, current evaluator invocation {:?}, \
         transport checks {}, current construction calls {}, admission allowance {:?}, \
         checker reservation {}. No runtime speedup is asserted.",
        history.origin().judgement().work(),
        history.preparation_usage().evaluation_work(),
        history.transport_usage().checks(),
        history.preparation_usage().construction_calls(),
        history.preparation_usage().admission_work(),
        history.selection().usage().reserved_work(),
    );
    println!(
        "This target retains two immutable snapshots ({} bytes each) and two \
         one-cell closures; applicable prepared carrier {} bytes, fresh prepared \
         carrier {} bytes, separate historical proposal {} bytes. \
         Transport units count bounded rule groups, not primitive operations.",
        core::mem::size_of::<Snapshot>(),
        core::mem::size_of::<continuation::ApplicablePrepared<'_, '_>>(),
        core::mem::size_of::<continuation::Prepared<'_>>(),
        core::mem::size_of::<continuation::History<'_>>(),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use continuation::{ApplicabilityError, PreparationError};
    use intuit::{Error, LimitKind, Refusal};
    use intuitif::{CatalogError, SelectionError};
    use runtime::{Observation, RuntimeRefusal, State};

    #[test]
    fn all_eight_owned_assignments_keep_origin_and_current_effects_distinct() {
        for availability in [false, true] {
            for freshness in [false, true] {
                for replica in [false, true] {
                    let continuation =
                        Continuation::new(Owner::new([availability, freshness], replica));
                    let initial = continuation.snapshot();
                    let mut old_closure = [false];
                    let mut scratch = [true; 4];
                    let mut output = [false, false, true];
                    let settled = settle_primary(
                        continuation,
                        &initial,
                        &mut old_closure,
                        &mut scratch,
                        &mut output[..2],
                    );
                    assert_eq!(output, [availability, freshness, true]);
                    assert!(settled.receipt().validate(settled.state()));
                    assert_eq!(settled.history().judgement().work(), 7);
                    assert_eq!(
                        settled.history().preparation_usage().evaluation_work(),
                        Some(64)
                    );
                    let current = settled.snapshot();
                    let mut current_closure = [false];
                    if availability && freshness {
                        let ApplicablePrepareOutcome::Failed {
                            settled,
                            error,
                            usage,
                            transport,
                        } = settled.prepare_applicable(&current, &mut current_closure, CURRENT, 7)
                        else {
                            panic!("actual true Primary requires the explicit fresh route");
                        };
                        assert_eq!(error, ApplicabilityError::NotLicensed);
                        assert_eq!(usage.construction_calls(), 0);
                        assert_eq!(usage.evaluation_work(), None);
                        assert_eq!(transport.checks(), 1);
                        let (continuation, history, receipt) = settled.into_continuation();
                        assert_eq!(history.judgement().work(), 7);
                        assert!(receipt.validate(continuation.state()));
                        let PrepareOutcome::Forced {
                            judgement, usage, ..
                        } = continuation.prepare(
                            &current,
                            &mut current_closure,
                            &mut scratch,
                            ROUND,
                        )
                        else {
                            panic!("the returned true record is freshly forced");
                        };
                        assert_eq!(judgement.truth(), Truth::Forced);
                        assert_eq!(usage.evaluation_work(), Some(64));
                        continue;
                    }
                    let scratch_before = scratch;
                    let ApplicablePrepareOutcome::Ready(prepared) =
                        settled.prepare_applicable(&current, &mut current_closure, CURRENT, 7)
                    else {
                        panic!("actual false initial Primary licenses reuse");
                    };
                    assert_eq!(scratch, scratch_before);
                    assert_eq!(
                        prepared.current_query().model().valuation(),
                        &[false, false]
                    );
                    assert_eq!(
                        prepared.origin_judgement().query().model().valuation(),
                        &[false, false]
                    );
                    assert_eq!(prepared.preparation_usage().evaluation_work(), None);
                    assert_eq!(prepared.preparation_usage().construction_calls(), 4);
                    assert_eq!(prepared.preparation_usage().admission_work(), Some(1));
                    assert_eq!(prepared.transport_usage().checks(), 7);
                    let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch)
                    else {
                        panic!("the freshly admitted Replica is checked");
                    };
                    assert_eq!(pending.action(), Observation::Replica);
                    assert_eq!(pending.selection().index(), 0);
                    assert_eq!(pending.selection().probe().offset, 2);
                    assert_eq!(pending.selection().witness().values(), &[false, true]);
                    assert_eq!(pending.selection().usage().reserved_work(), 9);
                    let ApplicableObservationOutcome::Observed {
                        continuation,
                        receipt,
                        history,
                    } = pending.observe(&mut output[..1])
                    else {
                        panic!("one cell holds Replica");
                    };
                    assert_eq!(output, [replica, freshness, true]);
                    assert_eq!(
                        continuation.state(),
                        State {
                            primary: Some(false),
                            replica: Some(replica)
                        }
                    );
                    assert!(receipt.validate(continuation.state()));
                    assert!(
                        history
                            .origin_receipt()
                            .validate(history.origin().returned_state())
                    );
                    assert_eq!(history.preparation_usage().evaluation_work(), None);
                    assert_eq!(history.origin().judgement().work(), 7);
                    let endpoint = continuation.snapshot();
                    let mut endpoint_closure = [false];
                    let endpoint =
                        continuation.prepare(&endpoint, &mut endpoint_closure, &mut scratch, ROUND);
                    if replica {
                        assert!(matches!(endpoint, PrepareOutcome::Forced { .. }));
                    } else {
                        let PrepareOutcome::NoOffers {
                            judgement, usage, ..
                        } = endpoint
                        else {
                            panic!("both-false is a local stop");
                        };
                        assert_eq!(judgement.truth(), Truth::NegationForced);
                        assert_eq!(usage.admission_work(), None);
                    }
                }
            }
        }
    }

    #[test]
    fn equal_valuation_stale_snapshot_refuses_before_current_construction() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [false; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        assert_eq!(initial.values(), settled.snapshot().values());
        let mut current_closure = [false, true];
        let ApplicablePrepareOutcome::Failed {
            settled,
            error,
            usage,
            transport,
        } = settled.prepare_applicable(&initial, &mut current_closure, CURRENT, 7)
        else {
            panic!("the full record changed despite equal valuation");
        };
        assert_eq!(
            error,
            ApplicabilityError::Preparation(PreparationError::StaleSnapshot)
        );
        assert_eq!(usage.construction_calls(), 0);
        assert_eq!(transport.checks(), 2);
        assert_eq!(current_closure, [false, true]);
        assert_eq!(settled.state().primary, Some(false));
        assert_eq!(settled.history().judgement().work(), 7);
    }

    #[test]
    fn each_transport_boundary_returns_actual_origin_and_partial_current_buffer() {
        for allowance in 0..7 {
            let continuation = Continuation::new(Owner::new([false, true], true));
            let initial = continuation.snapshot();
            let mut old_closure = [false];
            let mut scratch = [true; 4];
            let mut output = [true; 2];
            let settled = settle_primary(
                continuation,
                &initial,
                &mut old_closure,
                &mut scratch,
                &mut output,
            );
            let current = settled.snapshot();
            let mut closure = [false, false];
            let ApplicablePrepareOutcome::Failed {
                settled,
                error,
                usage,
                transport,
            } = settled.prepare_applicable(&current, &mut closure, CURRENT, allowance)
            else {
                panic!("each incomplete transport allowance refuses explicitly");
            };
            assert_eq!(error, ApplicabilityError::Transport);
            assert_eq!(transport.checks(), allowance);
            assert_eq!(usage.evaluation_work(), None);
            assert_eq!(usage.admission_work(), None);
            assert_eq!(
                usage.construction_calls(),
                if allowance < 2 { 0 } else { 4 }
            );
            assert_eq!(closure, [allowance >= 2, false]);
            assert_eq!(settled.state().primary, Some(false));
            assert!(settled.receipt().validate(settled.state()));
            assert_eq!(
                settled.history().preparation_usage().evaluation_work(),
                Some(64)
            );
        }
    }

    #[test]
    fn construction_and_admission_refusals_preserve_usage_and_can_retry() {
        let continuation = Continuation::new(Owner::new([false, true], false));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [true; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        let current = settled.snapshot();
        let mut closure = [false, true];
        let ApplicablePrepareOutcome::Failed {
            settled,
            error,
            usage,
            transport,
        } = settled.prepare_applicable(
            &current,
            &mut closure,
            RoundLimits {
                construction: Limits { work: 0, ..LIMITS },
                ..CURRENT
            },
            7,
        )
        else {
            panic!("rows work is independently bounded");
        };
        assert_eq!(
            error,
            ApplicabilityError::Preparation(PreparationError::Rows(Error::Refused(
                Refusal::Budget(LimitKind::Work)
            )))
        );
        assert_eq!(usage.construction_calls(), 1);
        assert_eq!(transport.checks(), 2);
        assert_eq!(closure, [false, true]);
        let ApplicablePrepareOutcome::Failed {
            settled,
            error,
            usage,
            transport,
        } = settled.prepare_applicable(
            &current,
            &mut closure,
            RoundLimits {
                admission: CatalogLimits { probes: 1, work: 0 },
                ..CURRENT
            },
            7,
        )
        else {
            panic!("current admission still occurs");
        };
        assert_eq!(
            error,
            ApplicabilityError::Preparation(PreparationError::Admission(CatalogError::Refused(
                Refusal::Budget(LimitKind::Work)
            )))
        );
        assert_eq!(usage.construction_calls(), 4);
        assert_eq!(usage.evaluation_work(), None);
        assert_eq!(usage.admission_work(), Some(0));
        assert_eq!(transport.checks(), 7);
        assert_eq!(closure, [true, true]);
        let ApplicablePrepareOutcome::Ready(prepared) =
            settled.prepare_applicable(&current, &mut closure, CURRENT, 7)
        else {
            panic!("explicit retry retains the actually observed owner");
        };
        let (settled, usage, transport, search) = prepared.into_settled();
        assert_eq!(usage.admission_work(), Some(1));
        assert_eq!(transport.checks(), 7);
        assert_eq!((search.attempts(), search.reserved_work()), (0, 0));
        assert_eq!(settled.state().primary, Some(false));
    }

    #[test]
    fn short_runtime_output_refusal_retry_and_consuming_recovery_keep_paid_evidence() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [false, true, true];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output[..2],
        );
        let current = settled.snapshot();
        let mut closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) =
            settled.prepare_applicable(&current, &mut closure, CURRENT, 7)
        else {
            panic!("reuse is licensed");
        };
        let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("current Replica is selected");
        };
        let before = output;
        let ApplicableObservationOutcome::Refused { pending, reason } =
            pending.observe(&mut output[..0])
        else {
            panic!("Replica needs one actual output cell");
        };
        assert_eq!(
            reason,
            RuntimeRefusal::Storage {
                required: 1,
                available: 0
            }
        );
        assert_eq!(output, before);
        assert_eq!(pending.selection().usage().reserved_work(), 9);
        let (settled, preparation, transport, selection) = pending.into_settled();
        assert_eq!(
            settled.state(),
            State {
                primary: Some(false),
                replica: None
            }
        );
        assert_eq!(preparation.evaluation_work(), None);
        assert_eq!(transport.checks(), 7);
        assert_eq!(selection.usage().reserved_work(), 9);
        assert_eq!(settled.history().selection().usage().reserved_work(), 9);
        let mut retry_closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) =
            settled.prepare_applicable(&current, &mut retry_closure, CURRENT, 7)
        else {
            panic!("recovery permits an explicitly paid new search");
        };
        let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("retry checks Replica again");
        };
        let ApplicableObservationOutcome::Refused { pending, .. } =
            pending.observe(&mut output[..0])
        else {
            panic!("short output still refuses");
        };
        let ApplicableObservationOutcome::Observed {
            continuation,
            receipt,
            history,
        } = pending.observe(&mut output[..1])
        else {
            panic!("retry uses returned owner and actual output");
        };
        assert!(receipt.validate(continuation.state()));
        assert_eq!(output, [true, false, true]);
        assert_eq!(history.selection().usage().reserved_work(), 9);
        assert_eq!(history.origin().judgement().work(), 7);
    }

    #[test]
    fn checker_refusal_returns_dirty_scratch_and_recovery_allows_explicit_retry() {
        let continuation = Continuation::new(Owner::new([false, true], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [true; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        let current = settled.snapshot();
        let mut closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) = settled.prepare_applicable(
            &current,
            &mut closure,
            RoundLimits {
                checker: Limits { work: 1, ..LIMITS },
                search_work: 2,
                ..CURRENT
            },
            7,
        ) else {
            panic!("checker refusal follows successful preparation");
        };
        let ApplicableProbeOutcome::Failed {
            settled,
            error,
            preparation,
            transport,
            ..
        } = prepared.step(&mut scratch)
        else {
            panic!("one checker unit is insufficient");
        };
        let SelectionError::Checker { usage, .. } = error else {
            panic!("an actual checker was invoked");
        };
        assert_eq!((usage.attempts(), usage.reserved_work()), (1, 2));
        assert_eq!(preparation.evaluation_work(), None);
        assert_eq!(transport.checks(), 7);
        assert_eq!(scratch[3], true);
        let mut retry_closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) =
            settled.prepare_applicable(&current, &mut retry_closure, CURRENT, 7)
        else {
            panic!("retained origin survives checker refusal");
        };
        let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("dirty scratch supports a fresh complete check");
        };
        assert_eq!(pending.selection().witness().values(), &[false, true]);
    }

    #[test]
    fn ordinary_fresh_prepare_still_refuses_zero_evaluation_allowance() {
        let continuation = Continuation::new(Owner::new([false, true], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [true; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        let current = settled.snapshot();
        let (continuation, history, receipt) = settled.into_continuation();
        let mut closure = [false];
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(&current, &mut closure, &mut scratch, CURRENT)
        else {
            panic!("ordinary fresh preparation continues to evaluate");
        };
        assert_eq!(
            error,
            PreparationError::Evaluation(Refusal::Budget(LimitKind::Work))
        );
        assert_eq!(usage.evaluation_work(), Some(0));
        assert_eq!(usage.admission_work(), None);
        assert_eq!(history.judgement().work(), 7);
        assert!(receipt.validate(continuation.state()));
    }

    #[test]
    fn partial_checker_scratch_write_survives_refusal_and_successful_retry() {
        let continuation = Continuation::new(Owner::new([false, true], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [true; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        let current = settled.snapshot();
        let mut closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) = settled.prepare_applicable(
            &current,
            &mut closure,
            RoundLimits {
                checker: Limits { work: 4, ..LIMITS },
                search_work: 5,
                ..CURRENT
            },
            7,
        ) else {
            panic!("current preparation succeeds before checker work is consumed");
        };
        scratch.fill(true);
        let before = scratch;
        let ApplicableProbeOutcome::Failed {
            settled,
            error,
            preparation,
            transport,
            ..
        } = prepared.step(&mut scratch)
        else {
            panic!("bounded current evaluation refuses before completing the checker");
        };
        assert_ne!(scratch, before);
        assert_eq!(scratch, [false, true, true, true]);
        let SelectionError::Checker {
            index,
            error,
            usage,
        } = error
        else {
            panic!("the actual checker was invoked");
        };
        assert_eq!(index, 0);
        assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
        assert_eq!((usage.attempts(), usage.reserved_work()), (1, 5));
        assert_eq!(preparation.evaluation_work(), None);
        assert_eq!(transport.checks(), 7);
        assert_eq!(settled.state().primary, Some(false));
        assert_eq!(settled.history().judgement().work(), 7);
        let dirty = scratch;
        let mut retry_closure = [false];
        let ApplicablePrepareOutcome::Ready(prepared) =
            settled.prepare_applicable(&current, &mut retry_closure, CURRENT, 7)
        else {
            panic!("explicit retry retains the actual origin and current endpoint");
        };
        assert_eq!(scratch, dirty);
        let ApplicableProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("fresh complete checking accepts dirty scratch");
        };
        assert_eq!(pending.selection().probe().offset, 2);
        assert_eq!(pending.selection().witness().values(), &[false, true]);
        assert_eq!(pending.selection().usage().reserved_work(), 9);
        assert_eq!(pending.current_query().model().valuation(), &[false, false]);
        assert_eq!(pending.origin_judgement().work(), 7);
    }

    #[test]
    fn settlement_requires_actual_success_and_short_primary_retry_retains_origin() {
        let continuation = Continuation::new(Owner::new([true, false], true));
        let initial = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [true; 4];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&initial, &mut closure, &mut scratch, ROUND)
        else {
            panic!("initial preparation succeeds");
        };
        let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("Primary is actually selected");
        };
        let mut output = [false, true, true];
        let SettlementOutcome::Refused { pending, reason } =
            pending.observe_settled(&mut output[..1])
        else {
            panic!("a refusal cannot manufacture a settled observation");
        };
        assert_eq!(
            reason,
            RuntimeRefusal::Storage {
                required: 2,
                available: 1
            }
        );
        assert_eq!(pending.judgement().work(), 7);
        assert_eq!(pending.selection().usage().reserved_work(), 9);
        assert_eq!(output, [false, true, true]);
        let SettlementOutcome::Observed(settled) = pending.observe_settled(&mut output[..2]) else {
            panic!("retry consumes the returned owner for the actual Primary read");
        };
        assert_eq!(
            settled.state(),
            State {
                primary: Some(false),
                replica: None
            }
        );
        assert!(settled.receipt().validate(settled.state()));
        assert_eq!(settled.history().judgement().work(), 7);
        assert_eq!(output, [true, false, true]);
    }

    #[test]
    fn other_actual_observations_refuse_reuse_and_recover_the_fresh_endpoint() {
        let owner = Owner::new([false, true], false);
        let mut output = [true; 2];
        let runtime::Transition::Observed { owner, .. } =
            owner.observe(Observation::Primary, &mut output)
        else {
            panic!("the primitive records actual false Primary");
        };
        let continuation = Continuation::new(owner);
        let snapshot = continuation.snapshot();
        let mut closure = [false];
        let mut scratch = [true; 4];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("ordinary fresh preparation offers remaining Replica");
        };
        let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("fresh Replica selection succeeds");
        };
        let SettlementOutcome::Observed(settled) = pending.observe_settled(&mut output[..1]) else {
            panic!("the second actual observation can be settled");
        };
        let endpoint = settled.snapshot();
        let mut endpoint_closure = [false];
        let ApplicablePrepareOutcome::Failed {
            settled,
            error,
            usage,
            ..
        } = settled.prepare_applicable(&endpoint, &mut endpoint_closure, CURRENT, 7)
        else {
            panic!("actual Replica is outside the opt-in initial-Primary license");
        };
        assert_eq!(error, ApplicabilityError::NotLicensed);
        assert_eq!(usage.construction_calls(), 0);
        let (continuation, history, receipt) = settled.into_continuation();
        assert_eq!(history.action(), Observation::Replica);
        assert!(receipt.validate(continuation.state()));
        let PrepareOutcome::NoOffers {
            judgement, usage, ..
        } = continuation.prepare(&endpoint, &mut endpoint_closure, &mut scratch, ROUND)
        else {
            panic!("fresh both-false preparation retains the local stop");
        };
        assert_eq!(judgement.truth(), Truth::NegationForced);
        assert_eq!(usage.evaluation_work(), Some(64));
    }

    #[test]
    fn short_construction_storage_and_selection_allowance_return_actual_buffers() {
        let continuation = Continuation::new(Owner::new([false, true], true));
        let initial = continuation.snapshot();
        let mut old_closure = [false];
        let mut scratch = [true; 4];
        let mut output = [true; 2];
        let settled = settle_primary(
            continuation,
            &initial,
            &mut old_closure,
            &mut scratch,
            &mut output,
        );
        let current = settled.snapshot();
        let mut closure = [false, true];
        let ApplicablePrepareOutcome::Failed {
            settled,
            error,
            usage,
            transport,
        } = settled.prepare_applicable(&current, &mut closure[..0], CURRENT, 7)
        else {
            panic!("actual current reachability needs its closure cell");
        };
        assert!(matches!(
            error,
            ApplicabilityError::Preparation(PreparationError::Reachability(
                Refusal::Storage { .. }
            ))
        ));
        assert_eq!(usage.construction_calls(), 2);
        assert_eq!(transport.checks(), 2);
        assert_eq!(closure, [false, true]);
        let ApplicablePrepareOutcome::Ready(prepared) = settled.prepare_applicable(
            &current,
            &mut closure,
            RoundLimits {
                search_work: 8,
                ..CURRENT
            },
            7,
        ) else {
            panic!("preparation is independent of the later selection allowance");
        };
        let before = scratch;
        let ApplicableProbeOutcome::Failed {
            settled,
            error,
            preparation,
            transport,
            ..
        } = prepared.step(&mut scratch)
        else {
            panic!("nine reservation units are needed before checking Replica");
        };
        let SelectionError::Refused { usage, .. } = error else {
            panic!("insufficient selection work refuses before checker invocation");
        };
        assert_eq!((usage.attempts(), usage.reserved_work()), (0, 0));
        assert_eq!(scratch, before);
        assert_eq!(preparation.admission_work(), Some(1));
        assert_eq!(preparation.evaluation_work(), None);
        assert_eq!(transport.checks(), 7);
        assert_eq!(settled.state().primary, Some(false));
    }

    #[test]
    fn equal_actual_trace_retains_current_services_and_avoids_only_one_evaluation() {
        let mut scratch = [true; 4];
        let mut fresh_output = [true; 3];
        let fresh = Continuation::new(Owner::new([true, false], true));
        let fresh_initial = fresh.snapshot();
        let mut fresh_origin_closure = [false];
        let fresh_settled = settle_primary(
            fresh,
            &fresh_initial,
            &mut fresh_origin_closure,
            &mut scratch,
            &mut fresh_output[..2],
        );
        let fresh_current = fresh_settled.snapshot();
        let (fresh, fresh_origin, fresh_receipt) = fresh_settled.into_continuation();
        let mut fresh_current_closure = [false];
        let current_limits = RoundLimits {
            evaluation: LIMITS,
            ..CURRENT
        };
        let PrepareOutcome::Ready(fresh_prepared) = fresh.prepare(
            &fresh_current,
            &mut fresh_current_closure,
            &mut scratch,
            current_limits,
        ) else {
            panic!("the conservative baseline evaluates the same current service");
        };
        let fresh_preparation = fresh_prepared.preparation_usage();
        let fresh_current_work = fresh_prepared.judgement().work();
        let ProbeOutcome::Selected(fresh_pending) = fresh_prepared.step(&mut scratch) else {
            panic!("baseline checks current Replica");
        };
        let continuation::ObservationOutcome::Observed {
            continuation: fresh_endpoint,
            receipt: fresh_replica_receipt,
            history: fresh_history,
        } = fresh_pending.observe(&mut fresh_output[..1])
        else {
            panic!("baseline observes actual Replica");
        };

        let reused = Continuation::new(Owner::new([true, false], true));
        let reused_initial = reused.snapshot();
        let mut reused_origin_closure = [false];
        let mut reused_output = [true; 3];
        let reused_settled = settle_primary(
            reused,
            &reused_initial,
            &mut reused_origin_closure,
            &mut scratch,
            &mut reused_output[..2],
        );
        let reused_current = reused_settled.snapshot();
        let mut reused_current_closure = [false];
        let ApplicablePrepareOutcome::Ready(reused_prepared) = reused_settled.prepare_applicable(
            &reused_current,
            &mut reused_current_closure,
            current_limits,
            7,
        ) else {
            panic!("reuse admits and checks the same current service");
        };
        let reused_preparation = reused_prepared.preparation_usage();
        let ApplicableProbeOutcome::Selected(reused_pending) = reused_prepared.step(&mut scratch)
        else {
            panic!("reuse freshly checks current Replica");
        };
        let ApplicableObservationOutcome::Observed {
            continuation: reused_endpoint,
            receipt: reused_replica_receipt,
            history: reused_history,
        } = reused_pending.observe(&mut reused_output[..1])
        else {
            panic!("reuse observes actual Replica");
        };

        assert_eq!(fresh_endpoint.state(), reused_endpoint.state());
        assert_eq!(fresh_output, reused_output);
        assert_eq!(
            fresh_origin.judgement().work(),
            reused_history.origin().judgement().work()
        );
        assert!(fresh_receipt.validate(fresh_origin.returned_state()));
        assert!(fresh_replica_receipt.validate(fresh_endpoint.state()));
        assert!(reused_replica_receipt.validate(reused_endpoint.state()));
        assert_eq!(fresh_current_work, 7);
        assert_eq!(fresh_preparation.evaluation_work(), Some(64));
        assert_eq!(reused_preparation.evaluation_work(), None);
        assert_eq!(
            fresh_preparation.construction_calls(),
            reused_preparation.construction_calls()
        );
        assert_eq!(
            fresh_preparation.construction_work(),
            reused_preparation.construction_work()
        );
        assert_eq!(
            fresh_preparation.admission_work(),
            reused_preparation.admission_work()
        );
        assert_eq!(
            fresh_history.selection().probe().offset,
            reused_history.selection().probe().offset
        );
        assert_eq!(
            fresh_history.selection().witness().values(),
            reused_history.selection().witness().values()
        );
        assert_eq!(
            fresh_history.selection().usage().reserved_work(),
            reused_history.selection().usage().reserved_work()
        );
        assert_eq!(reused_history.transport_usage().checks(), 7);
    }
}
