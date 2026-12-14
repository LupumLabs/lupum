use super::recorded_rows::{Pending, PreparationError, Prepared, RoundLimits};
use super::recorded_rows_runtime::{
    Inspect, InspectionError, InspectionRejection, RuntimeRefusal, SourceError, Transition,
};
use super::{
    Continuation, Observation, ObservationOutcome, Owner, Plan, PrepareOutcome, ProbeOutcome,
    ROUND, Source,
};
use intuit::{Error, LimitKind, Refusal, Truth};
use intuitif::{CatalogError, SelectionError};

fn ready<'m>(
    continuation: Continuation,
    snapshot: &'m super::recorded_rows::Snapshot,
    closure: &'m mut [bool],
    scratch: &mut [bool],
    limits: RoundLimits,
) -> Prepared<'m> {
    let PrepareOutcome::Ready(value) = continuation.prepare(snapshot, closure, scratch, limits)
    else {
        panic!("ready");
    };
    value
}

fn select<'m>(mut prepared: Prepared<'m>, scratch: &mut [bool]) -> Pending<'m> {
    loop {
        match prepared.step(scratch) {
            ProbeOutcome::Continue(next) => prepared = next,
            ProbeOutcome::Selected(value) => return value,
            other => panic!("selection: {other:?}"),
        }
    }
}

// Independent queue search over the input source and an oracle prefix record.
// This never invokes the adapter's relaxation or Intuit's closure computation.
fn oracle_reachable(
    lengths: [usize; 3],
    slots: [Option<usize>; 6],
    counts: [usize; 3],
) -> [bool; 3] {
    let mut reached = [true, false, false];
    let mut queue = std::collections::VecDeque::from([0]);
    while let Some(source) = queue.pop_front() {
        for slot in 0..counts[source].min(lengths[source]) {
            if let Some(target) = slots[source * 2 + slot] {
                if !reached[target] {
                    reached[target] = true;
                    queue.push_back(target);
                }
            }
        }
    }
    reached
}

#[test]
fn every_two_slot_source_and_valuation_agrees_with_an_independent_finite_oracle() {
    let lengths = [2; 3];
    let mut admitted = 0;
    for encoded in 0usize..4096 {
        let mut remaining = encoded;
        let mut slots = [None; 6];
        for slot in &mut slots {
            let digit = remaining % 4;
            remaining /= 4;
            *slot = (digit != 0).then_some(digit.saturating_sub(1));
        }
        for valuation in 0usize..8 {
            let values = [valuation & 1 != 0, valuation & 2 != 0, valuation & 4 != 0];
            let persistent = (0..3).all(|source| {
                (0..2).all(|slot| {
                    slots[source * 2 + slot].is_none_or(|target| !values[source] || values[target])
                })
            });
            let checked = Source::new(lengths, slots, values);
            assert_eq!(checked.is_ok(), persistent);
            let Ok(source) = checked else {
                continue;
            };
            admitted += 1;
            let full = oracle_reachable(lengths, slots, lengths);
            let full_positive = (0..3).any(|world| full[world] && values[world]);
            let mut continuation = Continuation::new(Owner::new(source));
            let mut counts = [0; 3];
            let mut ended = [false; 3];
            let mut calls = 0;
            let mut scratch = [encoded & 1 != 0; 4];
            loop {
                let reached = oracle_reachable(lengths, slots, counts);
                let snapshot = continuation.snapshot(Plan::optimistic());
                assert_eq!(snapshot.reachable(), &reached);
                assert_eq!(snapshot.record().cursors(), counts);
                assert_eq!(snapshot.record().exhausted(), ended);
                let mut cursor = 0;
                for (world, count) in counts.into_iter().enumerate() {
                    assert_eq!(
                        &snapshot.entries()[cursor..cursor + count],
                        &slots[world * 2..world * 2 + count]
                    );
                    cursor += count;
                    assert_eq!(snapshot.prefixes()[world].end, cursor);
                    assert_eq!(snapshot.prefixes()[world].exhausted, ended[world]);
                }
                let mut closure = [true; 10];
                match continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND) {
                    PrepareOutcome::Ready(prepared) => {
                        assert!(!(0..3).any(|world| reached[world] && values[world]));
                        let pending = select(prepared, &mut scratch);
                        let world = (0..3)
                            .find(|world| reached[*world] && !ended[*world])
                            .unwrap();
                        assert_eq!(
                            pending.action(),
                            Inspect {
                                source: world,
                                next_slot: counts[world]
                            }
                        );
                        assert!(core::ptr::eq(
                            pending.selection().probe(),
                            &snapshot.probes()[0]
                        ));
                        let expected = if counts[world] == lengths[world] {
                            ended[world] = true;
                            Observation::End
                        } else {
                            let value = slots[world * 2 + counts[world]];
                            counts[world] += 1;
                            match value {
                                Some(target) => Observation::Step { target },
                                None => Observation::Disabled,
                            }
                        };
                        let mut output = [Observation::End, Observation::Step { target: 99 }];
                        let ObservationOutcome::Observed {
                            continuation: returned,
                            receipt,
                            ..
                        } = pending.observe(&mut output, 1)
                        else {
                            panic!("actual inspection");
                        };
                        assert_eq!(receipt.observation(), expected);
                        assert_eq!(output, [expected, Observation::Step { target: 99 }]);
                        calls += 1;
                        assert_eq!(returned.remaining_inspections() + calls, 9);
                        assert!(calls <= 9);
                        continuation = returned;
                    }
                    PrepareOutcome::Reached(value) => {
                        assert!(full_positive);
                        let target = value.target_judgement().query().world();
                        assert!(reached[target] && values[target]);
                        assert!(value.target_judgement().is_forced());
                        assert_eq!(
                            value.target_judgement().query().model().valuation()[0],
                            values[0]
                        );
                        break;
                    }
                    PrepareOutcome::CompleteAbsent(value) => {
                        assert!(!full_positive);
                        assert!((0..3).all(|world| !reached[world] || ended[world]));
                        assert_eq!(value.judgement().truth(), Truth::NegationForced);
                        assert_eq!(value.cone().world(), 0);
                        assert_eq!(
                            value.cone().reachability().rows().entries(),
                            snapshot.entries()
                        );
                        break;
                    }
                    other => {
                        panic!("optimistic finite policy must progress or conclude: {other:?}")
                    }
                }
                assert!(closure[9]);
                assert_eq!(scratch[3], encoded & 1 != 0);
            }
        }
    }
    assert!(admitted > 10_000);
}

#[test]
fn source_admission_checks_late_targets_lengths_and_persistence() {
    assert!(matches!(
        Source::new([0, 0, 3], [None; 6], [false; 3]),
        Err(SourceError::RowLength {
            source: 2,
            length: 3
        })
    ));
    assert!(matches!(
        Source::new(
            [0, 0, 2],
            [None, None, None, None, None, Some(3)],
            [false; 3]
        ),
        Err(SourceError::Target {
            source: 2,
            slot: 1,
            target: 3
        })
    ));
    assert!(matches!(
        Source::new(
            [0, 0, 2],
            [None, None, None, None, None, Some(0)],
            [false, false, true]
        ),
        Err(SourceError::NonPersistent {
            source: 2,
            slot: 1,
            target: 0
        })
    ));
    // Inactive storage stays exact data without becoming an enumeration slot.
    assert!(Source::new([0; 3], [Some(99); 6], [false; 3]).is_ok());
}

#[test]
fn absence_needs_actual_end_for_each_reachable_row_and_ignores_unreachable_truth() {
    let source = Source::new(
        [1, 0, 0],
        [Some(1), None, None, None, None, None],
        [false, false, true],
    )
    .unwrap();
    let mut continuation = Continuation::new(Owner::new(source));
    let mut scratch = [false; 4];
    for expected in [
        Observation::Step { target: 1 },
        Observation::End,
        Observation::End,
    ] {
        let snapshot = continuation.snapshot(Plan::optimistic());
        let mut closure = [false; 10];
        let pending = select(
            ready(continuation, &snapshot, &mut closure, &mut scratch, ROUND),
            &mut scratch,
        );
        let ObservationOutcome::Observed {
            continuation: returned,
            receipt,
            ..
        } = pending.observe(&mut [Observation::Disabled], 1)
        else {
            panic!("inspection");
        };
        assert_eq!(receipt.observation(), expected);
        continuation = returned;
    }
    let snapshot = continuation.snapshot(Plan::optimistic());
    assert_eq!(snapshot.record().exhausted(), [true, true, false]);
    let mut closure = [false; 10];
    let PrepareOutcome::CompleteAbsent(value) =
        continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
    else {
        panic!("complete relative absence");
    };
    assert_eq!(value.judgement().truth(), Truth::NegationForced);
    assert_eq!(
        value.cone().reachability().rows().prefixes(),
        snapshot.prefixes()
    );
    assert_eq!(
        value.cone().reachability().frame().accessible(0, 2),
        Some(false)
    );
    assert_eq!(value.usage().admission_work(), None);
    let (continuation, _) = value.into_continuation();
    assert_eq!(continuation.remaining_inspections(), 1);
}

#[test]
fn final_false_profile_and_disabled_policy_stop_locally_with_open_rows() {
    let source = Source::new([0; 3], [None; 6], [false; 3]).unwrap();
    let continuation = Continuation::new(Owner::new(source));
    let plan = Plan {
        enabled: [true; 3],
        proposed: [false; 3],
    };
    let snapshot = continuation.snapshot(plan);
    let mut closure = [false; 10];
    let mut scratch = [true; 4];
    let prepared = ready(continuation, &snapshot, &mut closure, &mut scratch, ROUND);
    let ProbeOutcome::NoMatch {
        continuation,
        judgement,
        usage,
        ..
    } = prepared.step(&mut scratch)
    else {
        panic!("last false proposal");
    };
    assert_eq!((usage.attempts(), usage.reserved_work()), (1, 9));
    assert_eq!(judgement.truth(), Truth::NegationForced);
    assert_eq!(continuation.record().exhausted(), [false; 3]);
    let omitted = continuation.snapshot(Plan {
        enabled: [false; 3],
        proposed: [true; 3],
    });
    let mut other_closure = [false; 10];
    let PrepareOutcome::NoOffers {
        continuation,
        usage,
        ..
    } = continuation.prepare(&omitted, &mut other_closure, &mut scratch, ROUND)
    else {
        panic!("local no offers");
    };
    assert_eq!(usage.admission_work(), None);
    assert_eq!(continuation.remaining_inspections(), 3);
    assert_eq!(continuation.record().exhausted(), [false; 3]);
}

#[test]
fn stale_snapshots_reject_disabled_and_end_records_despite_equal_valuation_and_reachability() {
    for lengths in [[1, 0, 0], [0; 3]] {
        let source = Source::new(lengths, [None; 6], [false; 3]).unwrap();
        let continuation = Continuation::new(Owner::new(source));
        let old = continuation.snapshot(Plan::optimistic());
        let mut closure = [false; 10];
        let mut scratch = [true; 4];
        let pending = select(
            ready(continuation, &old, &mut closure, &mut scratch, ROUND),
            &mut scratch,
        );
        let ObservationOutcome::Observed { continuation, .. } =
            pending.observe(&mut [Observation::Step { target: 99 }], 1)
        else {
            panic!("changed record");
        };
        let current = continuation.snapshot(Plan::optimistic());
        assert_eq!(old.values(), current.values());
        assert_eq!(old.reachable(), current.reachable());
        let mut retry_closure = [false; 10];
        let before = scratch;
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(&old, &mut retry_closure, &mut scratch, ROUND)
        else {
            panic!("stale");
        };
        assert_eq!(error, PreparationError::StaleSnapshot);
        assert_eq!(usage.construction_calls(), 0);
        assert_eq!(scratch, before);
        assert_eq!(retry_closure, [false; 10]);
        assert!(continuation.record().agrees(current.record()));
    }
}

#[test]
fn snapshot_agreement_pins_inactive_source_tails_and_valuation() {
    let source = Source::new([0; 3], [None; 6], [false; 3]).unwrap();
    let snapshot = Continuation::new(Owner::new(source)).snapshot(Plan::optimistic());
    for source in [
        Source::new([0; 3], [Some(99); 6], [false; 3]).unwrap(),
        Source::new([0; 3], [None; 6], [false, false, true]).unwrap(),
    ] {
        let continuation = Continuation::new(Owner::new(source));
        let mut closure = [true; 10];
        let mut scratch = [true; 4];
        let PrepareOutcome::Failed { error, usage, .. } =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("all source inputs bound");
        };
        assert_eq!(error, PreparationError::StaleSnapshot);
        assert_eq!(usage.construction_calls(), 0);
        assert_eq!(closure, [true; 10]);
        assert_eq!(scratch, [true; 4]);
    }
}

#[test]
fn runtime_work_capacity_retries_and_pending_recovery_preserve_exact_buffers_and_paid_evidence() {
    let source = Source::new([1, 0, 0], [None; 6], [false; 3]).unwrap();
    let continuation = Continuation::new(Owner::new(source));
    let snapshot = continuation.snapshot(Plan::optimistic());
    let mut closure = [false; 10];
    let mut scratch = [false; 4];
    let pending = select(
        ready(continuation, &snapshot, &mut closure, &mut scratch, ROUND),
        &mut scratch,
    );
    let original = pending.action();
    let mut output = [Observation::Step { target: 99 }; 2];
    let pointer = output.as_ptr();
    let ObservationOutcome::Failed { pending, error } = pending.observe(&mut output, 0) else {
        panic!("work refusal");
    };
    assert_eq!(error, InspectionError::Refused(RuntimeRefusal::Work));
    assert_eq!(output, [Observation::Step { target: 99 }; 2]);
    let ObservationOutcome::Failed { pending, error } = pending.observe(&mut output[..0], 1) else {
        panic!("capacity refusal");
    };
    assert_eq!(
        error,
        InspectionError::Refused(RuntimeRefusal::Storage {
            required: 1,
            available: 0
        })
    );
    assert_eq!(pending.action(), original);
    assert_eq!(pending.selection().usage().reserved_work(), 9);
    let (continuation, preparation, historical) = pending.into_continuation();
    assert_eq!(preparation.construction_calls(), 4);
    assert_eq!(historical.usage().attempts(), 1);
    assert_eq!(continuation.remaining_inspections(), 4);
    let Transition::Observed { owner, receipt } =
        continuation.into_owner().inspect(original, &mut output, 1)
    else {
        panic!("reuse returned owner and actual buffer");
    };
    assert_eq!(output.as_ptr(), pointer);
    assert_eq!(
        output,
        [Observation::Disabled, Observation::Step { target: 99 }]
    );
    assert!(receipt.validates(&owner));
    assert_eq!(owner.remaining_inspections(), 3);
    assert_eq!(historical.witness().values(), &[true]);
    assert_eq!(
        historical.witness().subject().query().model().valuation(),
        &[false; 3]
    );
}

#[test]
fn owner_rejects_invalid_and_replayed_slot_requests_before_any_writes() {
    let source = Source::new([0; 3], [None; 6], [false; 3]).unwrap();
    let mut owner = Owner::new(source);
    let mut output = [Observation::Step { target: 99 }; 2];
    for (action, expected) in [
        (
            Inspect {
                source: 3,
                next_slot: 0,
            },
            InspectionRejection::Source { source: 3 },
        ),
        (
            Inspect {
                source: 0,
                next_slot: 1,
            },
            InspectionRejection::Cursor {
                source: 0,
                expected: 0,
                supplied: 1,
            },
        ),
    ] {
        let Transition::Failed {
            owner: returned,
            error,
        } = owner.inspect(action, &mut output, 1)
        else {
            panic!("rejection");
        };
        assert_eq!(error, InspectionError::Rejected(expected));
        assert_eq!(output, [Observation::Step { target: 99 }; 2]);
        assert_eq!(returned.remaining_inspections(), 3);
        owner = returned;
    }
    let action = Inspect {
        source: 0,
        next_slot: 0,
    };
    let Transition::Observed { owner, .. } = owner.inspect(action, &mut output, 1) else {
        panic!("actual End");
    };
    let before = output;
    let Transition::Failed { owner, error } = owner.inspect(action, &mut output, 1) else {
        panic!("cannot replay End");
    };
    assert_eq!(
        error,
        InspectionError::Rejected(InspectionRejection::Ended { source: 0 })
    );
    assert_eq!(owner.remaining_inspections(), 2);
    assert_eq!(output, before);
}

#[test]
fn preparation_refusals_retain_phase_usage_and_actual_dirty_buffers_for_retry() {
    let cases = [
        (
            RoundLimits {
                construction: intuit::Limits {
                    work: 0,
                    ..ROUND.construction
                },
                ..ROUND
            },
            1,
            PreparationError::Rows(Error::Refused(Refusal::Budget(LimitKind::Work))),
        ),
        (
            RoundLimits {
                construction: intuit::Limits {
                    work: 3,
                    ..ROUND.construction
                },
                ..ROUND
            },
            2,
            PreparationError::Reachability(Refusal::Budget(LimitKind::Work)),
        ),
        (
            RoundLimits {
                construction: intuit::Limits {
                    atoms: 0,
                    ..ROUND.construction
                },
                ..ROUND
            },
            3,
            PreparationError::Valuation(Error::Refused(Refusal::Budget(LimitKind::Atoms))),
        ),
        (
            RoundLimits {
                construction: intuit::Limits {
                    nodes: 0,
                    ..ROUND.construction
                },
                ..ROUND
            },
            4,
            PreparationError::Formula(Error::Refused(Refusal::Budget(LimitKind::Nodes))),
        ),
        (
            RoundLimits {
                evaluation: intuit::Limits {
                    work: 2,
                    ..ROUND.evaluation
                },
                ..ROUND
            },
            4,
            PreparationError::Evaluation(Refusal::Budget(LimitKind::Work)),
        ),
        (
            RoundLimits {
                closure: intuit::Limits {
                    work: 0,
                    ..ROUND.closure
                },
                ..ROUND
            },
            4,
            PreparationError::Closure(Error::Refused(Refusal::Budget(LimitKind::Work))),
        ),
        (
            RoundLimits {
                admission: intuitif::CatalogLimits { probes: 0, work: 3 },
                ..ROUND
            },
            4,
            PreparationError::Admission(CatalogError::ProbeLimit {
                offered: 1,
                maximum: 0,
            }),
        ),
        (
            RoundLimits {
                admission: intuitif::CatalogLimits { probes: 3, work: 0 },
                ..ROUND
            },
            4,
            PreparationError::Admission(CatalogError::Refused(Refusal::Budget(LimitKind::Work))),
        ),
    ];
    for (limits, calls, expected) in cases {
        let source = Source::new([1, 0, 0], [None; 6], [false; 3]).unwrap();
        let continuation = Continuation::new(Owner::new(source));
        let snapshot = continuation.snapshot(Plan::optimistic());
        let mut closure = [false; 10];
        closure[9] = true;
        let closure_pointer = closure.as_ptr();
        let mut scratch = [true; 4];
        let scratch_pointer = scratch.as_ptr();
        let PrepareOutcome::Failed {
            continuation,
            error,
            usage,
        } = continuation.prepare(&snapshot, &mut closure, &mut scratch, limits)
        else {
            panic!("phase refusal");
        };
        assert_eq!(error, expected);
        assert_eq!(usage.construction_calls(), calls);
        assert!(closure[9]);
        assert!(scratch[3]);
        if calls == 1 {
            assert_eq!(
                closure,
                [
                    false, false, false, false, false, false, false, false, false, true
                ]
            );
        }
        if calls == 2 {
            assert_eq!(closure[..9], [false; 9]);
        }
        if matches!(error, PreparationError::Evaluation(_)) {
            assert_eq!(scratch, [false, true, true, true]);
        }
        let prepared = ready(continuation, &snapshot, &mut closure, &mut scratch, ROUND);
        let (continuation, fresh, search) = prepared.into_continuation();
        assert_eq!(fresh.construction_calls(), 4);
        assert_eq!(search.attempts(), 0);
        assert_eq!(continuation.remaining_inspections(), 4);
        assert_eq!(closure.as_ptr(), closure_pointer);
        assert_eq!(scratch.as_ptr(), scratch_pointer);
    }
}

#[test]
fn checker_and_search_refusals_preserve_owner_and_reservations_with_same_scratch_retry() {
    for checker in [false, true] {
        let source = Source::new([0; 3], [None; 6], [false; 3]).unwrap();
        let continuation = Continuation::new(Owner::new(source));
        let snapshot = continuation.snapshot(if checker {
            Plan {
                enabled: [true; 3],
                proposed: [false; 3],
            }
        } else {
            Plan::optimistic()
        });
        let mut closure = [false; 10];
        let mut scratch = [false, false, false, true];
        let pointer = scratch.as_ptr();
        let limits = if checker {
            RoundLimits {
                checker: intuit::Limits {
                    work: 3,
                    ..ROUND.checker
                },
                ..ROUND
            }
        } else {
            RoundLimits {
                search_work: 0,
                ..ROUND
            }
        };
        let prepared = ready(continuation, &snapshot, &mut closure, &mut scratch, limits);
        if checker {
            scratch[0] = true;
        }
        let ProbeOutcome::Failed {
            continuation,
            preparation,
            error,
            ..
        } = prepared.step(&mut scratch)
        else {
            panic!("search failure");
        };
        assert_eq!(preparation.construction_calls(), 4);
        match error {
            SelectionError::Refused { next, usage, .. } => {
                assert!(!checker);
                assert_eq!(next, 0);
                assert_eq!((usage.attempts(), usage.reserved_work()), (0, 0));
                assert!(!scratch[0]);
            }
            SelectionError::Checker {
                index,
                usage,
                error,
            } => {
                assert!(checker);
                assert_eq!(index, 0);
                assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
                assert_eq!((usage.attempts(), usage.reserved_work()), (1, 4));
                assert!(!scratch[0]);
            }
        }
        let current = continuation.snapshot(Plan::optimistic());
        let prepared = ready(continuation, &current, &mut closure, &mut scratch, ROUND);
        let pending = select(prepared, &mut scratch);
        assert_eq!(scratch.as_ptr(), pointer);
        assert_eq!(pending.selection().usage().reserved_work(), 9);
        assert_eq!(pending.selection().witness().work(), 3);
        assert!(scratch[3]);
    }
}

#[test]
fn continue_rebases_the_last_offer_to_its_exact_open_source_and_slot() {
    let source = Source::new(
        [1, 0, 0],
        [Some(1), None, None, None, None, None],
        [false; 3],
    )
    .unwrap();
    let mut output = [Observation::Disabled, Observation::Step { target: 99 }];
    let Transition::Observed { owner, .. } = Owner::new(source).inspect(
        Inspect {
            source: 0,
            next_slot: 0,
        },
        &mut output,
        1,
    ) else {
        panic!("recorded root edge");
    };
    let continuation = Continuation::new(owner);
    let snapshot = continuation.snapshot(Plan {
        enabled: [true; 3],
        proposed: [false, true, false],
    });
    assert_eq!(snapshot.actions().len(), 2);
    let mut closure = [true; 10];
    let mut scratch = [true; 4];
    let prepared = ready(continuation, &snapshot, &mut closure, &mut scratch, ROUND);
    let ProbeOutcome::Continue(prepared) = prepared.step(&mut scratch) else {
        panic!("first false profile cannot realize the positive goal");
    };
    assert_eq!(prepared.search_usage().attempts(), 1);
    let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("last optimistic offer is compatible");
    };
    assert_eq!(pending.selection().index(), 1);
    assert_eq!(
        pending.action(),
        Inspect {
            source: 1,
            next_slot: 0
        }
    );
    assert_eq!(pending.selection().usage().attempts(), 2);
    let ObservationOutcome::Observed {
        continuation,
        receipt,
        history,
    } = pending.observe(&mut output, 1)
    else {
        panic!("actual row-one End");
    };
    assert_eq!(receipt.action().source, 1);
    assert_eq!(receipt.observation(), Observation::End);
    assert_eq!(continuation.record().exhausted(), [false, true, false]);
    assert_eq!(history.selection().index(), 1);
    assert_eq!(output, [Observation::End, Observation::Step { target: 99 }]);
}

#[test]
fn disabled_false_target_and_actual_end_precede_a_reachable_true_target() {
    let source = Source::new(
        [2, 1, 0],
        [None, Some(1), Some(2), None, None, None],
        [false, false, true],
    )
    .unwrap();
    let mut continuation = Continuation::new(Owner::new(source));
    let mut scratch = [true; 4];
    let mut output = [Observation::Disabled, Observation::Step { target: 99 }];
    for expected in [
        Observation::Disabled,
        Observation::Step { target: 1 },
        Observation::End,
        Observation::Step { target: 2 },
    ] {
        let snapshot = continuation.snapshot(Plan::optimistic());
        let rank = continuation.remaining_inspections();
        let mut closure = [false; 10];
        let PrepareOutcome::Ready(prepared) =
            continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
        else {
            panic!("ready");
        };
        let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
            panic!("selected");
        };
        assert_eq!(pending.selection().witness().values(), &[true]);
        let ObservationOutcome::Observed {
            continuation: returned,
            receipt,
            history,
        } = pending.observe(&mut output, 1)
        else {
            panic!("observed");
        };
        assert_eq!(receipt.observation(), expected);
        assert_eq!(output, [expected, Observation::Step { target: 99 }]);
        assert_eq!(returned.remaining_inspections() + 1, rank);
        assert!(receipt.after().agrees(returned.record()));
        assert!(history.snapshot().record().agrees(snapshot.record()));
        continuation = returned;
    }
    let snapshot = continuation.snapshot(Plan::optimistic());
    let mut closure = [false; 10];
    let PrepareOutcome::Reached(reached) =
        continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND)
    else {
        panic!("reached");
    };
    assert_eq!(reached.target_judgement().query().world(), 2);
    assert!(reached.target_judgement().is_forced());
    assert!(!reached.target_judgement().query().model().valuation()[0]);
    assert_eq!(
        reached
            .target_judgement()
            .query()
            .model()
            .frame()
            .accessible(0, 2),
        Some(true)
    );
}
