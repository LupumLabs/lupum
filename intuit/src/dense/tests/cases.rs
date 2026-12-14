use super::*;

#[test]
fn conclusion_retains_claim_certificate_and_separate_work() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [
            Some(DenseExclusion {
                implication: 1,
                rank: 1,
            }),
            None,
        ];
        let reasons = [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion];
        let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
        let checked = certificate
            .validate_exclusions(&mut [false; 2], UNLIMITED)
            .unwrap()
            .unwrap();
        let mut reconstruction = [false, false, true];
        let mut scratch = [false, false, true];
        let result = checked
            .validate_cases(
                DenseClaim::Forced,
                &mut reconstruction,
                &mut scratch,
                UNLIMITED,
            )
            .unwrap()
            .unwrap();
        assert_eq!(result.claim(), DenseClaim::Forced);
        assert_eq!(result.claim().claim(), crate::Claim::Forced);
        assert_eq!(DenseClaim::NotForced.claim(), crate::Claim::NotForced);
        assert_eq!(result.work(), 16);
        assert_eq!(result.exclusions().work(), checked.work());
        assert!(core::ptr::eq(
            result.exclusions().certificate().reasons(),
            &reasons
        ));
        assert!(core::ptr::eq(
            result.exclusions().certificate().exclusions(),
            &entries
        ));
        assert!(reconstruction[2] && scratch[2]);
        reconstruction.fill(false);
        scratch.fill(false);
        assert_eq!(result.claim(), DenseClaim::Forced);
        assert!(
            checked
                .validate_cases(
                    DenseClaim::NotForced,
                    &mut reconstruction,
                    &mut scratch,
                    UNLIMITED
                )
                .unwrap()
                .is_none()
        );
        assert_eq!(
            checked
                .validate_cases(
                    DenseClaim::Forced,
                    &mut reconstruction,
                    &mut scratch,
                    Limits {
                        work: 15,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            Refusal::Budget(LimitKind::Work)
        );
    });
}

#[test]
fn an_omitted_exclusion_cannot_justify_an_assignment() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [None; 2];
        for reasons in [
            [DenseReason::Conclusion; 2],
            [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion],
        ] {
            let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
            let checked = certificate
                .validate_exclusions(&mut [false; 2], UNLIMITED)
                .unwrap()
                .unwrap();
            for claim in [DenseClaim::Forced, DenseClaim::NotForced] {
                assert!(
                    checked
                        .validate_cases(claim, &mut [false; 2], &mut [false; 2], UNLIMITED)
                        .unwrap()
                        .is_none()
                );
            }
        }
    });
}

#[test]
fn invalid_local_and_excluded_require_different_evidence() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let entries = [
                None,
                Some(DenseExclusion {
                    implication: 2,
                    rank: 1,
                }),
            ];
            for proposed in [
                DenseReason::InvalidLocal { world: 0 },
                DenseReason::Excluded { world: 0 },
            ] {
                let reasons = [DenseReason::Conclusion, proposed];
                let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
                let checked = certificate
                    .validate_exclusions(&mut [false; 3], UNLIMITED)
                    .unwrap()
                    .unwrap();
                let result = checked
                    .validate_cases(
                        DenseClaim::NotForced,
                        &mut [false; 3],
                        &mut [false; 3],
                        UNLIMITED,
                    )
                    .unwrap();
                match proposed {
                    DenseReason::InvalidLocal { .. } => assert_eq!(result.unwrap().work(), 23),
                    DenseReason::Excluded { .. } => assert!(result.is_none()),
                    _ => unreachable!(),
                }
            }
        },
    );
}

fn with_chain(check: impl FnOnce(FrontierQuery<'_, '_, '_>)) {
    let prefixes = [
        RowPrefix {
            end: 3,
            exhausted: false,
        },
        RowPrefix {
            end: 4,
            exhausted: false,
        },
        RowPrefix {
            end: 4,
            exhausted: false,
        },
    ];
    let entries = [None, Some(1), Some(1), Some(2)];
    let rows = Rows::new(&prefixes, &entries, UNLIMITED).unwrap();
    let mut accessibility = [false; 9];
    let closure = rows.reachability(&mut accessibility, UNLIMITED).unwrap();
    let observation = closure.with_valuation(0, &[], UNLIMITED).unwrap();
    let nodes = [Node::Top, Node::Imp(0, 0), Node::Top];
    let formula = Formula::new(0, &nodes, UNLIMITED).unwrap();
    check(observation.frontier_query(formula, 0).unwrap());
}

#[test]
fn nonpersistence_requires_an_immediate_recorded_edge() {
    with_chain(|subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [None; 2];
        assert!(subject.query().model().frame().relates(0, 2));
        for target in [1, 2] {
            let mut reasons = [DenseReason::Conclusion; 8];
            reasons[1] = DenseReason::Nonpersistent { source: 0, target };
            let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
            let checked = certificate
                .validate_exclusions(&mut [false; 3], UNLIMITED)
                .unwrap()
                .unwrap();
            let result = checked
                .validate_cases(
                    DenseClaim::Forced,
                    &mut [false; 9],
                    &mut [false; 3],
                    UNLIMITED,
                )
                .unwrap();
            assert_eq!(result.is_some(), target == 1);
            if let Some(conclusion) = result {
                assert_eq!(conclusion.work(), 8 * 13 + 2 + 2 * 3);
            }
        }
    });
}

#[test]
fn both_scratch_capacities_precede_writes_and_work() {
    with_subject(&[Node::Top], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let certificate = layout
            .certificate(&[None], &[DenseReason::Conclusion], UNLIMITED)
            .unwrap();
        let checked = certificate
            .validate_exclusions(&mut [], UNLIMITED)
            .unwrap()
            .unwrap();
        let limits = Limits {
            work: 0,
            ..UNLIMITED
        };
        let mut reconstruction = [false, true];
        assert_eq!(
            checked
                .validate_cases(DenseClaim::Forced, &mut [], &mut [], limits)
                .unwrap_err(),
            Refusal::Storage {
                required: 1,
                available: 0
            }
        );
        assert_eq!(
            checked
                .validate_cases(DenseClaim::Forced, &mut reconstruction, &mut [], limits)
                .unwrap_err(),
            Refusal::Storage {
                required: 1,
                available: 0
            }
        );
        assert_eq!(reconstruction, [false, true]);
        let mut scratch = [false, true];
        assert_eq!(
            checked
                .validate_cases(
                    DenseClaim::Forced,
                    &mut reconstruction,
                    &mut scratch,
                    limits
                )
                .unwrap_err(),
            Refusal::Budget(LimitKind::Work)
        );
        assert_eq!(reconstruction, [false, true]);
        assert_eq!(scratch, [false, true]);
        let limits = Limits { cells: 0, ..limits };
        assert!(matches!(
            checked.validate_cases(DenseClaim::Forced, &mut [], &mut [], limits),
            Err(Refusal::Budget(LimitKind::Cells))
        ));
    });
}

#[test]
fn interrupted_case_validation_can_retry_from_partial_scratch() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [
            Some(DenseExclusion {
                implication: 1,
                rank: 1,
            }),
            None,
        ];
        let reasons = [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion];
        let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
        let checked = certificate
            .validate_exclusions(&mut [false; 2], UNLIMITED)
            .unwrap()
            .unwrap();
        for work in 0..16 {
            let mut reconstruction = [false, true, true, false];
            let mut scratch = [true, false, false, true];
            assert_eq!(
                checked
                    .validate_cases(
                        DenseClaim::Forced,
                        &mut reconstruction,
                        &mut scratch,
                        Limits { work, ..UNLIMITED }
                    )
                    .unwrap_err(),
                Refusal::Budget(LimitKind::Work)
            );
            assert_eq!(&reconstruction[2..], &[true, false]);
            assert_eq!(&scratch[2..], &[false, true]);
            let receipt = checked
                .validate_cases(
                    DenseClaim::Forced,
                    &mut reconstruction,
                    &mut scratch,
                    Limits {
                        work: 16,
                        ..UNLIMITED
                    },
                )
                .unwrap()
                .unwrap();
            assert_eq!(receipt.work(), 16);
            assert_eq!(&reconstruction[2..], &[true, false]);
            assert_eq!(&scratch[2..], &[false, true]);
        }
    });
}

#[test]
fn closed_rows_reconstruct_implications_without_assignment_bits() {
    for (nodes, claim) in [
        ([Node::Top, Node::Top, Node::Imp(0, 1)], DenseClaim::Forced),
        (
            [Node::Top, Node::Bottom, Node::Imp(0, 1)],
            DenseClaim::NotForced,
        ),
    ] {
        with_subject(&nodes, 1, &[false], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            assert_eq!(layout.cases(), 1);
            let entries = [None; 4];
            let certificate = layout
                .certificate(&entries, &[DenseReason::Conclusion], UNLIMITED)
                .unwrap();
            let checked = certificate
                .validate_exclusions(&mut [], UNLIMITED)
                .unwrap()
                .unwrap();
            let result = checked
                .validate_cases(claim, &mut [false; 3], &mut [false; 3], UNLIMITED)
                .unwrap()
                .unwrap();
            assert_eq!(result.work(), 8);
            assert_eq!(result.claim(), claim);
        });
    }
}

proptest! {
    #[test]
    fn every_assignment_consumes_the_same_owned_budget(worlds in 1usize..4, implications in 0usize..3) {
        let mut nodes = vec![Node::Top];
        nodes.extend((0..implications).map(|_| Node::Imp(0, 0)));
        nodes.push(Node::Top);
        with_subject(&nodes, 0, &vec![true; worlds], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let entries = vec![None; layout.signatures()];
            let reasons = vec![DenseReason::Conclusion; layout.cases()];
            let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
            let checked = certificate.validate_exclusions(&mut [], UNLIMITED).unwrap().unwrap();
            let cells = nodes.len() * worlds;
            let mut reconstruction = vec![false; cells + 1];
            let mut scratch = vec![true; nodes.len() + 1];
            reconstruction[cells] = true;
            let work = layout.cases() * (1 + nodes.len() + cells);
            let receipt = checked.validate_cases(DenseClaim::Forced, &mut reconstruction, &mut scratch,
                Limits { work, ..UNLIMITED }).unwrap().unwrap();
            assert_eq!(receipt.work(), work);
            assert_eq!(checked.validate_cases(DenseClaim::Forced, &mut reconstruction, &mut scratch,
                Limits { work: work - 1, ..UNLIMITED }).unwrap_err(), Refusal::Budget(LimitKind::Work));
            assert!(reconstruction[cells]);
            assert_eq!(scratch, vec![true; nodes.len() + 1]);
        });
    }

    #[test]
    fn edge_scan_charges_disabled_and_duplicate_slots(slots in prop::collection::vec(prop::option::of(0usize..2), 0..16), work in 0usize..18) {
        let prefixes = [RowPrefix { end: slots.len(), exhausted: false }, RowPrefix { end: slots.len(), exhausted: false }];
        let rows = Rows::new(&prefixes, &slots, UNLIMITED).unwrap();
        let first = slots.iter().position(|slot| *slot == Some(1));
        let charged = first.map_or(slots.len(), |position| position + 1);
        let result = crate::dense::universal::edge(rows, 0, 1, Budget { remaining: work });
        if work < charged {
            prop_assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
        } else {
            let (present, rest) = result.unwrap();
            prop_assert_eq!(present, first.is_some());
            prop_assert_eq!(rest.remaining, work - charged);
        }
    }
}
