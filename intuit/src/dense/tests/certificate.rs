use super::*;

#[test]
fn complete_tables_retain_subject_and_do_not_assert_logical_validity() {
    let nodes = [Node::Top, Node::Imp(0, 0), Node::And(0, 1), Node::Imp(0, 0)];
    with_subject(&nodes, 1, &[true, false, true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut exclusions = vec![None; layout.signatures()];
        exclusions[0] = Some(DenseExclusion {
            implication: 1,
            rank: 1,
        });
        exclusions[1] = Some(DenseExclusion {
            implication: 3,
            rank: usize::MAX,
        });
        let mut reasons = vec![DenseReason::Conclusion; layout.cases()];
        reasons[0] = DenseReason::InvalidLocal { world: 0 };
        reasons[1] = DenseReason::Nonpersistent {
            source: 1,
            target: 1,
        };
        reasons[2] = DenseReason::Excluded { world: 2 };
        let certificate = layout
            .certificate(&exclusions, &reasons, UNLIMITED)
            .unwrap();
        assert!(core::ptr::eq(
            certificate.exclusions(),
            exclusions.as_slice()
        ));
        assert!(core::ptr::eq(certificate.reasons(), reasons.as_slice()));
        assert!(core::ptr::eq(
            certificate.layout().subject().query().formula().nodes(),
            &nodes
        ));
        assert!(core::ptr::eq(
            certificate
                .layout()
                .subject()
                .observation()
                .reachability()
                .rows()
                .prefixes(),
            subject.observation().reachability().rows().prefixes()
        ));
        assert_eq!(
            certificate.layout().subject().query().world(),
            subject.query().world()
        );
        assert_eq!(
            certificate.admission_work(),
            exclusions.len() + reasons.len()
        );
        assert_eq!(certificate.layout().signatures(), layout.signatures());
        assert_eq!(certificate.layout().cases(), layout.cases());
    });
}

#[test]
fn zero_coordinate_tables_require_exactly_one_row_each() {
    with_subject(&[Node::Top], 0, &[false], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        assert_eq!(
            layout
                .certificate(&[None], &[DenseReason::Conclusion], UNLIMITED)
                .unwrap()
                .admission_work(),
            2
        );
        for actual in [0, 2] {
            assert_eq!(
                layout
                    .certificate(&vec![None; actual], &[DenseReason::Conclusion], UNLIMITED)
                    .unwrap_err(),
                DenseError::Rejected(DenseRejection::Length {
                    table: DenseTable::Exclusions,
                    expected: 1,
                    actual
                })
            );
            assert_eq!(
                layout
                    .certificate(&[None], &vec![DenseReason::Conclusion; actual], UNLIMITED)
                    .unwrap_err(),
                DenseError::Rejected(DenseRejection::Length {
                    table: DenseTable::Reasons,
                    expected: 1,
                    actual
                })
            );
        }
    });
}

#[test]
fn every_row_uses_one_shared_work_allowance() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let exclusions = vec![None; layout.signatures()];
        let reasons = vec![DenseReason::Conclusion; layout.cases()];
        let exact = exclusions.len() + reasons.len();
        for work in 0..=exact + 1 {
            let admitted = layout.certificate(&exclusions, &reasons, Limits { work, ..UNLIMITED });
            if work < exact {
                assert_eq!(
                    admitted.unwrap_err(),
                    DenseError::Refused(Refusal::Budget(LimitKind::Work))
                );
            } else {
                assert_eq!(admitted.unwrap().admission_work(), exact);
            }
        }
    });
}

#[test]
fn limits_and_lengths_precede_row_checks() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let exclusions = [
            Some(DenseExclusion {
                implication: usize::MAX,
                rank: 0,
            }),
            None,
        ];
        let reasons = [
            DenseReason::Excluded { world: usize::MAX },
            DenseReason::Conclusion,
        ];
        let refused = |kind| DenseError::Refused(Refusal::Budget(kind));
        assert_eq!(
            layout
                .certificate(
                    &[],
                    &[],
                    Limits {
                        nodes: 0,
                        work: 0,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            refused(LimitKind::Nodes)
        );
        assert_eq!(
            layout
                .certificate(
                    &exclusions,
                    &reasons,
                    Limits {
                        cells: 1,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            refused(LimitKind::Cells)
        );
        assert!(matches!(
            layout.certificate(
                &[],
                &[],
                Limits {
                    work: 0,
                    ..UNLIMITED
                }
            ),
            Err(DenseError::Rejected(DenseRejection::Length {
                table: DenseTable::Exclusions,
                ..
            }))
        ));
    });
}

#[test]
fn shared_work_precedes_each_row_rejection() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let exclusions = [
            Some(DenseExclusion {
                implication: usize::MAX,
                rank: 0,
            }),
            None,
        ];
        let reasons = [
            DenseReason::Excluded { world: usize::MAX },
            DenseReason::Conclusion,
        ];
        let refused = |kind| DenseError::Refused(Refusal::Budget(kind));
        assert_eq!(
            layout
                .certificate(
                    &exclusions,
                    &reasons,
                    Limits {
                        work: 0,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            refused(LimitKind::Work)
        );
        assert_eq!(
            layout
                .certificate(
                    &exclusions,
                    &reasons,
                    Limits {
                        work: 1,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            DenseError::Rejected(DenseRejection::Rank { signature: 0 })
        );
        assert_eq!(
            layout
                .certificate(
                    &[None, None],
                    &reasons,
                    Limits {
                        work: 2,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            refused(LimitKind::Work)
        );
        assert_eq!(
            layout
                .certificate(
                    &[None, None],
                    &reasons,
                    Limits {
                        work: 3,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            DenseError::Rejected(DenseRejection::World {
                assignment: 0,
                world: usize::MAX
            })
        );
    });
}

#[test]
fn exclusions_validate_every_row_and_raw_dag_position() {
    let nodes = [Node::Top, Node::Imp(0, 0), Node::And(0, 1), Node::Imp(0, 0)];
    with_subject(&nodes, 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let reasons = vec![DenseReason::Conclusion; layout.cases()];
        for signature in 0..layout.signatures() {
            let mut exclusions = vec![None; layout.signatures()];
            for node in [0, 2, nodes.len(), usize::MAX] {
                exclusions[signature] = Some(DenseExclusion {
                    implication: node,
                    rank: 7,
                });
                assert_eq!(
                    layout
                        .certificate(&exclusions, &reasons, UNLIMITED)
                        .unwrap_err(),
                    DenseError::Rejected(DenseRejection::Implication { signature, node })
                );
            }
            for implication in [1, 3] {
                exclusions[signature] = Some(DenseExclusion {
                    implication,
                    rank: usize::MAX,
                });
                assert!(layout.certificate(&exclusions, &reasons, UNLIMITED).is_ok());
            }
        }
    });
}

#[test]
fn every_reason_world_field_is_bounded() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[true, false],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let exclusions = vec![None; layout.signatures()];
            for assignment in 0..layout.cases() {
                for world in [2, usize::MAX] {
                    for invalid in [
                        DenseReason::InvalidLocal { world },
                        DenseReason::Excluded { world },
                        DenseReason::Nonpersistent {
                            source: world,
                            target: 0,
                        },
                        DenseReason::Nonpersistent {
                            source: 0,
                            target: world,
                        },
                    ] {
                        let mut reasons = vec![DenseReason::Conclusion; layout.cases()];
                        reasons[assignment] = invalid;
                        assert_eq!(
                            layout
                                .certificate(&exclusions, &reasons, UNLIMITED)
                                .unwrap_err(),
                            DenseError::Rejected(DenseRejection::World { assignment, world })
                        );
                    }
                }
            }
        },
    );
}

proptest! {
    #[test]
    fn acceptance_matches_complete_shape_coordinates_and_work(
        words in prop::collection::vec((any::<bool>(), any::<usize>(), any::<usize>()), 0..9),
        cases in prop::collection::vec((0u8..4, any::<usize>(), any::<usize>()), 0..5),
        work in 0usize..14,
    ) {
        with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true, false], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let exclusions: Vec<_> = words.iter().map(|&(present, node, rank)| present.then_some(DenseExclusion { implication: node % 3, rank: rank % 3 })).collect();
            let reasons: Vec<_> = cases.iter().map(|&(kind, left, right)| match kind {
                0 => DenseReason::Conclusion,
                1 => DenseReason::InvalidLocal { world: left % 3 },
                2 => DenseReason::Excluded { world: left % 3 },
                _ => DenseReason::Nonpersistent { source: left % 3, target: right % 3 },
            }).collect();
            let shaped = exclusions.len() == 4 && reasons.len() == 2;
            let ranks = exclusions.iter().all(|entry| entry.is_none_or(|entry| entry.rank > 0 && entry.implication == 1));
            let worlds = reasons.iter().all(|reason| match *reason {
                DenseReason::Conclusion => true,
                DenseReason::InvalidLocal { world } | DenseReason::Excluded { world } => world < 2,
                DenseReason::Nonpersistent { source, target } => source < 2 && target < 2,
            });
            let admitted = layout.certificate(&exclusions, &reasons, Limits { work, ..UNLIMITED });
            assert_eq!(admitted.is_ok(), shaped && ranks && worlds && work >= 6);
            if let Ok(certificate) = admitted {
                assert_eq!(certificate.admission_work(), 6);
                assert!(core::ptr::eq(certificate.exclusions(), exclusions.as_slice()));
                assert!(core::ptr::eq(certificate.reasons(), reasons.as_slice()));
            }
        });
    }
}
