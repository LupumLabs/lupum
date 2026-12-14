use super::*;

const fn entry(implication: usize, rank: usize) -> DenseExclusion {
    DenseExclusion { implication, rank }
}

#[test]
fn no_records_need_no_decode_storage() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 2, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let excluded = vec![None; layout.signatures()];
        let reasons = vec![DenseReason::Conclusion; layout.cases()];
        let certificate = layout.certificate(&excluded, &reasons, UNLIMITED).unwrap();
        let checked = certificate
            .validate_exclusions(&mut [], UNLIMITED)
            .unwrap()
            .unwrap();
        assert_eq!(checked.work(), 8);
        assert!(core::ptr::eq(
            checked.certificate().exclusions(),
            excluded.as_slice()
        ));
        assert!(core::ptr::eq(
            checked.certificate().reasons(),
            reasons.as_slice()
        ));
        assert_eq!(checked.certificate().layout().signature_bits(), 3);
        assert!(matches!(
            certificate.validate_exclusions(
                &mut [],
                Limits {
                    work: 7,
                    ..UNLIMITED
                }
            ),
            Err(Refusal::Budget(LimitKind::Work))
        ));
    });
}

#[test]
fn self_implication_exclusion_has_exact_shared_work() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [Some(entry(1, usize::MAX)), None];
        let certificate = layout
            .certificate(&entries, &[DenseReason::Conclusion; 2], UNLIMITED)
            .unwrap();
        for work in 0..=17 {
            let mut scratch = [false, false, true];
            let result =
                certificate.validate_exclusions(&mut scratch, Limits { work, ..UNLIMITED });
            if work < 16 {
                assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
            } else {
                assert_eq!(result.unwrap().unwrap().work(), 16);
                assert_eq!(scratch, [true, true, true]);
            }
            assert!(scratch[2]);
        }
    });
}

#[test]
fn nonlocal_sources_are_ignored_before_the_reason_bit() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let entries = [None, Some(entry(2, 1))];
            let certificate = layout
                .certificate(&entries, &[DenseReason::Conclusion; 2], UNLIMITED)
                .unwrap();
            let checked = certificate
                .validate_exclusions(&mut [false; 3], UNLIMITED)
                .unwrap()
                .unwrap();
            assert_eq!(checked.work(), 8);
        },
    );
}

#[test]
fn local_true_reason_rejects_before_targets() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let entries = [None, Some(entry(1, 1))];
        let certificate = layout
            .certificate(&entries, &[DenseReason::Conclusion; 2], UNLIMITED)
            .unwrap();
        assert!(
            certificate
                .validate_exclusions(
                    &mut [false; 2],
                    Limits {
                        work: 6,
                        ..UNLIMITED
                    }
                )
                .unwrap()
                .is_none()
        );
        assert!(matches!(
            certificate.validate_exclusions(
                &mut [false; 2],
                Limits {
                    work: 5,
                    ..UNLIMITED
                }
            ),
            Err(Refusal::Budget(LimitKind::Work))
        ));
    });
}

#[test]
fn ranks_close_every_local_witness_and_every_recorded_source() {
    let nodes = [Node::Atom(0), Node::Imp(0, 0), Node::Imp(0, 1)];
    with_subject(&nodes, 1, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let reasons = [DenseReason::Conclusion; 4];
        for (predecessor, accepted) in [
            (Some(entry(1, 1)), true),
            (None, false),
            (Some(entry(1, 2)), false),
            (Some(entry(2, 1)), false),
        ] {
            let entries = [
                Some(entry(2, 2)),
                predecessor,
                None,
                None,
                None,
                None,
                None,
                None,
            ];
            let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
            let result = certificate
                .validate_exclusions(&mut [false; 3], UNLIMITED)
                .unwrap();
            assert_eq!(result.is_some(), accepted);
            if let Some(checked) = result {
                for work in 0..=checked.work() {
                    let mut scratch = [true; 4];
                    let result =
                        certificate.validate_exclusions(&mut scratch, Limits { work, ..UNLIMITED });
                    if work < checked.work() {
                        assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                    } else {
                        assert_eq!(result.unwrap().unwrap().work(), checked.work());
                    }
                    assert!(scratch[3]);
                }
            }
        }
    });
}

#[test]
fn nonlocal_targets_do_not_supply_witnesses() {
    let nodes = [Node::Atom(0), Node::Imp(0, 0), Node::Imp(0, 1)];
    with_subject(&nodes, 1, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut scratch = [false; 3];
        let target = layout
            .signature(0b101)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        assert_eq!(target.values(), &[true, false, true]);
        assert!(target.validate_local(UNLIMITED).unwrap().is_none());
        let entries = [
            Some(entry(2, 2)),
            Some(entry(1, 1)),
            None,
            None,
            None,
            None,
            None,
            None,
        ];
        let certificate = layout
            .certificate(&entries, &[DenseReason::Conclusion; 4], UNLIMITED)
            .unwrap();
        assert!(
            certificate
                .validate_exclusions(&mut scratch, UNLIMITED)
                .unwrap()
                .is_some()
        );
    });
}

#[test]
fn input_limits_precede_scans_and_decode_storage_precedes_writes() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 2, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut entries = [None; 8];
        entries[0] = Some(entry(1, 1));
        let certificate = layout
            .certificate(&entries, &[DenseReason::Conclusion; 2], UNLIMITED)
            .unwrap();
        for (limits, kind) in [
            (
                Limits {
                    worlds: 0,
                    ..UNLIMITED
                },
                LimitKind::Worlds,
            ),
            (
                Limits {
                    atoms: 1,
                    ..UNLIMITED
                },
                LimitKind::Atoms,
            ),
            (
                Limits {
                    nodes: 1,
                    ..UNLIMITED
                },
                LimitKind::Nodes,
            ),
            (
                Limits {
                    cells: 7,
                    ..UNLIMITED
                },
                LimitKind::Cells,
            ),
            (
                Limits {
                    work: 0,
                    ..UNLIMITED
                },
                LimitKind::Work,
            ),
        ] {
            let mut scratch = [true];
            assert_eq!(
                certificate
                    .validate_exclusions(&mut scratch, limits)
                    .unwrap_err(),
                Refusal::Budget(kind)
            );
            assert_eq!(scratch, [true]);
        }
        let mut scratch = [true];
        assert_eq!(
            certificate
                .validate_exclusions(
                    &mut scratch,
                    Limits {
                        work: 1,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            Refusal::Storage {
                required: 2,
                available: 1
            }
        );
        assert_eq!(scratch, [true]);
    });
}

fn laws(nodes: &[Node], values: &[bool]) -> bool {
    nodes.iter().enumerate().all(|(i, node)| match *node {
        Node::Imp(left, right) => !values[i] || !values[left] || values[right],
        _ => true,
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn admitted_exclusions_match_the_finite_semantic_conditions(
        atoms in 0usize..3,
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..7),
        choices in prop::collection::vec((any::<bool>(), any::<usize>(), 1usize..5), 1..17),
        initial in any::<bool>(),
    ) {
        let nodes = decode::dag(atoms, &instructions);
        let implications: Vec<_> = nodes.iter().enumerate().filter_map(|(i, node)| matches!(node, Node::Imp(..)).then_some(i)).collect();
        with_subject(&nodes, atoms, &[true], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let entries: Vec<_> = (0..layout.signatures()).map(|i| {
                let (present, reason, rank) = choices[i % choices.len()];
                if present && !implications.is_empty() { Some(entry(implications[reason % implications.len()], rank)) } else { None }
            }).collect();
            let values: Vec<Vec<bool>> = (0..layout.signatures()).map(|i| {
                let mut scratch = vec![initial; nodes.len()];
                layout.signature(i).unwrap().decode(&mut scratch, UNLIMITED).unwrap().values().to_vec()
            }).collect();
            let expected = entries.iter().enumerate().all(|(source, entry)| {
                let Some(entry) = entry else { return true; };
                if !laws(&nodes, &values[source]) { return true; }
                if values[source][entry.implication] { return false; }
                let Node::Imp(left, right) = nodes[entry.implication] else { unreachable!() };
                values.iter().enumerate().all(|(target, values)| {
                    !(laws(&nodes, values) && source & target == source && values[left] && !values[right])
                        || entries[target].is_some_and(|predecessor| predecessor.rank < entry.rank)
                })
            });
            let reasons = vec![DenseReason::Conclusion; layout.cases()];
            let certificate = layout.certificate(&entries, &reasons, UNLIMITED).unwrap();
            let mut scratch = vec![initial; nodes.len() + 2];
            let checked = certificate.validate_exclusions(&mut scratch, UNLIMITED).unwrap();
            assert_eq!(checked.is_some(), expected);
            if let Some(checked) = checked {
                assert!(matches!(certificate.validate_exclusions(&mut scratch,
                    Limits { work: checked.work() - 1, ..UNLIMITED }), Err(Refusal::Budget(LimitKind::Work))));
                assert_eq!(certificate.validate_exclusions(&mut scratch,
                    Limits { work: checked.work(), ..UNLIMITED }).unwrap().unwrap().work(), checked.work());
            }
            assert_eq!(&scratch[nodes.len()..], &[initial, initial]);
        });
    }
}
