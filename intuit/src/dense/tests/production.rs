use super::*;

const STALE: DenseReason = DenseReason::Excluded { world: usize::MAX };

fn reference_reason(
    assignment: DenseAssignment<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    claim: DenseClaim,
) -> Option<DenseReason> {
    let subject = assignment.layout().subject();
    let query = subject.query();
    let graph = query.formula();
    let worlds = query.model().frame().worlds();
    let mut storage = vec![false; query.required_cells()];
    let rows = assignment.reconstruct(&mut storage, UNLIMITED).unwrap();
    let value = |world, node| rows.values()[node * worlds + world];
    if value(query.world(), graph.nodes().len() - 1) == (claim == DenseClaim::Forced) {
        return Some(DenseReason::Conclusion);
    }
    for world in 0..worlds {
        if graph
            .nodes()
            .iter()
            .enumerate()
            .any(|(i, node)| match *node {
                Node::Imp(a, b) => value(world, i) && value(world, a) && !value(world, b),
                _ => false,
            })
        {
            return Some(DenseReason::InvalidLocal { world });
        }
        let mut key = 0;
        for atom in 0..graph.atoms() {
            key |= usize::from(query.model().value(world, atom)) << atom;
        }
        let mut bit = graph.atoms();
        for (node, instruction) in graph.nodes().iter().enumerate() {
            if matches!(instruction, Node::Imp(_, _)) {
                key |= usize::from(value(world, node)) << bit;
                bit += 1;
            }
        }
        if exclusions[key].is_some() {
            return Some(DenseReason::Excluded { world });
        }
        for &target in subject
            .observation()
            .reachability()
            .rows()
            .row(world)
            .unwrap()
            .iter()
            .flatten()
        {
            let atoms = (0..graph.atoms())
                .all(|a| !query.model().value(world, a) || query.model().value(target, a));
            let nodes = (0..graph.nodes().len()).all(|i| !value(world, i) || value(target, i));
            if !atoms || !nodes {
                return Some(DenseReason::Nonpersistent {
                    source: world,
                    target,
                });
            }
        }
    }
    None
}

#[test]
fn coverage_retains_exact_evidence_and_separate_work_without_scratch() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut exclusions = [None; 2];
        let settled = layout
            .saturate(&mut exclusions, &mut [false; 2], UNLIMITED)
            .unwrap();
        let mut reasons = [STALE; 3];
        let reason_ptr = reasons.as_ptr();
        let mut reconstruction = [false, false, true];
        let mut scratch = [false, false, true];
        let DenseCaseOutcome::Covered(covered) = settled
            .produce_cases(
                DenseClaim::Forced,
                &mut reasons,
                &mut reconstruction,
                &mut scratch,
                UNLIMITED,
            )
            .unwrap()
        else {
            panic!("reflexivity must be covered")
        };
        assert_eq!(
            covered.reasons(),
            [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion]
        );
        assert_eq!(covered.reasons().as_ptr(), reason_ptr);
        assert!(core::ptr::eq(
            covered.saturation().exclusions(),
            settled.exclusions()
        ));
        assert_eq!(covered.saturation().work(), 37);
        assert_eq!(covered.work(), 17);
        assert!(reconstruction[2] && scratch[2]);
        reconstruction.fill(false);
        scratch.fill(false);
        assert_eq!(covered.claim(), DenseClaim::Forced);
        let certificate = layout
            .certificate(
                covered.saturation().exclusions(),
                covered.reasons(),
                UNLIMITED,
            )
            .unwrap();
        let checked = certificate
            .validate_exclusions(&mut scratch, UNLIMITED)
            .unwrap()
            .unwrap();
        assert!(
            checked
                .validate_cases(
                    covered.claim(),
                    &mut reconstruction,
                    &mut scratch,
                    UNLIMITED
                )
                .unwrap()
                .is_some()
        );
        assert_eq!(reasons[2], STALE);
    });
}

#[test]
fn counterassignment_releases_reason_and_scratch_storage() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut exclusions = [None; 2];
        let settled = layout
            .saturate(&mut exclusions, &mut [false; 2], UNLIMITED)
            .unwrap();
        let mut reasons = [STALE; 3];
        let mut reconstruction = [false, false, true];
        let mut scratch = [false, false, true];
        let DenseCaseOutcome::Counterassignment(counter) = settled
            .produce_cases(
                DenseClaim::NotForced,
                &mut reasons,
                &mut reconstruction,
                &mut scratch,
                UNLIMITED,
            )
            .unwrap()
        else {
            panic!("reflexivity refutes universal nonforcing")
        };
        assert_eq!(counter.assignment().index(), 1);
        assert_eq!(counter.work(), 17);
        assert_eq!(counter.claim(), DenseClaim::NotForced);
        assert!(core::ptr::eq(
            counter.saturation().exclusions(),
            settled.exclusions()
        ));
        assert_eq!(reasons, [DenseReason::Conclusion, STALE, STALE]);
        assert!(reconstruction[2] && scratch[2]);
        reasons.fill(DenseReason::Conclusion);
        reconstruction.fill(false);
        scratch.fill(false);
        let rows = counter
            .assignment()
            .reconstruct(&mut reconstruction, UNLIMITED)
            .unwrap();
        assert_eq!(rows.value(0, 1), Some(true));
    });
}

#[test]
fn counterassignment_does_not_prove_the_opposite_universal_claim() {
    with_subject(
        &[Node::Atom(0), Node::Atom(1), Node::Imp(0, 1)],
        2,
        &[true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = [None; 8];
            let settled = layout
                .saturate(&mut exclusions, &mut [false; 3], UNLIMITED)
                .unwrap();
            for (claim, expected) in [(DenseClaim::Forced, 0), (DenseClaim::NotForced, 1)] {
                let mut reasons = [STALE; 2];
                let outcome = settled
                    .produce_cases(
                        claim,
                        &mut reasons,
                        &mut [false; 3],
                        &mut [false; 3],
                        UNLIMITED,
                    )
                    .unwrap();
                let DenseCaseOutcome::Counterassignment(counter) = outcome else {
                    panic!("both root values are possible")
                };
                assert_eq!(counter.assignment().index(), expected);
            }
        },
    );
}

#[test]
fn every_work_cutoff_preserves_tails_and_retries_dirty_prefixes() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut exclusions = [None; 2];
        let settled = layout
            .saturate(&mut exclusions, &mut [false; 2], UNLIMITED)
            .unwrap();
        for claim in [DenseClaim::Forced, DenseClaim::NotForced] {
            for work in 0..=18 {
                let mut reasons = [STALE; 3];
                let mut reconstruction = [true, false, true];
                let mut scratch = [false, true, false];
                let result = settled.produce_cases(
                    claim,
                    &mut reasons,
                    &mut reconstruction,
                    &mut scratch,
                    Limits { work, ..UNLIMITED },
                );
                if work < 17 {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    match result.unwrap() {
                        DenseCaseOutcome::Covered(covered) => assert_eq!(covered.work(), 17),
                        DenseCaseOutcome::Counterassignment(counter) => {
                            assert_eq!(counter.work(), 17);
                        }
                    }
                }
                assert_eq!(reasons[2], STALE);
                assert!(reconstruction[2]);
                assert!(!scratch[2]);
                let result = settled
                    .produce_cases(
                        DenseClaim::Forced,
                        &mut reasons,
                        &mut reconstruction,
                        &mut scratch,
                        UNLIMITED,
                    )
                    .unwrap();
                let DenseCaseOutcome::Covered(covered) = result else {
                    panic!("retry must cover reflexivity")
                };
                assert_eq!(
                    covered.reasons(),
                    [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion]
                );
                assert_eq!(reasons[2], STALE);
                assert!(reconstruction[2]);
                assert!(!scratch[2]);
            }
        }
    });
}

#[test]
fn all_capacities_precede_writes_and_work() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true, true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = [None; 2];
            let settled = layout
                .saturate(&mut exclusions, &mut [false; 3], UNLIMITED)
                .unwrap();
            for (r, v, s, expected) in [
                (
                    3,
                    0,
                    0,
                    Refusal::Storage {
                        required: 4,
                        available: 3,
                    },
                ),
                (
                    4,
                    5,
                    0,
                    Refusal::Storage {
                        required: 6,
                        available: 5,
                    },
                ),
                (
                    4,
                    6,
                    2,
                    Refusal::Storage {
                        required: 3,
                        available: 2,
                    },
                ),
                (4, 6, 3, Refusal::Budget(LimitKind::Work)),
            ] {
                let mut reasons = vec![STALE; r];
                let mut reconstruction = vec![true; v];
                let mut scratch = vec![true; s];
                assert_eq!(
                    settled
                        .produce_cases(
                            DenseClaim::NotForced,
                            &mut reasons,
                            &mut reconstruction,
                            &mut scratch,
                            Limits {
                                work: 0,
                                ..UNLIMITED
                            }
                        )
                        .unwrap_err(),
                    expected
                );
                assert_eq!(reasons, vec![STALE; r]);
                assert_eq!(reconstruction, vec![true; v]);
                assert_eq!(scratch, vec![true; s]);
            }
        },
    );
}

#[test]
fn input_and_cell_limits_precede_capacities() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true, true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = [None; 2];
            let settled = layout
                .saturate(&mut exclusions, &mut [false; 3], UNLIMITED)
                .unwrap();
            for (limits, kind) in [
                (
                    Limits {
                        worlds: 0,
                        nodes: 0,
                        cells: 0,
                        work: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Worlds,
                ),
                (
                    Limits {
                        nodes: 0,
                        cells: 0,
                        work: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Nodes,
                ),
                (
                    Limits {
                        cells: 3,
                        work: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Cells,
                ),
                (
                    Limits {
                        cells: 5,
                        work: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Cells,
                ),
            ] {
                assert!(
                    matches!(settled.produce_cases(DenseClaim::Forced, &mut [], &mut [], &mut [], limits), Err(Refusal::Budget(found)) if found == kind)
                );
            }
        },
    );
}

#[test]
fn closed_boundaries_still_produce_one_reason() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, false],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = [None; 2];
            let settled = layout
                .saturate(&mut exclusions, &mut [false; 2], UNLIMITED)
                .unwrap();
            let mut reasons = [STALE; 2];
            let DenseCaseOutcome::Covered(covered) = settled
                .produce_cases(
                    DenseClaim::Forced,
                    &mut reasons,
                    &mut [false; 4],
                    &mut [false; 2],
                    UNLIMITED,
                )
                .unwrap()
            else {
                panic!("closed reflexivity is forced")
            };
            assert_eq!(covered.reasons(), [DenseReason::Conclusion]);
            assert_eq!(covered.work(), 11);
            assert_eq!(reasons[1], STALE);
        },
    );
}

#[test]
fn locality_precedes_exclusion() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true, true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = [None; 2];
            let settled = layout
                .saturate(&mut exclusions, &mut [false; 3], UNLIMITED)
                .unwrap();
            let mut reasons = [STALE; 4];
            let DenseCaseOutcome::Covered(covered) = settled
                .produce_cases(
                    DenseClaim::NotForced,
                    &mut reasons,
                    &mut [false; 6],
                    &mut [false; 3],
                    UNLIMITED,
                )
                .unwrap()
            else {
                panic!("top implies bottom is never forced")
            };
            assert_eq!(
                covered.reasons(),
                [
                    DenseReason::Conclusion,
                    DenseReason::InvalidLocal { world: 0 },
                    DenseReason::Conclusion,
                    DenseReason::InvalidLocal { world: 0 }
                ]
            );
        },
    );
}

#[test]
fn ascending_world_search_can_select_a_world_other_than_the_root() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true, true], |subject| {
        let subject = subject
            .observation()
            .frontier_query(subject.query().formula(), 1)
            .unwrap();
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut exclusions = [None; 2];
        let settled = layout
            .saturate(&mut exclusions, &mut [false; 2], UNLIMITED)
            .unwrap();
        let mut reasons = [STALE; 4];
        let DenseCaseOutcome::Covered(covered) = settled
            .produce_cases(
                DenseClaim::Forced,
                &mut reasons,
                &mut [false; 4],
                &mut [false; 2],
                UNLIMITED,
            )
            .unwrap()
        else {
            panic!("reflexivity is forced at either world")
        };
        assert_eq!(
            covered.reasons(),
            [
                DenseReason::Excluded { world: 0 },
                DenseReason::Excluded { world: 1 },
                DenseReason::Conclusion,
                DenseReason::Conclusion
            ]
        );
    });
}

#[test]
fn disabled_and_duplicate_slots_preserve_reasons_and_charge_physical_work() {
    let mut costs = Vec::new();
    let mut outputs = Vec::new();
    for padded in [false, true] {
        let entries = if padded {
            vec![None, Some(1), Some(1), Some(2)]
        } else {
            vec![Some(1), Some(2)]
        };
        let prefixes = [
            RowPrefix {
                end: entries.len() - 1,
                exhausted: false,
            },
            RowPrefix {
                end: entries.len(),
                exhausted: false,
            },
            RowPrefix {
                end: entries.len(),
                exhausted: false,
            },
        ];
        let rows = Rows::new(&prefixes, &entries, UNLIMITED).unwrap();
        let mut accessibility = [false; 9];
        let closure = rows.reachability(&mut accessibility, UNLIMITED).unwrap();
        let observation = closure.with_valuation(0, &[], UNLIMITED).unwrap();
        let nodes = [Node::Top, Node::Imp(0, 0), Node::Top];
        let formula = Formula::new(0, &nodes, UNLIMITED).unwrap();
        let layout = observation
            .frontier_query(formula, 0)
            .unwrap()
            .dense_layout(UNLIMITED)
            .unwrap();
        let mut exclusions = [None; 2];
        let settled = layout
            .saturate(&mut exclusions, &mut [false; 3], UNLIMITED)
            .unwrap();
        let mut reasons = [STALE; 8];
        let DenseCaseOutcome::Counterassignment(counter) = settled
            .produce_cases(
                DenseClaim::NotForced,
                &mut reasons,
                &mut [false; 9],
                &mut [false; 3],
                UNLIMITED,
            )
            .unwrap()
        else {
            panic!("top refutes universal nonforcing")
        };
        assert_eq!(counter.assignment().index(), 7);
        assert_eq!(
            reasons[1],
            DenseReason::Nonpersistent {
                source: 0,
                target: 1
            }
        );
        assert_eq!(
            reasons[3],
            DenseReason::Nonpersistent {
                source: 1,
                target: 2
            }
        );
        assert_eq!(reasons[7], STALE);
        costs.push(counter.work());
        outputs.push(reasons);
    }
    assert_eq!(outputs[0], outputs[1]);
    assert_eq!(costs[1] - costs[0], 12);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn produced_prefix_matches_independent_candidate_enumeration(
        atoms in 0usize..3,
        pending in prop::collection::vec(any::<bool>(), 1..3),
        edges in prop::collection::vec(any::<bool>(), 4),
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..7),
    ) {
        let nodes = decode::dag(atoms, &instructions);
        let worlds = pending.len();
        let adjacency: Vec<Vec<_>> = (0..worlds).map(|w| (0..worlds).filter(|&v| edges[w * worlds + v]).collect()).collect();
        let valuation = vec![false; atoms * worlds];
        reconstruct::with_observation(&nodes, atoms, &pending, &adjacency, &valuation, |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut exclusions = vec![None; layout.signatures()];
            let mut scratch = vec![false; nodes.len() + 1];
            let settled = layout.saturate(&mut exclusions, &mut scratch, UNLIMITED).unwrap();
            for claim in [DenseClaim::Forced, DenseClaim::NotForced] {
                let mut expected = Vec::new();
                let mut missing = None;
                for index in 0..layout.cases() {
                    if let Some(reason) = reference_reason(layout.assignment(index).unwrap(), settled.exclusions(), claim) {
                        expected.push(reason);
                    } else {
                        missing = Some(index);
                        break;
                    }
                }
                let mut reasons = vec![STALE; layout.cases() + 1];
                let mut reconstruction = vec![false; subject.query().required_cells() + 1];
                let result = settled.produce_cases(claim, &mut reasons, &mut reconstruction, &mut scratch, UNLIMITED).unwrap();
                let work = match result {
                    DenseCaseOutcome::Covered(covered) => {
                        assert_eq!(missing, None);
                        assert_eq!(covered.reasons(), expected);
                        let certificate = layout.certificate(settled.exclusions(), covered.reasons(), UNLIMITED).unwrap();
                        let checked = certificate.validate_exclusions(&mut scratch, UNLIMITED).unwrap().unwrap();
                        assert!(checked.validate_cases(claim, &mut reconstruction, &mut scratch, UNLIMITED).unwrap().is_some());
                        covered.work()
                    }
                    DenseCaseOutcome::Counterassignment(counter) => {
                        assert_eq!(missing, Some(counter.assignment().index()));
                        assert_eq!(&reasons[..expected.len()], expected);
                        assert_eq!(reasons[expected.len()], STALE);
                        counter.work()
                    }
                };
                let reconstruction_work = nodes.len() * (worlds + 1) + layout.implications() * pending.iter().filter(|p| !**p).count() * worlds;
                let bound = layout.cases() * (1 + reconstruction_work + worlds * (1 + atoms + 3 * nodes.len()) + subject.observation().reachability().rows().entries().len() * (1 + atoms + nodes.len()));
                assert!(work <= bound);
                assert_eq!(reasons[layout.cases()], STALE);
                assert!(!reconstruction[subject.query().required_cells()]);
                assert!(!scratch[nodes.len()]);
            }
        });
    }
}
