//! Coverage, source identity, cumulative work, and scratch recovery.

extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use super::*;
use crate::{Formula, Node, RowPrefix, Rows};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 32,
    cells: 256,
    work: 100_000,
};
const EMPTY: [RupStep; 1] = [RupStep {
    literal_end: 0,
    hint_end: 2,
}];

#[derive(Clone, Copy)]
struct TestProof<'p> {
    source: usize,
    steps: &'p [RupStep],
    literals: &'p [Literal],
    hints: &'p [usize],
}

fn check_negation<'r, 'm, 'f>(
    encoding: Cnf<'f, '_>,
    observation: Presentation<'r, 'm>,
    world: usize,
    proofs: &[TestProof<'_>],
    scratch: NegationScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<NegationOutcome<'r, 'm, 'f>, NegationError> {
    let mut entries = Vec::new();
    let mut steps = Vec::new();
    let mut literals = Vec::new();
    let mut hints = Vec::new();
    for proof in proofs {
        entries.push(FrontierProof {
            source: proof.source,
            steps: steps.len()..steps.len() + proof.steps.len(),
            literals: literals.len()..literals.len() + proof.literals.len(),
            hints: hints.len()..hints.len() + proof.hints.len(),
        });
        steps.extend_from_slice(proof.steps);
        literals.extend_from_slice(proof.literals);
        hints.extend_from_slice(proof.hints);
    }
    encoding.check_negation(
        observation,
        world,
        FrontierProofs {
            entries: &entries,
            steps: &steps,
            literals: &literals,
            hints: &hints,
        },
        scratch,
        limits,
    )
}

fn with_cnf(atoms: usize, nodes: &[Node], test: impl FnOnce(Cnf<'_, '_>)) {
    let formula = Formula::new(atoms, nodes, LIMITS).unwrap();
    let layout = formula.cnf_layout(LIMITS).unwrap();
    let mut ends = vec![0; layout.clauses()];
    let mut literals = vec![Literal::Positive(0); layout.literals()];
    test(
        formula
            .encode_cnf(&mut ends, &mut literals, LIMITS)
            .unwrap(),
    );
}

fn present<'r, 'm>(
    prefixes: &'r [RowPrefix],
    entries: &'r [Option<usize>],
    atoms: usize,
    values: &'m [bool],
    storage: &'m mut [bool],
) -> Presentation<'r, 'm> {
    Rows::new(prefixes, entries, LIMITS)
        .unwrap()
        .reachability(storage, LIMITS)
        .unwrap()
        .with_valuation(atoms, values, LIMITS)
        .unwrap()
}

fn bottom_proof(source: usize) -> TestProof<'static> {
    TestProof {
        source,
        steps: &EMPTY,
        literals: &[],
        hints: &[1, 2],
    }
}

#[test]
fn pending_admission_and_replay_share_one_allowance() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        for work in 0..=12 {
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [usize::MAX, 41];
            let mut evaluation = [true, false];
            let result = check_negation(
                encoding,
                observation,
                0,
                &[bottom_proof(0)],
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                Limits { work, ..LIMITS },
            );
            if work == 12 {
                let NegationOutcome::Proven(proven) = result.unwrap() else {
                    panic!("Bottom has no witness")
                };
                assert_eq!(proven.work(), 12);
                assert_eq!(proven.subject().query().world(), 0);
                assert!(core::ptr::eq(
                    proven.subject().query().formula().nodes(),
                    encoding.formula().nodes()
                ));
                assert_eq!(assignments[0], None);
            } else {
                assert!(matches!(
                    result,
                    Err(NegationError::Refused(Refusal::Budget(LimitKind::Work))
                        | NegationError::Proof {
                            world: 0,
                            error: RupError::Refused(Refusal::Budget(LimitKind::Work))
                        })
                ));
            }
            assert_eq!(assignments[1], Some(false));
            assert_eq!(trail[1], 41);
            assert_eq!(evaluation, [true, false]);
        }
    });
}

#[test]
fn mixed_sources_charge_false_sealed_evaluation() {
    let mut closure = [false; 9];
    let observation = present(
        &[
            RowPrefix {
                end: 2,
                exhausted: true,
            },
            RowPrefix {
                end: 2,
                exhausted: false,
            },
            RowPrefix {
                end: 2,
                exhausted: true,
            },
        ],
        &[Some(1), Some(2)],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        let mut assignments = [Some(false), Some(true)];
        let mut trail = [usize::MAX, 57];
        let mut evaluation = [true, true];
        let result = check_negation(
            encoding,
            observation,
            0,
            &[bottom_proof(1)],
            NegationScratch {
                assignments: &mut assignments,
                trail: &mut trail,
                evaluation: &mut evaluation,
            },
            LIMITS,
        )
        .unwrap();
        let NegationOutcome::Proven(proven) = result else {
            panic!("Bottom has no witness")
        };
        assert_eq!(proven.work(), 23);
        assert_eq!(assignments, [None, Some(true)]);
        assert_eq!(trail[1], 57);
        assert_eq!(evaluation, [false, true]);
        let result = check_negation(
            encoding,
            observation,
            0,
            &[bottom_proof(1)],
            NegationScratch {
                assignments: &mut assignments,
                trail: &mut trail,
                evaluation: &mut evaluation,
            },
            Limits { work: 22, ..LIMITS },
        );
        assert!(matches!(
            result,
            Err(NegationError::Refused(Refusal::Budget(LimitKind::Work)))
        ));
    });
}

#[test]
fn source_coverage_rejects_missing_misordered_and_extra_proofs() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        let cases = [
            (vec![], NegationRejection::MissingProof { source: 0 }),
            (
                vec![bottom_proof(1)],
                NegationRejection::ProofSource {
                    position: 0,
                    expected: 0,
                    actual: 1,
                },
            ),
            (
                vec![bottom_proof(0), bottom_proof(0)],
                NegationRejection::ProofTail { position: 1 },
            ),
        ];
        for (proofs, expected) in cases {
            let result = check_negation(
                encoding,
                observation,
                0,
                &proofs,
                NegationScratch {
                    assignments: &mut [None],
                    trail: &mut [0],
                    evaluation: &mut [false],
                },
                LIMITS,
            );
            assert!(matches!(result, Err(NegationError::Rejected(actual)) if actual == expected));
        }
    });
}

#[test]
fn pending_assumptions_come_from_the_named_source() {
    for known in [false, true] {
        let mut closure = [false];
        let values = [known];
        let observation = present(
            &[RowPrefix {
                end: 0,
                exhausted: false,
            }],
            &[],
            1,
            &values,
            &mut closure,
        );
        with_cnf(
            1,
            &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)],
            |encoding| {
                let proofs = [TestProof {
                    source: 0,
                    steps: &[RupStep {
                        literal_end: 0,
                        hint_end: 4,
                    }],
                    literals: &[],
                    hints: &[2, 3, 7, 6],
                }];
                let result = check_negation(
                    encoding,
                    observation,
                    0,
                    &proofs,
                    NegationScratch {
                        assignments: &mut [Some(true); 4],
                        trail: &mut [usize::MAX; 4],
                        evaluation: &mut [false; 3],
                    },
                    LIMITS,
                );
                if known {
                    assert!(matches!(result, Ok(NegationOutcome::Proven(_))));
                } else {
                    assert!(matches!(
                        result,
                        Err(NegationError::Proof {
                            world: 0,
                            error: RupError::Rejected(_)
                        })
                    ));
                }
            },
        );
    }
}

#[test]
fn sealed_witness_retains_the_observed_profile_and_outlives_scratch() {
    let mut closure = [false; 4];
    let observation = present(
        &[
            RowPrefix {
                end: 1,
                exhausted: true,
            },
            RowPrefix {
                end: 1,
                exhausted: true,
            },
        ],
        &[Some(1)],
        1,
        &[false, true],
        &mut closure,
    );
    with_cnf(1, &[Node::Atom(0)], |encoding| {
        let mut assignments = [Some(false); 2];
        let mut trail = [usize::MAX; 2];
        let mut evaluation = [false, false];
        let result = check_negation(
            encoding,
            observation,
            0,
            &[],
            NegationScratch {
                assignments: &mut assignments,
                trail: &mut trail,
                evaluation: &mut evaluation,
            },
            LIMITS,
        )
        .unwrap();
        evaluation[0] = false;
        let NegationOutcome::Witness(witness) = result else {
            panic!("reachable p refutes universal negation")
        };
        assert_eq!(witness.source(), 1);
        assert_eq!(witness.values(), &[true]);
        assert!(core::ptr::eq(
            witness.values().as_ptr(),
            observation.model().valuation()[1..].as_ptr()
        ));
        assert_eq!(witness.subject().query().world(), 0);
        assert_eq!(witness.work(), 8);
        assert_eq!(assignments, [Some(false); 2]);
        assert_eq!(trail, [usize::MAX; 2]);
        assert_eq!(evaluation, [false, false]);
    });
}

#[test]
fn short_scratch_preserves_every_buffer() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        for short in [
            NegationBuffer::Assignments,
            NegationBuffer::Trail,
            NegationBuffer::Evaluation,
        ] {
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [19, 23];
            let mut evaluation = [true, false];
            let result = check_negation(
                encoding,
                observation,
                0,
                &[bottom_proof(0)],
                NegationScratch {
                    assignments: if short == NegationBuffer::Assignments {
                        &mut assignments[..0]
                    } else {
                        &mut assignments
                    },
                    trail: if short == NegationBuffer::Trail {
                        &mut trail[..0]
                    } else {
                        &mut trail
                    },
                    evaluation: if short == NegationBuffer::Evaluation {
                        &mut evaluation[..0]
                    } else {
                        &mut evaluation
                    },
                },
                LIMITS,
            );
            assert!(
                matches!(result, Err(NegationError::Storage { buffer, required: 1, available: 0 }) if buffer == short)
            );
            assert_eq!(assignments, [Some(true), Some(false)]);
            assert_eq!(trail, [19, 23]);
            assert_eq!(evaluation, [true, false]);
        }
    });
}

#[test]
fn terminal_cycles_need_no_proof_for_unreachable_pending_sources() {
    let mut closure = [false; 9];
    let observation = present(
        &[
            RowPrefix {
                end: 1,
                exhausted: true,
            },
            RowPrefix {
                end: 2,
                exhausted: true,
            },
            RowPrefix {
                end: 2,
                exhausted: false,
            },
        ],
        &[Some(1), Some(0)],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        let outcome = check_negation(
            encoding,
            observation,
            0,
            &[],
            NegationScratch {
                assignments: &mut [None],
                trail: &mut [0],
                evaluation: &mut [true],
            },
            LIMITS,
        )
        .unwrap();
        let NegationOutcome::Proven(proven) = outcome else {
            panic!("Bottom has no witness")
        };
        assert_eq!(proven.work(), 15);
    });
    with_cnf(0, &[Node::Bottom, Node::Imp(0, 0)], |encoding| {
        let outcome = check_negation(
            encoding,
            observation,
            0,
            &[TestProof {
                source: usize::MAX,
                steps: &[],
                literals: &[],
                hints: &[usize::MAX],
            }],
            NegationScratch {
                assignments: &mut [None; 2],
                trail: &mut [0; 2],
                evaluation: &mut [false; 2],
            },
            LIMITS,
        )
        .unwrap();
        let NegationOutcome::Witness(witness) = outcome else {
            panic!("Bottom implies itself")
        };
        assert_eq!(witness.source(), 0);
        assert_eq!(witness.values(), &[]);
    });
}

#[test]
fn failed_source_replay_can_retry_with_the_same_scratch() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        let mut assignments = [Some(true), Some(false)];
        let mut trail = [usize::MAX, 11];
        let mut evaluation = [true, false];
        for hints in [&[1, 1][..], &[1, 2][..]] {
            let result = check_negation(
                encoding,
                observation,
                0,
                &[TestProof {
                    hints,
                    ..bottom_proof(0)
                }],
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                LIMITS,
            );
            if hints == [1, 1] {
                assert!(matches!(
                    result,
                    Err(NegationError::Proof {
                        world: 0,
                        error: RupError::Rejected(_)
                    })
                ));
            } else {
                assert!(matches!(result, Ok(NegationOutcome::Proven(_))));
                assert_eq!(assignments[0], None);
            }
            assert_eq!(assignments[1], Some(false));
            assert_eq!(trail[1], 11);
            assert_eq!(evaluation, [true, false]);
        }
    });
}

#[test]
fn subject_and_dimension_failures_preserve_every_buffer() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        for (world, limits) in [
            (1, LIMITS),
            (
                0,
                Limits {
                    worlds: 0,
                    ..LIMITS
                },
            ),
        ] {
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [7, 11];
            let mut evaluation = [true, false];
            let result = check_negation(
                encoding,
                observation,
                world,
                &[bottom_proof(0)],
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                limits,
            );
            if world == 1 {
                assert!(matches!(
                    result,
                    Err(NegationError::Rejected(NegationRejection::Subject(_)))
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(NegationError::Refused(Refusal::Budget(LimitKind::Worlds)))
                ));
            }
            assert_eq!(assignments, [Some(true), Some(false)]);
            assert_eq!(trail, [7, 11]);
            assert_eq!(evaluation, [true, false]);
        }
    });
}

proptest! {
    #[test]
    fn complete_bottom_proofs_cover_exactly_the_pending_frontier(
        worlds in 1usize..=4,
        edges in prop::collection::vec(any::<bool>(), 16),
        exhausted in prop::collection::vec(any::<bool>(), 4),
        stale in any::<bool>(),
    ) {
        let mut entries = Vec::new();
        let mut prefixes = Vec::new();
        for (source, &closed) in exhausted.iter().enumerate().take(worlds) {
            for target in 0..worlds {
                if edges[source * worlds + target] { entries.push(Some(target)); }
            }
            prefixes.push(RowPrefix { end: entries.len(), exhausted: closed });
        }
        let mut closure = vec![false; worlds * worlds];
        let observation = present(&prefixes, &entries, 0, &[], &mut closure);
        let proofs: Vec<_> = (0..worlds).filter(|&source|
            observation.model().frame().relates(0, source) && !exhausted[source]
        ).map(bottom_proof).collect();
        with_cnf(0, &[Node::Bottom], |encoding| {
            let mut assignments = [Some(stale), Some(!stale)];
            let mut trail = [usize::MAX, 37];
            let mut evaluation = [stale, !stale];
            let result = check_negation(encoding,observation, 0, &proofs, NegationScratch {
                assignments: &mut assignments, trail: &mut trail, evaluation: &mut evaluation,
            }, LIMITS).unwrap();
            let NegationOutcome::Proven(proven) = result else { panic!("Bottom has no witness") };
            assert!(proven.work() <= LIMITS.work);
            assert_eq!(assignments[1], Some(!stale));
            assert_eq!(trail[1], 37);
            assert_eq!(evaluation[1], !stale);
            for omitted in 0..proofs.len() {
                let mut incomplete = proofs.clone();
                let _ = incomplete.remove(omitted);
                let result = check_negation(encoding,observation, 0, &incomplete, NegationScratch {
                    assignments: &mut assignments, trail: &mut trail, evaluation: &mut evaluation,
                }, LIMITS);
                assert!(matches!(result, Err(NegationError::Rejected(_))));
            }
        });
    }
}

#[test]
fn proof_ranges_reject_before_leaf_mutation() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        for table in [ProofTable::Steps, ProofTable::Literals, ProofTable::Hints] {
            for (start, end) in [(2, 1), (0, usize::MAX)] {
                let mut entry = FrontierProof {
                    source: 0,
                    steps: 0..1,
                    literals: 0..0,
                    hints: 0..2,
                };
                let selected = match table {
                    ProofTable::Steps => &mut entry.steps,
                    ProofTable::Literals => &mut entry.literals,
                    ProofTable::Hints => &mut entry.hints,
                };
                *selected = start..end;
                let mut assignments = [Some(true), Some(false)];
                let mut trail = [7, 11];
                let mut evaluation = [true, false];
                let result = encoding.check_negation(
                    observation,
                    0,
                    FrontierProofs {
                        entries: &[entry],
                        steps: &EMPTY,
                        literals: &[],
                        hints: &[1, 2],
                    },
                    NegationScratch {
                        assignments: &mut assignments,
                        trail: &mut trail,
                        evaluation: &mut evaluation,
                    },
                    LIMITS,
                );
                assert!(
                    matches!(result, Err(NegationError::Rejected(NegationRejection::ProofRange {
                    position: 0, table: actual, start: actual_start, end: actual_end, ..
                })) if actual == table && actual_start == start && actual_end == end)
                );
                assert_eq!(assignments, [Some(true), Some(false)]);
                assert_eq!(trail, [7, 11]);
                assert_eq!(evaluation, [true, false]);
            }
        }
    });
}

#[test]
fn shared_offset_proof_ranges_replay_independently() {
    let mut closure = [false; 4];
    let observation = present(
        &[
            RowPrefix {
                end: 1,
                exhausted: false,
            },
            RowPrefix {
                end: 1,
                exhausted: false,
            },
        ],
        &[Some(1)],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        let entries = [0, 1].map(|source| FrontierProof {
            source,
            steps: 1..2,
            literals: 1..1,
            hints: 1..3,
        });
        let steps = [
            RupStep {
                literal_end: usize::MAX,
                hint_end: usize::MAX,
            },
            EMPTY[0],
        ];
        let mut assignments = [Some(true), Some(false)];
        let mut trail = [usize::MAX, 11];
        let mut evaluation = [true, false];
        let result = encoding
            .check_negation(
                observation,
                0,
                FrontierProofs {
                    entries: &entries,
                    steps: &steps,
                    literals: &[Literal::Positive(usize::MAX)],
                    hints: &[usize::MAX, 1, 2, usize::MAX],
                },
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                LIMITS,
            )
            .unwrap();
        let NegationOutcome::Proven(proven) = result else {
            panic!("Bottom has no witness")
        };
        assert_eq!(proven.work(), 24);
        assert_eq!(assignments, [None, Some(false)]);
        assert_eq!(trail[1], 11);
        assert_eq!(evaluation, [true, false]);
    });
}

#[test]
fn later_sources_clear_earlier_positive_assumptions() {
    let mut closure = [false; 4];
    let observation = present(
        &[
            RowPrefix {
                end: 0,
                exhausted: false,
            },
            RowPrefix {
                end: 1,
                exhausted: false,
            },
        ],
        &[Some(0)],
        1,
        &[true, false],
        &mut closure,
    );
    with_cnf(
        1,
        &[Node::Atom(0), Node::Bottom, Node::And(0, 1)],
        |encoding| {
            let entries = [0, 1].map(|source| FrontierProof {
                source,
                steps: 0..1,
                literals: 0..0,
                hints: 0..3,
            });
            let mut assignments = [Some(true); 5];
            let mut trail = [usize::MAX; 5];
            let mut evaluation = [true; 4];
            let result = encoding
                .check_negation(
                    observation,
                    1,
                    FrontierProofs {
                        entries: &entries,
                        steps: &[RupStep {
                            literal_end: 0,
                            hint_end: 3,
                        }],
                        literals: &[],
                        hints: &[7, 5, 3],
                    },
                    NegationScratch {
                        assignments: &mut assignments,
                        trail: &mut trail,
                        evaluation: &mut evaluation,
                    },
                    LIMITS,
                )
                .unwrap();
            assert!(matches!(result, NegationOutcome::Proven(_)));
            assert_eq!(assignments, [None, None, None, None, Some(true)]);
            assert_eq!(trail[4], usize::MAX);
            assert_eq!(evaluation, [true; 4]);
        },
    );
}
