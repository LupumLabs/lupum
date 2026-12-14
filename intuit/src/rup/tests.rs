//! Context identity, strict evidence framing, work bounds, and scratch recovery.

extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use super::*;
use crate::{Formula, LimitKind, Node};

const LIMITS: Limits = Limits {
    worlds: 0,
    atoms: 8,
    nodes: 64,
    cells: 1024,
    work: 16384,
};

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

const NEGATION: [Node; 3] = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
const NEGATION_HINTS: [usize; 4] = [2, 3, 7, 6];

#[test]
fn exact_work_preserves_subject_baseline_and_tails() {
    with_cnf(0, &[Node::Bottom], |cnf| {
        let steps = [RupStep {
            literal_end: 0,
            hint_end: 2,
        }];
        let proof = cnf
            .rup_proof(&steps, &[], &[1, 2], Limits { work: 3, ..LIMITS })
            .unwrap();
        assert_eq!(proof.admission_work(), 3);
        assert_eq!(proof.steps(), steps);
        assert_eq!(proof.hints(), &[1, 2]);
        assert_eq!(proof.literals(), &[]);
        assert!(core::ptr::eq(proof.cnf().ends(), cnf.ends()));
        let mut assignments = [Some(true), Some(false)];
        let mut trail = [usize::MAX, 19];
        let result = proof
            .check(
                &[],
                &mut assignments,
                &mut trail,
                Limits { work: 8, ..LIMITS },
            )
            .unwrap();
        assert_eq!(result.work(), 8);
        assert!(core::ptr::eq(result.cnf().literals(), cnf.literals()));
        assert_eq!(result.assumptions(), &[]);
        assert_eq!(assignments, [None, Some(false)]);
        assert_eq!(trail, [0, 19]);
    });
}

#[test]
fn every_short_work_refuses_and_retry_reinitializes_scratch() {
    with_cnf(0, &[Node::Bottom], |cnf| {
        let proof = cnf
            .rup_proof(
                &[RupStep {
                    literal_end: 0,
                    hint_end: 2,
                }],
                &[],
                &[1, 2],
                LIMITS,
            )
            .unwrap();
        for work in 0..8 {
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [usize::MAX, 19];
            assert_eq!(
                proof
                    .check(&[], &mut assignments, &mut trail, Limits { work, ..LIMITS })
                    .unwrap_err(),
                RupError::Refused(Refusal::Budget(LimitKind::Work))
            );
            assert_eq!(assignments[1], Some(false));
            assert_eq!(trail[1], 19);
            let result = proof
                .check(&[], &mut assignments, &mut trail, LIMITS)
                .unwrap();
            assert_eq!(result.work(), 8);
            assert_eq!(assignments, [None, Some(false)]);
        }
    });
}

#[test]
fn changed_baseline_rechecks_evidence() {
    with_cnf(1, &NEGATION, |cnf| {
        let proof = cnf
            .rup_proof(
                &[RupStep {
                    literal_end: 0,
                    hint_end: 4,
                }],
                &[],
                &NEGATION_HINTS,
                LIMITS,
            )
            .unwrap();
        let mut assignments = [Some(false); 5];
        let mut trail = [usize::MAX; 5];
        let assumptions = [true];
        let result = proof
            .check(&assumptions, &mut assignments, &mut trail, LIMITS)
            .unwrap();
        assert!(core::ptr::eq(result.assumptions(), assumptions.as_slice()));
        assert_eq!(assignments, [Some(true), None, None, None, Some(false)]);
        assert!(matches!(
            proof.check(&[false], &mut assignments, &mut trail, LIMITS),
            Err(RupError::Rejected(RupRejection::NonUnitHint {
                step: 0,
                hint: 0
            }))
        ));
        assert!(
            proof
                .check(&assumptions, &mut assignments, &mut trail, LIMITS)
                .is_ok()
        );
    });
}

#[test]
fn duplicate_base_occurrences_form_one_distinct_unit() {
    let nodes = [
        Node::Atom(0),
        Node::And(0, 0),
        Node::Bottom,
        Node::Imp(1, 2),
    ];
    with_cnf(1, &nodes, |cnf| {
        let proof = cnf
            .rup_proof(
                &[RupStep {
                    literal_end: 0,
                    hint_end: 5,
                }],
                &[],
                &[10, 6, 9, 5, 2],
                LIMITS,
            )
            .unwrap();
        let mut assignments = [None; 5];
        let mut trail = [usize::MAX; 5];
        assert!(
            proof
                .check(&[true], &mut assignments, &mut trail, LIMITS)
                .is_ok()
        );
        assert_eq!(assignments, [Some(true), None, None, None, None]);
    });
}

#[test]
fn learned_clause_publication_rolls_back_candidate_negation() {
    with_cnf(1, &NEGATION, |cnf| {
        let steps = [
            RupStep {
                literal_end: 1,
                hint_end: 1,
            },
            RupStep {
                literal_end: 1,
                hint_end: 5,
            },
        ];
        let proof = cnf
            .rup_proof(&steps, &[Literal::Positive(1)], &[2, 8, 3, 7, 6], LIMITS)
            .unwrap();
        let mut assignments = [None; 4];
        let mut trail = [usize::MAX; 4];
        assert!(
            proof
                .check(&[true], &mut assignments, &mut trail, LIMITS)
                .is_ok()
        );
        assert_eq!(assignments, [Some(true), None, None, None]);
    });
}

#[test]
fn immediate_baseline_conflict_requires_no_hints() {
    with_cnf(1, &NEGATION, |cnf| {
        let steps = [
            RupStep {
                literal_end: 1,
                hint_end: 0,
            },
            RupStep {
                literal_end: 1,
                hint_end: 4,
            },
        ];
        let proof = cnf
            .rup_proof(&steps, &[Literal::Positive(0)], &NEGATION_HINTS, LIMITS)
            .unwrap();
        let mut assignments = [None; 4];
        let mut trail = [usize::MAX; 4];
        assert!(
            proof
                .check(&[true], &mut assignments, &mut trail, LIMITS)
                .is_ok()
        );
        let steps = [
            RupStep {
                literal_end: 1,
                hint_end: 1,
            },
            RupStep {
                literal_end: 1,
                hint_end: 5,
            },
        ];
        let proof = cnf
            .rup_proof(&steps, &[Literal::Positive(0)], &[1, 2, 3, 7, 6], LIMITS)
            .unwrap();
        assert_eq!(
            proof
                .check(&[true], &mut assignments, &mut trail, LIMITS)
                .unwrap_err(),
            RupError::Rejected(RupRejection::HintSuffix { step: 0, hint: 0 })
        );
    });
}

#[test]
fn strict_hints_reject_redundancy_suffixes_and_missing_conflict() {
    with_cnf(0, &[Node::Bottom], |cnf| {
        for (hints, expected) in [
            (&[][..], RupRejection::MissingConflict { step: 0 }),
            (&[1][..], RupRejection::MissingConflict { step: 0 }),
            (
                &[1, 1, 2][..],
                RupRejection::SatisfiedHint { step: 0, hint: 1 },
            ),
            (
                &[1, 2, 1][..],
                RupRejection::HintSuffix { step: 0, hint: 2 },
            ),
        ] {
            let steps = [RupStep {
                literal_end: 0,
                hint_end: hints.len(),
            }];
            let proof = cnf.rup_proof(&steps, &[], hints, LIMITS).unwrap();
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [usize::MAX, 23];
            assert_eq!(
                proof
                    .check(&[], &mut assignments, &mut trail, LIMITS)
                    .unwrap_err(),
                RupError::Rejected(expected)
            );
            assert_eq!((assignments[1], trail[1]), (Some(false), 23));
        }
    });
}

#[test]
fn admission_checks_the_entire_frame_and_canonical_candidates() {
    with_cnf(0, &[Node::Bottom], |cnf| {
        let last = RupStep {
            literal_end: 0,
            hint_end: 2,
        };
        assert_eq!(
            cnf.rup_proof(&[], &[], &[], LIMITS).unwrap_err(),
            RupRejection::EmptyProof.into()
        );
        assert!(matches!(
            cnf.rup_proof(&[last], &[], &[1, 2, 1], LIMITS),
            Err(RupError::Rejected(RupRejection::Tail {
                table: RupTable::Hints,
                ..
            }))
        ));
        assert!(matches!(
            cnf.rup_proof(
                &[RupStep {
                    literal_end: usize::MAX,
                    hint_end: 0
                }],
                &[],
                &[],
                LIMITS
            ),
            Err(RupError::Rejected(RupRejection::End { .. }))
        ));
        assert!(matches!(
            cnf.rup_proof(&[last, last], &[], &[1, 2], LIMITS),
            Err(RupError::Rejected(RupRejection::EarlyEmpty { .. }))
        ));
        for id in [0, 3, usize::MAX] {
            assert!(matches!(
                cnf.rup_proof(
                    &[RupStep {
                        literal_end: 0,
                        hint_end: 1
                    }],
                    &[],
                    &[id],
                    LIMITS
                ),
                Err(RupError::Rejected(RupRejection::Hint { .. }))
            ));
        }
        for literals in [
            &[Literal::Positive(0), Literal::Positive(0)][..],
            &[Literal::Positive(0), Literal::Negative(0)][..],
        ] {
            let steps = [
                RupStep {
                    literal_end: 2,
                    hint_end: 0,
                },
                RupStep {
                    literal_end: 2,
                    hint_end: 2,
                },
            ];
            assert!(matches!(
                cnf.rup_proof(&steps, literals, &[1, 2], LIMITS),
                Err(RupError::Rejected(RupRejection::LiteralOrder { .. }))
            ));
        }
        let steps = [
            RupStep {
                literal_end: 1,
                hint_end: 0,
            },
            RupStep {
                literal_end: 1,
                hint_end: 2,
            },
        ];
        assert!(matches!(
            cnf.rup_proof(&steps, &[Literal::Negative(usize::MAX)], &[1, 2], LIMITS),
            Err(RupError::Rejected(RupRejection::Literal { .. }))
        ));
        assert_eq!(
            cnf.rup_proof(&[last], &[], &[1, 2], Limits { work: 2, ..LIMITS })
                .unwrap_err(),
            Refusal::Budget(LimitKind::Work).into()
        );
    });
}

#[test]
fn capacity_and_assumption_shape_failures_preserve_every_buffer() {
    with_cnf(0, &[Node::Bottom], |cnf| {
        let proof = cnf
            .rup_proof(
                &[RupStep {
                    literal_end: 0,
                    hint_end: 2,
                }],
                &[],
                &[1, 2],
                LIMITS,
            )
            .unwrap();
        let mut assignments = [Some(true), Some(false)];
        let mut trail = [17, 19];
        assert!(matches!(
            proof.check(&[true], &mut assignments, &mut trail, LIMITS),
            Err(RupError::Rejected(RupRejection::Assumptions { .. }))
        ));
        assert!(matches!(
            proof.check(&[], &mut assignments[..0], &mut trail, LIMITS),
            Err(RupError::Storage {
                buffer: RupBuffer::Assignments,
                ..
            })
        ));
        assert!(matches!(
            proof.check(&[], &mut assignments, &mut trail[..0], LIMITS),
            Err(RupError::Storage {
                buffer: RupBuffer::Trail,
                ..
            })
        ));
        assert!(matches!(
            proof.check(
                &[],
                &mut assignments,
                &mut trail,
                Limits { cells: 2, ..LIMITS }
            ),
            Err(RupError::Refused(Refusal::Budget(LimitKind::Cells)))
        ));
        assert_eq!(assignments, [Some(true), Some(false)]);
        assert_eq!(trail, [17, 19]);
    });
}

fn classical(nodes: &[Node], atoms: &[bool]) -> bool {
    let mut values = Vec::new();
    for node in nodes {
        values.push(match *node {
            Node::Atom(a) => atoms[a],
            Node::Bottom => false,
            Node::Top => true,
            Node::And(a, b) => values[a] && values[b],
            Node::Or(a, b) => values[a] || values[b],
            Node::Imp(a, b) => !values[a] || values[b],
        });
    }
    *values.last().unwrap()
}

proptest! {
    #[test]
    fn arbitrary_learned_prefixes_fill_and_restore_the_trail(
        candidates in prop::collection::vec(prop::array::uniform4(any::<bool>()), 1..6),
        cut in any::<usize>(),
    ) {
        with_cnf(2, &[Node::Atom(0), Node::Atom(1), Node::Bottom], |cnf| {
            let mut steps = Vec::new();
            let mut literals = Vec::new();
            let mut hints = Vec::new();
            for candidate in candidates {
                for (variable, positive) in candidate.into_iter().enumerate() {
                    literals.push(if positive { Literal::Positive(variable) } else { Literal::Negative(variable) });
                }
                hints.extend([cnf.ends().len() - 1, cnf.ends().len()]);
                steps.push(RupStep { literal_end: literals.len(), hint_end: hints.len() });
            }
            hints.extend([cnf.ends().len() - 1, cnf.ends().len()]);
            steps.push(RupStep { literal_end: literals.len(), hint_end: hints.len() });
            let proof = cnf.rup_proof(&steps, &literals, &hints, LIMITS).unwrap();
            let mut assignments = vec![Some(true); cnf.variables() + 1];
            let mut trail = vec![usize::MAX; cnf.variables() + 1];
            let work = proof.check(&[false; 2], &mut assignments, &mut trail, LIMITS).unwrap().work();
            assert_eq!(&assignments[..cnf.variables()], &[None; 5]);
            assert!(matches!(proof.check(&[false; 2], &mut assignments, &mut trail,
                Limits { work: cut % work, ..LIMITS }), Err(RupError::Refused(Refusal::Budget(LimitKind::Work)))));
            let retried = proof.check(&[false; 2], &mut assignments, &mut trail, Limits { work, ..LIMITS }).unwrap();
            assert_eq!(retried.work(), work);
            assert_eq!(&assignments[..cnf.variables()], &[None; 5]);
            assert_eq!(assignments[cnf.variables()], Some(true));
            assert_eq!(trail[cnf.variables()], usize::MAX);
        });
    }

    #[test]
    fn arbitrary_admitted_replay_never_refutes_a_countermodel(
        raw in prop::collection::vec((0u8..6, 0usize..16, 0usize..16), 1..7),
        assumptions in prop::array::uniform2(any::<bool>()),
        hints in prop::collection::vec(0usize..32, 0..24),
        work in 0usize..256,
    ) {
        let mut nodes = Vec::new();
        for (kind, a, b) in raw {
            let position = nodes.len();
            nodes.push(match (kind, position) {
                (1, _) => Node::Bottom, (2, _) => Node::Top,
                (0, _) | (_, 0) => Node::Atom(a % 2), (3, _) => Node::And(a % position, b % position),
                (4, _) => Node::Or(a % position, b % position), _ => Node::Imp(a % position, b % position),
            });
        }
        with_cnf(2, &nodes, |cnf| {
            let steps = [RupStep { literal_end: 0, hint_end: hints.len() }];
            if let Ok(proof) = cnf.rup_proof(&steps, &[], &hints, LIMITS) {
                let mut assignments = vec![Some(false); cnf.variables() + 2];
                let mut trail = vec![usize::MAX; cnf.variables() + 2];
                if let Ok(result) = proof.check(&assumptions, &mut assignments, &mut trail, Limits { work, ..LIMITS }) {
                    assert!(result.work() <= work);
                    for bits in 0..4 {
                        let atoms = [bits & 1 != 0, bits & 2 != 0];
                        if assumptions.iter().zip(atoms).all(|(required, value)| !required || value) {
                            assert!(!classical(&nodes, &atoms));
                        }
                    }
                }
                assert_eq!(&assignments[cnf.variables()..], &[Some(false); 2]);
                assert_eq!(&trail[cnf.variables()..], &[usize::MAX; 2]);
            }
        });
    }
}
