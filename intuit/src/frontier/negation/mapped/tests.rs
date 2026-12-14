//! Representative coverage, deferred publication, and shared work.

extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use super::*;
use crate::{
    Formula, FrontierProof, LimitKind, Literal, NegationBuffer, Node, Presentation, ProofTable,
    Refusal, RowPrefix, Rows, RupError, RupRejection, RupStep,
};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 32,
    cells: 256,
    work: 100_000,
};

fn present<'r, 'm>(
    prefixes: &'r [RowPrefix],
    entries: &'r [Option<usize>],
    atoms: usize,
    values: &'m [bool],
    closure: &'m mut [bool],
) -> Presentation<'r, 'm> {
    Rows::new(prefixes, entries, LIMITS)
        .unwrap()
        .reachability(closure, LIMITS)
        .unwrap()
        .with_valuation(atoms, values, LIMITS)
        .unwrap()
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

fn entry(source: usize) -> FrontierProof {
    FrontierProof {
        source,
        steps: 0..1,
        literals: 0..0,
        hints: 0..2,
    }
}

fn tables(entries: &[FrontierProof]) -> FrontierProofs<'_> {
    FrontierProofs {
        entries,
        steps: &[RupStep {
            literal_end: 0,
            hint_end: 2,
        }],
        literals: &[],
        hints: &[1, 2],
    }
}

#[test]
fn later_representative_charges_deferral_and_does_not_retain_evidence() {
    let mut closure = [false; 4];
    let observation = present(
        &[RowPrefix {
            end: 1,
            exhausted: false,
        }; 2],
        &[Some(1)],
        0,
        &[],
        &mut closure,
    );
    with_cnf(0, &[Node::Bottom], |encoding| {
        for work in 0..=13 {
            let mut assignments = [Some(true), Some(false)];
            let mut trail = [usize::MAX, 41];
            let mut evaluation = [true, false];
            let result = {
                let mapping = vec![Some(1), Some(1)];
                let cover = observation.check_cover(0, &mapping, LIMITS).unwrap();
                assert_eq!(cover.work(), 2);
                encoding.check_covered_negation(
                    cover,
                    tables(&[entry(1)]),
                    NegationScratch {
                        assignments: &mut assignments,
                        trail: &mut trail,
                        evaluation: &mut evaluation,
                    },
                    Limits { work, ..LIMITS },
                )
            };
            if work == 13 {
                let NegationOutcome::Proven(proven) = result.unwrap() else {
                    panic!("Bottom has no witness")
                };
                assert_eq!(proven.work(), 13);
                assert_eq!(proven.subject().query().world(), 0);
                assert!(core::ptr::eq(
                    proven.subject().query().formula().nodes(),
                    encoding.formula().nodes()
                ));
                assert!(core::ptr::eq(
                    proven.subject().observation().model().valuation(),
                    observation.model().valuation()
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(NegationError::Refused(Refusal::Budget(LimitKind::Work))
                        | NegationError::Proof {
                            world: 1,
                            error: RupError::Refused(Refusal::Budget(LimitKind::Work)),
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
fn representative_failure_or_incomplete_names_cannot_publish() {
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
                exhausted: false,
            },
        ],
        &[Some(1), Some(2)],
        0,
        &[],
        &mut closure,
    );
    let cover = observation
        .check_cover(0, &[None, Some(2), Some(2)], LIMITS)
        .unwrap();
    with_cnf(0, &[Node::Bottom], |encoding| {
        for (entries, expected) in [
            (vec![], NegationRejection::MissingProof { source: 2 }),
            (
                vec![entry(1)],
                NegationRejection::ProofSource {
                    position: 0,
                    expected: 2,
                    actual: 1,
                },
            ),
            (
                vec![entry(2), entry(2)],
                NegationRejection::ProofTail { position: 1 },
            ),
        ] {
            assert_eq!(
                encoding
                    .check_covered_negation(
                        cover,
                        tables(&entries),
                        NegationScratch {
                            assignments: &mut [None],
                            trail: &mut [0],
                            evaluation: &mut [true]
                        },
                        LIMITS,
                    )
                    .unwrap_err(),
                NegationError::Rejected(expected)
            );
        }
    });
    with_cnf(0, &[Node::Top], |encoding| {
        assert!(matches!(
            encoding.check_covered_negation(
                cover,
                tables(&[entry(2)]),
                NegationScratch {
                    assignments: &mut [Some(true)],
                    trail: &mut [usize::MAX],
                    evaluation: &mut [false]
                },
                LIMITS,
            ),
            Err(NegationError::Proof { world: 2, .. })
        ));
    });
}

#[test]
fn sealed_witness_precedes_later_malformed_representatives() {
    let mut closure = [false; 9];
    let observation = present(
        &[
            RowPrefix {
                end: 2,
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
        &[Some(1), Some(2)],
        1,
        &[false, true, false],
        &mut closure,
    );
    let cover = observation
        .check_cover(0, &[None, None, Some(2)], LIMITS)
        .unwrap();
    with_cnf(1, &[Node::Atom(0)], |encoding| {
        let malformed = [FrontierProof {
            source: usize::MAX,
            hints: 7..9,
            ..entry(2)
        }];
        let mut assignments = [Some(false); 3];
        let mut trail = [37; 3];
        let mut evaluation = [false, true];
        let result = encoding
            .check_covered_negation(
                cover,
                tables(&malformed),
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                LIMITS,
            )
            .unwrap();
        let NegationOutcome::Witness(witness) = result else {
            panic!("sealed p is a witness")
        };
        assert_eq!(witness.source(), 1);
        assert_eq!(witness.values(), &[true]);
        assert!(core::ptr::eq(
            witness.values().as_ptr(),
            observation.model().valuation()[1..].as_ptr()
        ));
        assert_eq!(assignments, [Some(false); 3]);
        assert_eq!(trail, [37; 3]);
        assert!(evaluation[1]);
        let independent = encoding
            .check_negation(
                observation,
                0,
                tables(&malformed),
                NegationScratch {
                    assignments: &mut [None; 2],
                    trail: &mut [0; 2],
                    evaluation: &mut [false],
                },
                LIMITS,
            )
            .unwrap();
        let NegationOutcome::Witness(independent) = independent else {
            panic!("same sealed source")
        };
        assert_eq!(witness.work(), independent.work());
    });
}

#[test]
fn fresh_preflight_limits_and_storage_preserve_all_scratch() {
    let mut closure = [false; 4];
    let observation = present(
        &[RowPrefix {
            end: 1,
            exhausted: false,
        }; 2],
        &[Some(1)],
        1,
        &[false, true],
        &mut closure,
    );
    let cover = observation.check_cover(0, &[Some(0); 2], LIMITS).unwrap();
    with_cnf(1, &[Node::Bottom], |encoding| {
        for limits in [
            Limits {
                worlds: 1,
                ..LIMITS
            },
            Limits { atoms: 0, ..LIMITS },
            Limits { nodes: 0, ..LIMITS },
            Limits { cells: 1, ..LIMITS },
        ] {
            let mut assignments = [Some(true); 3];
            let mut trail = [29; 3];
            let mut evaluation = [true; 2];
            assert!(matches!(
                encoding.check_covered_negation(
                    cover,
                    tables(&[entry(0)]),
                    NegationScratch {
                        assignments: &mut assignments,
                        trail: &mut trail,
                        evaluation: &mut evaluation
                    },
                    limits,
                ),
                Err(NegationError::Refused(_))
            ));
            assert_eq!(assignments, [Some(true); 3]);
            assert_eq!(trail, [29; 3]);
            assert_eq!(evaluation, [true; 2]);
        }
        for short in [
            NegationBuffer::Assignments,
            NegationBuffer::Trail,
            NegationBuffer::Evaluation,
        ] {
            let mut assignments = [Some(true); 3];
            let mut trail = [29; 3];
            let mut evaluation = [true; 2];
            assert!(
                matches!(encoding.check_covered_negation(cover, tables(&[entry(0)]),
                NegationScratch {
                    assignments: if short == NegationBuffer::Assignments { &mut assignments[..1] } else { &mut assignments },
                    trail: if short == NegationBuffer::Trail { &mut trail[..1] } else { &mut trail },
                    evaluation: if short == NegationBuffer::Evaluation { &mut evaluation[..0] } else { &mut evaluation },
                }, LIMITS,
            ), Err(NegationError::Storage { buffer, .. }) if buffer == short)
            );
            assert_eq!(assignments, [Some(true); 3]);
            assert_eq!(trail, [29; 3]);
            assert_eq!(evaluation, [true; 2]);
        }
    });
}

#[test]
fn nonzero_root_defers_a_cycle_without_visiting_unreachable_evidence() {
    let mut closure = [false; 16];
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
            RowPrefix {
                end: 3,
                exhausted: false,
            },
            RowPrefix {
                end: 3,
                exhausted: false,
            },
        ],
        &[Some(2), Some(1), Some(3)],
        0,
        &[],
        &mut closure,
    );
    let cover = observation
        .check_cover(1, &[None, Some(3), Some(3), Some(3)], LIMITS)
        .unwrap();
    with_cnf(0, &[Node::Bottom], |encoding| {
        let result = encoding
            .check_covered_negation(
                cover,
                tables(&[entry(3)]),
                NegationScratch {
                    assignments: &mut [None],
                    trail: &mut [0],
                    evaluation: &mut [false],
                },
                LIMITS,
            )
            .unwrap();
        let NegationOutcome::Proven(proven) = result else {
            panic!("Bottom")
        };
        assert_eq!(proven.subject().query().world(), 1);
        assert_eq!(proven.work(), 15);
    });
}

#[test]
fn covered_sources_do_not_replay_a_representatives_strict_hints() {
    let mut closure = [false; 4];
    let observation = present(
        &[RowPrefix {
            end: 1,
            exhausted: false,
        }; 2],
        &[Some(1)],
        1,
        &[false, true],
        &mut closure,
    );
    let cover = observation.check_cover(0, &[Some(0); 2], LIMITS).unwrap();
    with_cnf(
        1,
        &[
            Node::Atom(0),
            Node::Bottom,
            Node::Imp(0, 1),
            Node::And(0, 2),
        ],
        |encoding| {
            let steps = [RupStep {
                literal_end: 0,
                hint_end: 6,
            }];
            let hints = [10, 7, 1, 8, 3, 6];
            let selected = FrontierProof {
                hints: 0..6,
                ..entry(0)
            };
            let proofs = FrontierProofs {
                entries: core::slice::from_ref(&selected),
                steps: &steps,
                literals: &[],
                hints: &hints,
            };
            let result = encoding.check_covered_negation(
                cover,
                proofs,
                NegationScratch {
                    assignments: &mut [Some(true); 5],
                    trail: &mut [usize::MAX; 5],
                    evaluation: &mut [false; 4],
                },
                LIMITS,
            );
            assert!(
                matches!(result, Ok(NegationOutcome::Proven(_))),
                "{result:?}"
            );
            let result = encoding.check_negation(
                observation,
                0,
                FrontierProofs {
                    entries: &[
                        selected.clone(),
                        FrontierProof {
                            source: 1,
                            ..selected.clone()
                        },
                    ],
                    ..proofs
                },
                NegationScratch {
                    assignments: &mut [None; 5],
                    trail: &mut [0; 5],
                    evaluation: &mut [false; 4],
                },
                LIMITS,
            );
            assert!(
                matches!(
                    result,
                    Err(NegationError::Proof {
                        world: 1,
                        error: RupError::Rejected(RupRejection::SatisfiedHint { step: 0, hint: 2 }),
                    })
                ),
                "{result:?}"
            );
        },
    );
}

#[test]
fn deferred_range_failure_preserves_scratch_and_replay_failure_can_retry() {
    let mut closure = [false; 4];
    let observation = present(
        &[RowPrefix {
            end: 1,
            exhausted: false,
        }; 2],
        &[Some(1)],
        0,
        &[],
        &mut closure,
    );
    let cover = observation.check_cover(0, &[Some(1); 2], LIMITS).unwrap();
    with_cnf(0, &[Node::Bottom], |encoding| {
        let mut assignments = [Some(true), Some(false)];
        let mut trail = [usize::MAX, 41];
        let mut evaluation = [true, false];
        for table in [ProofTable::Steps, ProofTable::Literals, ProofTable::Hints] {
            let mut selected = entry(1);
            *match table {
                ProofTable::Steps => &mut selected.steps,
                ProofTable::Literals => &mut selected.literals,
                ProofTable::Hints => &mut selected.hints,
            } = 0..usize::MAX;
            let result = encoding.check_covered_negation(
                cover,
                tables(&[selected]),
                NegationScratch {
                    assignments: &mut assignments,
                    trail: &mut trail,
                    evaluation: &mut evaluation,
                },
                LIMITS,
            );
            assert!(
                matches!(result, Err(NegationError::Rejected(NegationRejection::ProofRange {
                position: 0, table: actual, ..
            })) if actual == table)
            );
            assert_eq!(assignments, [Some(true), Some(false)]);
            assert_eq!(trail, [usize::MAX, 41]);
            assert_eq!(evaluation, [true, false]);
        }
        for hints in [&[1, 1][..], &[1, 2][..]] {
            let result = encoding.check_covered_negation(
                cover,
                FrontierProofs {
                    hints,
                    ..tables(&[entry(1)])
                },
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
                        world: 1,
                        error: RupError::Rejected(_)
                    })
                ));
            } else {
                assert!(matches!(result, Ok(NegationOutcome::Proven(_))));
                assert_eq!(assignments[0], None);
            }
            assert_eq!(assignments[1], Some(false));
            assert_eq!(trail[1], 41);
            assert_eq!(evaluation, [true, false]);
        }
    });
}

proptest! {
    #[test]
    fn identity_and_compression_match_independent_receipts(
        rows in prop::collection::vec((any::<bool>(), any::<bool>(), any::<u8>()), 1..7),
        root_seed in 0usize..7, atoms in 0usize..4, last in any::<bool>(),
    ) {
        let worlds = rows.len();
        let root = root_seed % worlds;
        let mut entries = Vec::new();
        let mut prefixes = Vec::new();
        for &(_, exhausted, edges) in &rows {
            entries.extend((0..worlds).filter(|&target| edges & (1 << target) != 0).map(Some));
            prefixes.push(RowPrefix { end: entries.len(), exhausted });
        }
        let mut reached = vec![false; worlds];
        let mut pending_walk = vec![root];
        while let Some(source) = pending_walk.pop() {
            if !reached[source] {
                reached[source] = true;
                pending_walk.extend((0..worlds).filter(|&target| rows[source].2 & (1 << target) != 0));
            }
        }
        let values = vec![false; worlds * atoms];
        let mut closure = vec![false; worlds * worlds];
        let observation = present(&prefixes, &entries, atoms, &values, &mut closure);
        let pending: Vec<_> = (0..worlds).filter(|&s| reached[s] && !prefixes[s].exhausted).collect();
        let identity: Vec<_> = (0..worlds).map(|s| pending.contains(&s).then_some(s)).collect();
        let mut representatives: Vec<_> = pending.iter().copied().filter(|&s| rows[s].0).collect();
        if representatives.is_empty() {
            representatives.extend(if last { pending.last() } else { pending.first() }.copied());
        }
        let mapping: Vec<_> = (0..worlds).map(|s| {
            if !pending.contains(&s) { None }
            else if representatives.contains(&s) { Some(s) }
            else { Some(representatives[s % representatives.len()]) }
        }).collect();
        let all: Vec<_> = pending.iter().map(|&s| entry(s)).collect();
        let chosen: Vec<_> = representatives.into_iter().map(entry).collect();
        with_cnf(atoms, &[Node::Bottom], |encoding| {
            let run = |map: Option<&[Option<usize>]>, records: &[FrontierProof], work| {
                let mut assignments = vec![Some(true); encoding.variables()];
                let mut trail = vec![usize::MAX; encoding.variables()];
                let mut evaluation = [true];
                let scratch = NegationScratch { assignments: &mut assignments, trail: &mut trail, evaluation: &mut evaluation };
                let limits = Limits { work, ..LIMITS };
                match map {
                    None => encoding.check_negation(observation, root, tables(records), scratch, limits),
                    Some(mapping) => encoding.check_covered_negation(observation.check_cover(root, mapping, LIMITS).unwrap(), tables(records), scratch, limits),
                }
            };
            let NegationOutcome::Proven(independent) = run(None, &all, LIMITS.work).unwrap() else { panic!("Bottom") };
            let NegationOutcome::Proven(identical) = run(Some(&identity), &all, LIMITS.work).unwrap() else { panic!("Bottom") };
            let NegationOutcome::Proven(compressed) = run(Some(&mapping), &chosen, LIMITS.work).unwrap() else { panic!("Bottom") };
            assert_eq!(identical.work(), independent.work());
            let leaf = encoding.rup_proof(tables(&all).steps, &[], &[1, 2], LIMITS).unwrap();
            let mut assignments = vec![None; encoding.variables()];
            let mut trail = vec![0; encoding.variables()];
            let assumptions = vec![false; atoms];
            let refutation = leaf.check(&assumptions, &mut assignments, &mut trail, LIMITS).unwrap();
            let omitted = pending.len() - chosen.len();
            assert_eq!(compressed.work() + omitted * (leaf.admission_work() + refutation.work()), independent.work());
            assert!(run(Some(&mapping), &chosen, compressed.work()).is_ok());
            assert!(run(Some(&mapping), &chosen, compressed.work() - 1).is_err());
        });
    }
}
