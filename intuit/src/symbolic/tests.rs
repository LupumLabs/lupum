extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use super::*;
use crate::{Error, Frame, LimitKind, Model, Node, Refusal, Rejection};

const UNLIMITED: Limits = Limits {
    worlds: usize::MAX,
    atoms: usize::MAX,
    nodes: usize::MAX,
    cells: usize::MAX,
    work: usize::MAX,
};

const NODES23: [Node; 8] = [
    Node::Atom(0),
    Node::Bottom,
    Node::Imp(0, 1),
    Node::Imp(2, 1),
    Node::Or(3, 3),
    Node::And(4, 3),
    Node::Top,
    Node::Imp(6, 0),
];
const WEIGHTS23: [usize; 1] = [1];
const DEMANDS23: [usize; 2] = [2, 3];
const MINIMA23: [usize; 2] = [0, 3];
const PARENTS23: [Option<SymbolicParent>; 2] = [
    None,
    Some(SymbolicParent {
        previous: 0,
        demand: 1,
    }),
];
const F0: SymbolicCutoff = SymbolicCutoff::Finite(0);
const F1: SymbolicCutoff = SymbolicCutoff::Finite(1);
const F2: SymbolicCutoff = SymbolicCutoff::Finite(2);
const F3: SymbolicCutoff = SymbolicCutoff::Finite(3);
const INF: SymbolicCutoff = SymbolicCutoff::Infinity;
const CUTOFFS23: [SymbolicCutoff; 32] = [
    F0, F1, INF, INF, // atom
    F0, F1, F0, F1, // bottom
    F2, F1, F0, F1, // negation
    F0, F3, INF, INF, // double negation
    F0, F3, INF, INF, // shared disjunction
    F0, F3, INF, INF, // shared conjunction
    INF, INF, INF, INF, // top
    F0, F1, INF, INF, // top implying atom
];

fn evidence23() -> SymbolicCandidate<'static> {
    SymbolicCandidate {
        phase: SymbolicPhase { lo: 0, hi: 1 },
        minima: &MINIMA23,
        parents: &PARENTS23,
        cutoffs: &CUTOFFS23,
    }
}

fn check23(
    evidence: SymbolicCandidate<'_>,
) -> Result<SymbolicArtifact<'_, '_, '_, '_>, SymbolicError> {
    Formula::new(1, &NODES23, UNLIMITED)
        .unwrap()
        .check_symbolic(&WEIGHTS23, &DEMANDS23, evidence, UNLIMITED)
}

fn artifact23() -> SymbolicArtifact<'static, 'static, 'static, 'static> {
    check23(evidence23()).unwrap()
}

const NODES4: [Node; 3] = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
const MINIMA4: [usize; 1] = [0];
const PARENTS4: [Option<SymbolicParent>; 1] = [None];
const CUTOFFS4: [SymbolicCutoff; 6] = [F0, INF, F0, F0, F0, F0];

fn evidence4() -> SymbolicCandidate<'static> {
    SymbolicCandidate {
        phase: SymbolicPhase { lo: 1, hi: 3 },
        minima: &MINIMA4,
        parents: &PARENTS4,
        cutoffs: &CUTOFFS4,
    }
}

fn artifact4() -> SymbolicArtifact<'static, 'static, 'static, 'static> {
    Formula::new(1, &NODES4, UNLIMITED)
        .unwrap()
        .check_symbolic(&[1], &[4], evidence4(), UNLIMITED)
        .unwrap()
}

fn refused(error: SymbolicError, refusal: Refusal) {
    assert_eq!(error, SymbolicError::Refused(refusal));
}

#[test]
fn accepts_shared_nontrivial_rows_and_retains_exact_inputs() {
    let artifact = artifact23();
    assert_eq!(artifact.modulus(), 1);
    assert_eq!(artifact.delta(), 2);
    assert_eq!(artifact.masks(), 2);
    assert_eq!(artifact.phase(), SymbolicPhase { lo: 0, hi: 1 });
    assert!(core::ptr::eq(artifact.formula().nodes(), &NODES23));
    assert!(core::ptr::eq(artifact.weights(), &WEIGHTS23));
    assert!(core::ptr::eq(artifact.demands(), &DEMANDS23));
    assert!(core::ptr::eq(artifact.minima(), &MINIMA23));
    assert!(core::ptr::eq(artifact.parents(), &PARENTS23));
    assert!(core::ptr::eq(artifact.cutoffs(), &CUTOFFS23));
    let answer = artifact.query(4, 0, 1, UNLIMITED).unwrap();
    assert_eq!(answer.node(), 4);
    assert_eq!(answer.mask(), 0);
    assert_eq!(answer.credit(), 1);
    assert_eq!(answer.artifact().phase(), artifact.phase());
    assert!(answer.is_forced());
}

#[test]
fn neutral_hole_and_not_forced_are_distinct_from_negation() {
    let artifact = artifact23();
    assert!(artifact.query(3, 0, 1, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(3, 0, 2, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(3, 0, 3, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(0, 0, 1, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(2, 0, 1, UNLIMITED).unwrap().is_forced());
    assert_eq!(artifact.cutoffs()[5], F1);
    for credit in [0, 1, 2, 3, 8, usize::MAX] {
        assert!(artifact.query(6, 0, credit, UNLIMITED).unwrap().is_forced());
        assert!(artifact.query(0, 1, credit, UNLIMITED).unwrap().is_forced());
    }
}

#[test]
fn singleton_normalization_and_zero_acquisition_cost() {
    let artifact = artifact4();
    assert_eq!(artifact.modulus(), 4);
    assert_eq!(artifact.delta(), 1);
    assert!(artifact.query(0, 1, 0, UNLIMITED).unwrap().is_forced());
    // Potential 1 is in phase even though raw credit residue 0 is outside it.
    assert!(!artifact.query(2, 0, 1, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(2, 0, 2, UNLIMITED).unwrap().is_forced());
    assert_eq!(arithmetic::level(0, 1, 4).unwrap(), 0);
    assert_eq!(arithmetic::level(1, 1, 4).unwrap(), 0);
}

#[test]
fn phase_boundaries_reject_before_any_logical_answer() {
    let artifact = artifact4();
    for (credit, phase) in [(0, 0), (3, 3), (4, 0)] {
        assert_eq!(
            artifact.query(0, 0, credit, UNLIMITED).unwrap_err(),
            SymbolicError::Rejected(SymbolicRejection::QueryPhase {
                phase,
                lo: 1,
                hi: 3
            }),
        );
    }
    let scan_only = Limits {
        work: 1,
        ..UNLIMITED
    };
    assert!(matches!(
        artifact.query(0, 0, 0, scan_only),
        Err(SymbolicError::Rejected(
            SymbolicRejection::QueryPhase { .. }
        ))
    ));
    refused(
        artifact.query(0, 0, 1, scan_only).unwrap_err(),
        Refusal::Budget(LimitKind::Work),
    );
}

#[test]
fn empty_atoms_have_one_mask_and_empty_acquisition_fold() {
    let nodes = [Node::Bottom, Node::Top, Node::Imp(1, 1)];
    let cutoffs = [F0, F1, INF, INF, INF, INF];
    let artifact = Formula::new(0, &nodes, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[],
            &DEMANDS23,
            SymbolicCandidate {
                cutoffs: &cutoffs,
                ..evidence23()
            },
            UNLIMITED,
        )
        .unwrap();
    assert_eq!(artifact.masks(), 1);
    assert_eq!(artifact.work(), 39);
    for credit in [0, 1, 2, 5, usize::MAX] {
        assert!(!artifact.query(0, 0, credit, UNLIMITED).unwrap().is_forced());
        let answer = artifact.query(2, 0, credit, UNLIMITED).unwrap();
        assert!(answer.is_forced());
        assert_eq!(answer.work(), 1);
    }
    assert!(matches!(
        Formula::new(0, &[], UNLIMITED),
        Err(Error::Rejected(Rejection::EmptyFormula))
    ));
}

#[test]
fn rejects_empty_zero_or_noncanonical_original_menu() {
    let formula = Formula::new(1, &NODES23, UNLIMITED).unwrap();
    for (demands, rejection) in [
        (&[][..], SymbolicRejection::EmptyMenu),
        (&[0][..], SymbolicRejection::ZeroDemand { demand: 0 }),
        (&[2, 2][..], SymbolicRejection::DemandOrder { demand: 1 }),
        (&[3, 2][..], SymbolicRejection::DemandOrder { demand: 1 }),
        (&[2, 0][..], SymbolicRejection::ZeroDemand { demand: 1 }),
    ] {
        assert_eq!(
            formula
                .check_symbolic(&WEIGHTS23, demands, evidence23(), UNLIMITED)
                .unwrap_err(),
            SymbolicError::Rejected(rejection)
        );
    }
    assert_eq!(
        formula
            .check_symbolic(&[0], &DEMANDS23, evidence23(), UNLIMITED)
            .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::ZeroWeight { atom: 0 })
    );
}

#[test]
fn rejects_incomplete_table_shapes() {
    let formula = Formula::new(1, &NODES23, UNLIMITED).unwrap();
    assert_eq!(
        formula
            .check_symbolic(&[], &DEMANDS23, evidence23(), UNLIMITED)
            .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::Length {
            table: SymbolicTable::Weights,
            expected: 1,
            actual: 0
        })
    );
    let cases = [
        (
            SymbolicCandidate {
                minima: &MINIMA23[..1],
                ..evidence23()
            },
            SymbolicTable::Minima,
            2,
            1,
        ),
        (
            SymbolicCandidate {
                parents: &PARENTS23[..1],
                ..evidence23()
            },
            SymbolicTable::Parents,
            2,
            1,
        ),
        (
            SymbolicCandidate {
                cutoffs: &CUTOFFS23[..31],
                ..evidence23()
            },
            SymbolicTable::Cutoffs,
            32,
            31,
        ),
    ];
    for (candidate, table, expected, actual) in cases {
        assert_eq!(
            check23(candidate).unwrap_err(),
            SymbolicError::Rejected(SymbolicRejection::Length {
                table,
                expected,
                actual
            })
        );
    }
}

#[test]
fn rejects_bad_phase_intervals_and_nonconstant_levels() {
    for phase in [
        SymbolicPhase { lo: 0, hi: 0 },
        SymbolicPhase { lo: 1, hi: 1 },
        SymbolicPhase { lo: 0, hi: 2 },
    ] {
        assert_eq!(
            check23(SymbolicCandidate {
                phase,
                ..evidence23()
            })
            .unwrap_err(),
            SymbolicError::Rejected(SymbolicRejection::PhaseInterval {
                lo: phase.lo,
                hi: phase.hi,
                modulus: 1
            })
        );
    }
    let error = Formula::new(1, &NODES4, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[1],
            &[4],
            SymbolicCandidate {
                phase: SymbolicPhase { lo: 0, hi: 2 },
                ..evidence4()
            },
            UNLIMITED,
        )
        .unwrap_err();
    assert_eq!(
        error,
        SymbolicError::Rejected(SymbolicRejection::PhaseLevel {
            mask: 1,
            lower: 1,
            upper: 0
        })
    );
}

#[test]
fn rejects_bad_neutral_root_residue_or_missing_parent() {
    assert_eq!(
        check23(SymbolicCandidate {
            minima: &[2, 3],
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::ZeroMinimum { value: 2 })
    );
    let root_parent = [PARENTS23[1], PARENTS23[1]];
    assert_eq!(
        check23(SymbolicCandidate {
            parents: &root_parent,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::RootParent)
    );
    assert_eq!(
        check23(SymbolicCandidate {
            minima: &[0, 4],
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::MinimumResidue {
            residue: 1,
            value: 4
        })
    );
    assert_eq!(
        check23(SymbolicCandidate {
            parents: &[None, None],
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::MissingParent { residue: 1 })
    );
}

#[test]
fn rejects_bad_parent_coordinates_residues_and_distances() {
    for parent in [
        SymbolicParent {
            previous: 2,
            demand: 1,
        },
        SymbolicParent {
            previous: 0,
            demand: 2,
        },
    ] {
        let parents = [None, Some(parent)];
        assert_eq!(
            check23(SymbolicCandidate {
                parents: &parents,
                ..evidence23()
            })
            .unwrap_err(),
            SymbolicError::Rejected(SymbolicRejection::ParentCoordinate {
                residue: 1,
                previous: parent.previous,
                demand: parent.demand
            })
        );
    }
    let parents = [
        None,
        Some(SymbolicParent {
            previous: 0,
            demand: 0,
        }),
    ];
    assert_eq!(
        check23(SymbolicCandidate {
            parents: &parents,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::ParentResidue {
            residue: 1,
            actual: 0
        })
    );
    assert_eq!(
        check23(SymbolicCandidate {
            minima: &[0, 5],
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::ParentDistance {
            residue: 1,
            expected: 3,
            actual: 5
        })
    );
    let cycle = [
        None,
        Some(SymbolicParent {
            previous: 1,
            demand: 0,
        }),
    ];
    assert_eq!(
        check23(SymbolicCandidate {
            parents: &cycle,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::ParentDistance {
            residue: 1,
            expected: 5,
            actual: 3
        })
    );
}

#[test]
fn rejects_attained_but_nonminimal_neutral_distances() {
    let parents = [
        None,
        Some(SymbolicParent {
            previous: 0,
            demand: 2,
        }),
    ];
    let error = Formula::new(1, &NODES23, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[1],
            &[2, 3, 5],
            SymbolicCandidate {
                minima: &[0, 5],
                parents: &parents,
                ..evidence23()
            },
            UNLIMITED,
        )
        .unwrap_err();
    assert_eq!(
        error,
        SymbolicError::Rejected(SymbolicRejection::NeutralEdge {
            residue: 0,
            demand: 1,
            target: 1
        })
    );
}

#[test]
fn rejects_wrong_finite_residue_and_forged_infinity() {
    let mut cutoffs = CUTOFFS23;
    cutoffs[5] = F0;
    assert_eq!(
        check23(SymbolicCandidate {
            cutoffs: &cutoffs,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::CutoffResidue {
            node: 1,
            mask: 0,
            residue: 1,
            value: 0
        })
    );
    cutoffs = CUTOFFS23;
    cutoffs[8] = INF;
    assert_eq!(
        check23(SymbolicCandidate {
            cutoffs: &cutoffs,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::Equation {
            node: 2,
            mask: 0,
            residue: 0,
            expected: F2,
            actual: INF
        })
    );
    cutoffs = CUTOFFS23;
    cutoffs[16] = F2; // shared node 4 is unused by the final root, but still checked.
    assert_eq!(
        check23(SymbolicCandidate {
            cutoffs: &cutoffs,
            ..evidence23()
        })
        .unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::Equation {
            node: 4,
            mask: 0,
            residue: 0,
            expected: F0,
            actual: F2
        })
    );
}

#[test]
fn constructor_uses_one_exact_shared_work_envelope() {
    let artifact = artifact23();
    assert_eq!(artifact.work(), 162);
    assert_eq!(artifact4().work(), 43);
    let formula = artifact.formula();
    let exact = Limits {
        work: 162,
        ..UNLIMITED
    };
    assert_eq!(
        formula
            .check_symbolic(&WEIGHTS23, &DEMANDS23, evidence23(), exact)
            .unwrap()
            .work(),
        162
    );
    refused(
        formula
            .check_symbolic(
                &WEIGHTS23,
                &DEMANDS23,
                evidence23(),
                Limits { work: 161, ..exact },
            )
            .unwrap_err(),
        Refusal::Budget(LimitKind::Work),
    );
    refused(
        formula
            .check_symbolic(
                &WEIGHTS23,
                &DEMANDS23,
                evidence23(),
                Limits { work: 0, ..exact },
            )
            .unwrap_err(),
        Refusal::Budget(LimitKind::Work),
    );
    assert_eq!(CUTOFFS23, *artifact.cutoffs());
}

#[test]
fn query_has_an_independent_exact_budget_and_rejects_unknown_coordinates() {
    let artifact = artifact23();
    let exact = Limits {
        work: 2,
        ..UNLIMITED
    };
    assert_eq!(artifact.query(3, 0, 1, exact).unwrap().work(), 2);
    refused(
        artifact
            .query(3, 0, 1, Limits { work: 1, ..exact })
            .unwrap_err(),
        Refusal::Budget(LimitKind::Work),
    );
    let no_work = Limits {
        work: 0,
        ..UNLIMITED
    };
    assert_eq!(
        artifact.query(8, 0, 0, no_work).unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::Node { node: 8 })
    );
    assert_eq!(
        artifact.query(0, 2, 0, no_work).unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::Mask { mask: 2 })
    );
}

#[test]
fn cell_and_input_limits_precede_lengths_and_worlds_do_not_bound_masks() {
    let formula = Formula::new(1, &NODES23, UNLIMITED).unwrap();
    let exact = Limits {
        cells: 32,
        worlds: 0,
        ..UNLIMITED
    };
    let artifact = formula
        .check_symbolic(&WEIGHTS23, &DEMANDS23, evidence23(), exact)
        .unwrap();
    assert!(artifact.query(6, 0, usize::MAX, exact).unwrap().is_forced());
    let short = Limits { cells: 31, ..exact };
    refused(
        formula
            .check_symbolic(&WEIGHTS23, &DEMANDS23, evidence23(), short)
            .unwrap_err(),
        Refusal::Budget(LimitKind::Cells),
    );
    refused(
        artifact.query(6, 0, 0, short).unwrap_err(),
        Refusal::Budget(LimitKind::Cells),
    );
    let small_atoms = Limits {
        atoms: 0,
        ..UNLIMITED
    };
    refused(
        formula
            .check_symbolic(&WEIGHTS23, &DEMANDS23, evidence23(), small_atoms)
            .unwrap_err(),
        Refusal::Budget(LimitKind::Atoms),
    );
    let small_nodes = Limits {
        nodes: 7,
        ..UNLIMITED
    };
    refused(
        artifact.query(0, 0, 0, small_nodes).unwrap_err(),
        Refusal::Budget(LimitKind::Nodes),
    );
    let extra_cutoffs = [INF; 33];
    refused(
        formula
            .check_symbolic(
                &WEIGHTS23,
                &DEMANDS23,
                SymbolicCandidate {
                    cutoffs: &extra_cutoffs,
                    ..evidence23()
                },
                exact,
            )
            .unwrap_err(),
        Refusal::Budget(LimitKind::Cells),
    );
}

#[test]
fn full_word_finite_cutoff_is_not_infinity() {
    let nodes = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1), Node::Top];
    let cutoffs = [
        F0,
        INF,
        F0,
        F0,
        SymbolicCutoff::Finite(usize::MAX),
        F0,
        INF,
        INF,
    ];
    let candidate = SymbolicCandidate {
        phase: SymbolicPhase { lo: 0, hi: 1 },
        minima: &[0],
        parents: &[None],
        cutoffs: &cutoffs,
    };
    let artifact = Formula::new(1, &nodes, UNLIMITED)
        .unwrap()
        .check_symbolic(&[usize::MAX], &[1], candidate, UNLIMITED)
        .unwrap();
    assert!(
        artifact
            .query(2, 0, usize::MAX - 1, UNLIMITED)
            .unwrap()
            .is_forced()
    );
    assert!(
        !artifact
            .query(2, 0, usize::MAX, UNLIMITED)
            .unwrap()
            .is_forced()
    );
    assert!(
        artifact
            .query(3, 0, usize::MAX, UNLIMITED)
            .unwrap()
            .is_forced()
    );
    assert!(
        artifact
            .query(0, 1, usize::MAX, UNLIMITED)
            .unwrap()
            .is_forced()
    );
}

#[test]
fn huge_singleton_and_overflow_free_potential_phase() {
    let candidate = SymbolicCandidate {
        phase: SymbolicPhase {
            lo: 0,
            hi: usize::MAX - 1,
        },
        minima: &[0],
        parents: &[None],
        cutoffs: &[F0, INF],
    };
    let artifact = Formula::new(1, &[Node::Atom(0)], UNLIMITED)
        .unwrap()
        .check_symbolic(&[usize::MAX - 1], &[usize::MAX], candidate, UNLIMITED)
        .unwrap();
    assert_eq!(artifact.modulus(), usize::MAX);
    assert_eq!(artifact.delta(), 1);
    let answer = artifact.query(0, 1, usize::MAX - 1, UNLIMITED).unwrap();
    assert!(answer.is_forced()); // raw credit + weight would overflow.
    assert_eq!(
        arithmetic::residue_add(usize::MAX - 1, usize::MAX - 1, usize::MAX),
        usize::MAX - 2
    );
    assert_eq!(
        artifact.query(0, 1, usize::MAX, UNLIMITED).unwrap_err(),
        SymbolicError::Rejected(SymbolicRejection::QueryPhase {
            phase: usize::MAX - 1,
            lo: 0,
            hi: usize::MAX - 1
        })
    );
}

#[test]
fn unrepresentable_weight_sum_or_dimensions_refuse() {
    let nodes = [Node::Top];
    let candidate = SymbolicCandidate {
        phase: SymbolicPhase { lo: 0, hi: 1 },
        minima: &[0],
        parents: &[None],
        cutoffs: &[INF],
    };
    let formula = Formula::new(2, &nodes, UNLIMITED).unwrap();
    refused(
        formula
            .check_symbolic(&[usize::MAX, 1], &[1], candidate, UNLIMITED)
            .unwrap_err(),
        Refusal::Overflow,
    );
    let atoms = usize::BITS as usize;
    let weights = vec![1; atoms];
    let formula = Formula::new(atoms, &nodes, UNLIMITED).unwrap();
    refused(
        formula
            .check_symbolic(&weights, &[1], candidate, UNLIMITED)
            .unwrap_err(),
        Refusal::Overflow,
    );
    let formula = Formula::new(atoms - 1, &nodes, UNLIMITED).unwrap();
    refused(
        formula
            .check_symbolic(
                &weights[..atoms - 1],
                &DEMANDS23,
                SymbolicCandidate {
                    cutoffs: &[INF, INF],
                    ..evidence23()
                },
                UNLIMITED,
            )
            .unwrap_err(),
        Refusal::Overflow,
    );
}

#[test]
fn overflowing_finite_neutral_edge_is_refusal_not_infinity() {
    let parents = [
        None,
        Some(SymbolicParent {
            previous: 0,
            demand: 1,
        }),
    ];
    let candidate = SymbolicCandidate {
        minima: &[0, usize::MAX],
        parents: &parents,
        cutoffs: &[INF, INF],
        ..evidence23()
    };
    let formula = Formula::new(0, &[Node::Top], UNLIMITED).unwrap();
    refused(
        formula
            .check_symbolic(&[], &[2, usize::MAX], candidate, UNLIMITED)
            .unwrap_err(),
        Refusal::Overflow,
    );
}

#[test]
fn overflowing_nonwinning_implication_candidate_conservatively_refuses() {
    let mut cutoffs = Vec::new();
    for node in 0..NODES23.len() {
        for mask in 0..4 {
            let offset = node * 4 + (mask & 1) * 2;
            cutoffs.extend_from_slice(&CUTOFFS23[offset..offset + 2]);
        }
    }
    let formula = Formula::new(2, &NODES23, UNLIMITED).unwrap();
    let candidate = SymbolicCandidate {
        cutoffs: &cutoffs,
        ..evidence23()
    };
    refused(
        formula
            .check_symbolic(&[1, usize::MAX - 1], &DEMANDS23, candidate, UNLIMITED)
            .unwrap_err(),
        Refusal::Overflow,
    );
}

// This oracle expands only tiny test models. Its edges use original acquisitions
// and original neutral spending, then transitive closure. It never uses the
// cutoff recurrence or neutral minima.
fn finite_execution(
    weights: &[usize],
    demands: &[usize],
    maximum: usize,
) -> (Vec<bool>, Vec<bool>) {
    let masks = 1 << weights.len();
    let width = maximum + 1;
    let worlds = masks * width;
    let mut access = vec![false; worlds * worlds];
    let mut values = vec![false; worlds * weights.len()];
    for mask in 0..masks {
        for credit in 0..=maximum {
            let source = mask * width + credit;
            access[source * worlds + source] = true;
            for (atom, weight) in weights.iter().copied().enumerate() {
                values[source * weights.len() + atom] = mask & (1 << atom) != 0;
                if mask & (1 << atom) == 0 && credit >= weight {
                    let target = (mask | (1 << atom)) * width + credit - weight;
                    access[source * worlds + target] = true;
                }
            }
            for demand in demands {
                if credit >= *demand {
                    let target = mask * width + credit - demand;
                    access[source * worlds + target] = true;
                }
            }
        }
    }
    for via in 0..worlds {
        for source in 0..worlds {
            for target in 0..worlds {
                if access[source * worlds + via] && access[via * worlds + target] {
                    access[source * worlds + target] = true;
                }
            }
        }
    }
    (access, values)
}

fn compare_execution(artifact: SymbolicArtifact<'_, '_, '_, '_>, maximum: usize) {
    let (access, values) = finite_execution(artifact.weights(), artifact.demands(), maximum);
    let worlds = artifact.masks() * (maximum + 1);
    let frame = Frame::new(worlds, &access, UNLIMITED).unwrap();
    let model = Model::new(frame, artifact.formula().atoms(), &values, UNLIMITED).unwrap();
    let mut scratch = vec![false; artifact.formula().nodes().len() * worlds];
    for node in 0..artifact.formula().nodes().len() {
        let prefix = Formula::new(
            artifact.formula().atoms(),
            &artifact.formula().nodes()[..=node],
            UNLIMITED,
        )
        .unwrap();
        for mask in 0..artifact.masks() {
            for credit in 0..=maximum {
                let answer = artifact.query(node, mask, credit, UNLIMITED);
                if let Ok(answer) = answer {
                    let judgement = model
                        .query(prefix, mask * (maximum + 1) + credit)
                        .unwrap()
                        .evaluate(&mut scratch, UNLIMITED)
                        .unwrap();
                    assert_eq!(
                        answer.is_forced(),
                        judgement.is_forced(),
                        "node={node}, mask={mask}, credit={credit}"
                    );
                } else {
                    assert!(matches!(
                        answer,
                        Err(SymbolicError::Rejected(
                            SymbolicRejection::QueryPhase { .. }
                        ))
                    ));
                }
            }
        }
    }
}

#[test]
fn accepted_rows_match_independent_full_future_evaluation() {
    compare_execution(artifact23(), 12);
    compare_execution(artifact4(), 12);
}

#[test]
fn nonuniform_two_atom_phase_with_zero_acquisition_matches_execution() {
    let nodes = [
        Node::Atom(0),
        Node::Atom(1),
        Node::Bottom,
        Node::Imp(0, 2),
        Node::Imp(1, 2),
        Node::Or(3, 4),
    ];
    let cutoffs = [
        F0, F1, INF, INF, F0, F1, INF, INF, // atom 0
        F0, F1, F0, F1, INF, INF, INF, INF, // atom 1
        F0, F1, F0, F1, F0, F1, F0, F1, // bottom
        F0, F1, F0, F1, F2, F1, F0, F1, // negation of atom 0
        F2, F1, F2, F3, F0, F1, F0, F1, // negation of atom 1
        F2, F1, F2, F3, F2, F1, F0, F1, // disjunction
    ];
    let artifact = Formula::new(2, &nodes, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[1, 3],
            &[4, 6],
            SymbolicCandidate {
                phase: SymbolicPhase { lo: 1, hi: 2 },
                minima: &MINIMA23,
                parents: &PARENTS23,
                cutoffs: &cutoffs,
            },
            UNLIMITED,
        )
        .unwrap();
    assert_eq!(artifact.modulus(), 2);
    assert_eq!(artifact.delta(), 2);
    assert_eq!(arithmetic::level(0, 1, 2).unwrap(), 0);
    assert_eq!(arithmetic::level(1, 1, 2).unwrap(), 0);
    assert!(artifact.query(5, 0, 1, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(5, 0, 3, UNLIMITED).unwrap().is_forced());
    assert!(artifact.query(5, 1, 2, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(5, 1, 4, UNLIMITED).unwrap().is_forced());
    assert!(matches!(
        artifact.query(5, 0, 0, UNLIMITED),
        Err(SymbolicError::Rejected(
            SymbolicRejection::QueryPhase { .. }
        ))
    ));
    compare_execution(artifact, 12);
}

#[test]
fn accepts_nontrivial_minimum_and_maximum_operands() {
    let nodes = [
        Node::Atom(0),
        Node::Bottom,
        Node::Imp(0, 1),
        Node::Or(0, 2),
        Node::And(0, 2),
        Node::Top,
    ];
    let cutoffs = [
        F0, F1, INF, INF, F0, F1, F0, F1, F2, F1, F0, F1, F2, F1, INF, INF, F0, F1, F0, F1, INF,
        INF, INF, INF,
    ];
    let artifact = Formula::new(1, &nodes, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[1],
            &DEMANDS23,
            SymbolicCandidate {
                cutoffs: &cutoffs,
                ..evidence23()
            },
            UNLIMITED,
        )
        .unwrap();
    compare_execution(artifact, 8);
    assert!(artifact.query(3, 0, 0, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(3, 0, 1, UNLIMITED).unwrap().is_forced());
    assert!(
        artifact
            .query(3, 1, usize::MAX, UNLIMITED)
            .unwrap()
            .is_forced()
    );
    assert!(!artifact.query(4, 1, 0, UNLIMITED).unwrap().is_forced());
}

#[test]
fn rejects_each_changed_wellformed_row_payload() {
    for position in 0..CUTOFFS23.len() {
        let mut cutoffs = CUTOFFS23;
        cutoffs[position] = match cutoffs[position] {
            SymbolicCutoff::Finite(_) => INF,
            SymbolicCutoff::Infinity => SymbolicCutoff::Finite(position % 2),
        };
        assert!(
            matches!(
                check23(SymbolicCandidate {
                    cutoffs: &cutoffs,
                    ..evidence23()
                }),
                Err(SymbolicError::Rejected(SymbolicRejection::Equation { .. }))
            ),
            "changed payload {position}"
        );
    }
}

#[test]
fn tagged_cutoffs_and_finite_increase_keep_full_word_boundary() {
    let finite = SymbolicCutoff::Finite(usize::MAX);
    assert!(arithmetic::less(finite, INF));
    assert!(!arithmetic::less(INF, finite));
    assert_eq!(arithmetic::minimum(finite, INF), finite);
    assert_eq!(arithmetic::maximum(finite, INF), INF);
    assert_eq!(arithmetic::increase(finite, 0).unwrap(), finite);
    assert_eq!(arithmetic::increase(INF, usize::MAX).unwrap(), INF);
    assert_eq!(arithmetic::increase(finite, 1), Err(Refusal::Overflow));
    assert_eq!(arithmetic::level(usize::MAX, 0, 1).unwrap(), usize::MAX);
    assert_eq!(arithmetic::level(usize::MAX, 0, usize::MAX).unwrap(), 1);
    assert_eq!(arithmetic::shift(0, usize::MAX - 1, usize::MAX), 1);
}

#[test]
fn scaled_original_menu_with_three_residues_matches_execution() {
    let nodes = [
        Node::Atom(0),
        Node::Bottom,
        Node::Imp(0, 1),
        Node::Imp(2, 1),
    ];
    let cutoffs = [
        F0,
        F1,
        F2,
        INF,
        INF,
        INF,
        F0,
        F1,
        F2,
        F0,
        F1,
        F2,
        F3,
        F1,
        F2,
        F0,
        F1,
        F2,
        F0,
        SymbolicCutoff::Finite(7),
        SymbolicCutoff::Finite(5),
        INF,
        INF,
        INF,
    ];
    let parents = [
        None,
        Some(SymbolicParent {
            previous: 0,
            demand: 2,
        }),
        Some(SymbolicParent {
            previous: 0,
            demand: 1,
        }),
    ];
    let artifact = Formula::new(1, &nodes, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[2],
            &[6, 10, 14],
            SymbolicCandidate {
                phase: SymbolicPhase { lo: 0, hi: 2 },
                minima: &[0, 7, 5],
                parents: &parents,
                cutoffs: &cutoffs,
            },
            UNLIMITED,
        )
        .unwrap();
    assert_eq!(artifact.modulus(), 2);
    assert_eq!(artifact.delta(), 3);
    compare_execution(artifact, 14);
    assert!(artifact.query(3, 0, 2, UNLIMITED).unwrap().is_forced());
    assert!(!artifact.query(3, 0, 6, UNLIMITED).unwrap().is_forced());
}

#[test]
fn zero_normalized_cost_is_checked_instead_of_discarded() {
    let mut cutoffs = CUTOFFS4;
    cutoffs[4] = SymbolicCutoff::Finite(1);
    let error = Formula::new(1, &NODES4, UNLIMITED)
        .unwrap()
        .check_symbolic(
            &[1],
            &[4],
            SymbolicCandidate {
                cutoffs: &cutoffs,
                ..evidence4()
            },
            UNLIMITED,
        )
        .unwrap_err();
    assert_eq!(
        error,
        SymbolicError::Rejected(SymbolicRejection::Equation {
            node: 2,
            mask: 0,
            residue: 0,
            expected: F0,
            actual: SymbolicCutoff::Finite(1)
        })
    );
}

proptest! {
    #[test]
    fn modular_arithmetic_matches_wider_integer_reference(
        modulus in 1usize..=usize::MAX,
        left in any::<usize>(),
        right in any::<usize>(),
    ) {
        let l = left % modulus;
        let r = right % modulus;
        let expected = ((l as u128 + r as u128) % modulus as u128) as usize;
        prop_assert_eq!(arithmetic::residue_add(l, r, modulus), expected);
        let expected = ((l as u128 + modulus as u128 - r as u128) % modulus as u128) as usize;
        prop_assert_eq!(arithmetic::shift(l, right, modulus), expected);
    }

    #[test]
    fn level_matches_wider_integer_ceiling(weight in any::<usize>(), phase in any::<usize>(), modulus in 1usize..=usize::MAX) {
        let gap = (weight as u128).saturating_sub(phase as u128);
        let expected = gap.div_ceil(modulus as u128) as usize;
        prop_assert_eq!(arithmetic::level(weight, phase, modulus).unwrap(), expected);
    }
}
