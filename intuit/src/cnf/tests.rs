//! CNF correspondence, exact admission, and buffer preservation controls.

extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use super::*;

const LIMITS: Limits = Limits {
    worlds: 0,
    atoms: 8,
    nodes: 64,
    cells: 512,
    work: 4096,
};

fn classical(nodes: &[Node], atoms: &[bool]) -> Vec<bool> {
    let mut values = Vec::new();
    for node in nodes {
        values.push(match *node {
            Node::Atom(atom) => atoms[atom],
            Node::Bottom => false,
            Node::Top => true,
            Node::And(a, b) => values[a] && values[b],
            Node::Or(a, b) => values[a] || values[b],
            Node::Imp(a, b) => !values[a] || values[b],
        });
    }
    values
}

fn satisfied(cnf: Cnf<'_, '_>, assignment: &[bool]) -> bool {
    let mut start = 0;
    for &end in cnf.ends() {
        assert!(start < end && end <= cnf.literals().len());
        let satisfied = cnf.literals()[start..end]
            .iter()
            .any(|literal| match *literal {
                Literal::Positive(variable) => assignment[variable],
                Literal::Negative(variable) => !assignment[variable],
            });
        if !satisfied {
            return false;
        }
        start = end;
    }
    assert_eq!(start, cnf.literals().len());
    true
}

#[test]
fn every_gate_preserves_the_classical_assignment() {
    let nodes = [
        Node::Atom(0),
        Node::Atom(1),
        Node::Bottom,
        Node::Top,
        Node::And(0, 1),
        Node::Or(0, 1),
        Node::Imp(0, 1),
        Node::Imp(6, 4),
    ];
    for length in 1..=nodes.len() {
        let formula = Formula::new(2, &nodes[..length], LIMITS).unwrap();
        let layout = formula.cnf_layout(LIMITS).unwrap();
        let mut ends = vec![usize::MAX; layout.clauses()];
        let mut literals = vec![Literal::Negative(usize::MAX); layout.literals()];
        let cnf = formula
            .encode_cnf(&mut ends, &mut literals, LIMITS)
            .unwrap();
        for bits in 0..4 {
            let atoms = [bits & 1 != 0, bits & 2 != 0];
            let outputs = classical(formula.nodes(), &atoms);
            let mut assignment = atoms.to_vec();
            assignment.extend(&outputs);
            assert_eq!(satisfied(cnf, &assignment), outputs[length - 1]);
            for changed in 0..length {
                assignment[2 + changed] = !assignment[2 + changed];
                assert!(!satisfied(cnf, &assignment));
                assignment[2 + changed] = !assignment[2 + changed];
            }
        }
    }
}

#[test]
fn exact_admission_retains_subject_borrows_and_tails() {
    let nodes = [Node::Top, Node::And(0, 0), Node::Imp(1, 0)];
    let formula = Formula::new(0, &nodes, LIMITS).unwrap();
    let layout = formula.cnf_layout(LIMITS).unwrap();
    assert_eq!(
        (layout.variables(), layout.clauses(), layout.literals()),
        (3, 8, 16)
    );
    assert_eq!(layout.work(), 2 * nodes.len() + 8 + 16);
    let mut ends = vec![usize::MAX; layout.clauses() + 2];
    let mut literals = vec![Literal::Negative(usize::MAX); layout.literals() + 3];
    let end_ptr = ends.as_ptr();
    let literal_ptr = literals.as_ptr();
    let limits = Limits {
        atoms: 0,
        nodes: nodes.len(),
        cells: layout.literals(),
        work: layout.work(),
        ..LIMITS
    };
    let cnf = formula
        .encode_cnf(&mut ends, &mut literals, limits)
        .unwrap();
    assert_eq!(cnf.ends().as_ptr(), end_ptr);
    assert_eq!(cnf.literals().as_ptr(), literal_ptr);
    assert!(core::ptr::eq(cnf.formula().nodes(), nodes.as_slice()));
    assert_eq!(cnf.work(), layout.work());
    assert_eq!(cnf.variables(), layout.variables());
    assert_eq!(cnf.literals().last(), Some(&Literal::Positive(2)));
    assert!(
        cnf.literals()
            .iter()
            .all(|literal| literal.variable() < cnf.variables())
    );
    assert_eq!(&ends[layout.clauses()..], &[usize::MAX; 2]);
    assert_eq!(
        &literals[layout.literals()..],
        &[Literal::Negative(usize::MAX); 3]
    );
}

#[test]
fn every_refusal_preserves_all_storage() {
    let nodes = [Node::Atom(0), Node::Top, Node::Imp(0, 1)];
    let formula = Formula::new(1, &nodes, LIMITS).unwrap();
    let layout = formula.cnf_layout(LIMITS).unwrap();
    for limits in [
        Limits { atoms: 0, ..LIMITS },
        Limits { nodes: 2, ..LIMITS },
        Limits {
            cells: layout.literals() - 1,
            ..LIMITS
        },
        Limits {
            work: nodes.len() - 1,
            ..LIMITS
        },
        Limits {
            work: layout.work() - 1,
            ..LIMITS
        },
    ] {
        let mut ends = vec![37; layout.clauses() + 1];
        let mut literals = vec![Literal::Positive(91); layout.literals() + 1];
        let saved_ends = ends.clone();
        let saved_literals = literals.clone();
        assert!(
            formula
                .encode_cnf(&mut ends, &mut literals, limits)
                .is_err()
        );
        assert_eq!(ends, saved_ends);
        assert_eq!(literals, saved_literals);
    }
    for short_ends in [true, false] {
        let mut ends = vec![37; layout.clauses() - usize::from(short_ends)];
        let mut literals =
            vec![Literal::Positive(91); layout.literals() - usize::from(!short_ends)];
        let saved_ends = ends.clone();
        let saved_literals = literals.clone();
        let error = formula
            .encode_cnf(&mut ends, &mut literals, LIMITS)
            .unwrap_err();
        let (buffer, required) = if short_ends {
            (CnfBuffer::Ends, layout.clauses())
        } else {
            (CnfBuffer::Literals, layout.literals())
        };
        assert_eq!(
            error,
            EncodingError::Storage {
                buffer,
                required,
                available: required - 1
            }
        );
        assert_eq!(ends, saved_ends);
        assert_eq!(literals, saved_literals);
    }
}

#[test]
fn layout_scan_has_its_own_exact_work_requirement() {
    let nodes = [Node::Top, Node::And(0, 0)];
    let formula = Formula::new(0, &nodes, LIMITS).unwrap();
    let layout = formula
        .cnf_layout(Limits {
            work: nodes.len(),
            ..LIMITS
        })
        .unwrap();
    assert_eq!(layout.work(), 4 + 5 + 9);
    assert_eq!(
        formula.cnf_layout(Limits {
            work: nodes.len() - 1,
            ..LIMITS
        }),
        Err(Refusal::Budget(LimitKind::Work))
    );
}

#[test]
fn variable_overflow_refuses_before_writing() {
    let limits = Limits {
        atoms: usize::MAX,
        cells: usize::MAX,
        ..LIMITS
    };
    let formula = Formula::new(usize::MAX, &[Node::Top], limits).unwrap();
    let mut ends = [17; 2];
    let mut literals = [Literal::Negative(19); 2];
    assert_eq!(formula.cnf_layout(limits), Err(Refusal::Overflow));
    assert!(matches!(
        formula.encode_cnf(&mut ends, &mut literals, limits),
        Err(EncodingError::Refused(Refusal::Overflow))
    ));
    assert_eq!(ends, [17; 2]);
    assert_eq!(literals, [Literal::Negative(19); 2]);
}

proptest! {
    #[test]
    fn generated_dags_have_exact_extension_and_unique_outputs(
        tape in prop::collection::vec((0_u8..6, any::<usize>(), any::<usize>()), 1..7),
        atoms in prop::array::uniform3(any::<bool>()),
    ) {
        let nodes: Vec<_> = tape.iter().enumerate().map(|(i, &(kind, a, b))| {
            match (kind, i) {
                (0, _) => Node::Atom(a % atoms.len()),
                (1, _) => Node::Bottom,
                (2, _) | (_, 0) => Node::Top,
                (3, _) => Node::And(a % i, b % i),
                (4, _) => Node::Or(a % i, b % i),
                _ => Node::Imp(a % i, b % i),
            }
        }).collect();
        let formula = Formula::new(atoms.len(), &nodes, LIMITS).unwrap();
        let layout = formula.cnf_layout(LIMITS).unwrap();
        let mut ends = vec![0; layout.clauses()];
        let mut literals = vec![Literal::Positive(0); layout.literals()];
        let cnf = formula.encode_cnf(&mut ends, &mut literals, LIMITS).unwrap();
        let expected = classical(&nodes, &atoms);
        let mut solutions = 0;
        for bits in 0..(1_usize << nodes.len()) {
            let outputs: Vec<_> = (0..nodes.len()).map(|i| bits & (1 << i) != 0).collect();
            let mut assignment = atoms.to_vec();
            assignment.extend(&outputs);
            if satisfied(cnf, &assignment) {
                prop_assert_eq!(&outputs, &expected);
                solutions += 1;
            }
        }
        prop_assert_eq!(solutions, usize::from(*expected.last().unwrap()));
        let mut previous = 0;
        for &end in cnf.ends() {
            prop_assert!((1..=3).contains(&(end - previous)));
            previous = end;
        }
        prop_assert_eq!(previous, cnf.literals().len());
        prop_assert!(cnf.literals().iter().all(|literal| literal.variable() < cnf.variables()));
        prop_assert!(layout.clauses() <= 3 * nodes.len() + 1);
        prop_assert!(layout.literals() <= 7 * nodes.len() + 1);
    }

    #[test]
    fn checked_add_agrees_with_wide_arithmetic(left in any::<usize>(), right in any::<usize>()) {
        let total = left as u128 + right as u128;
        match add(left, right) {
            Ok(value) => prop_assert_eq!(value as u128, total),
            Err(error) => {
                prop_assert_eq!(error, Refusal::Overflow);
                prop_assert!(total > usize::MAX as u128);
            }
        }
    }
}

#[test]
fn clause_order_and_duplicate_occurrences_are_stable() {
    use Literal::{Negative as N, Positive as P};
    let cases: &[(Node, &[usize], &[Literal])] = &[
        (
            Node::Atom(1),
            &[10, 12, 13],
            &[N(4), P(1), P(4), N(1), P(4)],
        ),
        (Node::Bottom, &[9, 10], &[N(4), P(4)]),
        (Node::Top, &[9, 10], &[P(4), P(4)]),
        (
            Node::And(0, 1),
            &[10, 12, 15, 16],
            &[N(4), P(2), N(4), P(3), P(4), N(2), N(3), P(4)],
        ),
        (
            Node::Or(0, 1),
            &[10, 12, 15, 16],
            &[P(4), N(2), P(4), N(3), N(4), P(2), P(3), P(4)],
        ),
        (
            Node::Imp(0, 1),
            &[10, 12, 15, 16],
            &[P(4), P(2), P(4), N(3), N(4), N(2), P(3), P(4)],
        ),
        (
            Node::Imp(0, 0),
            &[10, 12, 15, 16],
            &[P(4), P(2), P(4), N(2), N(4), N(2), P(2), P(4)],
        ),
    ];
    for &(node, expected_ends, expected_literals) in cases {
        let nodes = [Node::Atom(0), Node::Atom(1), node];
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let mut ends = [0; 8];
        let mut literals = [P(0); 16];
        let cnf = formula
            .encode_cnf(&mut ends, &mut literals, LIMITS)
            .unwrap();
        assert_eq!(&cnf.ends()[..4], &[2, 4, 6, 8]);
        assert_eq!(
            &cnf.literals()[..8],
            &[N(2), P(0), P(2), N(0), N(3), P(1), P(3), N(1)]
        );
        assert_eq!(&cnf.ends()[4..], expected_ends);
        assert_eq!(&cnf.literals()[8..], expected_literals);
    }
}

#[test]
fn maximum_variable_numbering_needs_no_vocabulary_sized_output() {
    let limits = Limits {
        atoms: usize::MAX,
        cells: usize::MAX,
        ..LIMITS
    };
    let formula = Formula::new(usize::MAX - 1, &[Node::Top], limits).unwrap();
    let cnf = formula
        .encode_cnf(&mut [0; 2], &mut [Literal::Positive(0); 2], limits)
        .map(|cnf| {
            assert_eq!(cnf.variables(), usize::MAX);
            assert_eq!(cnf.literals(), &[Literal::Positive(usize::MAX - 1); 2]);
        });
    assert_eq!(cnf, Ok(()));
}
