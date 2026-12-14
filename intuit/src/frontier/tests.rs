extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use crate::{
    Claim, Completion, Error, Formula, LimitKind, Limits, Matrix, Node, Presentation, Refusal,
    Rejection, RowPrefix, Rows,
};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 64,
    cells: 512,
    work: 100_000,
};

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

#[test]
fn pending_profile_retains_subject_and_outlives_scratch() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        1,
        &[false],
        &mut closure,
    );
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    let mut scratch = [false, true];
    let witness = query
        .check(0, &[true], &mut scratch, LIMITS)
        .unwrap()
        .unwrap();
    scratch[0] = false;
    assert_eq!(scratch, [false, true]);
    assert_eq!(witness.values(), &[true]);
    assert_eq!(witness.subject().query().world(), 0);
    assert_eq!(
        witness.subject().observation().model().valuation(),
        &[false]
    );
    assert_eq!(witness.source(), 0);
    assert_eq!(witness.work(), 3);
}

#[test]
fn sealed_profiles_preserve_false_and_unused_true_atoms() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: true,
        }],
        &[],
        2,
        &[false, true],
        &mut closure,
    );
    let formula = Formula::new(2, &[Node::Top], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    for values in [[true, true], [false, false]] {
        let mut scratch = [true, false];
        assert!(
            query
                .check(0, &values, &mut scratch, Limits { work: 2, ..LIMITS })
                .unwrap()
                .is_none()
        );
        assert_eq!(scratch, [true, false]);
    }
    let witness = query
        .check(0, &[false, true], &mut [false], LIMITS)
        .unwrap()
        .unwrap();
    assert_eq!(witness.work(), 5);
    let mut closure = [false];
    let pending = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        2,
        &[false, true],
        &mut closure,
    )
    .frontier_query(formula, 0)
    .unwrap();
    assert!(
        pending
            .check(0, &[true, false], &mut [false], LIMITS)
            .unwrap()
            .is_none()
    );
    assert!(
        pending
            .check(0, &[true, true], &mut [false], LIMITS)
            .unwrap()
            .is_some()
    );
}

#[test]
fn terminal_cycles_require_the_whole_cone_to_be_closed() {
    let mut closure = [false; 4];
    let observation = present(
        &[
            RowPrefix {
                end: 1,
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
    let formula = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    assert!(query.check(0, &[], &mut [false], LIMITS).unwrap().is_none());
    assert!(query.check(1, &[], &mut [false], LIMITS).unwrap().is_some());
    let mut closure = [false; 4];
    let closed = present(
        &[
            RowPrefix {
                end: 1,
                exhausted: true,
            },
            RowPrefix {
                end: 2,
                exhausted: true,
            },
        ],
        &[Some(1), Some(0)],
        0,
        &[],
        &mut closure,
    )
    .frontier_query(formula, 0)
    .unwrap();
    assert!(
        closed
            .check(0, &[], &mut [false], LIMITS)
            .unwrap()
            .is_some()
    );
    assert_eq!(closed.observation().model().frame().worlds(), 2);
}

#[test]
fn closed_nonterminal_and_unreachable_sources_supply_no_witness() {
    let mut closure = [false; 9];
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
    let formula = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    assert!(query.check(0, &[], &mut [false], LIMITS).unwrap().is_none());
    assert!(query.check(1, &[], &mut [false], LIMITS).unwrap().is_some());
    assert!(
        query
            .check(2, &[], &mut [false], Limits { work: 0, ..LIMITS })
            .unwrap()
            .is_none()
    );
}

#[test]
fn reachability_uses_the_selected_nonzero_root() {
    let prefixes = [
        RowPrefix {
            end: 1,
            exhausted: true,
        },
        RowPrefix {
            end: 1,
            exhausted: false,
        },
    ];
    let mut closure = [false; 4];
    let observation = present(&prefixes, &[Some(1)], 0, &[], &mut closure);
    let formula = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 1).unwrap();
    let witness = query.check(1, &[], &mut [false], LIMITS).unwrap().unwrap();
    assert_eq!(witness.subject().query().world(), 1);
    assert_eq!(witness.source(), 1);
    assert!(
        query
            .check(0, &[], &mut [false], Limits { work: 0, ..LIMITS })
            .unwrap()
            .is_none()
    );
}

#[test]
fn false_formula_rejects_with_scratch_independent_acceptance() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        1,
        &[false],
        &mut closure,
    );
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    for value in [false, true] {
        let profile = [value];
        let mut first = [false, true];
        let mut second = [true, false];
        let accepted_first = query
            .check(0, &profile, &mut first, LIMITS)
            .unwrap()
            .is_some();
        let accepted_second = query
            .check(0, &profile, &mut second, LIMITS)
            .unwrap()
            .is_some();
        assert_eq!(accepted_first, value);
        assert_eq!(accepted_second, value);
        assert_eq!(first, [value, true]);
        assert_eq!(second, [value, false]);
    }
}

#[test]
fn invalid_subjects_precede_execution_refusal() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        1,
        &[false],
        &mut closure,
    );
    let formula = Formula::new(1, &[Node::Top], LIMITS).unwrap();
    assert!(matches!(
        observation.frontier_query(formula, 1),
        Err(Error::Rejected(Rejection::World { world: 1 }))
    ));
    assert!(matches!(
        observation.frontier_query(Formula::new(0, &[Node::Top], LIMITS).unwrap(), 0),
        Err(Error::Rejected(Rejection::Vocabulary))
    ));
    let query = observation.frontier_query(formula, 0).unwrap();
    let limits = Limits {
        worlds: 0,
        work: 0,
        ..LIMITS
    };
    assert!(matches!(
        query.check(1, &[], &mut [], limits),
        Err(Error::Rejected(Rejection::World { world: 1 }))
    ));
    assert!(matches!(
        query.check(0, &[], &mut [], limits),
        Err(Error::Rejected(Rejection::Shape {
            matrix: Matrix::Valuation,
            expected: 1,
            actual: 0
        }))
    ));
}

#[test]
fn refusal_never_yields_evidence_or_modifies_excess_storage() {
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
    let nodes = [Node::Bottom, Node::Top, Node::Imp(0, 1)];
    let query = observation
        .frontier_query(Formula::new(0, &nodes, LIMITS).unwrap(), 0)
        .unwrap();
    assert_eq!(query.required_cells(), 3);
    for work in 0..7 {
        let mut scratch = [false, false, false, true];
        assert!(matches!(
            query.check(0, &[], &mut scratch, Limits { work, ..LIMITS }),
            Err(Error::Refused(Refusal::Budget(LimitKind::Work)))
        ));
        assert!(scratch[3]);
    }
    assert_eq!(
        query
            .check(0, &[], &mut [false; 3], Limits { work: 7, ..LIMITS })
            .unwrap()
            .unwrap()
            .work(),
        7
    );
    assert!(matches!(
        query.check(0, &[], &mut [false; 2], LIMITS),
        Err(Error::Refused(Refusal::Storage {
            required: 3,
            available: 2
        }))
    ));
    for limits in [
        Limits {
            worlds: 0,
            ..LIMITS
        },
        Limits { nodes: 2, ..LIMITS },
        Limits { cells: 2, ..LIMITS },
    ] {
        let mut scratch = [true; 4];
        assert!(matches!(
            query.check(0, &[], &mut scratch, limits),
            Err(Error::Refused(_))
        ));
        assert_eq!(scratch, [true; 4]);
    }
    let contradiction = observation
        .frontier_query(Formula::new(0, &[Node::Bottom], LIMITS).unwrap(), 0)
        .unwrap();
    assert!(matches!(
        contradiction.check(0, &[], &mut [true], Limits { work: 2, ..LIMITS }),
        Err(Error::Refused(Refusal::Budget(LimitKind::Work)))
    ));
    assert!(
        contradiction
            .check(0, &[], &mut [true], Limits { work: 3, ..LIMITS })
            .unwrap()
            .is_none()
    );
}

fn classical(nodes: &[Node], root: usize, values: &[bool]) -> bool {
    match nodes[root] {
        Node::Atom(atom) => values[atom],
        Node::Bottom => false,
        Node::Top => true,
        Node::And(a, b) => classical(nodes, a, values) && classical(nodes, b, values),
        Node::Or(a, b) => classical(nodes, a, values) || classical(nodes, b, values),
        Node::Imp(a, b) => !classical(nodes, a, values) || classical(nodes, b, values),
    }
}

proptest! {
    #[test]
    fn checked_profiles_construct_admissible_refutations(
        closed in any::<bool>(),
        known in prop::collection::vec(any::<bool>(), 2),
        values in prop::collection::vec(any::<bool>(), 2),
        raw in prop::collection::vec((0usize..6, any::<usize>(), any::<usize>()), 1..12),
    ) {
        let nodes: Vec<_> = raw.iter().enumerate().map(|(i, &(kind, a, b))| {
            match (kind, i) {
                (0, _) => Node::Atom(a % 2),
                (1, _) => Node::Bottom,
                (2, _) | (_, 0) => Node::Top,
                (3, _) => Node::And(a % i, b % i),
                (4, _) => Node::Or(a % i, b % i),
                _ => Node::Imp(a % i, b % i),
            }
        }).collect();
        let prefixes = [RowPrefix { end: 0, exhausted: closed }];
        let mut closure = [false];
        let observation = present(&prefixes, &[], 2, &known, &mut closure);
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let query = observation.frontier_query(formula, 0).unwrap();
        let mut scratch = vec![false; query.required_cells() + 1];
        scratch[query.required_cells()] = true;
        let checked = query.check(0, &values, &mut scratch, LIMITS).unwrap();
        let compatible = if closed { known == values } else {
            known.iter().zip(&values).all(|(&a, &b)| !a || b)
        };
        prop_assert_eq!(checked.is_some(), compatible && classical(&nodes, nodes.len() - 1, &values));
        prop_assert!(scratch[query.required_cells()]);
        if let Some(witness) = checked {
            let candidate_prefixes = [RowPrefix { end: usize::from(!closed), exhausted: true }, RowPrefix { end: usize::from(!closed), exhausted: true }];
            let candidate_entries: &[Option<usize>] = if closed { &[] } else { &[Some(1)] };
            let mut candidate_values = known.clone();
            candidate_values.extend_from_slice(&values);
            let mut candidate_closure = [false; 4];
            let candidate = present(&candidate_prefixes, candidate_entries, 2, &candidate_values, &mut candidate_closure);
            let completion = Completion::new(observation, candidate, &[0], LIMITS).unwrap();
            let mut scratch = vec![false; nodes.len() * 2];
            prop_assert!(completion.query(formula, 0).unwrap().refute(Claim::NegationForced, &mut scratch, LIMITS).unwrap().is_some());
            prop_assert!(witness.work() <= LIMITS.work);
        }
    }
}

#[test]
fn admission_orders_dimensions_before_storage_and_work() {
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 1,
            exhausted: false,
        }],
        &[None],
        1,
        &[false],
        &mut closure,
    );
    let query = observation
        .frontier_query(Formula::new(1, &[Node::Top], LIMITS).unwrap(), 0)
        .unwrap();
    for (limits, expected) in [
        (
            Limits {
                worlds: 0,
                atoms: 0,
                nodes: 0,
                cells: 0,
                work: 0,
            },
            LimitKind::Worlds,
        ),
        (
            Limits {
                worlds: 1,
                atoms: 0,
                nodes: 0,
                cells: 0,
                work: 0,
            },
            LimitKind::Atoms,
        ),
        (
            Limits {
                worlds: 1,
                atoms: 1,
                nodes: 0,
                cells: 0,
                work: 0,
            },
            LimitKind::Nodes,
        ),
        (
            Limits {
                worlds: 1,
                atoms: 1,
                nodes: 1,
                cells: 0,
                work: 0,
            },
            LimitKind::Cells,
        ),
    ] {
        assert!(
            matches!(query.check(0, &[true], &mut [], limits), Err(Error::Refused(Refusal::Budget(kind))) if kind == expected)
        );
    }
    assert!(matches!(
        query.check(0, &[true], &mut [], Limits { work: 0, ..LIMITS }),
        Err(Error::Refused(Refusal::Storage {
            required: 1,
            available: 0
        }))
    ));
}

#[test]
fn pending_descendant_profile_refutes_negation_at_a_closed_ancestor() {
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
        &[Some(1), Some(2)],
        1,
        &[false; 3],
        &mut closure,
    );
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    let query = observation.frontier_query(formula, 0).unwrap();
    assert!(
        query
            .query()
            .evaluate(&mut [false; 3], LIMITS)
            .unwrap()
            .is_negation_forced()
    );
    assert!(
        query
            .check(0, &[true], &mut [false], LIMITS)
            .unwrap()
            .is_none()
    );
    assert!(
        query
            .check(1, &[true], &mut [false], LIMITS)
            .unwrap()
            .is_none()
    );
    let witness = query
        .check(2, &[true], &mut [false], LIMITS)
        .unwrap()
        .unwrap();
    assert_eq!(witness.source(), 2);
    assert_eq!(witness.subject().query().world(), 0);
    assert_eq!(witness.work(), 3);
}

proptest! {
    #[test]
    fn graph_profiles_match_traversal_and_materialized_completions(
        edges in prop::collection::vec(any::<bool>(), 9),
        closed in prop::collection::vec(any::<bool>(), 3),
        seeds in prop::collection::vec(any::<bool>(), 6),
        profile in prop::collection::vec(any::<bool>(), 2),
        source in 0usize..3,
    ) {
        let mut reach = vec![vec![false; 3]; 3];
        for (root, reachable) in reach.iter_mut().enumerate() {
            let mut pending = vec![root];
            while let Some(world) = pending.pop() {
                if !reachable[world] {
                    reachable[world] = true;
                    pending.extend((0..3).filter(|&target| edges[world * 3 + target]));
                }
            }
        }
        let mut known = [false; 6];
        for world in 0..3 {
            for atom in 0..2 {
                known[world * 2 + atom] = (0..3).any(|past| reach[past][world] && seeds[past * 2 + atom]);
            }
        }
        let mut prefixes = Vec::new();
        let mut entries = Vec::new();
        for world in 0..3 {
            entries.push(None);
            for target in 0..3 {
                if edges[world * 3 + target] {
                    entries.extend_from_slice(&[Some(target), Some(target)]);
                }
            }
            prefixes.push(RowPrefix { end: entries.len(), exhausted: closed[world] });
        }
        let mut closure = [false; 9];
        let observation = present(&prefixes, &entries, 2, &known, &mut closure);
        let nodes = [Node::Atom(0), Node::Atom(1), Node::Imp(0, 1), Node::Imp(2, 0), Node::Or(3, 1)];
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let query = observation.frontier_query(formula, 0).unwrap();
        let compatible = if closed[source] {
            (0..3).all(|future| !reach[source][future] || (reach[future][source] && closed[future]))
                && known[source * 2..source * 2 + 2] == profile
        } else {
            (0..2).all(|atom| !known[source * 2 + atom] || profile[atom])
        };
        let expected = reach[0][source] && compatible && classical(&nodes, nodes.len() - 1, &profile);
        let mut scratch = [false; 6];
        scratch[5] = true;
        let checked = query.check(source, &profile, &mut scratch, LIMITS).unwrap();
        prop_assert_eq!(checked.is_some(), expected);
        prop_assert!(scratch[5]);
        if let Some(witness) = checked {
            prop_assert_eq!(witness.source(), source);
            prop_assert!(core::ptr::eq(witness.values(), profile.as_slice()));
            let mut candidate_entries = Vec::new();
            let mut candidate_prefixes = Vec::new();
            let mut start = 0;
            for (world, prefix) in prefixes.iter().enumerate() {
                candidate_entries.extend_from_slice(&entries[start..prefix.end]);
                if world == source && !closed[source] {
                    candidate_entries.push(Some(3));
                }
                candidate_prefixes.push(RowPrefix { end: candidate_entries.len(), exhausted: true });
                start = prefix.end;
            }
            candidate_prefixes.push(RowPrefix { end: candidate_entries.len(), exhausted: true });
            let mut candidate_values = known.to_vec();
            candidate_values.extend_from_slice(witness.values());
            let mut candidate_closure = [false; 16];
            let candidate = present(&candidate_prefixes, &candidate_entries, 2, &candidate_values, &mut candidate_closure);
            let completion = Completion::new(observation, candidate, &[0, 1, 2], LIMITS).unwrap();
            prop_assert!(completion.query(formula, 0).unwrap().refute(Claim::NegationForced, &mut [false; 20], LIMITS).unwrap().is_some());
            let cost = 2 + usize::from(closed[source]) * 3 + nodes.len() * 2 + 2;
            prop_assert_eq!(witness.work(), cost);
            prop_assert!(matches!(query.check(source, &profile, &mut [false; 5], Limits { work: cost - 1, ..LIMITS }), Err(Error::Refused(Refusal::Budget(LimitKind::Work)))), "short work must refuse");
            prop_assert!(query.check(source, &profile, &mut [false; 5], Limits { work: cost, ..LIMITS }).unwrap().is_some(), "exact work must accept");
        }
    }
}
