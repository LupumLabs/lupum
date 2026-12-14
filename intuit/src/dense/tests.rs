extern crate alloc;

use crate::{Formula, Rows};
use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use super::*;

mod boundary;
mod cases;
mod certificate;
mod decode;
mod exclusions;
mod locality;
mod production;
mod profile;
mod reconstruct;
mod saturation;

const UNLIMITED: Limits = Limits {
    worlds: usize::MAX,
    atoms: usize::MAX,
    nodes: usize::MAX,
    cells: usize::MAX,
    work: usize::MAX,
};

fn with_subject(
    nodes: &[Node],
    atoms: usize,
    pending: &[bool],
    check: impl FnOnce(FrontierQuery<'_, '_, '_>),
) {
    let prefixes: Vec<_> = pending
        .iter()
        .map(|pending| RowPrefix {
            end: 0,
            exhausted: !pending,
        })
        .collect();
    let rows = Rows::new(&prefixes, &[], UNLIMITED).unwrap();
    let mut accessibility = vec![false; pending.len() * pending.len()];
    let reachability = rows.reachability(&mut accessibility, UNLIMITED).unwrap();
    let valuation = vec![false; pending.len() * atoms];
    let observation = reachability
        .with_valuation(atoms, &valuation, UNLIMITED)
        .unwrap();
    let formula = Formula::new(atoms, nodes, UNLIMITED).unwrap();
    check(observation.frontier_query(formula, 0).unwrap());
}

#[test]
fn checked_words_retain_the_exact_layout() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(3).unwrap();
        let assignment = layout.assignment(1).unwrap();
        assert_eq!(signature.index(), 3);
        assert_eq!(assignment.index(), 1);
        for retained in [signature.layout(), assignment.layout()] {
            assert!(core::ptr::eq(
                retained.subject().query().formula().nodes(),
                subject.query().formula().nodes()
            ));
            assert!(core::ptr::eq(
                retained
                    .subject()
                    .observation()
                    .reachability()
                    .rows()
                    .prefixes(),
                subject.observation().reachability().rows().prefixes()
            ));
            assert_eq!(retained.subject().query().world(), subject.query().world());
            assert_eq!(retained.signatures(), layout.signatures());
            assert_eq!(retained.cases(), layout.cases());
        }
        assert!(layout.signature(layout.signatures()).is_none());
        assert!(layout.assignment(layout.cases()).is_none());
        assert!(layout.signature(usize::MAX).is_none());
        assert!(layout.assignment(usize::MAX).is_none());
    });
}

#[test]
fn zero_width_words_have_no_coordinates() {
    with_subject(&[Node::Top], 0, &[false], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(0).unwrap();
        let assignment = layout.assignment(0).unwrap();
        assert!(layout.signature(1).is_none());
        assert!(layout.assignment(1).is_none());
        assert_eq!(signature.atom(0), None);
        assert_eq!(signature.implication(0, UNLIMITED), Ok(None));
        assert_eq!(assignment.implication(0, 0, UNLIMITED), Ok(None));
    });
}

#[test]
fn raw_coordinate_gaps_preserve_word_order() {
    let nodes = [
        Node::Top,
        Node::Imp(0, 0),
        Node::And(0, 1),
        Node::Imp(0, 0),
        Node::Or(1, 3),
    ];
    with_subject(&nodes, 2, &[false, true, false, true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(0b1001).unwrap();
        assert_eq!(signature.atom(0), Some(true));
        assert_eq!(signature.atom(1), Some(false));
        assert_eq!(signature.atom(2), None);
        assert_eq!(signature.implication(1, UNLIMITED), Ok(Some(false)));
        assert_eq!(signature.implication(3, UNLIMITED), Ok(Some(true)));
        let assignment = layout.assignment(0b1001).unwrap();
        assert_eq!(assignment.implication(1, 1, UNLIMITED), Ok(Some(true)));
        assert_eq!(assignment.implication(1, 3, UNLIMITED), Ok(Some(false)));
        assert_eq!(assignment.implication(3, 1, UNLIMITED), Ok(Some(false)));
        assert_eq!(assignment.implication(3, 3, UNLIMITED), Ok(Some(true)));
    });
}

#[test]
fn absent_coordinates_do_not_spend_work() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        1,
        &[false, true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let signature = layout.signature(0).unwrap();
            let assignment = layout.assignment(0).unwrap();
            let no_work = Limits {
                work: 0,
                ..UNLIMITED
            };
            assert_eq!(signature.atom(usize::MAX), None);
            for node in [0, 2, usize::MAX] {
                assert_eq!(signature.implication(node, no_work), Ok(None));
                assert_eq!(assignment.implication(1, node, no_work), Ok(None));
            }
            for world in [0, 2, usize::MAX] {
                assert_eq!(assignment.implication(world, 1, no_work), Ok(None));
            }
        },
    );
}

#[test]
fn coordinate_scans_share_exact_prefix_work() {
    let nodes = [Node::Top, Node::Imp(0, 0), Node::Top, Node::Imp(0, 0)];
    with_subject(&nodes, 1, &[false, true, true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(0).unwrap();
        let assignment = layout.assignment(0).unwrap();
        assert_eq!(
            signature.implication(
                3,
                Limits {
                    work: 3,
                    ..UNLIMITED
                }
            ),
            Ok(Some(false))
        );
        assert_eq!(
            signature.implication(
                3,
                Limits {
                    work: 2,
                    ..UNLIMITED
                }
            ),
            Err(Refusal::Budget(LimitKind::Work))
        );
        assert_eq!(
            assignment.implication(
                2,
                3,
                Limits {
                    work: 5,
                    ..UNLIMITED
                }
            ),
            Ok(Some(false))
        );
        for work in [0, 1, 2, 3, 4] {
            assert_eq!(
                assignment.implication(2, 3, Limits { work, ..UNLIMITED }),
                Err(Refusal::Budget(LimitKind::Work))
            );
        }
        let refused = Limits {
            nodes: 3,
            work: 0,
            ..UNLIMITED
        };
        assert_eq!(
            signature.implication(usize::MAX, refused),
            Err(Refusal::Budget(LimitKind::Nodes))
        );
        assert_eq!(
            assignment.implication(usize::MAX, usize::MAX, refused),
            Err(Refusal::Budget(LimitKind::Nodes))
        );
    });
}

#[test]
fn highest_admissible_atomic_bit_is_read_without_shift_overflow() {
    let atoms = usize::BITS as usize - 1;
    with_subject(&[Node::Top], atoms, &[false], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(1 << (atoms - 1)).unwrap();
        assert_eq!(signature.atom(atoms - 1), Some(true));
        assert_eq!(signature.atom(atoms - 2), Some(false));
        assert_eq!(signature.atom(atoms), None);
    });
}

#[test]
fn highest_admissible_implication_and_assignment_bits_are_read() {
    let width = usize::BITS as usize - 1;
    let mut nodes = vec![Node::Top];
    nodes.extend(core::iter::repeat_n(Node::Imp(0, 0), width));
    with_subject(&nodes, 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let index = 1 << (width - 1);
        let signature = layout.signature(index).unwrap();
        let assignment = layout.assignment(index).unwrap();
        assert_eq!(signature.implication(width, UNLIMITED), Ok(Some(true)));
        assert_eq!(signature.implication(width - 1, UNLIMITED), Ok(Some(false)));
        assert_eq!(assignment.implication(0, width, UNLIMITED), Ok(Some(true)));
        assert_eq!(
            assignment.implication(0, width - 1, UNLIMITED),
            Ok(Some(false))
        );
    });
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &vec![true; width],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let assignment = layout.assignment(1 << (width - 1)).unwrap();
            assert_eq!(
                assignment.implication(width - 1, 1, UNLIMITED),
                Ok(Some(true))
            );
            assert_eq!(
                assignment.implication(width - 2, 1, UNLIMITED),
                Ok(Some(false))
            );
        },
    );
}

#[test]
fn coordinate_access_checks_each_input_limit_before_absence_and_work() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true, true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let signature = layout.signature(0).unwrap();
        let assignment = layout.assignment(0).unwrap();
        for (limits, kind) in [
            (
                Limits {
                    worlds: 1,
                    atoms: 0,
                    nodes: 0,
                    cells: 0,
                    work: 0,
                },
                LimitKind::Worlds,
            ),
            (
                Limits {
                    atoms: 0,
                    nodes: 0,
                    cells: 0,
                    work: 0,
                    ..UNLIMITED
                },
                LimitKind::Atoms,
            ),
            (
                Limits {
                    nodes: 1,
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
        ] {
            assert_eq!(
                signature.implication(usize::MAX, limits),
                Err(Refusal::Budget(kind))
            );
            assert_eq!(
                assignment.implication(usize::MAX, usize::MAX, limits),
                Err(Refusal::Budget(kind))
            );
        }
    });
}

proptest! {
    #[test]
    fn signature_words_cover_independent_coordinates(
        atoms in 0..4_usize,
        selected in prop::collection::vec(any::<bool>(), 0..6),
        word in any::<usize>(),
    ) {
        let nodes: Vec<_> = core::iter::once(Node::Top)
            .chain(selected.iter().map(|chosen| if *chosen { Node::Imp(0, 0) } else { Node::Top }))
            .collect();
        with_subject(&nodes, atoms, &[true], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let index = word % layout.signatures();
            let signature = layout.signature(index).unwrap();
            let mut decoded = Vec::new();
            for atom in 0..atoms {
                decoded.push(signature.atom(atom).unwrap());
            }
            for (node, entry) in nodes.iter().enumerate() {
                let actual = signature.implication(node, UNLIMITED).unwrap();
                if matches!(entry, Node::Imp(_, _)) {
                    decoded.push(actual.unwrap());
                } else {
                    assert_eq!(actual, None);
                }
            }
            let reconstructed = decoded.iter().enumerate().fold(0, |packed, (i, value)| {
                packed | (usize::from(*value) << i)
            });
            assert_eq!(reconstructed, index);
            assert_eq!(decoded.len(), layout.signature_bits());
        });
    }

    #[test]
    fn assignment_words_cover_pending_worlds_and_implications(
        selected in prop::collection::vec(any::<bool>(), 0..6),
        pending in prop::collection::vec(any::<bool>(), 1..4),
        word in any::<usize>(),
    ) {
        let nodes: Vec<_> = core::iter::once(Node::Top)
            .chain(selected.iter().map(|chosen| if *chosen { Node::Imp(0, 0) } else { Node::Top }))
            .collect();
        with_subject(&nodes, 0, &pending, |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let index = word % layout.cases();
            let assignment = layout.assignment(index).unwrap();
            let mut decoded = Vec::new();
            for (world, open) in pending.iter().enumerate() {
                for (node, entry) in nodes.iter().enumerate() {
                    let actual = assignment.implication(world, node, UNLIMITED).unwrap();
                    if *open && matches!(entry, Node::Imp(_, _)) {
                        decoded.push(actual.unwrap());
                    } else {
                        assert_eq!(actual, None);
                    }
                }
            }
            let reconstructed = decoded.iter().enumerate().fold(0, |packed, (i, value)| {
                packed | (usize::from(*value) << i)
            });
            assert_eq!(reconstructed, index);
            assert_eq!(decoded.len(), layout.assignment_bits());
        });
    }
}

#[test]
fn counts_complete_vocabulary_and_each_implication_occurrence() {
    let nodes = [
        Node::Top,
        Node::Imp(0, 0),
        Node::Imp(0, 0),
        Node::Or(1, 2),
        Node::Top,
    ];
    with_subject(&nodes, 2, &[false, true], |subject| {
        let result = subject.dense_layout(UNLIMITED).unwrap();
        assert_eq!(result.implications(), 2);
        assert_eq!(result.pending_worlds(), 1);
        assert_eq!(result.signature_bits(), 4);
        assert_eq!(result.assignment_bits(), 2);
        assert_eq!(result.signatures(), 16);
        assert_eq!(result.cases(), 4);
        assert_eq!(result.sizing_work(), 13);
        assert!(core::ptr::eq(
            result.subject().query().formula().nodes(),
            &raw const nodes[..]
        ));
        assert_eq!(result.subject().query().world(), 0);
    });
}

#[test]
fn closed_boundary_has_one_assignment_and_does_not_erase_signatures() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[false], |q| {
        let result = q.dense_layout(UNLIMITED).unwrap();
        assert_eq!(result.pending_worlds(), 0);
        assert_eq!(result.assignment_bits(), 0);
        assert_eq!(result.signatures(), 4);
        assert_eq!(result.cases(), 1);
        assert_eq!(result.sizing_work(), 5);
    });
}

#[test]
fn empty_coordinate_spaces_still_have_one_row() {
    with_subject(&[Node::Top], 0, &[true], |q| {
        let result = q.dense_layout(UNLIMITED).unwrap();
        assert_eq!(result.implications(), 0);
        assert_eq!(result.pending_worlds(), 1);
        assert_eq!(result.signatures(), 1);
        assert_eq!(result.cases(), 1);
        assert_eq!(result.sizing_work(), 2);
    });
    assert_eq!(
        power(0, 1, Budget { remaining: 0 }).map(|(rows, budget)| (rows, budget.remaining)),
        Ok((1, 0))
    );
    assert_eq!(
        power(0, 0, Budget { remaining: 0 }).map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Budget(LimitKind::Cells))
    );
}

#[test]
fn per_table_limits_do_not_bound_the_sum() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true], |q| {
        let admitted = Limits {
            cells: 4,
            ..UNLIMITED
        };
        let result = q.dense_layout(admitted).unwrap();
        assert_eq!(result.signatures(), 4);
        assert_eq!(result.cases(), 2);
        assert_eq!(
            q.dense_layout(Limits {
                cells: 3,
                ..admitted
            })
            .unwrap_err(),
            Refusal::Budget(LimitKind::Cells)
        );
    });
}

#[test]
fn unreachable_pending_worlds_count() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, true, true],
        |q| {
            assert_eq!(q.query().model().frame().accessible(0, 1), Some(false));
            let result = q.dense_layout(UNLIMITED).unwrap();
            assert_eq!(result.pending_worlds(), 2);
            assert_eq!(result.assignment_bits(), 2);
            assert_eq!(result.cases(), 4);
            assert_eq!(result.sizing_work(), 8);
        },
    );
}

#[test]
fn every_call_checks_its_own_input_limits_before_work() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 2, &[true, false], |q| {
        let cases = [
            (
                Limits {
                    worlds: 1,
                    work: 0,
                    ..UNLIMITED
                },
                LimitKind::Worlds,
            ),
            (
                Limits {
                    atoms: 1,
                    work: 0,
                    ..UNLIMITED
                },
                LimitKind::Atoms,
            ),
            (
                Limits {
                    nodes: 1,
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
        ];
        for (limits, expected) in cases {
            assert_eq!(
                q.dense_layout(limits).unwrap_err(),
                Refusal::Budget(expected)
            );
        }
    });
}

#[test]
fn retains_every_subject_component_and_checks_each_input_table() {
    let prefixes = [
        RowPrefix {
            end: 5,
            exhausted: false,
        },
        RowPrefix {
            end: 9,
            exhausted: true,
        },
        RowPrefix {
            end: 13,
            exhausted: false,
        },
    ];
    let entries = [
        Some(1),
        None,
        Some(1),
        None,
        Some(1),
        Some(0),
        None,
        Some(0),
        None,
        Some(2),
        None,
        Some(2),
        None,
    ];
    let values = [
        true, false, false, true, true, false, false, true, false, true, false, false,
    ];
    let nodes = [Node::Atom(0), Node::Atom(1), Node::Imp(0, 1), Node::Top];
    let rows = Rows::new(&prefixes, &entries, UNLIMITED).unwrap();
    let mut accessibility = [false; 9];
    let reachability = rows.reachability(&mut accessibility, UNLIMITED).unwrap();
    let expected_accessibility = reachability.frame().accessibility();
    let observation = reachability.with_valuation(4, &values, UNLIMITED).unwrap();
    let formula = Formula::new(4, &nodes, UNLIMITED).unwrap();
    let query = observation.frontier_query(formula, 1).unwrap();
    let result = query.dense_layout(UNLIMITED).unwrap();
    let retained = result.subject();
    let retained_rows = retained.observation().reachability().rows();
    assert!(core::ptr::eq(
        retained_rows.prefixes(),
        &raw const prefixes[..]
    ));
    assert!(core::ptr::eq(
        retained_rows.entries(),
        &raw const entries[..]
    ));
    assert!(core::ptr::eq(
        retained.query().formula().nodes(),
        &raw const nodes[..]
    ));
    assert!(core::ptr::eq(
        retained.query().model().frame().accessibility(),
        expected_accessibility
    ));
    assert!(core::ptr::eq(
        retained.observation().model().frame().accessibility(),
        expected_accessibility
    ));
    assert!(core::ptr::eq(
        retained.query().model().valuation(),
        &raw const values[..]
    ));
    assert!(core::ptr::eq(
        retained.observation().model().valuation(),
        &raw const values[..]
    ));
    assert_eq!(retained.query().formula().atoms(), 4);
    assert_eq!(retained.query().model().atoms(), 4);
    assert_eq!(retained.query().model().frame().worlds(), 3);
    assert_eq!(retained.query().world(), 1);
    assert_eq!(
        retained.query().model().frame().accessible(1, 0),
        Some(true)
    );
    assert_eq!(
        retained.query().model().frame().accessible(1, 2),
        Some(false)
    );
    assert_eq!(result.signatures(), 32);
    assert_eq!(result.cases(), 4);
    assert_eq!(result.sizing_work(), 14);
    assert_input_tables_precede_work(query);
}

fn assert_input_tables_precede_work(query: FrontierQuery<'_, '_, '_>) {
    // Each prefix must be admitted before the first sizing charge.
    for cells in [8, 11, 12] {
        assert_eq!(
            query
                .dense_layout(Limits {
                    cells,
                    work: 0,
                    ..UNLIMITED
                })
                .unwrap_err(),
            Refusal::Budget(LimitKind::Cells)
        );
    }
    assert_eq!(
        query
            .dense_layout(Limits {
                cells: 13,
                work: 0,
                ..UNLIMITED
            })
            .unwrap_err(),
        Refusal::Budget(LimitKind::Work)
    );
}

#[test]
fn a_single_budget_covers_scans_and_both_powers() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true], |q| {
        let result = q
            .dense_layout(Limits {
                work: 6,
                ..UNLIMITED
            })
            .unwrap();
        assert_eq!(result.sizing_work(), 6);
        for work in 0..6 {
            assert_eq!(
                q.dense_layout(Limits { work, ..UNLIMITED }).unwrap_err(),
                Refusal::Budget(LimitKind::Work)
            );
        }
    });
}

#[test]
fn formula_prefix_cells_are_admitted_before_work() {
    with_subject(&[Node::Top, Node::Top], 0, &[false], |q| {
        assert_eq!(
            q.dense_layout(Limits {
                cells: 1,
                work: 0,
                ..UNLIMITED
            })
            .unwrap_err(),
            Refusal::Budget(LimitKind::Cells)
        );
    });
}

#[test]
fn case_table_has_its_own_capacity_bound() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0), Node::Imp(0, 0)],
        0,
        &[true, true, true],
        |q| {
            let limits = Limits {
                cells: 64,
                work: 14,
                ..UNLIMITED
            };
            let result = q.dense_layout(limits).unwrap();
            assert_eq!(result.signatures(), 4);
            assert_eq!(result.cases(), 64);
            assert_eq!(result.sizing_work(), 14);
            assert_eq!(
                q.dense_layout(Limits {
                    cells: 63,
                    ..limits
                })
                .unwrap_err(),
                Refusal::Budget(LimitKind::Cells)
            );
        },
    );
}

#[test]
fn huge_exponents_stop_on_the_first_unadmitted_doubling() {
    assert_eq!(
        power(usize::MAX, 1, Budget { remaining: 1 })
            .map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Budget(LimitKind::Cells))
    );
    assert_eq!(
        power(usize::MAX, usize::MAX, Budget { remaining: 0 })
            .map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Budget(LimitKind::Work))
    );
}

#[test]
fn machine_word_boundary_preserves_refusal_precedence() {
    let bits = usize::BITS as usize;
    assert_eq!(
        power(
            bits - 1,
            usize::MAX,
            Budget {
                remaining: bits - 1
            }
        )
        .map(|(rows, budget)| (rows, budget.remaining)),
        Ok((1 << (bits - 1), 0))
    );
    assert_eq!(
        power(bits, usize::MAX, Budget { remaining: bits })
            .map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Overflow)
    );
    assert_eq!(
        power(
            bits,
            usize::MAX,
            Budget {
                remaining: bits - 1
            }
        )
        .map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Budget(LimitKind::Work))
    );
    assert_eq!(
        power(bits - 1, (1 << (bits - 1)) - 1, Budget { remaining: bits })
            .map(|(rows, budget)| (rows, budget.remaining)),
        Err(Refusal::Budget(LimitKind::Cells))
    );
}

#[test]
fn bit_dimensions_refuse_overflow() {
    assert_eq!(coordinates(usize::MAX, 1, 0), Err(Refusal::Overflow));
    assert_eq!(coordinates(0, usize::MAX, 2), Err(Refusal::Overflow));
    assert_eq!(coordinates(0, usize::MAX, 0), Ok((usize::MAX, 0)));
}

proptest! {
    #[test]
    fn successful_power_has_exact_rows_and_exact_charges(
        bits in 0..usize::BITS as usize,
        cells in any::<usize>(),
        work in any::<usize>(),
    ) {
        let rows = 1usize << bits;
        let result = power(bits, cells, Budget { remaining: work });
        prop_assert_eq!(result.is_ok(), rows <= cells && bits <= work);
        if let Ok((actual, budget)) = result {
            prop_assert_eq!(actual, rows);
            prop_assert_eq!(budget.remaining, work - bits);
        }
    }

    #[test]
    fn real_subjects_have_exact_dense_sizes_and_work(
        atoms in 0usize..5,
        implications in 0usize..4,
        pending in prop::collection::vec(any::<bool>(), 1..4),
    ) {
        let mut nodes = vec![Node::Top];
        nodes.extend(core::iter::repeat_n(Node::Imp(0, 0), implications));
        let pending_worlds = pending.iter().filter(|&&value| value).count();
        let signature_bits = atoms + implications;
        let assignment_bits = pending_worlds * implications;
        let signatures = 1usize << signature_bits;
        let cases = 1usize << assignment_bits;
        let work = nodes.len() + pending.len() + signature_bits + assignment_bits;
        let cells = signatures.max(cases).max(pending.len() * pending.len())
            .max(pending.len() * atoms).max(nodes.len());
        with_subject(&nodes, atoms, &pending, |q| {
            let limits = Limits { cells, work, ..UNLIMITED };
            let result = q.dense_layout(limits).unwrap();
            assert_eq!(result.signatures(), signatures);
            assert_eq!(result.cases(), cases);
            assert_eq!(result.sizing_work(), work);
            assert_eq!(
                q.dense_layout(Limits { work: work - 1, ..limits }).unwrap_err(),
                Refusal::Budget(LimitKind::Work)
            );
        });
    }
}
