use super::*;

pub(super) fn with_observation(
    nodes: &[Node],
    atoms: usize,
    pending: &[bool],
    edges: &[Vec<usize>],
    valuation: &[bool],
    check: impl FnOnce(FrontierQuery<'_, '_, '_>),
) {
    let mut entries = Vec::new();
    let prefixes: Vec<_> = pending
        .iter()
        .zip(edges)
        .map(|(open, row)| {
            entries.extend(row.iter().copied().map(Some));
            RowPrefix {
                end: entries.len(),
                exhausted: !open,
            }
        })
        .collect();
    let rows = Rows::new(&prefixes, &entries, UNLIMITED).unwrap();
    let mut accessibility = vec![false; pending.len() * pending.len()];
    let reachability = rows.reachability(&mut accessibility, UNLIMITED).unwrap();
    let observation = reachability
        .with_valuation(atoms, valuation, UNLIMITED)
        .unwrap();
    let formula = Formula::new(atoms, nodes, UNLIMITED).unwrap();
    check(observation.frontier_query(formula, 0).unwrap());
}

fn expected(assignment: DenseAssignment<'_, '_, '_>) -> Vec<bool> {
    let subject = assignment.layout().subject();
    let model = subject.query().model();
    let worlds = model.frame().worlds();
    let mut result = Vec::new();
    for (position, node) in subject.query().formula().nodes().iter().enumerate() {
        for world in 0..worlds {
            let value = match *node {
                Node::Atom(atom) => model.value(world, atom),
                Node::Bottom => false,
                Node::Top => true,
                Node::And(left, right) => {
                    result[left * worlds + world] && result[right * worlds + world]
                }
                Node::Or(left, right) => {
                    result[left * worlds + world] || result[right * worlds + world]
                }
                Node::Imp(left, right) => assignment
                    .implication(world, position, UNLIMITED)
                    .unwrap()
                    .unwrap_or_else(|| {
                        (0..worlds)
                            .filter(|&v| model.frame().relates(world, v))
                            .all(|v| {
                                (!result[left * worlds + v] || result[right * worlds + v])
                                    && assignment
                                        .implication(v, position, UNLIMITED)
                                        .unwrap()
                                        .unwrap_or(true)
                            })
                    }),
            };
            result.push(value);
        }
    }
    result
}

#[test]
fn exhausted_implications_require_reachable_pending_bits() {
    with_observation(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[false, true],
        &[vec![1], vec![]],
        &[],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            for word in 0..2 {
                let mut scratch = [false; 6];
                let rows = layout
                    .assignment(word)
                    .unwrap()
                    .reconstruct(&mut scratch, UNLIMITED)
                    .unwrap();
                assert_eq!(rows.values(), &[true, true, word == 1, word == 1]);
                assert_eq!(rows.work(), 8);
                assert_eq!(rows.assignment().index(), word);
                assert!(core::ptr::eq(
                    rows.assignment()
                        .layout()
                        .subject()
                        .query()
                        .formula()
                        .nodes(),
                    subject.query().formula().nodes()
                ));
                assert_eq!(rows.value(0, 1), Some(word == 1));
                for (world, node) in [(2, 0), (0, 2), (usize::MAX, 0), (0, usize::MAX)] {
                    assert_eq!(rows.value(world, node), None);
                }
                assert_eq!(&scratch[4..], &[false, false]);
            }
        },
    );
}

#[test]
fn exhausted_implications_also_require_no_known_counterexample() {
    with_observation(
        &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)],
        1,
        &[false, false, true],
        &[vec![1, 2], vec![], vec![]],
        &[false, true, false],
        |subject| {
            let mut scratch = [true; 9];
            let rows = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(1)
                .unwrap()
                .reconstruct(&mut scratch, UNLIMITED)
                .unwrap();
            assert_eq!(&rows.values()[6..], &[false, false, true]);
            assert_eq!(rows.work(), 18);
        },
    );
}

#[test]
fn cycles_and_unreachable_pending_rows_preserve_distinct_coordinates() {
    let nodes = [
        Node::Top,
        Node::Imp(0, 0),
        Node::And(0, 1),
        Node::Imp(0, 0),
        Node::Or(1, 3),
    ];
    with_observation(
        &nodes,
        2,
        &[true, false, true, false],
        &[vec![1], vec![0], vec![], vec![]],
        &[false; 8],
        |subject| {
            let mut scratch = [true; 20];
            let assignment = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(0b1001)
                .unwrap();
            let rows = assignment.reconstruct(&mut scratch, UNLIMITED).unwrap();
            assert_eq!(rows.values(), expected(assignment));
            assert_eq!(&rows.values()[4..8], &[true, true, false, true]);
            assert_eq!(&rows.values()[12..16], &[false, false, true, true]);
            assert_eq!(rows.work(), 41);
            assert!(matches!(
                assignment.reconstruct(
                    &mut scratch,
                    Limits {
                        work: 40,
                        ..UNLIMITED
                    }
                ),
                Err(Refusal::Budget(LimitKind::Work))
            ));
        },
    );
}

#[test]
fn input_and_storage_refusals_precede_work_and_preserve_scratch() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        1,
        &[true, false],
        |subject| {
            let assignment = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(0)
                .unwrap();
            for (limits, kind) in [
                (
                    Limits {
                        worlds: 1,
                        atoms: 0,
                        nodes: 2,
                        cells: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Worlds,
                ),
                (
                    Limits {
                        atoms: 0,
                        nodes: 2,
                        cells: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Atoms,
                ),
                (
                    Limits {
                        nodes: 2,
                        cells: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Nodes,
                ),
                (
                    Limits {
                        cells: 3,
                        ..UNLIMITED
                    },
                    LimitKind::Cells,
                ),
                (
                    Limits {
                        cells: 5,
                        ..UNLIMITED
                    },
                    LimitKind::Cells,
                ),
            ] {
                let mut scratch = [true; 5];
                assert!(
                    matches!(assignment.reconstruct(&mut scratch, Limits { work: 0, ..limits }), Err(Refusal::Budget(found)) if found == kind)
                );
                assert_eq!(scratch, [true; 5]);
            }
            for available in 0..6 {
                let mut scratch = vec![true; available];
                assert!(
                    matches!(assignment.reconstruct(&mut scratch, Limits { work: 0, ..UNLIMITED }), Err(Refusal::Storage { required: 6, available: found }) if found == available)
                );
                assert!(scratch.iter().all(|v| *v));
            }
        },
    );
}

#[test]
fn work_refusal_leaves_only_a_completed_cell_prefix() {
    let nodes = [Node::Top, Node::Bottom, Node::Imp(0, 1), Node::Or(1, 2)];
    with_subject(&nodes, 0, &[true, false, true], |subject| {
        let assignment = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .assignment(1)
            .unwrap();
        let expected = expected(assignment);
        for work in 0..=19 {
            for initial in [false, true] {
                let mut scratch = vec![initial; 14];
                let result = assignment.reconstruct(&mut scratch, Limits { work, ..UNLIMITED });
                if work < 19 {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    let rows = result.unwrap();
                    assert_eq!(rows.work(), 19);
                    assert_eq!(rows.values(), expected);
                }
                let mut remaining = work;
                let mut completed = 0;
                'nodes: for node in nodes {
                    if remaining == 0 {
                        break;
                    }
                    remaining -= 1;
                    for world in 0..3 {
                        let cost =
                            1 + usize::from(matches!(node, Node::Imp(_, _)) && world == 1) * 3;
                        if remaining < cost {
                            break 'nodes;
                        }
                        remaining -= cost;
                        completed += 1;
                    }
                }
                assert_eq!(&scratch[..completed], &expected[..completed]);
                assert!(scratch[completed..].iter().all(|value| *value == initial));
            }
        }
    });
}

#[test]
fn reconstruction_composes_one_owned_budget() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        0,
        &[true, false],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            for remaining in 0..=16 {
                let mut scratch = [false; 6];
                let result = (|| {
                    let (_, rest) = layout
                        .assignment(0)
                        .unwrap()
                        .reconstruct_with_budget(&mut scratch, Budget { remaining })?;
                    let (rows, rest) = layout
                        .assignment(1)
                        .unwrap()
                        .reconstruct_with_budget(&mut scratch, rest)?;
                    assert_eq!(rows.values(), &[true; 4]);
                    assert_eq!(rows.work(), 8);
                    Ok::<_, Refusal>(rest)
                })();
                if remaining < 16 {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    assert_eq!(result.unwrap().remaining, 0);
                }
                assert_eq!(&scratch[4..], &[false, false]);
            }
        },
    );
}

#[test]
fn highest_admitted_assignment_bit_reconstructs_without_overflow() {
    let width = usize::BITS as usize - 1;
    let mut nodes = vec![Node::Top];
    nodes.extend(core::iter::repeat_n(Node::Imp(0, 0), width));
    with_subject(&nodes, 0, &[true], |subject| {
        let mut scratch = vec![false; nodes.len()];
        let rows = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .assignment(1 << (width - 1))
            .unwrap()
            .reconstruct(&mut scratch, UNLIMITED)
            .unwrap();
        assert_eq!(rows.value(0, width), Some(true));
        assert_eq!(rows.value(0, width - 1), Some(false));
        assert_eq!(rows.work(), 2 * nodes.len());
    });
}

proptest! {
    #[test]
    fn arbitrary_observations_match_boundary_reconstruction(
        atoms in 0usize..3,
        pending in prop::collection::vec(any::<bool>(), 1..5),
        edges in prop::collection::vec(any::<bool>(), 16),
        seeds in prop::collection::vec(any::<bool>(), 8),
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..9),
        word in any::<usize>(),
    ) {
        let worlds = pending.len();
        let nodes = decode::dag(atoms, &instructions);
        let mut closure = vec![false; worlds * worlds];
        let adjacency: Vec<Vec<_>> = (0..worlds).map(|w| (0..worlds).filter(|&v| edges[w * worlds + v]).collect()).collect();
        for w in 0..worlds { for v in 0..worlds { closure[w * worlds + v] = w == v || edges[w * worlds + v]; } }
        for k in 0..worlds { for w in 0..worlds { for v in 0..worlds { closure[w * worlds + v] |= closure[w * worlds + k] && closure[k * worlds + v]; } } }
        let valuation: Vec<_> = (0..worlds).flat_map(|w| {
            let closure = &closure;
            let seeds = &seeds;
            (0..atoms).map(move |a| (0..worlds).any(|v| seeds[v * atoms + a] && closure[v * worlds + w]))
        }).collect();
        with_observation(&nodes, atoms, &pending, &adjacency, &valuation, |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let assignment = layout.assignment(word % layout.cases()).unwrap();
            let cost = nodes.len() * (worlds + 1) + layout.implications() * pending.iter().filter(|open| !**open).count() * worlds;
            let mut scratch = vec![true; nodes.len() * worlds + 2];
            let rows = assignment.reconstruct(&mut scratch, Limits { work: cost, ..UNLIMITED }).unwrap();
            assert_eq!(rows.values(), expected(assignment));
            assert_eq!(rows.work(), cost);
            if pending.iter().all(|open| !open) {
                let mut forced = vec![false; nodes.len() * worlds];
                let _ = subject.query().evaluate(&mut forced, UNLIMITED).unwrap();
                assert_eq!(rows.values(), forced);
            }
            assert!(matches!(assignment.reconstruct(&mut scratch, Limits { work: cost - 1, ..UNLIMITED }), Err(Refusal::Budget(LimitKind::Work))));
            assert_eq!(&scratch[nodes.len() * worlds..], &[true, true]);
        });
    }
}
