use super::{reconstruct::with_observation, *};

#[test]
fn profiles_preserve_unused_atoms_and_distinct_implications() {
    let nodes = [
        Node::Top,
        Node::Imp(0, 0),
        Node::And(0, 1),
        Node::Imp(0, 0),
        Node::Or(1, 3),
    ];
    with_observation(
        &nodes,
        3,
        &[true, false, true],
        &[vec![1], vec![], vec![]],
        &[true, false, true, true, false, true, false, true, false],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut scratch = [false; 17];
            let rows = layout
                .assignment(0b1001)
                .unwrap()
                .reconstruct(&mut scratch, UNLIMITED)
                .unwrap();
            for (world, index) in [13, 29, 18].into_iter().enumerate() {
                let signature = rows.profile(world, UNLIMITED).unwrap().unwrap();
                assert_eq!(signature.index(), index);
                assert!(core::ptr::eq(
                    signature.layout().subject().query().formula().nodes(),
                    nodes.as_slice()
                ));
                let mut decoded = [true; 7];
                let values = signature.decode(&mut decoded, UNLIMITED).unwrap();
                for node in 0..nodes.len() {
                    assert_eq!(Some(values.values()[node]), rows.value(world, node));
                }
                assert_eq!(&decoded[5..], &[true, true]);
            }
            let mut decoded = [false; 5];
            // Local laws do not require witnesses for false implications.
            assert!(
                rows.profile(0, UNLIMITED)
                    .unwrap()
                    .unwrap()
                    .decode(&mut decoded, UNLIMITED)
                    .unwrap()
                    .validate_local(UNLIMITED)
                    .unwrap()
                    .is_some()
            );
            assert_eq!(&scratch[15..], &[false, false]);
        },
    );
}

#[test]
fn profiling_preserves_nonlocal_assignments() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::Imp(0, 1)],
        0,
        &[true],
        |subject| {
            let mut scratch = [false; 3];
            let rows = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(1)
                .unwrap()
                .reconstruct(&mut scratch, UNLIMITED)
                .unwrap();
            let signature = rows.profile(0, UNLIMITED).unwrap().unwrap();
            assert_eq!(signature.index(), 1);
            let mut decoded = [false; 3];
            assert!(
                signature
                    .decode(&mut decoded, UNLIMITED)
                    .unwrap()
                    .validate_local(UNLIMITED)
                    .unwrap()
                    .is_none()
            );
        },
    );
}

#[test]
fn profiling_checks_inputs_and_row_cells_before_world_and_work() {
    with_subject(
        &[Node::Top, Node::Bottom, Node::And(0, 1)],
        1,
        &[true, false],
        |subject| {
            let mut scratch = [true; 8];
            let rows = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(0)
                .unwrap()
                .reconstruct(&mut scratch, UNLIMITED)
                .unwrap();
            let expected = rows.values().to_vec();
            for (limits, kind) in [
                (
                    Limits {
                        worlds: 1,
                        atoms: 0,
                        nodes: 2,
                        cells: 0,
                        work: 0,
                    },
                    LimitKind::Worlds,
                ),
                (
                    Limits {
                        atoms: 0,
                        nodes: 2,
                        cells: 0,
                        work: 0,
                        ..UNLIMITED
                    },
                    LimitKind::Atoms,
                ),
                (
                    Limits {
                        nodes: 2,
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
                    matches!(rows.profile(usize::MAX, limits), Err(Refusal::Budget(found)) if found == kind)
                );
            }
            let exact_cells = Limits {
                cells: rows.values().len(),
                work: 4,
                ..UNLIMITED
            };
            assert_eq!(rows.profile(0, exact_cells).unwrap().unwrap().index(), 0);
            for world in [2, usize::MAX] {
                assert!(
                    rows.profile(
                        world,
                        Limits {
                            work: 0,
                            ..UNLIMITED
                        }
                    )
                    .unwrap()
                    .is_none()
                );
            }
            for work in 0..=4 {
                let result = rows.profile(1, Limits { work, ..UNLIMITED });
                if work < 4 {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    assert_eq!(result.unwrap().unwrap().index(), 0);
                }
                assert_eq!(rows.values(), expected);
            }
            assert_eq!(&scratch[6..], &[true, true]);
        },
    );
}

#[test]
fn profiles_compose_one_owned_budget() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0)],
        2,
        &[true, false],
        |subject| {
            let mut scratch = [false; 4];
            let rows = subject
                .dense_layout(UNLIMITED)
                .unwrap()
                .assignment(1)
                .unwrap()
                .reconstruct(&mut scratch, UNLIMITED)
                .unwrap();
            for remaining in 0..=9 {
                let result = (|| {
                    let (absent, budget) =
                        rows.profile_with_budget(usize::MAX, Budget { remaining })?;
                    assert!(absent.is_none());
                    assert_eq!(budget.remaining, remaining);
                    let (first, budget) = rows.profile_with_budget(0, budget)?;
                    assert_eq!(first.unwrap().index(), 4);
                    let (second, budget) = rows.profile_with_budget(1, budget)?;
                    assert_eq!(second.unwrap().index(), 4);
                    Ok::<_, Refusal>(budget)
                })();
                if remaining < 8 {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    assert_eq!(result.unwrap().remaining, remaining - 8);
                }
            }
        },
    );
}

#[test]
fn profile_survives_reconstruction_scratch_reuse() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let mut scratch = [false; 2];
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .assignment(1)
            .unwrap()
            .reconstruct(&mut scratch, UNLIMITED)
            .unwrap()
            .profile(0, UNLIMITED)
            .unwrap()
            .unwrap();
        scratch.fill(false);
        assert_eq!(signature.index(), 1);
        assert_eq!(
            signature.decode(&mut scratch, UNLIMITED).unwrap().values(),
            &[true, true]
        );
    });
}

#[test]
fn zero_and_maximal_admitted_coordinates_encode_without_overflow() {
    with_subject(&[Node::Top, Node::Bottom], 0, &[false], |subject| {
        let mut scratch = [false; 2];
        let rows = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .assignment(0)
            .unwrap()
            .reconstruct(&mut scratch, UNLIMITED)
            .unwrap();
        assert_eq!(
            rows.profile(
                0,
                Limits {
                    work: 2,
                    ..UNLIMITED
                }
            )
            .unwrap()
            .unwrap()
            .index(),
            0
        );
    });
    let width = usize::BITS as usize - 1;
    for atoms in [0, width / 2, width] {
        let mut nodes = vec![Node::Top];
        nodes.extend(core::iter::repeat_n(Node::Imp(0, 0), width - atoms));
        with_observation(
            &nodes,
            atoms,
            &[true],
            &[vec![]],
            &vec![true; atoms],
            |subject| {
                let layout = subject.dense_layout(UNLIMITED).unwrap();
                let mut scratch = vec![false; nodes.len()];
                let rows = layout
                    .assignment(layout.cases() - 1)
                    .unwrap()
                    .reconstruct(&mut scratch, UNLIMITED)
                    .unwrap();
                let signature = rows
                    .profile(
                        0,
                        Limits {
                            work: width + 1,
                            ..UNLIMITED
                        },
                    )
                    .unwrap()
                    .unwrap();
                assert_eq!(signature.index(), layout.signatures() - 1);
                assert_eq!(signature.index(), (1usize << width) - 1);
            },
        );
    }
}

proptest! {
    #[test]
    fn arbitrary_profiles_decode_to_the_original_world(
        atoms in 0usize..4,
        pending in prop::collection::vec(any::<bool>(), 1..5),
        edges in prop::collection::vec(any::<bool>(), 16),
        atomic in prop::collection::vec(any::<bool>(), 3),
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..9),
        index in any::<usize>(),
    ) {
        let worlds = pending.len();
        let nodes = decode::dag(atoms, &instructions);
        let adjacency: Vec<Vec<_>> = (0..worlds).map(|w| (0..worlds).filter(|&v| edges[w * worlds + v]).collect()).collect();
        let valuation: Vec<_> = (0..worlds).flat_map(|_| atomic[..atoms].iter().copied()).collect();
        with_observation(&nodes, atoms, &pending, &adjacency, &valuation, |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut scratch = vec![false; nodes.len() * worlds];
            let rows = layout.assignment(index % layout.cases()).unwrap().reconstruct(&mut scratch, UNLIMITED).unwrap();
            for world in 0..worlds {
                let signature = rows.profile(world, Limits { work: atoms + nodes.len(), ..UNLIMITED }).unwrap().unwrap();
                assert!(signature.index() < layout.signatures());
                for (atom, value) in atomic.iter().enumerate().take(atoms) {
                    assert_eq!(signature.atom(atom), Some(*value));
                }
                let mut decoded = vec![false; nodes.len()];
                let values = signature.decode(&mut decoded, UNLIMITED).unwrap();
                for (node, value) in values.values().iter().enumerate() {
                    assert_eq!(rows.value(world, node), Some(*value));
                }
                assert!(matches!(rows.profile(world, Limits { work: atoms + nodes.len() - 1, ..UNLIMITED }), Err(Refusal::Budget(LimitKind::Work))));
            }
        });
    }
}
