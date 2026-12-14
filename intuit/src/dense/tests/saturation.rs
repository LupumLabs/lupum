use super::*;

const STALE: Option<DenseExclusion> = Some(DenseExclusion {
    implication: usize::MAX,
    rank: 0,
});

fn values(nodes: &[Node], atoms: usize, word: usize) -> Vec<bool> {
    let mut result = Vec::with_capacity(nodes.len());
    let mut coordinate = atoms;
    for node in nodes {
        let value = match *node {
            Node::Atom(atom) => word & (1 << atom) != 0,
            Node::Bottom => false,
            Node::Top => true,
            Node::And(left, right) => result[left] && result[right],
            Node::Or(left, right) => result[left] || result[right],
            Node::Imp(_, _) => {
                let value = word & (1 << coordinate) != 0;
                coordinate += 1;
                value
            }
        };
        result.push(value);
    }
    result
}

fn local(nodes: &[Node], values: &[bool]) -> bool {
    nodes.iter().enumerate().all(|(i, node)| match *node {
        Node::Imp(left, right) => !values[i] || !values[left] || values[right],
        _ => true,
    })
}

fn synchronous(nodes: &[Node], atoms: usize, decoded: &[Vec<bool>]) -> Vec<bool> {
    let mut members: Vec<_> = decoded.iter().map(|values| local(nodes, values)).collect();
    loop {
        let next: Vec<_> = decoded
            .iter()
            .enumerate()
            .map(|(source, values)| {
                members[source]
                    && nodes.iter().enumerate().all(|(i, node)| {
                        let Node::Imp(left, right) = *node else {
                            return true;
                        };
                        values[i]
                            || decoded.iter().enumerate().any(|(target, witness)| {
                                members[target]
                                    && (0..atoms).all(|atom| {
                                        source & (1 << atom) == 0 || target & (1 << atom) != 0
                                    })
                                    && values.iter().zip(witness).all(|(a, b)| !a || *b)
                                    && witness[left]
                                    && !witness[right]
                            })
                    })
            })
            .collect();
        if next == members {
            return members;
        }
        members = next;
    }
}

#[test]
fn every_work_cutoff_preserves_tails_and_retries_from_dirty_storage() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let expected = [
            Some(DenseExclusion {
                implication: 1,
                rank: 1,
            }),
            None,
        ];
        for work in 0..=38 {
            let mut storage = [STALE; 3];
            let mut scratch = [false; 3];
            let result = layout.saturate(&mut storage, &mut scratch, Limits { work, ..UNLIMITED });
            if work < 37 {
                assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
            } else {
                let settled = result.unwrap();
                assert_eq!(settled.work(), 37);
                assert_eq!(settled.removed(), 1);
                assert_eq!(settled.exclusions(), expected);
                scratch.fill(false);
                assert_eq!(settled.layout().signatures(), 2);
            }
            assert_eq!(storage[2], STALE);
            assert!(!scratch[2]);
            let settled = layout
                .saturate(&mut storage, &mut scratch, UNLIMITED)
                .unwrap();
            assert_eq!(settled.exclusions(), expected);
            assert_eq!(settled.work(), 37);
            assert_eq!(storage[2], STALE);
            assert!(!scratch[2]);
        }
    });
}

#[test]
fn later_removals_require_revisiting_earlier_sources() {
    let nodes = [
        Node::Atom(0),
        Node::Atom(1),
        Node::Imp(1, 0),
        Node::Imp(0, 2),
    ];
    with_subject(&nodes, 2, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut storage = [STALE; 16];
        let settled = layout
            .saturate(&mut storage, &mut [false; 4], UNLIMITED)
            .unwrap();
        let waiting = settled.exclusions()[0].unwrap();
        assert_eq!(waiting.implication, 3);
        for target in [1, 3] {
            let prior = settled.exclusions()[target].unwrap();
            assert_eq!(prior.implication, 2);
            assert!(prior.rank < waiting.rank);
        }
        let certificate = settled
            .layout()
            .certificate(
                settled.exclusions(),
                &[DenseReason::Conclusion; 4],
                UNLIMITED,
            )
            .unwrap();
        assert!(
            certificate
                .validate_exclusions(&mut [false; 4], UNLIMITED)
                .unwrap()
                .is_some()
        );
    });
}

#[test]
fn self_witnesses_and_nonlocal_slots_remain_empty() {
    let nodes = [Node::Atom(0), Node::Atom(1), Node::Imp(0, 1)];
    with_subject(&nodes, 2, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut storage = [STALE; 8];
        let settled = layout
            .saturate(&mut storage, &mut [true; 3], UNLIMITED)
            .unwrap();
        assert_eq!(settled.exclusions()[1], None);
        assert_eq!(settled.exclusions()[5], None);
        assert!(local(&nodes, &values(&nodes, 2, 1)));
        assert!(!local(&nodes, &values(&nodes, 2, 5)));
    });
}

#[test]
fn no_implications_preserve_all_unused_atom_assignments() {
    for atoms in 0..=2 {
        with_subject(&[Node::Top], atoms, &[false], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut storage = vec![STALE; layout.signatures()];
            let settled = layout
                .saturate(&mut storage, &mut [false], UNLIMITED)
                .unwrap();
            assert_eq!(settled.exclusions().len(), 1 << atoms);
            assert!(settled.exclusions().iter().all(Option::is_none));
            assert_eq!(settled.removed(), 0);
            assert_eq!(settled.work(), 1 + 5 * layout.signatures());
        });
    }
}

#[test]
fn repeated_implications_keep_independent_coordinates() {
    with_subject(
        &[Node::Top, Node::Imp(0, 0), Node::Imp(0, 0)],
        1,
        &[true],
        |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let mut storage = [STALE; 8];
            let settled = layout
                .saturate(&mut storage, &mut [false; 3], UNLIMITED)
                .unwrap();
            assert_eq!(settled.removed(), 6);
            assert!(settled.exclusions()[..6].iter().all(Option::is_some));
            assert_eq!(&settled.exclusions()[6..], &[None, None]);
        },
    );
}

#[test]
fn preflight_and_both_capacities_precede_initialization() {
    with_subject(&[Node::Top, Node::Imp(0, 0)], 1, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        for (limits, kind) in [
            (
                Limits {
                    worlds: 0,
                    ..UNLIMITED
                },
                LimitKind::Worlds,
            ),
            (
                Limits {
                    atoms: 0,
                    ..UNLIMITED
                },
                LimitKind::Atoms,
            ),
            (
                Limits {
                    nodes: 1,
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
        ] {
            let mut storage = [STALE; 3];
            let mut scratch = [true];
            assert_eq!(
                layout
                    .saturate(&mut storage, &mut scratch, limits)
                    .unwrap_err(),
                Refusal::Budget(kind)
            );
            assert_eq!(storage, [STALE; 3]);
            assert_eq!(scratch, [true]);
        }
        for (cells, decoded, required, available) in [(3, 1, 4, 3), (4, 1, 2, 1)] {
            let mut storage = vec![STALE; cells];
            let mut scratch = vec![true; decoded];
            assert_eq!(
                layout
                    .saturate(
                        &mut storage,
                        &mut scratch,
                        Limits {
                            work: 0,
                            ..UNLIMITED
                        }
                    )
                    .unwrap_err(),
                Refusal::Storage {
                    required,
                    available
                }
            );
            assert_eq!(storage, vec![STALE; cells]);
            assert_eq!(scratch, vec![true; decoded]);
        }
        let mut storage = [STALE; 6];
        let mut scratch = [true; 4];
        let settled = layout
            .saturate(
                &mut storage,
                &mut scratch,
                Limits {
                    cells: 4,
                    ..UNLIMITED
                },
            )
            .unwrap();
        assert_eq!(settled.exclusions().len(), 4);
        assert_eq!(&storage[4..], &[STALE; 2]);
        assert_eq!(&scratch[2..], &[true; 2]);
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn serial_production_matches_independent_synchronous_pruning(
        atoms in 0usize..3,
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..7),
        initial in any::<bool>(),
    ) {
        let nodes = decode::dag(atoms, &instructions);
        with_subject(&nodes, atoms, &[true], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let decoded: Vec<_> = (0..layout.signatures()).map(|word| values(&nodes, atoms, word)).collect();
            let expected = synchronous(&nodes, atoms, &decoded);
            let mut storage = vec![STALE; layout.signatures() + 2];
            let mut scratch = vec![initial; nodes.len() + 2];
            let settled = layout.saturate(&mut storage, &mut scratch, UNLIMITED).unwrap();
            for (word, entry) in settled.exclusions().iter().enumerate() {
                assert_eq!(entry.is_some(), local(&nodes, &decoded[word]) && !expected[word]);
            }
            let mut ranks: Vec<_> = settled.exclusions().iter().flatten().map(|entry| entry.rank).collect();
            ranks.sort_unstable();
            assert_eq!(ranks, (1..=settled.removed()).collect::<Vec<_>>());
            let bound = layout.signatures() + (layout.signatures() + 1) *
                (1 + layout.signatures() * (2 + 3 * nodes.len() +
                    layout.implications() * layout.signatures() * (1 + 2 * nodes.len())));
            assert!(settled.work() <= bound);
            let reasons = vec![DenseReason::Conclusion; layout.cases()];
            let certificate = layout.certificate(settled.exclusions(), &reasons, UNLIMITED).unwrap();
            assert!(certificate.validate_exclusions(&mut scratch, UNLIMITED).unwrap().is_some());
            assert_eq!(&storage[layout.signatures()..], &[STALE; 2]);
            assert_eq!(&scratch[nodes.len()..], &[initial; 2]);
        });
    }
}
