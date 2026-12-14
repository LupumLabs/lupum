use super::*;

#[test]
fn reconstruction_retains_shared_nodes_and_independent_implications() {
    let nodes = [
        Node::Atom(0),
        Node::Top,
        Node::Imp(1, 1),
        Node::Imp(1, 1),
        Node::And(0, 2),
        Node::Or(4, 3),
        Node::Bottom,
        Node::Imp(1, 6),
        Node::And(5, 7),
    ];
    with_subject(&nodes, 2, &[true], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(0b10101)
            .unwrap();
        let mut scratch = [false; 11];
        let decoded = signature.decode(&mut scratch, UNLIMITED).unwrap();
        assert_eq!(
            decoded.values(),
            &[true, true, true, false, true, true, false, true, true]
        );
        assert_eq!(decoded.work(), nodes.len());
        assert_eq!(decoded.signature().index(), signature.index());
        assert!(core::ptr::eq(
            decoded
                .signature()
                .layout()
                .subject()
                .query()
                .formula()
                .nodes(),
            &nodes
        ));
        assert_eq!(&scratch[9..], &[false, false]);
    });
}

#[test]
fn zero_width_signatures_reconstruct_constants() {
    let nodes = [Node::Top, Node::Bottom, Node::And(0, 1), Node::Or(0, 2)];
    with_subject(&nodes, 0, &[false], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(0)
            .unwrap();
        let mut scratch = [true; 4];
        assert_eq!(
            signature.decode(&mut scratch, UNLIMITED).unwrap().values(),
            &[true, false, false, true]
        );
    });
}

#[test]
fn every_work_refusal_preserves_the_unvisited_suffix() {
    let nodes = [
        Node::Bottom,
        Node::Top,
        Node::Imp(1, 0),
        Node::And(1, 2),
        Node::Or(0, 3),
    ];
    let expected = [false, true, true, true, true];
    with_subject(&nodes, 0, &[true], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(1)
            .unwrap();
        for initial in [false, true] {
            for work in 0..=nodes.len() + 1 {
                let mut scratch = [initial; 7];
                let result = signature.decode(&mut scratch, Limits { work, ..UNLIMITED });
                if work < nodes.len() {
                    assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
                } else {
                    let decoded = result.unwrap();
                    assert_eq!(decoded.values(), &expected);
                    assert_eq!(decoded.work(), nodes.len());
                }
                let completed = work.min(nodes.len());
                assert_eq!(&scratch[..completed], &expected[..completed]);
                assert!(scratch[completed..].iter().all(|value| *value == initial));
            }
        }
    });
}

#[test]
fn input_and_storage_refusals_are_atomic_and_precede_work() {
    let nodes = [Node::Top, Node::Imp(0, 0)];
    with_subject(&nodes, 0, &[true], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(0)
            .unwrap();
        let mut scratch = [true];
        assert_eq!(
            signature
                .decode(
                    &mut scratch,
                    Limits {
                        nodes: 1,
                        work: 0,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            Refusal::Budget(LimitKind::Nodes)
        );
        assert_eq!(scratch, [true]);
        assert_eq!(
            signature
                .decode(
                    &mut scratch,
                    Limits {
                        work: 0,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            Refusal::Storage {
                required: 2,
                available: 1
            }
        );
        assert_eq!(scratch, [true]);
        let mut scratch = [true; 3];
        assert_eq!(
            signature
                .decode(
                    &mut scratch,
                    Limits {
                        cells: 1,
                        ..UNLIMITED
                    }
                )
                .unwrap_err(),
            Refusal::Budget(LimitKind::Cells)
        );
        assert_eq!(scratch, [true; 3]);
        assert_eq!(
            signature
                .decode(
                    &mut scratch,
                    Limits {
                        cells: 2,
                        ..UNLIMITED
                    }
                )
                .unwrap()
                .values(),
            &[true, false]
        );
        assert!(scratch[2]);
    });
}

#[test]
fn decoding_does_not_erase_unused_atomic_coordinates() {
    with_subject(&[Node::Atom(0)], 2, &[false], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        for index in [1, 3] {
            let mut scratch = [false];
            let decoded = layout
                .signature(index)
                .unwrap()
                .decode(&mut scratch, UNLIMITED)
                .unwrap();
            assert_eq!(decoded.values(), &[true]);
            assert_eq!(decoded.signature().index(), index);
            assert_eq!(decoded.signature().atom(1), Some(index == 3));
        }
    });
}

#[test]
fn reconstruction_reads_the_highest_admitted_bit() {
    let width = usize::BITS as usize - 1;
    let mut nodes = vec![Node::Top];
    nodes.extend(core::iter::repeat_n(Node::Imp(0, 0), width));
    with_subject(&nodes, 0, &[true], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(1 << (width - 1))
            .unwrap();
        let mut scratch = vec![true; nodes.len()];
        let decoded = signature.decode(&mut scratch, UNLIMITED).unwrap();
        assert!(decoded.values()[0]);
        assert!(decoded.values()[width]);
        assert!(decoded.values()[1..width].iter().all(|value| !value));
    });
    with_subject(&[Node::Atom(width - 1)], width, &[false], |subject| {
        let signature = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(1 << (width - 1))
            .unwrap();
        let mut scratch = [false];
        assert_eq!(
            signature.decode(&mut scratch, UNLIMITED).unwrap().values(),
            &[true]
        );
    });
}

pub(super) fn dag(atoms: usize, instructions: &[(u8, usize, usize)]) -> Vec<Node> {
    instructions
        .iter()
        .enumerate()
        .map(|(position, &(kind, left, right))| match kind % 6 {
            0 if atoms > 0 => Node::Atom(left % atoms),
            1 => Node::Bottom,
            3 if position > 0 => Node::And(left % position, right % position),
            4 if position > 0 => Node::Or(left % position, right % position),
            5 if position > 0 => Node::Imp(left % position, right % position),
            _ => Node::Top,
        })
        .collect()
}

proptest! {
    #[test]
    fn arbitrary_words_reconstruct_every_local_instruction(
        atoms in 0usize..5,
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..21),
        word in any::<usize>(),
        initial in any::<bool>(),
        allowance in 0usize..24,
    ) {
        let nodes = dag(atoms, &instructions);
        with_subject(&nodes, atoms, &[true], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let signature = layout.signature(word % layout.signatures()).unwrap();
            let mut scratch = vec![initial; nodes.len() + 2];
            let result = signature.decode(&mut scratch, Limits { work: allowance, ..UNLIMITED });
            if allowance < nodes.len() {
                assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
            } else {
                let decoded = result.unwrap();
                assert_eq!(decoded.signature().index(), signature.index());
                assert_eq!(decoded.work(), nodes.len());
                assert_eq!(decoded.values().len(), nodes.len());
            }
            for (position, node) in nodes.iter().enumerate().take(allowance) {
                let expected = match *node {
                    Node::Bottom => false,
                    Node::Top => true,
                    Node::Atom(atom) => signature.atom(atom).unwrap(),
                    Node::And(left, right) => scratch[left] && scratch[right],
                    Node::Or(left, right) => scratch[left] || scratch[right],
                    Node::Imp(_, _) => signature.implication(position, UNLIMITED).unwrap().unwrap(),
                };
                assert_eq!(scratch[position], expected);
            }
            assert!(scratch[allowance.min(nodes.len())..].iter().all(|value| *value == initial));
        });
    }
}

#[test]
fn decoding_and_locality_share_one_owned_allowance() {
    let nodes = [Node::Top, Node::Bottom, Node::Imp(0, 1), Node::Top];
    with_subject(&nodes, 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        for work in 0..=15 {
            let mut scratch = [true; 6];
            let result = (|| {
                let (source, budget) = layout
                    .signature(1)
                    .unwrap()
                    .decode_with_budget(&mut scratch, Budget { remaining: work })?;
                let (local, budget) = crate::dense::locality::scan(source, budget)?;
                assert!(!local);
                let (target, budget) = layout
                    .signature(0)
                    .unwrap()
                    .decode_with_budget(&mut scratch, budget)?;
                let (local, budget) = crate::dense::locality::scan(target, budget)?;
                assert!(local);
                Ok::<_, Refusal>(budget)
            })();
            if work < 15 {
                assert!(matches!(result, Err(Refusal::Budget(LimitKind::Work))));
            } else {
                assert_eq!(result.unwrap().remaining, 0);
                assert_eq!(&scratch[..4], &[true, false, false, true]);
            }
            assert_eq!(&scratch[4..], &[true, true]);
        }
    });
}
