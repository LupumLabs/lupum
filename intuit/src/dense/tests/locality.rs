use super::*;
use crate::dense::locality::scan;

#[test]
fn local_receipt_retains_unused_atoms_and_shared_nodes() {
    let nodes = [Node::Top, Node::Imp(0, 0), Node::And(0, 1)];
    with_subject(&nodes, 2, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut scratch = [false; 5];
        let decoded = layout
            .signature(0b111)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        let local = decoded.validate_local(UNLIMITED).unwrap().unwrap();
        assert_eq!(local.work(), nodes.len());
        assert_eq!(local.decoded().signature().index(), 0b111);
        assert_eq!(local.decoded().signature().atom(1), Some(true));
        assert!(core::ptr::eq(local.decoded().values(), decoded.values()));
        assert_eq!(local.decoded().values(), &[true, true, true]);
        assert_eq!(&scratch[3..], &[false, false]);
    });
}

#[test]
fn independent_implications_stop_at_the_first_violation() {
    let nodes = [
        Node::Top,
        Node::Bottom,
        Node::Imp(0, 1),
        Node::Imp(0, 1),
        Node::Top,
    ];
    with_subject(&nodes, 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        for (word, cost, valid) in [(0, 5, true), (1, 3, false), (2, 4, false), (3, 3, false)] {
            let mut scratch = [false; 5];
            let decoded = layout
                .signature(word)
                .unwrap()
                .decode(&mut scratch, UNLIMITED)
                .unwrap();
            for work in 0..=nodes.len() + 1 {
                let result = decoded.validate_local(Limits { work, ..UNLIMITED });
                if work < cost {
                    assert_eq!(result.unwrap_err(), Refusal::Budget(LimitKind::Work));
                } else {
                    assert_eq!(result.unwrap().is_some(), valid);
                }
            }
        }
    });
}

#[test]
fn input_refusal_precedes_a_known_local_violation() {
    let nodes = [Node::Top, Node::Bottom, Node::Imp(0, 1)];
    with_subject(&nodes, 0, &[true], |subject| {
        let mut scratch = [false; 3];
        let decoded = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(1)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        for limits in [
            Limits {
                nodes: 2,
                work: 0,
                ..UNLIMITED
            },
            Limits {
                cells: 2,
                ..UNLIMITED
            },
        ] {
            let kind = if limits.nodes == 2 {
                LimitKind::Nodes
            } else {
                LimitKind::Cells
            };
            assert_eq!(
                decoded.validate_local(limits).unwrap_err(),
                Refusal::Budget(kind)
            );
            assert_eq!(decoded.values(), &[true, false, true]);
        }
    });
}

#[test]
fn local_validity_does_not_require_a_realizable_signature() {
    let nodes = [Node::Top, Node::Imp(0, 0)];
    with_subject(&nodes, 0, &[true], |subject| {
        let mut scratch = [true; 2];
        let decoded = subject
            .dense_layout(UNLIMITED)
            .unwrap()
            .signature(0)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        let local = decoded.validate_local(UNLIMITED).unwrap().unwrap();
        assert_eq!(local.decoded().values(), &[true, false]);
    });
}

#[test]
fn local_scan_returns_the_shared_allowance_on_both_outcomes() {
    let nodes = [Node::Top, Node::Bottom, Node::Imp(0, 1), Node::Top];
    with_subject(&nodes, 0, &[true], |subject| {
        let layout = subject.dense_layout(UNLIMITED).unwrap();
        let mut scratch = [false; 4];
        let nonlocal = layout
            .signature(1)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        let (valid, remaining) = scan(nonlocal, Budget { remaining: 7 }).unwrap();
        assert!(!valid);
        assert_eq!(remaining.remaining, 4);
        let local = layout
            .signature(0)
            .unwrap()
            .decode(&mut scratch, UNLIMITED)
            .unwrap();
        let (valid, remaining) = scan(local, remaining).unwrap();
        assert!(valid);
        assert_eq!(remaining.remaining, 0);
    });
}

proptest! {
    #[test]
    fn every_admitted_word_obeys_exact_local_scan_cutoffs(
        atoms in 0usize..5,
        instructions in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..21),
        word in any::<usize>(),
        initial in any::<bool>(),
        allowance in 0usize..24,
    ) {
        let nodes = decode::dag(atoms, &instructions);
        with_subject(&nodes, atoms, &[true], |subject| {
            let layout = subject.dense_layout(UNLIMITED).unwrap();
            let signature = layout.signature(word % layout.signatures()).unwrap();
            let mut scratch = vec![initial; nodes.len() + 2];
            let decoded = signature.decode(&mut scratch, UNLIMITED).unwrap();
            let before = decoded.values().to_vec();
            let first_violation = nodes.iter().enumerate().position(|(position, node)| match *node {
                Node::Imp(left, right) => decoded.values()[position] && decoded.values()[left] && !decoded.values()[right],
                _ => false,
            });
            let cost = first_violation.map_or(nodes.len(), |position| position + 1);
            let checked = decoded.validate_local(Limits { work: allowance, ..UNLIMITED });
            if allowance < cost {
                assert_eq!(checked.unwrap_err(), Refusal::Budget(LimitKind::Work));
            } else if let Some(local) = checked.unwrap() {
                assert!(first_violation.is_none());
                assert_eq!(local.work(), nodes.len());
                assert_eq!(local.decoded().signature().index(), signature.index());
            } else {
                assert!(first_violation.is_some());
            }
            assert_eq!(decoded.values(), before);
            assert_eq!(&scratch[nodes.len()..], &[initial, initial]);
        });
    }
}
