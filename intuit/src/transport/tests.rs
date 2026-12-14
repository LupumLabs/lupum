extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use crate::{Formula, Frame, LimitKind, Limits, Model, Node, Refusal, Rejection, Truth};

use super::{TransportError, TransportRejection};

const LIMITS: Limits = Limits {
    worlds: 4,
    atoms: 3,
    nodes: 32,
    cells: 128,
    work: 10_000,
};

fn model<'a>(worlds: usize, access: &'a [bool], atoms: usize, values: &'a [bool]) -> Model<'a> {
    Model::new(
        Frame::new(worlds, access, LIMITS).unwrap(),
        atoms,
        values,
        LIMITS,
    )
    .unwrap()
}

fn evaluate<'m, 'f>(model: Model<'m>, nodes: &'f [Node], world: usize) -> crate::Judgement<'m, 'f> {
    let formula = Formula::new(model.atoms(), nodes, LIMITS).unwrap();
    model
        .query(formula, world)
        .unwrap()
        .evaluate(
            &mut vec![false; model.frame().worlds() * nodes.len()],
            LIMITS,
        )
        .unwrap()
}

// Recursive forcing is independent of the evaluator's node-major dynamic table.
fn forces(model: Model<'_>, nodes: &[Node], node: usize, world: usize) -> bool {
    match nodes[node] {
        Node::Atom(atom) => model.atom(world, atom).unwrap(),
        Node::Top => true,
        Node::Bottom => false,
        Node::And(left, right) => {
            forces(model, nodes, left, world) && forces(model, nodes, right, world)
        }
        Node::Or(left, right) => {
            forces(model, nodes, left, world) || forces(model, nodes, right, world)
        }
        Node::Imp(left, right) => (0..model.frame().worlds()).all(|future| {
            !model.frame().accessible(world, future).unwrap()
                || !forces(model, nodes, left, future)
                || forces(model, nodes, right, future)
        }),
    }
}

fn classification(model: Model<'_>, nodes: &[Node], world: usize) -> Truth {
    let root = nodes.len() - 1;
    if forces(model, nodes, root, world) {
        Truth::Forced
    } else if (0..model.frame().worlds()).any(|future| {
        model.frame().accessible(world, future).unwrap() && forces(model, nodes, root, future)
    }) {
        Truth::Neither
    } else {
        Truth::NegationForced
    }
}

fn accepted(source: Model<'_>, target: Model<'_>, mapping: &[usize]) -> bool {
    (0..source.frame().worlds()).all(|world| {
        (0..source.atoms())
            .all(|atom| source.atom(world, atom) == target.atom(mapping[world], atom))
            && (0..source.frame().worlds()).all(|future| {
                !source.frame().accessible(world, future).unwrap()
                    || target
                        .frame()
                        .accessible(mapping[world], mapping[future])
                        .unwrap()
            })
            && (0..target.frame().worlds()).all(|future| {
                !target.frame().accessible(mapping[world], future).unwrap()
                    || (0..source.frame().worlds()).any(|lift| {
                        source.frame().accessible(world, lift).unwrap() && mapping[lift] == future
                    })
            })
    })
}

#[test]
fn noninjective_cycle_preserves_all_three_classifications_and_history() {
    let source = model(
        3,
        &[true, true, true, true, true, true, false, false, true],
        1,
        &[false, false, true],
    );
    let target = model(2, &[true, true, false, true], 1, &[false, true]);
    let mapping = [0, 0, 1];
    for (nodes, truth) in [
        (&[Node::Atom(0)][..], Truth::Neither),
        (&[Node::Bottom][..], Truth::NegationForced),
        (&[Node::Top][..], Truth::Forced),
    ] {
        let origin = evaluate(source, nodes, 0);
        let transported = origin.check_transport(target, 0, &mapping, LIMITS).unwrap();
        assert_eq!(transported.truth(), truth);
        assert_eq!(classification(target, nodes, 0), truth);
        assert_eq!(transported.work(), 42);
        assert_eq!(transported.origin().work(), origin.work());
        assert_eq!(transported.origin().query().world(), origin.query().world());
        assert!(core::ptr::eq(
            transported.origin().query().model().valuation(),
            source.valuation()
        ));
        assert!(core::ptr::eq(
            transported.target().model().valuation(),
            target.valuation()
        ));
        assert!(core::ptr::eq(
            transported.target().formula().nodes(),
            origin.query().formula().nodes()
        ));
        assert!(core::ptr::eq(transported.mapping(), &mapping));
    }
}

#[test]
fn identity_and_exact_shared_work_boundary() {
    let source = model(2, &[true, true, false, true], 1, &[false, true]);
    let origin = evaluate(source, &[Node::Atom(0)], 0);
    let mapping = [0, 1];
    for work in [0, 1, 21] {
        assert!(matches!(
            origin.check_transport(source, 0, &mapping, Limits { work, ..LIMITS }),
            Err(TransportError::Refused(Refusal::Budget(LimitKind::Work)))
        ));
    }
    let exact = origin
        .check_transport(source, 0, &mapping, Limits { work: 22, ..LIMITS })
        .unwrap();
    let extra = origin.check_transport(source, 0, &mapping, LIMITS).unwrap();
    assert_eq!(exact.work(), 22);
    assert_eq!(extra.work(), exact.work());
    assert_eq!(exact.truth(), Truth::Neither);
    assert_eq!(exact.origin().work(), 5);
}

#[test]
fn missing_future_is_rejected_even_with_equal_complete_atoms() {
    let source = model(1, &[true], 1, &[false]);
    let target = model(2, &[true, true, false, true], 1, &[false, false]);
    let origin = evaluate(source, &[Node::Atom(0)], 0);
    // Range, source, atom, order and the first target's complete search cost six.
    // The second target visit and its unsuccessful candidate search cost two more.
    assert!(matches!(
        origin.check_transport(target, 0, &[0], Limits { work: 7, ..LIMITS }),
        Err(TransportError::Refused(Refusal::Budget(LimitKind::Work)))
    ));
    assert!(matches!(
        origin.check_transport(target, 0, &[0], Limits { work: 8, ..LIMITS }),
        Err(TransportError::Rejected(TransportRejection::FutureLift {
            source: 0,
            target: 1
        }))
    ));
}

#[test]
fn dimensions_range_root_and_full_vocabulary_are_distinct_rejections() {
    let source = model(
        2,
        &[true, true, false, true],
        2,
        &[false, false, true, true],
    );
    let origin = evaluate(source, &[Node::Atom(0)], 0);
    let target = model(
        2,
        &[true, true, false, true],
        2,
        &[false, false, true, true],
    );
    assert!(matches!(
        origin.check_transport(target, 0, &[0], LIMITS),
        Err(TransportError::Rejected(TransportRejection::Length {
            expected: 2,
            actual: 1
        }))
    ));
    assert!(matches!(
        origin.check_transport(target, 0, &[0, 1, 1], LIMITS),
        Err(TransportError::Rejected(TransportRejection::Length {
            expected: 2,
            actual: 3
        }))
    ));
    assert!(matches!(
        origin.check_transport(target, 0, &[0, 2], LIMITS),
        Err(TransportError::Rejected(TransportRejection::Target {
            world: 1,
            target: 2
        }))
    ));
    assert!(matches!(
        origin.check_transport(target, 1, &[0, 1], LIMITS),
        Err(TransportError::Rejected(TransportRejection::Root {
            source: 0,
            target: 1,
            image: 0
        }))
    ));
    let wrong_vocabulary = model(2, &[true, true, false, true], 1, &[false, true]);
    assert!(matches!(
        origin.check_transport(wrong_vocabulary, 0, &[], Limits { work: 0, ..LIMITS }),
        Err(TransportError::Rejected(TransportRejection::Query(
            Rejection::Vocabulary
        )))
    ));
    assert!(matches!(
        origin.check_transport(
            target,
            2,
            &[],
            Limits {
                worlds: 0,
                work: 0,
                ..LIMITS
            }
        ),
        Err(TransportError::Rejected(TransportRejection::Query(
            Rejection::World { world: 2 }
        )))
    ));
    // Atom 1 is unused by the formula but still part of the contract.
    let unused_mismatch = model(2, &[true, true, false, true], 2, &[false, true, true, true]);
    assert!(matches!(
        origin.check_transport(unused_mismatch, 0, &[0, 1], LIMITS),
        Err(TransportError::Rejected(
            TransportRejection::AtomAgreement { world: 0, atom: 1 }
        ))
    ));
    for limits in [
        Limits {
            worlds: 1,
            ..LIMITS
        },
        Limits { atoms: 1, ..LIMITS },
        Limits { nodes: 0, ..LIMITS },
        Limits { cells: 3, ..LIMITS },
    ] {
        assert!(matches!(
            origin.check_transport(target, 0, &[0, 1], limits),
            Err(TransportError::Refused(Refusal::Budget(_)))
        ));
    }
}

#[test]
fn order_and_new_future_controls() {
    let source = model(2, &[true, true, false, true], 1, &[false, false]);
    let discrete = model(2, &[true, false, false, true], 1, &[false, false]);
    let origin = evaluate(source, &[Node::Atom(0)], 0);
    assert!(matches!(
        origin.check_transport(discrete, 0, &[0, 1], LIMITS),
        Err(TransportError::Rejected(TransportRejection::Monotonicity {
            source: 0,
            future: 1
        }))
    ));
    let old = model(1, &[true], 1, &[false]);
    let history = evaluate(old, &[Node::Atom(0)], 0);
    assert!(history.check_transport(old, 0, &[0], LIMITS).is_ok());
    let grown = model(2, &[true, true, false, true], 1, &[false, true]);
    assert_eq!(classification(grown, &[Node::Atom(0)], 0), Truth::Neither);
    assert!(matches!(
        history.check_transport(grown, 0, &[0], LIMITS),
        Err(TransportError::Rejected(TransportRejection::FutureLift {
            source: 0,
            target: 1
        }))
    ));
}

#[test]
fn no_target_evaluation_storage_is_required() {
    let source = model(2, &[true, true, false, true], 0, &[]);
    let nodes = [Node::Top; 8];
    let origin = evaluate(source, &nodes, 0);
    let transported = origin
        .check_transport(source, 0, &[0, 1], Limits { cells: 4, ..LIMITS })
        .unwrap();
    assert_eq!(transported.target().required_cells(), 16);
    assert_eq!(transported.truth(), Truth::Forced);
    assert!(matches!(
        transported
            .target()
            .evaluate(&mut [], Limits { cells: 4, ..LIMITS }),
        Err(Refusal::Budget(LimitKind::Cells))
    ));
}

fn closure(worlds: usize, bits: &[bool]) -> Vec<bool> {
    let mut access = bits[..worlds * worlds].to_vec();
    for world in 0..worlds {
        access[world * worlds + world] = true;
    }
    for via in 0..worlds {
        for source in 0..worlds {
            for target in 0..worlds {
                access[source * worlds + target] |=
                    access[source * worlds + via] && access[via * worlds + target];
            }
        }
    }
    access
}

fn persistent(worlds: usize, access: &[bool], seeds: &[bool]) -> Vec<bool> {
    (0..worlds * 2)
        .map(|position| {
            let (world, atom) = (position / 2, position % 2);
            (0..worlds).any(|source| seeds[source * 2 + atom] && access[source * worlds + world])
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]
    #[test]
    fn accepted_small_maps_agree_with_recursive_forcing(
        s in 1usize..4, t in 1usize..4,
        source_bits in prop::collection::vec(any::<bool>(), 9),
        target_bits in prop::collection::vec(any::<bool>(), 9),
        source_seeds in prop::collection::vec(any::<bool>(), 6),
        target_seeds in prop::collection::vec(any::<bool>(), 6),
        raw_map in prop::collection::vec(0usize..3, 3),
        program in prop::collection::vec(any::<u8>(), 1..9),
    ) {
        let source_access = closure(s, &source_bits);
        let target_access = closure(t, &target_bits);
        let source_values = persistent(s, &source_access, &source_seeds);
        let target_values = persistent(t, &target_access, &target_seeds);
        let source = model(s, &source_access, 2, &source_values);
        let target = model(t, &target_access, 2, &target_values);
        let mapping: Vec<_> = raw_map[..s].iter().map(|world| world % t).collect();
        let mut nodes = vec![Node::Atom(0), Node::Atom(1), Node::Top, Node::Bottom];
        for byte in program {
            let left = usize::from(byte) % nodes.len();
            let right = usize::from(byte / 3) % nodes.len();
            nodes.push(match byte % 3 {
                0 => Node::And(left, right),
                1 => Node::Or(left, right),
                _ => Node::Imp(left, right),
            });
        }
        let origin = evaluate(source, &nodes, 0);
        prop_assert_eq!(origin.truth(), classification(source, &nodes, 0));
        let result = origin.check_transport(target, mapping[0], &mapping, LIMITS);
        prop_assert_eq!(result.is_ok(), accepted(source, target, &mapping));
        if let Ok(transported) = result {
            prop_assert_eq!(transported.truth(), classification(target, &nodes, mapping[0]));
            let target_evaluation = evaluate(target, &nodes, mapping[0]);
            prop_assert_eq!(transported.truth(), target_evaluation.truth());
            prop_assert_eq!(transported.origin().work(), origin.work());
            let required = s + s * (1 + 2 + s + t * (1 + s));
            prop_assert_eq!(transported.work(), required);
            prop_assert!(origin.check_transport(target, mapping[0], &mapping,
                Limits { work: required, ..LIMITS }).is_ok(), "exact allowance");
            prop_assert!(matches!(origin.check_transport(target, mapping[0], &mapping,
                Limits { work: required - 1, ..LIMITS }), Err(TransportError::Refused(_))), "one short");
        }
    }
}
