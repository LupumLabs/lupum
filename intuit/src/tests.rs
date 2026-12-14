extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use super::*;

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 64,
    cells: 512,
    work: 100_000,
};
const CHAIN: [bool; 4] = [true, true, false, true];

fn chain(values: &[bool]) -> Model<'_> {
    Model::new(Frame::new(2, &CHAIN, LIMITS).unwrap(), 1, values, LIMITS).unwrap()
}

fn answer(model: Model<'_>, nodes: &[Node], world: usize) -> Truth {
    let formula = Formula::new(model.atoms(), nodes, LIMITS).unwrap();
    let mut scratch = vec![true; nodes.len() * model.frame().worlds()];
    model
        .query(formula, world)
        .unwrap()
        .evaluate(&mut scratch, LIMITS)
        .unwrap()
        .truth()
}

#[test]
fn absence_and_negation_are_different() {
    let model = chain(&[false, true]);
    assert_eq!(answer(model, &[Node::Atom(0)], 0), Truth::Neither);
    assert_eq!(answer(model, &[Node::Atom(0)], 1), Truth::Forced);
    assert_eq!(
        answer(chain(&[false, false]), &[Node::Atom(0)], 0),
        Truth::NegationForced
    );
    let negation = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
    assert_eq!(answer(model, &negation, 0), Truth::NegationForced);
}

#[test]
fn nested_classical_principles_fail_at_delayed_truth() {
    let model = chain(&[false, true]);
    let excluded_middle = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1), Node::Or(0, 2)];
    assert_eq!(answer(model, &excluded_middle, 0), Truth::Neither);
    let double_negation = [
        Node::Atom(0),
        Node::Bottom,
        Node::Imp(0, 1),
        Node::Imp(2, 1),
        Node::Imp(3, 0),
    ];
    assert_eq!(answer(model, &double_negation, 0), Truth::Neither);
}

#[test]
fn implication_includes_current_world_and_distant_futures() {
    let current = [Node::Top, Node::Bottom, Node::Imp(0, 1)];
    assert_eq!(
        answer(chain(&[false, false]), &current, 0),
        Truth::NegationForced
    );
    let access = [true, true, true, false, true, true, false, false, true];
    let frame = Frame::new(3, &access, LIMITS).unwrap();
    let model = Model::new(frame, 1, &[false, false, true], LIMITS).unwrap();
    assert_eq!(
        answer(model, &[Node::Atom(0), Node::Bottom, Node::Imp(0, 1)], 0),
        Truth::NegationForced
    );
}

#[test]
fn cyclic_worlds_remain_distinct_but_agree() {
    let frame = Frame::new(2, &[true; 4], LIMITS).unwrap();
    let model = Model::new(frame, 1, &[true, true], LIMITS).unwrap();
    assert_eq!(frame.worlds(), 2);
    assert_eq!(
        answer(model, &[Node::Atom(0)], 0),
        answer(model, &[Node::Atom(0)], 1)
    );
    assert_eq!(frame.accessible(2, 0), None);
    assert_eq!(model.atom(0, 1), None);
}

#[test]
fn incomplete_relations_and_nonpersistent_atoms_are_rejected() {
    assert!(matches!(
        Frame::new(1, &[false], LIMITS),
        Err(Error::Rejected(Rejection::Reflexivity { world: 0 }))
    ));
    let access = [true, true, false, false, true, true, false, false, true];
    assert!(matches!(
        Frame::new(3, &access, LIMITS),
        Err(Error::Rejected(Rejection::Transitivity {
            source: 0,
            via: 1,
            target: 2
        }))
    ));
    let frame = Frame::new(2, &CHAIN, LIMITS).unwrap();
    assert!(matches!(
        Model::new(frame, 1, &[true, false], LIMITS),
        Err(Error::Rejected(Rejection::Persistence {
            atom: 0,
            source: 0,
            target: 1
        }))
    ));
    assert!(matches!(
        Model::new(frame, 1, &[], LIMITS),
        Err(Error::Rejected(Rejection::Shape {
            matrix: Matrix::Valuation,
            expected: 2,
            actual: 0
        }))
    ));
}

#[test]
fn every_formula_node_is_validated() {
    assert!(matches!(
        Formula::new(0, &[], LIMITS),
        Err(Error::Rejected(Rejection::EmptyFormula))
    ));
    assert!(matches!(
        Formula::new(0, &[Node::Atom(0), Node::Top], LIMITS),
        Err(Error::Rejected(Rejection::Atom { node: 0, atom: 0 }))
    ));
    assert!(matches!(
        Formula::new(0, &[Node::Top, Node::And(0, 1)], LIMITS),
        Err(Error::Rejected(Rejection::Operand {
            node: 1,
            operand: 1
        }))
    ));
    assert!(matches!(
        Formula::new(0, &[Node::Imp(1, 1), Node::Top], LIMITS),
        Err(Error::Rejected(Rejection::Operand {
            node: 0,
            operand: 1
        }))
    ));
}

#[test]
fn empty_vocabulary_is_valid_but_empty_frame_has_no_point() {
    let frame = Frame::new(1, &[true], LIMITS).unwrap();
    let model = Model::new(frame, 0, &[], LIMITS).unwrap();
    assert_eq!(answer(model, &[Node::Top], 0), Truth::Forced);
    assert_eq!(answer(model, &[Node::Bottom], 0), Truth::NegationForced);
    let empty = Model::new(Frame::new(0, &[], LIMITS).unwrap(), 0, &[], LIMITS).unwrap();
    let formula = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    assert!(matches!(
        empty.query(formula, 0),
        Err(Error::Rejected(Rejection::World { world: 0 }))
    ));
}

#[test]
fn queries_bind_their_subject_and_do_not_borrow_scratch() {
    let model = chain(&[false, true]);
    let nodes = [Node::Atom(0)];
    let formula = Formula::new(1, &nodes, LIMITS).unwrap();
    let query = model.query(formula, 0).unwrap();
    assert_eq!(query.required_cells(), 2);
    let mut scratch = [true; 4];
    let result = query.evaluate(&mut scratch, LIMITS).unwrap();
    assert_eq!(scratch, [false, true, true, true]);
    scratch.fill(false);
    assert_eq!(result.truth(), Truth::Neither);
    assert_eq!(result.query().world(), 0);
    assert_eq!(result.query().model().valuation(), &[false, true]);
    assert_eq!(result.query().formula().nodes(), &nodes);
    assert!(!result.is_forced());
    assert!(!result.is_negation_forced());
    assert_eq!(
        query.evaluate(&mut scratch, LIMITS).unwrap().truth(),
        result.truth()
    );
    let other = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    assert!(matches!(
        model.query(other, 0),
        Err(Error::Rejected(Rejection::Vocabulary))
    ));
}

#[test]
fn query_binding_does_not_grant_execution_capacity() {
    let model = chain(&[false, true]);
    let formula = Formula::new(1, &[Node::Top; 4], LIMITS).unwrap();
    let query = model.query(formula, 0).unwrap();
    assert_eq!(query.required_cells(), 8);
    let mut scratch = [true; 10];
    assert!(matches!(
        query.evaluate(&mut scratch, Limits { cells: 4, ..LIMITS }),
        Err(Refusal::Budget(LimitKind::Cells))
    ));
    assert_eq!(scratch, [true; 10]);
}

#[test]
fn limits_refuse_without_manufacturing_answers() {
    let model = chain(&[false, true]);
    let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
    let mut scratch = [true; 2];
    let result = model
        .query(formula, 0)
        .unwrap()
        .evaluate(&mut scratch, LIMITS)
        .unwrap();
    assert_eq!(result.work(), 5);
    assert_eq!(
        model
            .query(formula, 0)
            .unwrap()
            .evaluate(&mut scratch, Limits { work: 5, ..LIMITS })
            .unwrap()
            .truth(),
        Truth::Neither
    );
    assert!(matches!(
        model
            .query(formula, 0)
            .unwrap()
            .evaluate(&mut scratch, Limits { work: 4, ..LIMITS }),
        Err(Refusal::Budget(LimitKind::Work))
    ));
    assert!(matches!(
        model
            .query(formula, 0)
            .unwrap()
            .evaluate(&mut [true], LIMITS),
        Err(Refusal::Storage {
            required: 2,
            available: 1
        })
    ));
    assert!(matches!(
        model
            .query(formula, 0)
            .unwrap()
            .evaluate(&mut scratch, Limits { cells: 2, ..LIMITS }),
        Err(Refusal::Budget(LimitKind::Cells))
    ));
    assert!(matches!(
        Formula::new(0, &[Node::Top], Limits { nodes: 0, ..LIMITS }),
        Err(Error::Refused(Refusal::Budget(LimitKind::Nodes)))
    ));
    assert!(matches!(
        Frame::new(1, &[true], Limits { work: 2, ..LIMITS }),
        Err(Error::Refused(Refusal::Budget(LimitKind::Work)))
    ));
    let unbounded = Limits {
        worlds: usize::MAX,
        cells: usize::MAX,
        ..LIMITS
    };
    assert!(matches!(
        Frame::new(usize::MAX, &[], unbounded),
        Err(Error::Refused(Refusal::Overflow))
    ));
}

#[test]
fn nested_evaluation_charges_every_phase_and_preserves_the_scratch_suffix() {
    let model = chain(&[false, true]);
    let nodes = [
        Node::Atom(0),
        Node::Bottom,
        Node::Imp(0, 1),
        Node::Imp(2, 1),
        Node::Imp(3, 0),
    ];
    let formula = Formula::new(1, &nodes, LIMITS).unwrap();
    // Five nodes, ten row cells, twelve implication checks, two negation checks.
    let required_work = 5 + 10 + 12 + 2;
    for work in 0..required_work {
        let mut scratch = [true; 12];
        assert!(matches!(
            model
                .query(formula, 0)
                .unwrap()
                .evaluate(&mut scratch, Limits { work, ..LIMITS }),
            Err(Refusal::Budget(LimitKind::Work))
        ));
        assert_eq!(&scratch[10..], &[true, true]);
    }
    let mut scratch = [true; 12];
    let result = model
        .query(formula, 0)
        .unwrap()
        .evaluate(
            &mut scratch,
            Limits {
                work: required_work,
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(result.work(), required_work);
    assert_eq!(result.truth(), Truth::Neither);
    assert_eq!(&scratch[10..], &[true, true]);
}

fn reference(
    model: Model<'_>,
    nodes: &[Node],
    node: usize,
    world: usize,
    memo: &mut [Option<bool>],
) -> bool {
    let worlds = model.frame().worlds();
    if let Some(value) = memo[node * worlds + world] {
        return value;
    }
    let value = match nodes[node] {
        Node::Atom(atom) => model.atom(world, atom).unwrap(),
        Node::Bottom => false,
        Node::Top => true,
        Node::And(a, b) => {
            reference(model, nodes, a, world, memo) && reference(model, nodes, b, world, memo)
        }
        Node::Or(a, b) => {
            reference(model, nodes, a, world, memo) || reference(model, nodes, b, world, memo)
        }
        Node::Imp(a, b) => (0..worlds).all(|future| {
            !model.frame().accessible(world, future).unwrap()
                || !reference(model, nodes, a, future, memo)
                || reference(model, nodes, b, future, memo)
        }),
    };
    memo[node * worlds + world] = Some(value);
    value
}

proptest! {
    #[test]
    fn query_acceptance_and_storage_match_the_subject(
        worlds in 0usize..6,
        model_atoms in 0usize..4,
        formula_atoms in 0usize..4,
        nodes in 1usize..9,
        world in 0usize..8,
    ) {
        let access: Vec<_> = (0..worlds)
            .flat_map(|source| (0..worlds).map(move |target| source == target))
            .collect();
        let values = vec![false; worlds * model_atoms];
        let frame = Frame::new(worlds, &access, LIMITS).unwrap();
        let model = Model::new(frame, model_atoms, &values, LIMITS).unwrap();
        let program = vec![Node::Top; nodes];
        let formula = Formula::new(formula_atoms, &program, LIMITS).unwrap();
        let result = model.query(formula, world);
        prop_assert_eq!(result.is_ok(), formula_atoms == model_atoms && world < worlds);
        if let Ok(query) = result {
            prop_assert_eq!(query.required_cells(), worlds * nodes);
            let mut scratch = vec![false; query.required_cells()];
            let judgement = query.evaluate(&mut scratch, LIMITS).unwrap();
            prop_assert_eq!(judgement.truth(), Truth::Forced);
            prop_assert_eq!(judgement.query().world(), world);
            prop_assert_eq!(judgement.work(), nodes * (worlds + 1));
        }
    }

    #[test]
    fn finite_evaluation_agrees_with_recursive_forcing(
        edges in prop::array::uniform9(any::<bool>()),
        seeds in prop::array::uniform6(any::<bool>()),
        program in prop::collection::vec((any::<u8>(), any::<u8>(), any::<u8>()), 1..40),
    ) {
        let mut access = edges;
        for world in 0..3 { access[world * 3 + world] = true; }
        for via in 0..3 {
            for source in 0..3 {
                for target in 0..3 {
                    access[source * 3 + target] |= access[source * 3 + via] && access[via * 3 + target];
                }
            }
        }
        let mut values = [false; 6];
        for source in 0..3 {
            for target in 0..3 {
                for atom in 0..2 {
                    values[target * 2 + atom] |= access[source * 3 + target] && seeds[source * 2 + atom];
                }
            }
        }
        let frame = Frame::new(3, &access, LIMITS).unwrap();
        let model = Model::new(frame, 2, &values, LIMITS).unwrap();
        let mut nodes = Vec::new();
        for (index, (kind, left, right)) in program.into_iter().enumerate() {
            let node = match kind % 6 {
                0 => Node::Atom(usize::from(left) % 2),
                1 => Node::Bottom,
                2 => Node::Top,
                _ if index == 0 => Node::Top,
                3 => Node::And(usize::from(left) % index, usize::from(right) % index),
                4 => Node::Or(usize::from(left) % index, usize::from(right) % index),
                _ => Node::Imp(usize::from(left) % index, usize::from(right) % index),
            };
            nodes.push(node);
        }
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let mut scratch = vec![true; nodes.len() * 3];
        let mut memo = vec![None; nodes.len() * 3];
        for world in 0..3 {
            let result = model.query(formula, world).unwrap().evaluate(&mut scratch, LIMITS).unwrap();
            let forced = reference(model, &nodes, nodes.len() - 1, world, &mut memo);
            let negated = (0..3).all(|future| !frame.accessible(world, future).unwrap()
                || !reference(model, &nodes, nodes.len() - 1, future, &mut memo));
            prop_assert_eq!(result.is_forced(), forced);
            prop_assert_eq!(result.is_negation_forced(), negated);
            for node in 0..nodes.len() {
                prop_assert_eq!(scratch[node * 3 + world], reference(model, &nodes, node, world, &mut memo));
            }
        }
    }
}

#[test]
fn rejections_and_limits_display_in_words() {
    use alloc::string::ToString;
    let shape = Rejection::Shape {
        matrix: Matrix::Valuation,
        expected: 4,
        actual: 3,
    };
    assert_eq!(
        shape.to_string(),
        "valuation matrix has 3 cells, expected 4"
    );
    assert_eq!(LimitKind::Work.to_string(), "work");
    assert_eq!(
        TransportRejection::Query(Rejection::World { world: 2 }).to_string(),
        "target query rejected: world 2 is outside the model"
    );
}
