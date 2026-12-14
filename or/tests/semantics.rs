//! Modal K laws and differential checks against recursive satisfaction.

#[cfg(feature = "issy")]
use or::bisimulation::Steps;
use or::{Error, Formula, Frame, Limits, Model, Node, Resource};
use proptest::prelude::*;

const LIMITS: Limits = Limits {
    worlds: 128,
    labels: 3,
    atoms: 2,
    edges: 256,
    nodes: 1024,
    cells: 2048,
    work: 4096,
};

#[test]
fn choice_before_and_after_a_have_the_same_traces_but_different_futures() {
    // Metis observer lifting. Both roots admit ab and ac. Only world 3
    // can take a single a step to a world offering both b and c.
    let ends = [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7];
    let frame = Frame::new(6, 3, &ends, &[1, 2, 4, 5, 5, 5, 5], LIMITS).unwrap();
    let formula = Formula::new(
        &[
            Node::True,
            Node::Diamond { label: 1, body: 0 },
            Node::Diamond { label: 2, body: 0 },
            Node::And(1, 2),
            Node::Diamond { label: 0, body: 3 },
        ],
        LIMITS,
    )
    .unwrap();
    let query = frame.unvalued().query(formula, 3, LIMITS).unwrap();
    assert_eq!(
        query.evaluate_all(&mut [false; 30], LIMITS).unwrap(),
        [false, false, false, true, false, false]
    );
}

#[test]
fn diamond_and_box_share_one_relation_without_persistence() {
    let frame = Frame::new(3, 1, &[3, 3, 4], &[2, 1, 2, 2], LIMITS).unwrap();
    let model = Model::new(frame, 1, &[true, true, false], LIMITS).unwrap();
    let evaluate = |root| {
        let nodes = [Node::Atom(0), root];
        let query = model
            .query(Formula::new(&nodes, LIMITS).unwrap(), 0, LIMITS)
            .unwrap();
        query.evaluate_all(&mut [true; 6], LIMITS).unwrap().to_vec()
    };
    assert_eq!(
        evaluate(Node::Diamond { label: 0, body: 0 }),
        [true, false, false]
    );
    assert_eq!(
        evaluate(Node::Box { label: 0, body: 0 }),
        [false, true, false]
    );
}

#[test]
fn wide_frames_and_deep_formulas_need_no_recursion() {
    let mut ends = [1; 100];
    ends[99] = 2;
    let frame = Frame::new(100, 1, &ends, &[99, 99], LIMITS).unwrap();
    let model = frame.unvalued();
    let mut nodes = vec![Node::True];
    for body in 0..999 {
        nodes.push(Node::Diamond { label: 0, body });
    }
    let limits = Limits {
        cells: 100_000,
        work: 101_998,
        ..LIMITS
    };
    let query = model
        .query(Formula::new(&nodes, limits).unwrap(), 0, limits)
        .unwrap();
    assert!(
        query
            .evaluate(&mut vec![false; query.required_cells()], limits)
            .unwrap()
    );
}

#[test]
fn incomplete_or_malformed_rows_are_never_dead_ends() {
    let reject =
        |ends: &[usize], targets: &[usize]| Frame::new(2, 1, ends, targets, LIMITS).unwrap_err();
    assert_eq!(
        reject(&[0], &[]),
        Error::Rows {
            expected: 2,
            actual: 1
        }
    );
    assert_eq!(reject(&[1, 0], &[1]), Error::RowEnd { row: 1, end: 0 });
    assert_eq!(reject(&[0, 1], &[]), Error::RowEnd { row: 1, end: 1 });
    assert_eq!(reject(&[0, 0], &[0]), Error::TrailingTargets { start: 0 });
    assert_eq!(reject(&[0, 1], &[2]), Error::Target { edge: 0, target: 2 });
    let empty = Frame::new(0, 1, &[], &[], LIMITS).unwrap();
    let truth = Formula::new(&[Node::True], LIMITS).unwrap();
    assert_eq!(
        empty.unvalued().query(truth, 0, LIMITS).unwrap_err(),
        Error::World(0)
    );
}

#[test]
fn unused_nodes_cannot_hide_invalid_references() {
    assert_eq!(Formula::new(&[], LIMITS).unwrap_err(), Error::EmptyFormula);
    assert_eq!(
        Formula::new(&[Node::Not(0), Node::True], LIMITS).unwrap_err(),
        Error::Operand {
            node: 0,
            operand: 0
        }
    );
    let frame = Frame::new(1, 0, &[], &[], LIMITS).unwrap();
    assert_eq!(
        Model::new(frame, 1, &[], LIMITS).unwrap_err(),
        Error::Valuation {
            expected: 1,
            actual: 0
        }
    );
    let model = frame.unvalued();
    for (node, expected) in [
        (Node::Atom(0), Error::Atom(0)),
        (Node::Box { label: 0, body: 0 }, Error::Label(0)),
    ] {
        let nodes = [Node::True, node, Node::True];
        let formula = Formula::new(&nodes, LIMITS).unwrap();
        assert_eq!(model.query(formula, 0, LIMITS).unwrap_err(), expected);
    }
}

#[test]
fn all_refusals_precede_writes_and_extra_storage_is_untouched() {
    let frame = Frame::new(2, 2, &[2, 3, 4, 4], &[0, 1, 0, 0], LIMITS).unwrap();
    let model = Model::new(frame, 1, &[true, false], LIMITS).unwrap();
    let formula = Formula::new(
        &[Node::Atom(0), Node::Diamond { label: 0, body: 0 }],
        LIMITS,
    )
    .unwrap();
    let query = model.query(formula, 1, LIMITS).unwrap();
    assert_eq!((query.required_cells(), query.required_work()), (4, 7));
    let mut scratch = [false; 5];
    for (limits, kind) in [
        (
            Limits {
                worlds: 1,
                ..LIMITS
            },
            Resource::Worlds,
        ),
        (
            Limits {
                labels: 1,
                ..LIMITS
            },
            Resource::Labels,
        ),
        (Limits { atoms: 0, ..LIMITS }, Resource::Atoms),
        (Limits { edges: 3, ..LIMITS }, Resource::Edges),
        (Limits { nodes: 1, ..LIMITS }, Resource::Nodes),
        (Limits { cells: 3, ..LIMITS }, Resource::Cells),
        (Limits { work: 6, ..LIMITS }, Resource::Work),
    ] {
        assert!(
            matches!(query.evaluate(&mut scratch, limits), Err(Error::Limit {resource, ..}) if resource == kind)
        );
        assert_eq!(scratch, [false; 5]);
    }
    assert_eq!(
        query.evaluate(&mut scratch[..3], LIMITS),
        Err(Error::Scratch {
            required: 4,
            actual: 3
        })
    );
    assert_eq!(scratch, [false; 5]);
    let exact = Limits {
        cells: 4,
        work: 7,
        ..LIMITS
    };
    assert!(query.evaluate(&mut scratch, exact).unwrap());
    assert!(!scratch[4]);
}

#[test]
fn unrepresentable_dimensions_refuse_before_traversal() {
    let limits = Limits {
        cells: usize::MAX,
        worlds: usize::MAX,
        ..LIMITS
    };
    assert_eq!(
        Frame::new(usize::MAX, 2, &[], &[], limits).unwrap_err(),
        Error::Overflow(Resource::Cells)
    );
    let frame = Frame::new(usize::MAX, 0, &[], &[], limits).unwrap();
    assert_eq!(
        Model::new(frame, 2, &[], limits).unwrap_err(),
        Error::Overflow(Resource::Cells)
    );
    let formula = Formula::new(&[Node::True, Node::Not(0)], limits).unwrap();
    assert_eq!(
        frame.unvalued().query(formula, 0, limits).unwrap_err(),
        Error::Overflow(Resource::Cells)
    );
    assert_eq!(
        Formula::new(&[Node::Atom(usize::MAX)], limits).unwrap_err(),
        Error::Overflow(Resource::Atoms)
    );
}

fn holds(nodes: &[Node], rows: &[Vec<usize>], values: &[bool], i: usize, world: usize) -> bool {
    let sat = |body, at| holds(nodes, rows, values, body, at);
    let targets = |label: usize| &rows[world * 2 + label];
    match nodes[i] {
        Node::True => true,
        Node::Atom(atom) => values[world * 2 + atom],
        Node::Not(body) => !sat(body, world),
        Node::And(a, b) => sat(a, world) && sat(b, world),
        Node::Diamond { label, body } => targets(label).iter().any(|&to| sat(body, to)),
        Node::Box { label, body } => targets(label).iter().all(|&to| sat(body, to)),
    }
}

fn truth_table(nodes: &[Node], rows: &[Vec<usize>], values: &[bool]) -> Vec<bool> {
    let mut table = vec![];
    for i in 0..nodes.len() {
        for world in 0..rows.len() / 2 {
            table.push(holds(nodes, rows, values, i, world));
        }
    }
    table
}

#[cfg(feature = "issy")]
fn packed(rows: &[Vec<usize>]) -> [Steps; 2] {
    let (pairs, rest) = rows.as_chunks::<2>();
    assert!(rest.is_empty());
    let mut steps = [Steps::empty(pairs.len()).unwrap(); 2];
    for (world, pair) in pairs.iter().enumerate() {
        for (relation, targets) in steps.iter_mut().zip(pair) {
            for &target in targets {
                assert!(relation.connect(world, target));
            }
        }
    }
    steps
}

#[cfg(feature = "issy")]
#[test]
fn packed_bit_63_and_empty_rows_for_diamond_and_box() {
    let mut rows = vec![vec![]; 2 * 64];
    rows[0] = vec![63]; // World zero has no successors under label one.
    rows[2 * 63 + 1] = vec![0, 7, 63];
    let steps = packed(&rows);
    let frame = Frame::from_steps(&steps, LIMITS).unwrap();
    // Only the last target witnesses atom zero and refutes atom one.
    let mut values = [false; 2 * 64];
    values[2 * 63] = true;
    values[1] = true;
    values[2 * 7 + 1] = true;
    let model = Model::new(frame, 2, &values, LIMITS).unwrap();
    let nodes = [
        Node::True,
        Node::Atom(0),
        Node::Atom(1),
        Node::Diamond { label: 1, body: 1 },
        Node::Box { label: 1, body: 2 },
        Node::Not(4),
        Node::And(3, 5),
    ];
    let formula = Formula::new(&nodes, LIMITS).unwrap();
    let query = model.query(formula, 63, LIMITS).unwrap();
    let expected = truth_table(&nodes, &rows, &values);
    let cells = expected.len();
    let work = cells + 2 * 3;
    assert_eq!(
        (query.required_cells(), query.required_work()),
        (cells, work)
    );
    let exact = Limits {
        cells,
        work,
        ..LIMITS
    };
    let mut scratch: Vec<_> = expected.iter().map(|b| !b).collect();
    scratch.extend([true, false]);
    let before = scratch.clone();
    let short = Limits {
        work: work - 1,
        ..exact
    };
    let refusal = Error::Limit {
        resource: Resource::Work,
        required: work,
        limit: short.work,
    };
    assert_eq!(model.query(formula, 63, short).unwrap_err(), refusal);
    assert_eq!(query.evaluate_all(&mut scratch, short), Err(refusal));
    assert_eq!(scratch, before);
    assert_eq!(
        query.evaluate_all(&mut scratch[..cells - 1], exact),
        Err(Error::Scratch {
            required: cells,
            actual: cells - 1
        })
    );
    assert_eq!(scratch, before);
    assert_eq!(
        query.evaluate_all(&mut scratch, exact).unwrap(),
        &expected[cells - 64..]
    );
    assert_eq!(scratch[..cells], expected);
    assert_eq!(scratch[cells..], [true, false]);
    assert_eq!(query.evaluate(&mut scratch, exact), Ok(true));
}

#[test]
fn binding_stops_at_the_first_unaffordable_prefix_or_unknown_name() {
    let frame = Frame::new(2, 1, &[2, 3], &[0, 1, 0], LIMITS).unwrap();
    let nodes = [
        Node::True,
        Node::Box { label: 0, body: 0 },
        Node::Diamond { label: 0, body: 0 },
        Node::Atom(0),
        Node::Box { label: 1, body: 0 },
        Node::True,
    ];
    let formula = Formula::new(&nodes, LIMITS).unwrap();
    let refusal = |work| {
        frame
            .unvalued()
            .query(formula, 0, Limits { work, ..LIMITS })
            .unwrap_err()
    };
    for (limit, required) in [(11, 12), (12, 15), (15, 18)] {
        assert_eq!(
            refusal(limit),
            Error::Limit {
                resource: Resource::Work,
                required,
                limit,
            }
        );
    }
    assert_eq!(refusal(18), Error::Atom(0));
    let model = Model::new(frame, 1, &[true, false], LIMITS).unwrap();
    assert_eq!(
        model.query(formula, 0, LIMITS).unwrap_err(),
        Error::Label(1)
    );
}

#[cfg(feature = "issy")]
proptest! {
    #[test]
    fn packed_binding_and_recheck_report_prefix_and_total_respectively(
        rows in prop::collection::vec(prop::collection::vec(0usize..4, 0..=6), 8),
        operators in prop::collection::vec((0usize..2, any::<bool>()), 1..16),
        limit in 0usize..200,
        initial in any::<bool>(),
    ) {
        let steps = packed(&rows);
        let model = Frame::from_steps(&steps, LIMITS).unwrap().unvalued();
        let mut nodes = vec![Node::True];
        let mut work = 4 * (operators.len() + 2);
        let cells = work;
        let mut denied = (work > limit).then_some(work);
        for (label, diamond) in operators {
            nodes.push(if diamond {
                Node::Diamond { label, body: 0 }
            } else {
                Node::Box { label, body: 0 }
            });
            // Packed rows collapse repetitions. Count distinct targets independently of the mask.
            for row in rows.iter().skip(label).step_by(2) {
                work += (0..4).filter(|target| row.contains(target)).count();
            }
            if work > limit {
                denied.get_or_insert(work);
            }
        }
        nodes.push(Node::True);
        let formula = Formula::new(&nodes, LIMITS).unwrap();
        let query = model.query(formula, 3, LIMITS).unwrap();
        prop_assert_eq!((query.required_cells(), query.required_work()), (cells, work));
        let limits = Limits { work: limit, ..LIMITS };
        let error = |required| Error::Limit { resource: Resource::Work, required, limit };
        prop_assert_eq!(model.query(formula, 3, limits).err(), denied.map(error));

        let mut short = vec![initial; cells - 1];
        let expected = if limit < work {
            error(work)
        } else {
            Error::Scratch { required: cells, actual: cells - 1 }
        };
        prop_assert_eq!(query.evaluate_all(&mut short, limits), Err(expected));
        prop_assert_eq!(query.evaluate(&mut short, limits), Err(expected));
        prop_assert_eq!(short, vec![initial; cells - 1]);
    }
}

proptest! {
    #[test]
    fn arbitrary_dags_agree_with_recursive_semantics(
        rows in prop::collection::vec(prop::collection::vec(0usize..4, 0..=3), 8),
        values in any::<[bool; 8]>(),
        ops in prop::collection::vec((0u8..6, any::<usize>(), any::<usize>()), 1..12),
    ) {
        let mut nodes = vec![Node::Atom(0)];
        for (op, a, b) in ops {
            let body = a % nodes.len();
            let label = b % 2;
            nodes.push(match op {
                0 => Node::True,
                1 => Node::Atom(a % 2),
                2 => Node::Not(body),
                3 => Node::And(body, b % nodes.len()),
                4 => Node::Diamond { label, body },
                _ => Node::Box { label, body },
            });
        }
        let mut ends = vec![];
        let mut targets = vec![];
        for label in 0..2 {
            for world in 0..4 {
                targets.extend_from_slice(&rows[2 * world + label]);
                ends.push(targets.len());
            }
        }
        #[cfg(feature = "issy")]
        let steps = packed(&rows);
        let frames = [
            Frame::new(4, 2, &ends, &targets, LIMITS).unwrap(),
            #[cfg(feature = "issy")]
            Frame::from_steps(&steps, LIMITS).unwrap(),
        ];
        let formula = Formula::new(&nodes, LIMITS).unwrap();
        let expected = truth_table(&nodes, &rows, &values);
        for frame in frames {
            let model = Model::new(frame, 2, &values, LIMITS).unwrap();
            let query = model.query(formula, 0, LIMITS).unwrap();
            let mut scratch = vec![true; query.required_cells()];
            let actual = query.evaluate_all(&mut scratch, LIMITS).unwrap();
            prop_assert_eq!(actual, &expected[expected.len() - 4..]);
            prop_assert_eq!(&scratch, &expected);
        }
    }
}
