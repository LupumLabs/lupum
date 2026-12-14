//! Readout of checked spoilers, including shared replies and arbitrary roots.
#![cfg(feature = "issy")]

use or::bisimulation::{
    Challenge, Fault, Separator, SeparatorError, Shape, Spoiler, SpoilerBudget, SpoilerQuery,
    SpoilerRefusal, SpoilerResource, Steps,
};
use or::{Error, Formula, Frame, Limits, Node, Resource};

const LIMITS: Limits = Limits {
    worlds: 64,
    labels: 3,
    atoms: 0,
    edges: 4096,
    nodes: 16_384,
    cells: 1_048_576,
    work: 2_000_000,
};

const ORIGIN: SpoilerQuery = SpoilerQuery { left: 0, right: 0 };

fn relation(n: usize, edges: &[(usize, usize)]) -> Steps {
    let mut table = Steps::empty(n).unwrap();
    for &(source, target) in edges {
        assert!(table.connect(source, target));
    }
    table
}

fn record(
    pair: (usize, usize),
    label: usize,
    from_left: bool,
    target: usize,
    window: (usize, usize),
    depth: usize,
) -> Challenge {
    Challenge {
        left: pair.0,
        right: pair.1,
        label,
        from_left,
        target,
        replies_start: window.0,
        replies_len: window.1,
        depth,
    }
}

fn holds(system: &[Steps], world: usize, formula: Formula<'_>) -> bool {
    let query = Frame::from_steps(system, LIMITS)
        .unwrap()
        .unvalued()
        .query(formula, world, LIMITS)
        .unwrap();
    query
        .evaluate(&mut vec![false; query.required_cells()], LIMITS)
        .unwrap()
}

fn verify(left: &[Steps], right: &[Steps], query: SpoilerQuery, graph: Spoiler<'_>) -> usize {
    let budget = SpoilerBudget {
        labels: left.len(),
        records: graph.challenges.len(),
        replies: graph.replies.len(),
        depth: graph.challenges.iter().map(|c| c.depth).max().unwrap(),
    };
    let plan = Separator::check(left, right, query, graph, budget, LIMITS).unwrap();
    let mut nodes = vec![Node::Atom(usize::MAX); plan.node_count()];
    let mut roots = vec![usize::MAX; graph.challenges.len()];
    let formula = plan.write(&mut nodes, &mut roots).unwrap();
    assert_eq!(formula.nodes().len(), plan.node_count());
    assert_eq!(plan.scratch_len(), graph.root + 1);
    if plan.scratch_len() < graph.challenges.len() {
        let mut prefix = vec![usize::MAX; plan.scratch_len()];
        let mut exact = vec![Node::Atom(usize::MAX); plan.node_count()];
        let result = plan.write(&mut exact, &mut prefix).unwrap();
        assert_eq!(result, formula);
        assert_eq!(prefix, roots[..plan.scratch_len()]);
    }
    assert!(holds(left, query.left, formula));
    assert!(!holds(right, query.right, formula));

    let mut depth: Vec<usize> = Vec::new();
    for &node in formula.nodes() {
        depth.push(match node {
            Node::True => 0,
            Node::Not(child) => depth[child],
            Node::And(a, b) => depth[a].max(depth[b]),
            Node::Diamond { body, .. } => depth[body] + 1,
            _ => panic!("outside the Hennessy-Milner fragment"),
        });
    }
    assert_eq!(depth.last(), Some(&plan.depth()));
    assert_eq!(plan.depth(), graph.challenges[graph.root].depth);
    // Compare the reverse bitmap pass to a traversal from the actual root.
    let mut seen = vec![false; graph.challenges.len()];
    let mut pending = vec![graph.root];
    while let Some(index) = pending.pop() {
        if !std::mem::replace(&mut seen[index], true) {
            let c = graph.challenges[index];
            pending.extend_from_slice(&graph.replies[c.replies_start..][..c.replies_len]);
        }
    }
    let mut charged = Vec::new();
    for (i, c) in graph.challenges.iter().enumerate() {
        if seen[i] {
            assert_eq!(depth[roots[i]], c.depth);
            charged.push(c.label);
        } else {
            assert_eq!(roots[i], usize::MAX);
        }
    }
    assert_eq!(roots[graph.root], formula.nodes().len() - 1);
    let labels = formula.nodes().iter().filter_map(|node| match node {
        Node::Diamond { label, .. } => Some(*label),
        _ => None,
    });
    assert!(labels.eq(charged.iter().copied()));

    for (system, world) in [(left, query.left), (right, query.right)] {
        let model = Frame::from_steps(system, LIMITS).unwrap().unvalued();
        let bound = model.query(formula, world, LIMITS).unwrap();
        let edges: Vec<_> = system
            .iter()
            .map(|relation| {
                (0..relation.states())
                    .map(|i| relation.targets(i).count_ones() as usize)
                    .sum::<usize>()
            })
            .collect();
        assert_eq!(
            bound.required_cells(),
            system[0].states() * plan.node_count()
        );
        assert_eq!(
            bound.required_work(),
            bound.required_cells() + charged.iter().map(|&l| edges[l]).sum::<usize>()
        );
    }
    plan.node_count()
}

#[test]
fn opposite_moves_at_siblings_and_an_interior_root() {
    // After a, the left offers b. The two right replies offer both b and c,
    // or neither. The separator needs both the test for b and the ban on c.
    let left = [
        relation(3, &[(0, 1)]),
        relation(3, &[(1, 2)]),
        relation(3, &[]),
    ];
    let right = [
        relation(4, &[(0, 1), (0, 2)]),
        relation(4, &[(1, 3)]),
        relation(4, &[(1, 3)]),
    ];
    let records = [
        record((1, 0), 1, true, 2, (0, 0), 1),
        record((1, 1), 2, false, 3, (0, 0), 1),
        record((1, 2), 1, true, 2, (0, 0), 1),
        record((0, 0), 0, true, 1, (1, 2), 2),
        record((2, 1), 1, false, 3, (0, 0), 1),
    ];
    let graph = Spoiler {
        challenges: &records,
        replies: &[usize::MAX, 2, 1, usize::MAX],
        root: 3,
    };
    assert_eq!(verify(&left, &right, ORIGIN, graph), 6);
    let mirrored = records.map(|c| Challenge {
        left: c.right,
        right: c.left,
        from_left: !c.from_left,
        ..c
    });
    assert_eq!(
        verify(
            &right,
            &left,
            ORIGIN,
            Spoiler {
                challenges: &mirrored,
                ..graph
            }
        ),
        9
    );
}

#[test]
fn overlapping_windows_share_an_exponential_number_of_paths() {
    // At (0, q) every smaller q is a reply. All 2016 citations fit in
    // 63 slots, and the root has 2^62 paths to the leaf.
    let left = [relation(1, &[(0, 0)])];
    let mut right = [relation(64, &[])];
    let mut records = Vec::new();
    for q in 0..64 {
        for i in 0..q {
            assert!(right[0].connect(q, i));
        }
        records.push(record((0, q), 0, true, 0, (0, q), q + 1));
    }
    let graph = Spoiler {
        challenges: &records,
        replies: &(0..63).collect::<Vec<_>>(),
        root: 63,
    };
    let query = SpoilerQuery { left: 0, right: 63 };
    assert_eq!(verify(&left, &right, query, graph), 1 + 64 + 62 * 63 / 2);
}

proptest::proptest! {
    #[test]
    fn a_loop_outlasts_any_finite_descent(
        masks in proptest::collection::vec(proptest::num::u16::ANY, 1..=16),
        from_left in proptest::bool::ANY,
        start in 0usize..16,
    ) {
        // The defender can move to any subset of strictly smaller states.
        let mover = [relation(1, &[(0, 0)])];
        let mut defender = [relation(masks.len(), &[])];
        let pair = |q| if from_left { (0, q) } else { (q, 0) };
        let mut records: Vec<Challenge> = Vec::new();
        let mut replies = Vec::new();
        for (q, mask) in masks.iter().enumerate() {
            let offset = replies.len();
            let mut depth = 1;
            for i in (0..q).rev().filter(|i| mask & (1 << i) != 0) {
                assert!(defender[0].connect(q, i));
                depth = depth.max(records[i].depth + 1);
                replies.push(i);
            }
            let window = (offset, replies.len() - offset);
            records.push(record(pair(q), 0, from_left, 0, window, depth));
        }
        let root = start % masks.len();
        let graph = Spoiler { challenges: &records, replies: &replies, root };
        let (left, right) = pair(root);
        let query = SpoilerQuery { left, right };
        let (l, r) = if from_left { (&mover, &defender) } else { (&defender, &mover) };
        verify(l, r, query, graph);
    }
}

#[test]
fn the_last_possible_record_and_a_deep_nonminimal_witness() {
    // Count down all 64 * 64 pairs. Label 0 decrements the right state,
    // label 1 borrows from the left, label 2 wins at (0, 0).
    let mut left = [relation(64, &[]); 3];
    let mut right = [relation(64, &[]); 3];
    assert!(left[2].connect(0, 0));
    assert!(right[1].connect(0, 63));
    for i in 0..64 {
        assert!(left[0].connect(i, i));
        if i > 0 {
            assert!(right[0].connect(i, i - 1));
            assert!(left[1].connect(i, i - 1));
        }
    }
    let mut records = vec![record((0, 0), 2, true, 0, (0, 0), 1)];
    for i in 1..4096 {
        let pair = (i / 64, i % 64);
        let label = usize::from(pair.1 == 0);
        let from_left = i % 2 == 0;
        let target = if from_left {
            (i - 1) / 64
        } else {
            (i - 1) % 64
        };
        records.push(record(pair, label, from_left, target, (i - 1, 1), i + 1));
    }
    let query = SpoilerQuery {
        left: 63,
        right: 63,
    };
    let graph = Spoiler {
        challenges: &records,
        replies: &(0..4095).collect::<Vec<_>>(),
        root: 4095,
    };
    assert_eq!(verify(&left, &right, query, graph), 1 + 4096 + 2048 * 2);
}

#[test]
fn checker_errors_retain_the_query_shape_record_and_resource() {
    let left = [relation(2, &[(0, 0)])];
    let right = [relation(1, &[])];
    let records = [
        record((0, 0), 0, true, 0, (0, 0), 1),
        record((1, 0), 0, true, usize::MAX, (0, 0), 1),
    ];
    let graph = Spoiler {
        challenges: &records,
        replies: &[usize::MAX],
        root: 0,
    };
    let budget = SpoilerBudget::for_sizes(1, 2, 1).unwrap();
    let check = |query, graph, budget| {
        Separator::check(&left, &right, query, graph, budget, LIMITS).unwrap_err()
    };
    assert_eq!(
        check(ORIGIN, graph, budget),
        SeparatorError::Invalid {
            record: 1,
            fault: Fault::Target
        }
    );
    assert_eq!(
        check(
            ORIGIN,
            Spoiler {
                root: usize::MAX,
                ..graph
            },
            budget
        ),
        SeparatorError::Malformed(Shape::Root)
    );
    assert_eq!(
        check(SpoilerQuery { left: 1, right: 0 }, graph, budget),
        SeparatorError::Refused(SpoilerRefusal::Query)
    );
    assert_eq!(
        check(
            ORIGIN,
            graph,
            SpoilerBudget {
                replies: 0,
                ..budget
            }
        ),
        SeparatorError::Refused(SpoilerRefusal::Resource {
            resource: SpoilerResource::Replies,
            supplied: 1,
            limit: 0
        })
    );
}

#[test]
fn exact_limits_and_short_buffers() {
    let left = [relation(1, &[])];
    let right = [relation(1, &[(0, 0)])];
    let graph = Spoiler {
        challenges: &[record((0, 0), 0, false, 0, (0, 0), 1)],
        replies: &[],
        root: 0,
    };
    let budget = SpoilerBudget::for_sizes(1, 1, 1).unwrap();
    let exact = Limits {
        labels: 1,
        nodes: 3,
        work: 3,
        ..LIMITS
    };
    let check = |limits| Separator::check(&left, &right, ORIGIN, graph, budget, limits);
    for (resource, limits, required) in [
        (Resource::Nodes, Limits { nodes: 2, ..exact }, 3),
        (Resource::Work, Limits { work: 2, ..exact }, 3),
        (Resource::Labels, Limits { labels: 0, ..exact }, 1),
    ] {
        assert_eq!(
            check(limits).unwrap_err(),
            SeparatorError::Formula(Error::Limit {
                resource,
                required,
                limit: required - 1
            })
        );
    }

    let plan = check(exact).unwrap();
    assert_eq!((plan.node_count(), plan.scratch_len()), (3, 1));
    let mut nodes = [Node::Atom(5); 4];
    let mut roots = [42; 2];
    assert_eq!(
        plan.write(&mut nodes[..2], &mut roots),
        Err(SeparatorError::Nodes {
            required: 3,
            provided: 2
        })
    );
    assert_eq!(
        plan.write(&mut nodes, &mut roots[..0]),
        Err(SeparatorError::Scratch {
            required: 1,
            provided: 0
        })
    );
    assert_eq!(nodes, [Node::Atom(5); 4]);
    assert_eq!(roots, [42; 2]);
    let result = plan.write(&mut nodes, &mut roots).unwrap();
    assert!(holds(&left, 0, result));
    assert!(!holds(&right, 0, result));
    assert_eq!(nodes[3], Node::Atom(5));
    assert_eq!(roots[1], 42);
}

#[test]
fn full_reply_window_crosses_a_bitmap_word_in_both_orientations() {
    let left = [relation(2, &[(0, 1)]), relation(2, &[(1, 1)])];
    let mut right = [relation(64, &[]); 2];
    let mut rows = Vec::new();
    for i in 0..64 {
        assert!(right[0].connect(0, i));
        rows.push(record((1, i), 1, true, 1, (0, 0), 1));
    }
    rows.push(record((0, 0), 0, true, 1, (0, 64), 2));
    let replies: Vec<_> = (0..64).rev().collect();
    for (a, b, count) in [(&left, &right, 129), (&right, &left, 258)] {
        let graph = Spoiler {
            challenges: &rows,
            replies: &replies,
            root: 64,
        };
        assert_eq!(verify(a, b, ORIGIN, graph), count);
        for c in &mut rows {
            std::mem::swap(&mut c.left, &mut c.right);
            c.from_left = !c.from_left;
        }
    }
}
