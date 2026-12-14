use proptest::prelude::*;
use serde_json::json;

use super::*;
use crate::prepared_native::SNAPSHOT;

fn snapshot() -> Value {
    serde_json::from_str(SNAPSHOT).unwrap()
}

fn report() -> ScalarControl {
    scalar_control(&snapshot()).unwrap()
}

fn region(report: &ScalarControl, cut: ScalarCut) -> &Region {
    report
        .regions
        .iter()
        .find(|region| region.cut == cut)
        .unwrap()
}

fn outcome(report: &ScalarControl, cut: ScalarCut, endpoint: Endpoint) -> Bounds {
    region(report, cut)
        .outcomes
        .iter()
        .find(|outcome| outcome.endpoint == endpoint)
        .unwrap()
        .bounds
}

#[test]
fn covers_all_recorded_statements_and_exceptional_subtrees() {
    let report = report();
    assert_eq!(report.source_statements(), 78);
    assert_eq!(report.regions.len(), CUTS.len());
    for cut in [ScalarCut::Guard, ScalarCut::Push, ScalarCut::Returning] {
        assert!(outcome(&report, cut, Endpoint::Exit(Exit::UnwindResume)).max_statements > 0);
    }
    assert!(
        outcome(
            &report,
            ScalarCut::Read,
            Endpoint::Exit(Exit::UndefinedBehavior)
        )
        .max_statements
            > 0
    );
    for cut in [ScalarCut::Guard, ScalarCut::Push] {
        assert!(outcome(&report, cut, Endpoint::Exit(Exit::UnwindTerminate)).max_statements > 0);
    }
}

#[test]
fn separates_push_return_from_increment_and_actual_function_return() {
    let report = report();
    assert_eq!(
        outcome(
            &report,
            ScalarCut::Push,
            Endpoint::Cut(ScalarCut::Increment)
        ),
        Bounds {
            min_statements: 1,
            max_statements: 1
        }
    );
    assert_eq!(
        outcome(
            &report,
            ScalarCut::Increment,
            Endpoint::Cut(ScalarCut::Guard)
        ),
        Bounds {
            min_statements: 8,
            max_statements: 8
        }
    );
    assert_eq!(
        outcome(
            &report,
            ScalarCut::Increment,
            Endpoint::Exit(Exit::CheckedArithmeticFailure)
        ),
        Bounds {
            min_statements: 5,
            max_statements: 5
        }
    );
    assert_eq!(
        outcome(&report, ScalarCut::Returning, Endpoint::Exit(Exit::Return)),
        Bounds {
            min_statements: 12,
            max_statements: 12
        }
    );
    assert!(
        !region(&report, ScalarCut::Push)
            .outcomes
            .iter()
            .any(|outcome| outcome.endpoint == Endpoint::Exit(Exit::Return))
    );
}

#[test]
fn conditional_drop_preserves_skip_return_and_unwind_edges() {
    let report = report();
    for node in report
        .nodes
        .iter()
        .filter(|node| node.operation == Operation::Drop)
    {
        assert_eq!(
            node.edges.iter().map(|edge| edge.kind).collect::<Vec<_>>(),
            [EdgeKind::Returned, EdgeKind::Unwind, EdgeKind::DropSkipped]
        );
        assert_eq!(node.edges[0].target, node.edges[2].target);
        assert_ne!(node.edges[0].target, node.edges[1].target);
    }
}

#[test]
fn source_cut_lengths_match_the_recorded_statement_inventory() {
    let report = report();
    for (cut, end, count) in [
        (ScalarCut::Entry, Endpoint::Cut(ScalarCut::Guard), 6),
        (ScalarCut::Guard, Endpoint::Cut(ScalarCut::Read), 10),
        (ScalarCut::Guard, Endpoint::Cut(ScalarCut::Returning), 11),
        (ScalarCut::Guard, Endpoint::Exit(Exit::UnwindResume), 12),
        (ScalarCut::Guard, Endpoint::Exit(Exit::UnwindTerminate), 14),
        (ScalarCut::Read, Endpoint::Cut(ScalarCut::Push), 13),
        (ScalarCut::Read, Endpoint::Exit(Exit::UndefinedBehavior), 13),
        (ScalarCut::Push, Endpoint::Cut(ScalarCut::Increment), 1),
        (ScalarCut::Push, Endpoint::Exit(Exit::UnwindResume), 6),
        (ScalarCut::Push, Endpoint::Exit(Exit::UnwindTerminate), 8),
        (ScalarCut::Increment, Endpoint::Cut(ScalarCut::Guard), 8),
        (
            ScalarCut::Increment,
            Endpoint::Exit(Exit::CheckedArithmeticFailure),
            5,
        ),
        (ScalarCut::Returning, Endpoint::Exit(Exit::Return), 12),
        (ScalarCut::Returning, Endpoint::Exit(Exit::UnwindResume), 10),
    ] {
        assert_eq!(
            outcome(&report, cut, end),
            Bounds {
                min_statements: count,
                max_statements: count
            }
        );
    }
    assert_eq!(
        report
            .regions
            .iter()
            .map(|region| region.outcomes.len())
            .sum::<usize>(),
        14
    );
}

fn graph(block: Value) -> Result<Vec<Node>, Refusal> {
    let mut builder = Builder { nodes: Vec::new() };
    builder.block(&block, "body", Target::Unterminated, &[], 0)?;
    builder.finish()
}

fn all_paths(nodes: &[Node]) -> Result<Outcomes, Refusal> {
    paths(
        nodes,
        &BTreeMap::new(),
        0,
        &mut BTreeSet::new(),
        &mut BTreeMap::new(),
        &mut BTreeSet::new(),
    )
}

#[test]
fn rejects_empty_loops_cycles_dead_ends_and_escaped_loop_targets() {
    assert!(graph(json!({"statements": [{"kind": {"Loop": {"statements": []}}}]})).is_err());
    let cycle = graph(
        json!({"statements": [{"kind": {"Loop": {"statements": [{"kind": {"Continue": 0}}]}}}]}),
    )
    .unwrap();
    assert!(all_paths(&cycle).is_err());
    let unterminated = graph(json!({"statements": [{"kind": "Nop"}]})).unwrap();
    assert!(all_paths(&unterminated).is_err());
    for target in [0, u64::MAX] {
        assert!(graph(json!({"statements": [{"kind": {"Break": target}}]})).is_err());
    }
}

#[test]
fn excludes_unreachable_statements_from_a_complete_coverage_claim() {
    let mut projection = snapshot();
    projection["fun_decls"][133]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind": "Nop"}));
    assert!(scalar_control(&projection).is_err());
}

#[test]
fn disconnected_cut_is_not_a_second_function_entry() {
    let mut report = report();
    report.nodes[0].edges = vec![Edge {
        kind: EdgeKind::Exit,
        target: Target::Exit(Exit::Return),
    }];
    assert_eq!(
        reachable(&report.nodes, Target::Statement(0)).unwrap(),
        BTreeSet::from([0])
    );
}

#[test]
fn unterminated_unwind_cannot_rejoin_normal_control() {
    let nodes = graph(json!({"statements": [
        {"kind": {"Call": {"call": {}, "on_unwind": {"statements": []}}}},
        {"kind": "Return"}
    ]}))
    .unwrap();
    assert!(reachable(&nodes, Target::Statement(0)).is_err());
    assert!(all_paths(&nodes).is_err());
}

#[test]
fn nested_break_uses_the_named_outer_loop_continuation() {
    let nodes = graph(json!({"statements": [
        {"kind": {"Loop": {"statements": [
            {"kind": {"Loop": {"statements": [{"kind": {"Break": 1}}]}}}
        ]}}},
        {"kind": "Return"}
    ]}))
    .unwrap();
    assert_eq!(
        all_paths(&nodes).unwrap(),
        Outcomes::from([(
            Endpoint::Exit(Exit::Return),
            Bounds {
                min_statements: 4,
                max_statements: 4
            }
        )])
    );
}

#[test]
fn limits_source_graph_size_and_nested_blocks() {
    assert!(
        graph(json!({"statements": vec![json!({"kind": "Nop"}); MAX_STATEMENTS + 1]})).is_err()
    );
    let mut block = json!({"statements": [{"kind": "Return"}]});
    for _ in 0..=MAX_BLOCK_DEPTH {
        block = json!({"statements": [{"kind": {"Loop": block}}]});
    }
    assert!(graph(block).is_err());
}

proptest! {
    #[test]
    fn branch_bounds_cover_each_linear_alternative(left in 0usize..50, right in 0usize..50) {
        let branch = |length| json!({"statements": vec![json!({"kind": "Nop"}); length]});
        let nodes = graph(json!({"statements": [
            {"kind": {"Switch": {"If": [true, branch(left), branch(right)]}}},
            {"kind": "Return"}
        ]})).unwrap();
        prop_assert_eq!(all_paths(&nodes).unwrap(), Outcomes::from([(Endpoint::Exit(Exit::Return), Bounds { min_statements: left.min(right) + 2, max_statements: left.max(right) + 2 })]));
    }
}
