use intuit::{Limits, Node};
use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_intuit::evaluate_observed;

fn main() {
    let resource = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut access = [false; 4];
    let mut values = [true; 2];
    let mut nodes = [Node::Atom(0)];
    let mut scratch = [false; 2];
    let limits = Limits {
        worlds: 2,
        atoms: 1,
        nodes: 1,
        cells: 4,
        work: 32,
    };
    let answer = evaluate_observed(
        &resource,
        2,
        &mut access,
        &mut values,
        &nodes,
        &mut scratch,
        limits,
        limits,
    );
    nodes[0] = Node::Bottom;
    assert!(answer.outcome().is_ok());
    assert_eq!(nodes[0], Node::Bottom);
}
