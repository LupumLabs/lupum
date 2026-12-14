use intuit::{Limits, Node};
use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_intuit::evaluate_observed;
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut resource = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut owner = Borrowed::new(&mut resource, ());
    let mut access = [false; 4];
    let mut values = [true; 2];
    let nodes = [Node::Atom(0)];
    let mut scratch = [false; 2];
    let limits = Limits {
        worlds: 2,
        atoms: 1,
        nodes: 1,
        cells: 4,
        work: 32,
    };
    with_expansion_scope(&mut owner, |mut scope| {
        let answer = evaluate_observed(
            scope.observe(),
            2,
            &mut access,
            &mut values,
            &nodes,
            &mut scratch,
            limits,
            limits,
        );
        let _ = scope.expand(0, 8, true);
        assert_eq!(answer.view().lower(), 1);
    });
}
