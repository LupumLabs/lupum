//! Pure contracted Boolean logic inside one affine resource action.

use issy::affect::{Computation, Coordinate::Axis, CubeMap};

#[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {
    x && y
}

fn main() {
    let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
    let plan = Computation::defer(|context: [bool; 2], writes: &mut Vec<bool>| {
        let value = meet(context[0], context[1]);
        writes.push(value);
        value
    })
    .reindex(diagonal);

    let mut writes = Vec::new();
    assert!(writes.is_empty());
    let value = plan.run([true], &mut writes);
    assert!(value);
    assert_eq!(writes, [true]);
}
