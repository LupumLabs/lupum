//! Rust compilation and behavior of the shared proof fixtures under `issy::settle`.

#[path = "fixtures/meet.rs"]
mod fixture;

#[path = "fixtures/select.rs"]
mod control_flow;

#[path = "fixtures/names.rs"]
mod names;

const BOTH: bool = fixture::meet(true, true);

#[test]
fn annotated_function_keeps_its_rust_behavior_and_constness() {
    for x in [false, true] {
        for y in [false, true] {
            assert_eq!(fixture::meet(x, y), x && y);
            assert_eq!(control_flow::select(x, y), y);
            assert_eq!(names::names(x, y), x && y);
        }
    }
    assert_eq!(fixture::meet(true, true), BOTH);
}
