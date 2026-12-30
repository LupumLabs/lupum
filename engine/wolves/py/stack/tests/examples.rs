//! Runs the example, which asserts what it shows.

use std::error::Error;

#[path = "../examples/stack_brief_and_gate.rs"]
mod stack_brief_and_gate;

#[test]
fn stack_brief_and_gate_holds() -> Result<(), Box<dyn Error>> {
    stack_brief_and_gate::main()
}
