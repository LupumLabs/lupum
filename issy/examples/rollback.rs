//! Run the workflow whose complete contract is checked by the proof pipeline.

#[path = "rollback/workflow.rs"]
mod workflow;

fn main() {
    let mut target = 7;
    let authorized = true;
    let maintenance = false;
    let valid = true;

    let refused = workflow::update(&mut target, 11, authorized, maintenance, valid, true);
    assert_eq!((refused, target), (Err(7), 7));
    println!("cancelled after staging: {refused:?}, target = {target}");

    let committed = workflow::update(&mut target, 11, authorized, maintenance, valid, false);
    assert_eq!((committed, target), (Ok(7), 11));
    println!("both policies accepted: {committed:?}, target = {target}");
}
