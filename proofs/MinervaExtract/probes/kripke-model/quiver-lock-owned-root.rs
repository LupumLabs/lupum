extern crate alloc;

use alloc::vec;

use deadlock::{LockId, Op, Programs};
use kripke::{Model, Successor};
use kripke_quiver::ClosedView;
use potentia::Incidence;

// One actual lock acquire, with complete full-state labels and one generator.
// The diagnostic admits a root and path and reads the interpreted action.
fn probe() -> bool {
    let programs = match Programs::new(1, vec![vec![Op::Acquire(LockId::new(0))]]) {
        Ok(programs) => programs,
        Err(_) => return false,
    };
    let initial = match programs.initial(0) {
        Ok(Some(state)) => state,
        _ => return false,
    };
    let (action, following) = match programs.successor(&initial, 0) {
        Ok(Successor::Step { action, state }) => (action, state),
        _ => return false,
    };
    let view = match ClosedView::new(
        &programs,
        [initial, following],
        [Incidence::new(0, 1)],
        [0],
        2,
    ) {
        Ok(view) => view,
        Err(_) => return false,
    };
    let root = match view.root(0, 0, 1) {
        Ok(root) => root,
        Err(_) => return false,
    };
    let path = match view.path::<1>(root.index(), &[0]) {
        Ok(path) => path,
        Err(_) => return false,
    };
    let execution = match view.interpret(path) {
        Ok(execution) => execution,
        Err(_) => return false,
    };
    execution.path().source().index() == root.index()
        && execution.path().target().index() == 1
        && execution.path().arrow_indices() == &[0]
        && execution.actions() == &[action]
        && action.index() == 0
}

#[test]
fn actual_closed_lock_view_retains_its_acquire_action() {
    assert!(probe());
}
