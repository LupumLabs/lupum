use issy_lifecycle::lease::CellLease;
use issy_lifecycle::release::{Attempt, Release};

fn main() {
    let mut target = 7;
    let Attempt::Retryable(remaining) = CellLease::new(&mut target, false).try_release() else {
        return;
    };
    target = 9;
    let _ = remaining.try_release();
    let _ = target;
}
