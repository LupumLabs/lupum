use issy_lifecycle::release::Attempt;
use issy_lifecycle::release::borrowed::{Borrowed, Readiness};

fn main() {
    let mut target = 7;
    let Attempt::Retryable(remaining) =
        Borrowed::new(&mut target, Readiness { ready: false }).try_release()
    else {
        return;
    };
    target = 9;
    let _ = remaining.try_release();
    let _ = target;
}
