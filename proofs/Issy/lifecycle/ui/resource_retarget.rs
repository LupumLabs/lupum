use issy_lifecycle::release::Attempt;
use issy_lifecycle::release::borrowed::{Borrowed, Readiness};

fn main() {
    let mut target = 7;
    let mut other = 9;
    let Attempt::Retryable(mut remaining) =
        Borrowed::new(&mut target, Readiness { ready: false }).try_release()
    else {
        return;
    };
    remaining.resource = &mut other;
    let _ = remaining.try_release();
}
