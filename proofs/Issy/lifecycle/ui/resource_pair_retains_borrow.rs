use issy_lifecycle::release::borrowed::{Borrowed, Readiness};
use issy_lifecycle::release::{Attempt, Then};

fn main() {
    let mut target = 7;
    let pair = Then::new(Readiness { ready: true }, Readiness { ready: false });
    let Attempt::Retryable(remaining) = Borrowed::new(&mut target, pair).try_release() else {
        return;
    };
    target = 9;
    let _ = remaining.try_release();
    let _ = target;
}
