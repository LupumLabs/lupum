use issy_lifecycle::protocol::Slot;
use issy_lifecycle::release::Finish;
use issy_lifecycle::release::borrowed::field::{Pair, WriteOnce};
use issy_lifecycle::release::borrowed::{Borrowed, finish};

fn main() {
    let mut pair = Pair { left: 5, right: 5 };
    let mut slot = Slot::Retiring(7);
    let resource = Borrowed::new(&mut pair.left, WriteOnce::Pending(6));
    let Finish::Retryable((), remaining) = finish(&mut slot, 7, (), resource) else {
        return;
    };
    pair.left = 9;
    let _ = remaining.try_release();
    let _ = pair.left;
}
