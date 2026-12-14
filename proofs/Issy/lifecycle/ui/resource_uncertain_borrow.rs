use issy_lifecycle::release::Attempt;
use issy_lifecycle::release::borrowed::{Borrowed, ReleaseResource};

struct Unknown;

impl ReleaseResource<u32> for Unknown {
    fn try_release(self, _: &mut u32) -> Attempt<Self> {
        Attempt::uncertain(self)
    }
}

fn main() {
    let mut target = 7;
    let Attempt::Uncertain(remaining) = Borrowed::new(&mut target, Unknown).try_release() else {
        return;
    };
    target = 9;
    drop(remaining);
    let _ = target;
}
