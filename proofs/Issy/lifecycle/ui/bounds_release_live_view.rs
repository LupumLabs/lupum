use issy_lifecycle::bounds::{self, Bounds};
use issy_lifecycle::release::{
    Attempt,
    borrowed::{Borrowed, ReleaseResource},
};

struct Keep;

impl ReleaseResource<Bounds> for Keep {
    fn try_release(self, _: &mut Bounds) -> Attempt<Self> {
        Attempt::Retryable(self)
    }
}

fn main() {
    let mut resource = match Bounds::new(1, 9) {
        Ok(bounds) => bounds,
        Err(_) => panic!(),
    };
    let mut owner = Borrowed::new(&mut resource, Keep);
    let view = bounds::observe(&mut owner);
    let _ = owner.try_release();
    assert_eq!(view.lower(), 1);
}
