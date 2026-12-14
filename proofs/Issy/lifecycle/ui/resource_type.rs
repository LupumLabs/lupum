use issy_lifecycle::release::borrowed::{Borrowed, Readiness};

fn main() {
    let mut resource = false;
    let owner = Borrowed::new(&mut resource, Readiness { ready: true });
    let _ = owner.try_release();
}
