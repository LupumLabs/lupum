use issy_lifecycle::bounds::{self, Bounds};
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut resource = match Bounds::new(1, 9) {
        Ok(bounds) => bounds,
        Err(_) => panic!(),
    };
    let mut owner = Borrowed::new(&mut resource, ());
    let view = bounds::observe(&mut owner);
    let replaced = owner.replace_resource(match Bounds::new(2, 8) {
        Ok(bounds) => bounds,
        Err(_) => panic!(),
    });
    assert_eq!(view.lower(), 1);
    drop(replaced);
}
