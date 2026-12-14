use core::marker::PhantomData;
use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_scope::ExpansionScope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut bounds = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut owner = Borrowed::new(&mut bounds, ());
    let mut scope = ExpansionScope {
        owner: &mut owner,
        brand: PhantomData,
    };
    assert!(scope.member(2).is_some());
}
