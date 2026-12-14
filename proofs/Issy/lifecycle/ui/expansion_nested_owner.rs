use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut outer = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut inner = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut outer_owner = Borrowed::new(&mut outer, ());
    let mut inner_owner = Borrowed::new(&mut inner, ());
    with_expansion_scope(&mut outer_owner, |mut outer_scope| {
        with_expansion_scope(&mut inner_owner, |mut inner_scope| {
            let inner_member = inner_scope.member(2).unwrap();
            // The outer live endpoint cannot accept the nested brand either.
            assert!(outer_scope.contains(inner_member));
        });
    });
}
