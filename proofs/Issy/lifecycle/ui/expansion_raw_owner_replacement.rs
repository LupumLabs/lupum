use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut resource = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut owner = Borrowed::new(&mut resource, ());
    with_expansion_scope(&mut owner, |mut scope| {
        let member = scope.member(2).unwrap();
        let _ = owner.replace_resource(Bounds::new(3, 4).unwrap_or_else(|_| panic!()));
        assert!(scope.contains(member));
    });
}
