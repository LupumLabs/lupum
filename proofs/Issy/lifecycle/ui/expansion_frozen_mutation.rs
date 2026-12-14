use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut bounds = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut owner = Borrowed::new(&mut bounds, ());
    with_expansion_scope(&mut owner, |mut scope| {
        let view = scope.observe();
        let _ = view.try_update(0, 8, true);
        assert_eq!((view.lower(), view.upper()), (1, 5));
    });
}
