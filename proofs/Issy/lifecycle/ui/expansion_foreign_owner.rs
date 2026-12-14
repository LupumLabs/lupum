use issy_lifecycle::bounds::Bounds;
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn main() {
    let mut first = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut second = Bounds::new(1, 5).unwrap_or_else(|_| panic!());
    let mut first_owner = Borrowed::new(&mut first, ());
    let mut second_owner = Borrowed::new(&mut second, ());
    with_expansion_scope(&mut first_owner, |mut first_scope| {
        let member = first_scope.member(2).unwrap();
        with_expansion_scope(&mut second_owner, |mut second_scope| {
            // Equal values do not make the second owner the issuing owner.
            assert!(second_scope.contains(member));
        });
    });
}
