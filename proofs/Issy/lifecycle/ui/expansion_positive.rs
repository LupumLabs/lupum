use issy_lifecycle::bounds::{self, Bounds, BoundsRenewal};
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

fn ordered(lower: u32, upper: u32) -> Bounds {
    match Bounds::new(lower, upper) {
        Ok(bounds) => bounds,
        Err(_) => panic!("ordered bounds were refused"),
    }
}

fn renewal(result: &BoundsRenewal, before: (u32, u32), after: (u32, u32), accepted: bool) {
    assert_eq!((result.before.lower, result.before.upper), before);
    assert_eq!((result.after.lower, result.after.upper), after);
    match &result.outcome {
        Ok(previous) => {
            assert!(accepted);
            assert_eq!(*previous, before.0);
        }
        Err(refusal) => {
            assert!(!accepted);
            assert_eq!(refusal.previous_lower, before.0);
        }
    }
}

fn main() {
    let mut resource = ordered(1, 5);
    let mut owner = Borrowed::new(&mut resource, ());
    let historical = with_expansion_scope(&mut owner, |mut scope| {
        assert!(scope.member(0).is_none());
        assert!(scope.member(6).is_none());
        assert_eq!(scope.member(1).expect("lower endpoint is admitted").index(), 1);
        assert_eq!(scope.member(5).expect("upper endpoint is admitted").index(), 5);
        let member = scope.member(2).expect("index 2 belongs to [1,5]");
        let copy = member;
        assert_eq!(copy.index(), 2);
        assert!(scope.contains(member));

        let historical = {
            let view = scope.observe();
            (view.lower(), view.upper())
        };
        renewal(&scope.expand(1, 5, true), (1, 5), (1, 5), true);
        assert!(scope.contains(copy));

        renewal(&scope.expand(0, 8, false), (1, 5), (1, 5), false);
        assert!(scope.contains(member));
        renewal(&scope.expand(2, 4, true), (1, 5), (1, 5), false);
        renewal(&scope.expand(0, 4, true), (1, 5), (1, 5), false);
        renewal(&scope.expand(2, 8, true), (1, 5), (1, 5), false);
        assert!(scope.contains(member));

        let first = scope.expand(0, 8, true);
        renewal(&first, (1, 5), (0, 8), true);
        assert!(scope.contains(member));
        assert!(scope.contains(copy));
        assert_eq!(scope.member(0).expect("expanded lower endpoint").index(), 0);
        assert_eq!(scope.member(8).expect("expanded upper endpoint").index(), 8);
        let second = scope.expand(0, 10, true);
        renewal(&second, (0, 8), (0, 10), true);
        assert!(scope.contains(member));
        // Both the exact pair and the first renewal remain historical copies.
        assert_eq!(historical, (1, 5));
        renewal(&first, (1, 5), (0, 8), true);
        let view = scope.observe();
        assert_eq!((view.lower(), view.upper()), (0, 10));
        assert_ne!(historical, (view.lower(), view.upper()));
        historical
    });
    assert_eq!(historical, (1, 5));
    // The endpoint's lexical end permits later raw access to this same owner.
    assert_eq!(
        (owner.resource_mut().lower(), owner.resource_mut().upper()),
        (0, 10)
    );

    let mut scalar_resource = ordered(1, 5);
    let mut scalar_owner = Borrowed::new(&mut scalar_resource, ());
    let scalar: u32 = with_expansion_scope(&mut scalar_owner, |mut scope| {
        scope
            .member(2)
            .expect("index 2 is initially admitted")
            .index()
    });
    assert_eq!(scalar, 2);
    // The escaped scalar carries no membership guarantee after the scope ends.
    match bounds::update(&mut scalar_owner, 3, 4, true) {
        Ok(previous_lower) => assert_eq!(previous_lower, 1),
        Err(_) => panic!("the unrestricted ordered update was refused"),
    }
    with_expansion_scope(&mut scalar_owner, |mut scope| {
        assert!(scope.member(scalar).is_none());
        let view = scope.observe();
        assert_eq!((view.lower(), view.upper()), (3, 4));
    });

    let mut equal = ordered(7, 7);
    let mut equal_owner = Borrowed::new(&mut equal, ());
    with_expansion_scope(&mut equal_owner, |mut scope| {
        let member = scope.member(7).expect("equal interval admits its endpoint");
        assert_eq!(member.index(), 7);
        assert!(scope.member(6).is_none());
        assert!(scope.member(8).is_none());
        renewal(&scope.expand(7, 7, true), (7, 7), (7, 7), true);
        assert!(scope.contains(member));
    });

    let mut extremes = ordered(0, u32::MAX);
    let mut extreme_owner = Borrowed::new(&mut extremes, ());
    with_expansion_scope(&mut extreme_owner, |mut scope| {
        let minimum = scope.member(0).expect("minimum is admitted");
        let maximum = scope.member(u32::MAX).expect("maximum is admitted");
        assert_eq!(minimum.index(), 0);
        assert_eq!(maximum.index(), u32::MAX);
        renewal(
            &scope.expand(0, u32::MAX, true),
            (0, u32::MAX),
            (0, u32::MAX),
            true,
        );
        assert!(scope.contains(minimum));
        assert!(scope.contains(maximum));
    });
}
