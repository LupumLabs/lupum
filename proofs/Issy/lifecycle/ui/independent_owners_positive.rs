use issy_lifecycle::bounds::{Bounds, BoundsRenewal};
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

type Request = (u32, u32, bool);
type Pair = (u32, u32);

fn ordered() -> Bounds {
    Bounds::new(1, 5).unwrap_or_else(|_| panic!("ordered construction refused"))
}

fn expect(result: &BoundsRenewal, before: Pair, after: Pair, accepted: bool) {
    assert_eq!((result.before.lower, result.before.upper), before);
    assert_eq!((result.after.lower, result.after.upper), after);
    match &result.outcome {
        Ok(previous_lower) => {
            assert!(accepted);
            assert_eq!(*previous_lower, before.0);
        }
        Err(refusal) => {
            assert!(!accepted);
            assert_eq!(refusal.previous_lower, before.0);
        }
    }
}

fn same_return(left: &BoundsRenewal, right: &BoundsRenewal) {
    assert_eq!(left.before.lower, right.before.lower);
    assert_eq!(left.before.upper, right.before.upper);
    assert_eq!(left.after.lower, right.after.lower);
    assert_eq!(left.after.upper, right.after.upper);
    match (&left.outcome, &right.outcome) {
        (Ok(left), Ok(right)) => assert_eq!(left, right),
        (Err(left), Err(right)) => assert_eq!(left.previous_lower, right.previous_lower),
        _ => panic!("owner-keyed outcome channels differ"),
    }
}

// Separate allocations and retained mutable borrows establish native independence.
// Requests and policies are fixed; no observer buffers or global state are shared.
fn independent(
    left_first: bool,
    left: Request,
    right: Request,
) -> (BoundsRenewal, BoundsRenewal, (Pair, Pair)) {
    let mut left_resource = ordered();
    let mut right_resource = ordered();
    let mut left_owner = Borrowed::new(&mut left_resource, ());
    let mut right_owner = Borrowed::new(&mut right_resource, ());
    with_expansion_scope(&mut left_owner, |mut left_scope| {
        let left_member = left_scope.member(2).expect("left owner admits 2");
        with_expansion_scope(&mut right_owner, |mut right_scope| {
            let right_member = right_scope.member(2).expect("right owner admits 2");
            let (a, b) = if left_first {
                let a = left_scope.expand(left.0, left.1, left.2);
                let left_view = left_scope.observe();
                let b = right_scope.expand(right.0, right.1, right.2);
                // Later use retains the actual A observation across B's update.
                assert_eq!(
                    (left_view.lower(), left_view.upper()),
                    (a.after.lower, a.after.upper)
                );
                (a, b)
            } else {
                let left_view = left_scope.observe();
                let b = right_scope.expand(right.0, right.1, right.2);
                assert_eq!((left_view.lower(), left_view.upper()), (1, 5));
                let right_view = right_scope.observe();
                let a = left_scope.expand(left.0, left.1, left.2);
                assert_eq!(
                    (right_view.lower(), right_view.upper()),
                    (b.after.lower, b.after.upper)
                );
                (a, b)
            };
            assert!(left_scope.contains(left_member));
            assert!(right_scope.contains(right_member));
            let left_view = left_scope.observe();
            let right_view = right_scope.observe();
            let final_pair = (
                (left_view.lower(), left_view.upper()),
                (right_view.lower(), right_view.upper()),
            );
            assert_eq!(final_pair.0, (a.after.lower, a.after.upper));
            assert_eq!(final_pair.1, (b.after.lower, b.after.upper));
            (a, b, final_pair)
        })
    })
}

fn shared(left_first: bool, left: Request, right: Request) -> (BoundsRenewal, BoundsRenewal, Pair) {
    let mut resource = ordered();
    let mut owner = Borrowed::new(&mut resource, ());
    with_expansion_scope(&mut owner, |mut scope| {
        let member = scope.member(2).expect("shared owner admits 2");
        let (a, b) = if left_first {
            let a = scope.expand(left.0, left.1, left.2);
            let b = scope.expand(right.0, right.1, right.2);
            (a, b)
        } else {
            let b = scope.expand(right.0, right.1, right.2);
            let a = scope.expand(left.0, left.1, left.2);
            (a, b)
        };
        assert!(scope.contains(member));
        let view = scope.observe();
        (a, b, (view.lower(), view.upper()))
    })
}

fn main() {
    // Each case runs each order once on fresh, equal-valued, independent owners.
    for (left, right, left_after, right_after, left_ok, right_ok) in [
        ((0, 8, true), (1, 9, true), (0, 8), (1, 9), true, true),
        ((0, 8, true), (2, 4, true), (0, 8), (1, 5), true, false),
        ((0, 8, false), (1, 9, true), (1, 5), (1, 9), false, true),
        ((2, 4, true), (0, 8, false), (1, 5), (1, 5), false, false),
    ] {
        let ab = independent(true, left, right);
        let ba = independent(false, left, right);
        same_return(&ab.0, &ba.0);
        same_return(&ab.1, &ba.1);
        expect(&ab.0, (1, 5), left_after, left_ok);
        expect(&ab.1, (1, 5), right_after, right_ok);
        assert_eq!(ab.2, ba.2);
        assert_eq!(ab.2, (left_after, right_after));
    }

    let ab = shared(true, (0, 8, true), (1, 9, true));
    let ba = shared(false, (0, 8, true), (1, 9, true));
    expect(&ab.0, (1, 5), (0, 8), true);
    expect(&ab.1, (0, 8), (0, 8), false);
    expect(&ba.1, (1, 5), (1, 9), true);
    expect(&ba.0, (1, 9), (1, 9), false);
    assert_eq!(ab.2, (0, 8));
    assert_eq!(ba.2, (1, 9));
    assert_ne!(ab.2, ba.2);

    let ab = shared(true, (0, 8, true), (0, 9, true));
    let ba = shared(false, (0, 8, true), (0, 9, true));
    expect(&ab.0, (1, 5), (0, 8), true);
    expect(&ab.1, (0, 8), (0, 9), true);
    expect(&ba.1, (1, 5), (0, 9), true);
    expect(&ba.0, (0, 9), (0, 9), false);
    assert_eq!(ab.2, ba.2);
    assert_eq!(ab.2, (0, 9));
    assert!(ab.0.outcome.is_ok());
    assert!(ba.0.outcome.is_err());
}
