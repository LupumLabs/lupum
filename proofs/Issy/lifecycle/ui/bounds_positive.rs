use issy_lifecycle::bounds::{
    self, Bounds, BoundsRefusal, BoundsRenewal, BoundsSnapshot, UnorderedBounds,
};
use issy_lifecycle::release::borrowed::Borrowed;

fn ordered(lower: u32, upper: u32) -> Bounds {
    match Bounds::new(lower, upper) {
        Ok(bounds) => bounds,
        Err(_) => panic!("ordered bounds were refused"),
    }
}

fn accepted(result: Result<u32, BoundsRefusal>) -> u32 {
    match result {
        Ok(previous_lower) => previous_lower,
        Err(_) => panic!("bounds update was refused"),
    }
}

fn refused(result: Result<u32, BoundsRefusal>) -> BoundsRefusal {
    match result {
        Ok(_) => panic!("bounds update was accepted"),
        Err(refusal) => refusal,
    }
}

fn snapshot(owner: &mut Borrowed<'_, Bounds, ()>) -> BoundsSnapshot {
    let view = bounds::observe(owner);
    let lower = view.lower();
    let upper = view.upper();
    BoundsSnapshot { lower, upper }
}

fn same(snapshot: &BoundsSnapshot, lower: u32, upper: u32) {
    assert_eq!(snapshot.lower, lower);
    assert_eq!(snapshot.upper, upper);
}

fn main() {
    let equal = ordered(7, 7);
    assert_eq!((equal.lower(), equal.upper()), (7, 7));
    let extremes = ordered(0, u32::MAX);
    assert_eq!((extremes.lower(), extremes.upper()), (0, u32::MAX));
    match Bounds::new(u32::MAX, 0) {
        Err(UnorderedBounds { lower, upper }) => {
            assert_eq!((lower, upper), (u32::MAX, 0));
        }
        Ok(_) => panic!("unordered constructor input was accepted"),
    }

    let mut resource = ordered(4, 12);
    let mut owner = Borrowed::new(&mut resource, ());

    // Both getter reads use one whole-resource view; its lexical end admits update.
    let observed = {
        let view = bounds::observe(&mut owner);
        (view.lower(), view.upper())
    };
    assert_eq!(observed, (4, 12));
    assert_eq!(accepted(bounds::update(&mut owner, 5, 11, true)), 4);
    same(&snapshot(&mut owner), 5, 11);

    let policy_refusal = refused(bounds::update(&mut owner, 6, 10, false));
    assert_eq!(policy_refusal.previous_lower, 5);
    same(&snapshot(&mut owner), 5, 11);

    let order_refusal = refused(bounds::update(&mut owner, 13, 12, true));
    assert_eq!(order_refusal.previous_lower, 5);
    same(&snapshot(&mut owner), 5, 11);

    let renewal = bounds::observe_update_observe(&mut owner, 7, 17, true);
    same(&renewal.before, 5, 11);
    match renewal.outcome {
        Ok(previous_lower) => assert_eq!(previous_lower, 5),
        Err(_) => panic!("ordered renewal was refused"),
    }
    same(&renewal.after, 7, 17);

    // Returned snapshots are historical copies, distinct from the later resource.
    assert_eq!(accepted(bounds::update(&mut owner, 9, 19, true)), 7);
    same(&renewal.before, 5, 11);
    same(&renewal.after, 7, 17);
    same(&snapshot(&mut owner), 9, 19);

    let refusal: BoundsRenewal = bounds::observe_update_observe(&mut owner, 20, 18, true);
    same(&refusal.before, 9, 19);
    match refusal.outcome {
        Err(error) => assert_eq!(error.previous_lower, 9),
        Ok(_) => panic!("unordered renewal was accepted"),
    }
    same(&refusal.after, 9, 19);
}
