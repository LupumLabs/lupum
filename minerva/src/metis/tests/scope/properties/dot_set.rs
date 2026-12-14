use crate::metis::{Cut, with_scope};
use proptest::prelude::*;

use super::{arb_dots, arb_roster, have};

proptest! {
    /// Scoped have-set folds commute with unbranded restriction.
    #[test]
    fn prop_scoped_dot_folds_commute_with_restriction(
        a in arb_dots(), b in arb_dots(), r in arb_roster(),
    ) {
        let (sa, sb) = (have(&a), have(&b));
        let expected_merge = sa.merge(&sb).restrict(r.iter().copied());
        let expected_intersect = sa.intersect(&sb).restrict(r.iter().copied());
        let expected_floor = sa.floor().restrict(r.iter().copied());
        let (merged, intersected, floored) = with_scope(r.iter().copied(), |scope| {
            let ra = scope.restrict_dots(&sa);
            let rb = scope.restrict_dots(&sb);
            (
                ra.merge(&rb).forget(),
                ra.intersect(&rb).forget(),
                ra.floor().forget(),
            )
        });
        prop_assert_eq!(merged, expected_merge);
        prop_assert_eq!(intersected, expected_intersect);
        prop_assert_eq!(floored, expected_floor);
    }

    /// `floor_cut` agrees with forget-then-floor_of, so the witness travels
    /// without dropping the brand mid-flight.
    #[test]
    fn prop_floor_cut_agrees_with_forget_then_floor_of(
        dots in arb_dots(), r in arb_roster(),
    ) {
        let set = have(&dots);
        let (branded, forgotten) = with_scope(r.iter().copied(), |scope| {
            let sd = scope.restrict_dots(&set);
            (sd.floor_cut().forget(), sd.forget())
        });
        prop_assert_eq!(&branded, &Cut::floor_of(&forgotten));
        prop_assert_eq!(
            branded.into_vector(),
            set.floor().restrict(r.iter().copied()),
        );
    }
}
