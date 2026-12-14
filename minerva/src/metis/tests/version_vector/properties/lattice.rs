extern crate alloc;

use super::super::super::support::arb_vv;
use alloc::vec::Vec;
use proptest::prelude::*;

proptest! {
    /// Merge is a semilattice join: commutative, associative, idempotent.
    #[test]
    fn prop_merge_commutative_associative_idempotent(
        a in arb_vv(), b in arb_vv(), c in arb_vv(),
    ) {
        prop_assert_eq!(a.merge(&b), b.merge(&a));
        prop_assert_eq!(a.merge(&b).merge(&c), a.merge(&b.merge(&c)));
        prop_assert_eq!(a.merge(&a), a);
    }

    /// Merge is the least upper bound, and it is exactly the pointwise maximum.
    #[test]
    fn prop_merge_is_least_upper_bound(a in arb_vv(), b in arb_vv()) {
        let m = a.merge(&b);
        prop_assert!(a <= m);
        prop_assert!(b <= m);
        // Pin the join as pointwise max over the generation domain and beyond.
        for station in 0u32..8 {
            prop_assert_eq!(m.get(station), a.get(station).max(b.get(station)));
        }
    }

    /// Differential oracle over the complete represented support. This catches
    /// omissions, accidental overwrite in either collision direction, zero
    /// insertion, and iteration-order drift without sharing the merge code.
    #[test]
    fn prop_merge_matches_linear_oracle(a in arb_vv(), b in arb_vv()) {
        let mut expected: Vec<(u32, u64)> = Vec::new();
        for (station, count) in a.iter().chain(b.iter()) {
            if let Some((_, held)) = expected.iter_mut().find(|(key, _)| *key == station) {
                *held = (*held).max(count);
            } else {
                expected.push((station, count));
            }
        }
        expected.sort_unstable_by_key(|(station, _)| *station);

        let actual: Vec<_> = a.merge(&b).iter().collect();
        prop_assert!(actual.iter().all(|(_, count)| *count > 0));
        prop_assert_eq!(actual, expected);
    }

    /// Meet is a semilattice meet: commutative, associative, idempotent.
    #[test]
    fn prop_meet_commutative_associative_idempotent(
        a in arb_vv(), b in arb_vv(), c in arb_vv(),
    ) {
        prop_assert_eq!(a.meet(&b), b.meet(&a));
        prop_assert_eq!(a.meet(&b).meet(&c), a.meet(&b.meet(&c)));
        prop_assert_eq!(a.meet(&a), a);
    }

    /// Meet is the greatest lower bound, and it is exactly the pointwise minimum.
    #[test]
    fn prop_meet_is_greatest_lower_bound(
        a in arb_vv(), b in arb_vv(), c in arb_vv(),
    ) {
        let m = a.meet(&b);
        prop_assert!(m <= a);
        prop_assert!(m <= b);
        // Greatest: a vector is a common lower bound iff it lies below the meet.
        prop_assert_eq!(c <= a && c <= b, c <= m);
        // Pin the meet as pointwise min over the generation domain and beyond.
        for station in 0u32..8 {
            prop_assert_eq!(m.get(station), a.get(station).min(b.get(station)));
        }
    }

    /// Join and meet absorb each other and distribute both ways: the vector
    /// order is a distributive lattice, now exercised in code rather than
    /// inherited from the ambient mathematics.
    #[test]
    fn prop_join_meet_absorption_and_distributivity(
        a in arb_vv(), b in arb_vv(), c in arb_vv(),
    ) {
        prop_assert_eq!(&a.meet(&a.merge(&b)), &a);
        prop_assert_eq!(&a.merge(&a.meet(&b)), &a);
        prop_assert_eq!(a.meet(&b.merge(&c)), a.meet(&b).merge(&a.meet(&c)));
        prop_assert_eq!(a.merge(&b.meet(&c)), a.merge(&b).meet(&a.merge(&c)));
    }
}

/// A compact mutation tripwire: both collision directions, disjoint support,
/// absent-as-zero, and canonical ordered iteration occur in one fixture.
#[test]
fn merge_collision_and_zero_elision_tripwire() {
    let mut left = crate::metis::VersionVector::new();
    left.observe(30, 4);
    left.observe(10, 9);
    left.observe(40, 0);
    left.observe(60, 6);

    let mut right = crate::metis::VersionVector::new();
    right.observe(10, 2); // Left wins this collision.
    right.observe(20, 7);
    right.observe(30, 8); // Right wins this collision.
    right.observe(50, 0);

    let merged: Vec<_> = left.merge(&right).iter().collect();
    assert_eq!(merged, alloc::vec![(10, 9), (20, 7), (30, 8), (60, 6)]);
    assert!(merged.iter().all(|(_, count)| *count > 0));
    assert_eq!(left.merge(&right).get(40), 0);
    assert_eq!(left.merge(&right).get(50), 0);
}
