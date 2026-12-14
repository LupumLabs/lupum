//! Support exactness across the sparse product: a dot lives under exactly
//! one component, and every write path refuses the straddle (law 1 applied
//! across kinds, the `DotMap` cross-key discipline one level up).

use super::super::super::support::dot;
use crate::metis::{Anchor, Dot, DotSet, DotStore, Dotted, Kind, Locus};

use super::super::{TestSpot, rank};
use super::{reg_block, seq_block};

#[test]
fn test_a_dot_lives_under_exactly_one_component() {
    let locus = Locus {
        anchor: Anchor::Origin,
        rank: rank(1),
    };

    // Tagged first: every other component refuses the same dot.
    let mut spot = TestSpot::new();
    assert!(spot.write_tag(dot(1, 1), Kind::Sequence));
    assert!(!spot.write_register(dot(1, 1), "x"));
    assert!(!spot.weave(dot(1, 1), locus));
    assert!(!spot.insert_kid(7, reg_block(dot(1, 1), "x")));

    // Registered first: the tag, the sequence, and the map refuse it.
    let mut spot = TestSpot::new();
    assert!(spot.write_register(dot(1, 2), "x"));
    assert!(!spot.write_tag(dot(1, 2), Kind::Register));
    assert!(!spot.weave(dot(1, 2), locus));
    assert!(!spot.insert_kid(7, seq_block(dot(1, 2), 1)));

    // Woven first: the scalar writes and the map refuse it.
    let mut spot = TestSpot::new();
    assert!(spot.weave(dot(1, 3), locus));
    assert!(!spot.write_tag(dot(1, 3), Kind::Sequence));
    assert!(!spot.write_register(dot(1, 3), "x"));
    assert!(!spot.insert_kid(7, reg_block(dot(1, 3), "x")));

    // Held by a kid (transitively): the parent's own components refuse it.
    let mut spot = TestSpot::new();
    assert!(spot.insert_kid(7, reg_block(dot(1, 4), "x")));
    assert!(!spot.write_tag(dot(1, 4), Kind::Map));
    assert!(!spot.write_register(dot(1, 4), "x"));
    assert!(!spot.weave(dot(1, 4), locus));
}

#[test]
fn test_component_refusals_pass_through() {
    // The components' own refusals stay live under the spot's methods: a
    // duplicate dot in the same component, and a bottom kid. The non-dot 0
    // no longer needs an arm at any write door: the type carries the law, so
    // the refused state is unrepresentable (ruling R-91).
    let mut spot = TestSpot::new();
    assert!(Dot::from_parts(1, 0).is_err());
    assert!(!spot.insert_kid(7, TestSpot::new()));

    assert!(spot.write_tag(dot(1, 1), Kind::Register));
    assert!(!spot.write_tag(dot(1, 1), Kind::Sequence));
}

#[test]
fn test_a_bottom_spot_vanishes_from_its_parent_map() {
    // Canonical form at spot grade: superseding everything under a kid
    // whose content is scalar leaves the kid bottom, and a bottom spot has
    // no key (exactly the `DotMap` canonical-drop the recipe already had,
    // now covering the whole sparse product).
    let mut page: Dotted<TestSpot> = Dotted::new();
    let delta = Dotted::from_store(super::page_with(7, reg_block(dot(1, 1), "x")));
    page.merge_from(&delta);
    assert!(page.store().kids().get(&7).is_some());

    let mut superseded = DotSet::new();
    assert!(superseded.insert(dot(1, 1)));
    page.merge_from(&Dotted::from_context(superseded));
    assert!(page.store().kids().get(&7).is_none());
    assert!(page.store().is_bottom());
}
