//! Convex-geometry dual audit (Edelman and Jamison).
//!
//! `proofs/Minerva/Minerva/Order/ConvexGeometry.lean` owns the
//! theorems at arbitrary size: complements in the ground set carry
//! antimatroids with the full set to convex geometries and back, and a
//! rooted union-closed family is accessible exactly when the closure of
//! its complements is anti-exchange. This suite is the bounded audit
//! over explicit bitmask families:
//!
//! * every family on at most four atoms: the full set as a member and
//!   the antimatroid axioms hold exactly when the complements form a
//!   convex geometry, and complementation is an involution;
//! * every rooted union-closed family on at most four atoms: the
//!   closure of the complements is anti-exchange exactly when the
//!   family is accessible, and the complements form a convex geometry
//!   exactly when, in addition, the full set is a member;
//! * the decided rows: `three`, the uniform matroid `U(2,3)`, a chain;
//! * sampled partial orders: the complements of the ideals are the
//!   up-sets, their closure is the up-closure, and it is anti-exchange.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::family_audit::{Family, arb_partial_order, atoms, has};
use alloc::vec::Vec;
use proptest::prelude::*;

fn ground(width: u32) -> u32 {
    (1u32 << width) - 1
}

/// The complements of the members in the full set of atoms.
fn compl(family: &Family) -> Family {
    let full = ground(family.width);
    Family::new(family.width, family.members.iter().map(|&x| full & !x))
}

/// Every member other than the full set grows by one atom to a member.
fn extension(family: &Family) -> bool {
    let full = ground(family.width);
    family
        .members
        .iter()
        .all(|&x| x == full || atoms(full & !x).any(|e| family.contains(x | (1 << e))))
}

fn convex_geometry(family: &Family) -> bool {
    family.contains(ground(family.width))
        && family.rooted()
        && family.inter_closed()
        && extension(family)
}

/// The closure of every set, indexed by mask.
fn closure_table(family: &Family) -> Vec<u32> {
    (0..(1u32 << family.width))
        .map(|j| family.close(j))
        .collect()
}

fn anti_exchange(width: u32, tau: &[u32]) -> bool {
    (0..(1u32 << width)).all(|a| {
        let hull = tau[a as usize];
        (0..width).all(|y| {
            (0..width).all(|z| {
                y == z
                    || has(hull, y)
                    || has(hull, z)
                    || !(has(tau[(a | (1 << y)) as usize], z)
                        && has(tau[(a | (1 << z)) as usize], y))
            })
        })
    })
}

fn exchange(width: u32, tau: &[u32]) -> bool {
    (0..(1u32 << width)).all(|a| {
        let hull = tau[a as usize];
        (0..width).all(|y| {
            (0..width).all(|z| {
                has(hull, z)
                    || !has(tau[(a | (1 << y)) as usize], z)
                    || has(tau[(a | (1 << z)) as usize], y)
            })
        })
    })
}

/// Every family on `width` atoms.
fn every_family(width: u32) -> impl Iterator<Item = Family> {
    let sets = 1u32 << width;
    (0..(1u64 << sets))
        .map(move |choice| Family::new(width, (0..sets).filter(move |&x| choice & (1 << x) != 0)))
}

/// Antimatroids with the full set as a member on `n` labelled atoms,
/// `n = 0..=4`: OEIS A224913.
const ANTIMATROIDS: [usize; 5] = [1, 1, 3, 22, 485];

#[test]
fn test_complements_of_antimatroids_are_convex_geometries() {
    for width in 0..=4u32 {
        let mut count = 0;
        for family in every_family(width) {
            let antimatroid = family.contains(ground(width)) && family.is_antimatroid();
            let dual = compl(&family);
            assert_eq!(
                antimatroid,
                convex_geometry(&dual),
                "family {:?} on {width} atoms",
                family.members
            );
            assert_eq!(compl(&dual), family, "complementation is an involution");
            count += usize::from(antimatroid);
        }
        assert_eq!(
            count, ANTIMATROIDS[width as usize],
            "antimatroids on {width} atoms"
        );
    }
}

#[test]
fn test_anti_exchange_closure_is_accessibility() {
    for width in 0..=4u32 {
        let mut rooted_union_closed = 0usize;
        for family in every_family(width) {
            if !family.rooted() || !family.union_closed() {
                continue;
            }
            rooted_union_closed += 1;
            let dual = compl(&family);
            assert!(dual.is_moore(), "the complements are a closure system");
            let tau = closure_table(&dual);
            let anti = anti_exchange(width, &tau);
            assert_eq!(anti, family.accessible(), "family {:?}", family.members);
            assert_eq!(
                convex_geometry(&dual),
                dual.rooted() && anti,
                "family {:?}",
                family.members
            );
            assert_eq!(
                anti && family.contains(ground(width)),
                family.contains(ground(width)) && family.is_antimatroid()
            );
        }
        assert!(rooted_union_closed > 0);
    }
}

#[test]
fn test_the_decided_rows() {
    // `three`: every subset of three atoms but the singleton of atom 1.
    let three = Family::subsets(3, |x| x != 0b010);
    let dual = compl(&three);
    assert!(three.is_antimatroid() && !three.inter_closed());
    assert!(!three.is_poset_antimatroid());
    assert!(convex_geometry(&dual));
    assert!(anti_exchange(3, &closure_table(&dual)));

    // `U(2,3)`: the closed sets have size other than two.
    let uniform = Family::subsets(3, |x| x.count_ones() != 2);
    let tau = closure_table(&uniform);
    assert!(uniform.is_moore() && uniform.rooted());
    assert!(exchange(3, &tau) && !anti_exchange(3, &tau));
    assert!(!compl(&uniform).accessible());
    assert!(!convex_geometry(&uniform));

    // A chain of ideals and its chain of complements.
    let chain = Family::new(3, [0b000, 0b001, 0b011, 0b111]);
    let dual = compl(&chain);
    assert!(chain.is_antimatroid());
    assert_eq!(dual, Family::new(3, [0b111, 0b110, 0b100, 0b000]));
    assert!(
        dual.members
            .iter()
            .all(|&x| { dual.members.iter().all(|&y| x & !y == 0 || y & !x == 0) })
    );
    assert!(convex_geometry(&dual));
    assert!(anti_exchange(3, &closure_table(&dual)));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn prop_ideal_complements_are_up_sets(pred in (1u32..=5).prop_flat_map(arb_partial_order)) {
        let width = u32::try_from(pred.len()).expect("small order");
        let full = ground(width);
        let succ: Vec<u32> = (0..width)
            .map(|d| (0..width).filter(|&e| has(pred[e as usize], d)).fold(0, |acc, e| acc | (1 << e)))
            .collect();
        let ideals = Family::ideals(width, full, &pred);
        let ups = Family::ideals(width, full, &succ);
        prop_assert_eq!(&compl(&ideals), &ups);
        let tau = closure_table(&ups);
        for (j, &hull) in tau.iter().enumerate() {
            let up = atoms(u32::try_from(j).expect("small mask"))
                .fold(0, |acc, d| acc | succ[d as usize]);
            prop_assert_eq!(hull, up);
        }
        prop_assert!(anti_exchange(width, &tau));
    }
}
