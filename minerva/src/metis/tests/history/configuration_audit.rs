//! Configuration-family audit (S828 intake).
//!
//! A configuration family is a finite family of finite sets over a
//! carrier. `proofs/MinervaOrder/MinervaOrder/ConfigurationFamily.lean`
//! owns the theorems at arbitrary size: `reach F`, the prefix sets of
//! the runs of `F`, is the largest accessible subfamily, so Theorem R
//! reads `reach F = F` exactly when `F` is accessible; a Moore family
//! is the fixed family of its own closure, and a family that omits the
//! universe is the fixed family of no extensive map; Theorem M, the
//! Baker-Pixley decomposition at arity two, rebuilds a rooted
//! majority-closed family as the conflict-free ideals of `canon F` and
//! `noCooccur F`, which gives the `PrimeBinary` equivalences; L1 and
//! L2 read intersection closure and bounded intersection closure off
//! the fibers and the intervals; `minExt` is an antichain under the
//! Sperner bound; `guardedClose` computes the least member of a fiber
//! of a prime binary family. This suite is the bounded audit those
//! theorems license, over explicit bitmask families:
//!
//! * sampled families over four atoms: `reach` is the deletion
//!   fixpoint, it is accessible, it contains every accessible
//!   subfamily, and it is the whole family exactly when the family is
//!   accessible;
//! * sampled Horn theories: the model family is Moore and fixed under
//!   its closure, its own reach exactly when accessible; every extensive map
//!   fixes the universe, so a family that omits the universe is no
//!   fixed family;
//! * every family over three atoms, and sampled families over four:
//!   the four prime binary equivalences of Theorem M;
//! * sampled families over four and five atoms, and sampled prime
//!   binary families: L1, L2, the minimal-extension antichain, the
//!   Sperner bound, and `guardedClose` against the least member;
//! * the Sperner bound is attained by the report's `F_{m, k}`, and its
//!   `F_6` keeps six minimal extensions although every pair of events
//!   co-occurs, which refutes the maximal-clique bound;
//! * the report's carriers recompute, grade column by grade column.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::family_audit::{Family, arb_horn, arb_partial_order, atoms};
use super::median_audit::{arb_conflict, majority_closed};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// The prefix sets of the runs: breadth-first from the empty set,
/// one event at a time, through members only.
fn reach(family: &Family) -> Family {
    if !family.contains(0) {
        return Family::new(family.width, BTreeSet::new());
    }
    let members = super::spine::reach([0u32], |&x| {
        (0..family.width)
            .map(|e| x | (1 << e))
            .filter(|&y| y != x && family.contains(y))
            .collect()
    });
    Family::new(family.width, members)
}

/// The greatest fixpoint of "keep `x` when `x` is empty or one
/// deletion of `x` is kept": members are dropped until nothing drops.
fn deletion_fixpoint(family: &Family) -> Family {
    let mut kept = family.members.clone();
    loop {
        let next: BTreeSet<u32> = kept
            .iter()
            .copied()
            .filter(|&x| x == 0 || atoms(x).any(|e| kept.contains(&(x & !(1 << e)))))
            .collect();
        if next == kept {
            return Family::new(family.width, kept);
        }
        kept = next;
    }
}

/// The members above a seed.
fn fiber(family: &Family, seed: u32) -> Family {
    Family::new(
        family.width,
        family.members.iter().copied().filter(|&x| seed & !x == 0),
    )
}

/// The members between a seed and a cap.
fn interval(family: &Family, seed: u32, cap: u32) -> Family {
    Family::new(
        family.width,
        family
            .members
            .iter()
            .copied()
            .filter(|&x| seed & !x == 0 && x & !cap == 0),
    )
}

/// The inclusion-minimal members above a seed.
fn min_ext(family: &Family, seed: u32) -> Vec<u32> {
    let above = fiber(family, seed);
    above
        .members
        .iter()
        .copied()
        .filter(|&x| !above.members.iter().any(|&y| y != x && y & !x == 0))
        .collect()
}

/// Two events that share no member.
fn no_cooccur(family: &Family, e: u32, f: u32) -> bool {
    !family.consistent((1 << e) | (1 << f))
}

/// The guarded causal closure: the canonical down-set of a seed inside
/// the carrier, refused when the seed leaves the carrier or the
/// down-set carries a conflict.
fn guarded_close(family: &Family, seed: u32) -> Option<u32> {
    let carrier = family.carrier();
    if seed & !carrier != 0 {
        return None;
    }
    let pred = family.canonical_predecessors();
    let down = atoms(seed).fold(seed, |acc, e| acc | pred[e as usize]);
    family.pairwise_consistent(down).then_some(down)
}

/// The binomial coefficient, by the multiplicative recurrence.
const fn binom(n: u32, k: u32) -> u32 {
    if k > n {
        return 0;
    }
    let mut value = 1;
    let mut i = 0;
    while i < k {
        value = value * (n - i) / (i + 1);
        i += 1;
    }
    value
}

/// The report's `F_{m, k}`: the power set of `m` atoms, plus the pivot
/// event with every `k`-subset. The pivot is atom `m`.
fn sperner_family(m: u32, k: u32) -> Family {
    let pivot = 1u32 << m;
    Family::subsets(m + 1, |x| x & pivot == 0 || (x & !pivot).count_ones() == k)
}

/// A random family over `count` atoms: a random subfamily of the power
/// set, with the empty set forced in half the draws.
fn arb_family(count: u32) -> impl Strategy<Value = Family> {
    (
        prop::collection::vec(any::<bool>(), 1usize << count),
        any::<bool>(),
    )
        .prop_map(move |(keep, root)| {
            let listed = keep
                .iter()
                .enumerate()
                .filter(|&(_, &k)| k)
                .map(|(i, _)| u32::try_from(i).expect("a small power set"));
            Family::new(count, listed.chain(root.then_some(0)))
        })
}

/// A random prime binary family: the conflict-free ideals of a random
/// partial order under a random hereditary binary conflict.
fn arb_prime_binary(count: u32) -> impl Strategy<Value = Family> {
    arb_partial_order(count)
        .prop_flat_map(move |pred| arb_conflict(count, pred))
        .prop_map(move |(pred, conflict)| {
            Family::subsets(count, |x| {
                atoms(x).all(|e| pred[e as usize] & !x == 0)
                    && atoms(x).all(|e| conflict[e as usize] & x == 0)
            })
        })
}

/// `eq_conf_of_majorityClosed`,
/// `primeBinary_iff_rooted_coincidenceFree_majorityClosed`,
/// `primeBinary_iff_accessible_majorityClosed`,
/// `primeBinary_unionClosed_iff`, `majorityClosed_iff_binaryConflict`: a
/// rooted majority-closed family is the conflict-free ideal form; the prime
/// class with binary conflict is that form with coincidence-freeness, and
/// on a nonempty family is accessibility with majority closure; such a
/// family is union-closed exactly on empty conflict; and inside the rooted
/// bounded-union intersection-closed base class majority is the
/// binary-conflict grade.
fn prime_binary_laws(family: &Family) {
    let rooted_majority = family.rooted() && majority_closed(family);
    assert_eq!(
        rooted_majority,
        *family == family.conflict_free_ideals(),
        "Theorem M: rooted and majority-closed is the conflict-free ideal form"
    );
    assert_eq!(
        family.is_prime_binary(),
        rooted_majority && family.coincidence_free(),
        "prime binary is rooted, coincidence-free, majority-closed"
    );
    if !family.members.is_empty() {
        assert_eq!(
            family.is_prime_binary(),
            family.accessible() && majority_closed(family),
            "on a nonempty family, prime binary is accessible and majority-closed"
        );
    }
    if family.is_prime_binary() {
        let carrier = family.carrier();
        let free = atoms(carrier).all(|e| atoms(carrier).all(|f| !no_cooccur(family, e, f)));
        assert_eq!(
            family.union_closed(),
            free,
            "a prime binary family is union-closed exactly without conflict"
        );
    }
    if family.rooted() && family.bounded_union() && family.inter_closed() {
        assert_eq!(
            majority_closed(family),
            family.binary_conflict(),
            "under rooted bounded union and intersection closure, majority is binary conflict"
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// `mem_reach_iff`, `reach_subset`, `reach_accessible`,
    /// `subset_reach_of_accessible`, `reach_eq_iff_accessible`: the prefix
    /// sets of the runs are the deletion fixpoint, they stay inside the
    /// family, they are accessible, they contain every accessible
    /// subfamily, and they are the whole family exactly when the family is
    /// accessible.
    #[test]
    fn prop_reach_is_the_largest_accessible_subfamily(family in arb_family(4)) {
        let reached = reach(&family);
        prop_assert!(reached.members.is_subset(&family.members), "reach stays inside the family");
        prop_assert!(reached.accessible(), "reach is accessible");
        prop_assert_eq!(&reach(&reached), &reached, "reach is idempotent");
        prop_assert_eq!(&reached, &deletion_fixpoint(&family), "reach is the deletion fixpoint");
        prop_assert_eq!(reached == family, family.accessible(), "Theorem R");
        if family.members.len() <= 10 {
            for listed in family.subfamilies() {
                let sub = Family::new(family.width, listed);
                if sub.accessible() {
                    prop_assert!(
                        sub.members.is_subset(&reached.members),
                        "an accessible subfamily lies inside reach"
                    );
                }
            }
        }
    }

    /// `reach_fixedFamily_iff`, `not_fixedFamily_of_univ_notMem`: the model
    /// family of a Horn theory is Moore and is the fixed family of its own
    /// closure, and it is its own reach exactly when it is accessible. Every
    /// extensive map fixes the universe, so a family that omits the
    /// universe is neither Moore nor a fixed family.
    #[test]
    fn prop_fixed_families_are_complete_exactly_when_accessible(
        (count, rules, lift) in (1u32..=4).prop_flat_map(|n| (
            Just(n),
            arb_horn(n),
            prop::collection::vec(0u32..(1u32 << n), 1usize << n),
        )),
    ) {
        let universe = (1u32 << count) - 1;
        let models = Family::subsets(count, |x| {
            rules.iter().all(|&(body, head)| body & !x != 0 || x & (1 << head) != 0)
        });
        prop_assert!(models.is_moore(), "Horn models are a Moore family");
        let fixed = Family::subsets(count, |j| models.close(j) == j);
        prop_assert_eq!(&fixed, &models, "a Moore family is the fixed family of its closure");
        prop_assert_eq!(
            reach(&fixed) == fixed,
            fixed.accessible(),
            "the fixed family is its own reach exactly when accessible"
        );

        let fixpoints = Family::subsets(count, |x| x | lift[x as usize] == x);
        prop_assert!(fixpoints.contains(universe), "an extensive map fixes the universe");
        let clipped = Family::new(
            count,
            fixed.members.iter().copied().filter(|&x| x != universe),
        );
        prop_assert!(!clipped.contains(universe), "the clipped family omits the universe");
        prop_assert!(!clipped.is_moore(), "a family omitting the universe is not Moore");
        prop_assert_ne!(&clipped, &fixpoints, "it is no fixed family of an extensive map");
    }

    /// The prime-binary equivalences on sampled families over four atoms.
    #[test]
    fn prop_majority_closure_is_the_prime_binary_form(family in arb_family(4)) {
        prime_binary_laws(&family);
    }

    /// `interClosed_iff_fiber_hasLeast`,
    /// `boundedInter_iff_seedInterval_hasLeast`, `minExt_antichain`,
    /// `minExt_singleton_iff`, `card_minExt_le`, `guardedClose_spec`:
    /// intersection closure is a least member in every nonempty fiber,
    /// bounded intersection closure is a least member in every interval
    /// below a member, `minExt` is an antichain, a singleton exactly when
    /// the fiber has a least member, and no wider than the Sperner bound;
    /// on a prime binary family `guardedClose` returns the least member of
    /// the fiber and refuses exactly when the fiber is empty.
    #[test]
    fn prop_least_extensions_and_the_sperner_bound(
        (family, prime) in (4u32..=5).prop_flat_map(|n| (arb_family(n), arb_prime_binary(n))),
    ) {
        let seeds = 1u32 << family.width;
        let l1 = (0..seeds).all(|seed| {
            let above = fiber(&family, seed);
            above.members.is_empty() || above.least().is_some()
        });
        prop_assert_eq!(l1, family.inter_closed(), "L1");
        let l2 = (0..seeds).all(|seed| {
            family
                .members
                .iter()
                .all(|&cap| seed & !cap != 0 || interval(&family, seed, cap).least().is_some())
        });
        prop_assert_eq!(l2, family.bounded_inter(), "L2");

        for seed in 0..seeds {
            let ext = min_ext(&family, seed);
            prop_assert!(
                ext.iter().all(|&x| ext.iter().all(|&y| x == y || y & !x != 0)),
                "the minimal extensions are an antichain"
            );
            prop_assert_eq!(
                ext.len() == 1,
                fiber(&family, seed).least().is_some(),
                "one minimal extension is a least member"
            );
            let free = (family.carrier() & !seed).count_ones();
            prop_assert!(
                u32::try_from(ext.len()).expect("a small antichain") <= binom(free, free / 2),
                "the Sperner bound holds"
            );
        }

        prop_assert!(prime.is_prime_binary(), "the generated family is prime binary");
        for seed in 0..(1u32 << prime.width) {
            let above = fiber(&prime, seed);
            prop_assert_eq!(guarded_close(&prime, seed), above.least(), "guardedClose is the least member");
            prop_assert_eq!(
                guarded_close(&prime, seed).is_none(),
                above.members.is_empty(),
                "guardedClose refuses exactly on an empty fiber"
            );
        }
    }
}

/// `primeBinary_iff_rooted_coincidenceFree_majorityClosed`,
/// `primeBinary_iff_accessible_majorityClosed`: the prime-binary
/// equivalences over every family on three atoms, all two hundred and
/// fifty-six of them.
#[test]
fn test_the_prime_binary_laws_hold_on_every_three_atom_family() {
    let mut count = 0;
    for choice in 0..(1u32 << 8) {
        let family = Family::subsets(3, |x| choice & (1 << x) != 0);
        prime_binary_laws(&family);
        count += 1;
    }
    assert_eq!(count, 256, "every family over three atoms was visited");
}

/// `card_minExt_le`, `six_row`, `six_pairs`, `six_minExt`: the Sperner
/// bound is attained. `F_{m, k}` is stable, its minimal extensions of the
/// pivot are the `k`-subsets, and the widest choice is the middle layer.
/// `F_6` keeps six minimal extensions although every pair of events
/// co-occurs, so the maximal-clique bound is false.
#[test]
fn test_the_sperner_bound_is_attained() {
    for m in 1..=5u32 {
        for k in 1..=m {
            let family = sperner_family(m, k);
            assert!(family.rooted(), "F_{m},{k} is rooted");
            assert!(family.accessible(), "F_{m},{k} is accessible");
            assert!(family.coincidence_free(), "F_{m},{k} is coincidence-free");
            assert!(family.bounded_union(), "F_{m},{k} has bounded union");
            assert!(family.bounded_inter(), "F_{m},{k} has bounded intersection");
            assert!(family.is_stable(), "F_{m},{k} is stable");
            let ext = min_ext(&family, 1 << m);
            assert_eq!(
                u32::try_from(ext.len()).expect("a small antichain"),
                binom(m, k),
                "the pivot has one minimal extension per k-subset"
            );
            assert!(binom(m, k) <= binom(m, m / 2), "the middle layer is widest");
        }
        let middle = if m == 1 { 1 } else { m / 2 };
        let widest = sperner_family(m, middle);
        assert_eq!(
            u32::try_from(min_ext(&widest, 1 << m).len()).expect("a small antichain"),
            binom(m, m / 2),
            "the bound is attained"
        );
    }

    let six = sperner_family(4, 2);
    assert_eq!(six.members.len(), 22, "F_6 has twenty-two members");
    assert_eq!(six.width, 5, "F_6 lives on five events");
    let carrier = six.carrier();
    assert!(
        atoms(carrier).all(|e| atoms(carrier).all(|f| !no_cooccur(&six, e, f))),
        "every pair of events of F_6 co-occurs"
    );
    let pivot = 1 << 4;
    assert_eq!(
        min_ext(&six, pivot),
        alloc::vec![
            pivot | 0b0011,
            pivot | 0b0101,
            pivot | 0b0110,
            pivot | 0b1001,
            pivot | 0b1010,
            pivot | 0b1100
        ],
        "the pivot has six minimal extensions"
    );
    assert_eq!(binom(4, 2), 6, "the Sperner bound at four free events");
}

const A: u32 = 1;
const B: u32 = 2;
const C: u32 = 4;

/// The eleven grade columns, in the order of the floor-family report:
/// root, access, coincidence, bounded union, global union, bounded
/// intersection, global intersection, pairwise-consistent union,
/// coherence, binary conflict, majority closure.
type Grades = [bool; 11];

const GAP_ROW: Grades = [
    true, false, true, false, false, true, true, false, false, true, false,
];
const BUNDLE_ROW: Grades = [
    true, false, false, true, true, true, true, true, true, true, true,
];
const CHAIN_ROW: Grades = [true; 11];
const CONF_ROW: Grades = [
    true, true, true, true, false, true, true, true, true, true, true,
];
const ALT_ROW: Grades = [
    true, true, true, true, false, true, false, true, true, true, false,
];
const TRIANGLE_ROW: Grades = [
    true, true, true, true, false, true, false, false, true, false, false,
];
const HYPER_ROW: Grades = [
    true, true, true, true, false, true, true, false, false, false, false,
];

/// `gap_row`, `gap_fixedFamily`, `bundle_row`, `chain_row`, `conf_row`,
/// `conf_not_fixedFamily`, `alt_row`, `triangle_row`, `hyper_row`,
/// `skel_row`: the report's carriers, recomputed column by column. The gap
/// family is Moore and not accessible, so its reach is a proper subfamily.
/// The bundle admits no run past the empty set. The chain and the conflict
/// pair are prime binary, and the conflict pair omits the universe. The
/// alternative family is stable with two minimal extensions. The triangle
/// is the report's Example 19. The hypergraph and the skeleton hold one
/// grade profile between them.
#[test]
fn test_the_report_carriers_recompute() {
    let gap = Family::new(3, [0, A, B, A | B | C]);
    assert_eq!(gap.grades(), GAP_ROW, "the gap family");
    assert!(gap.is_moore(), "the gap family is Moore");
    assert_eq!(
        reach(&gap),
        Family::new(3, [0, A, B]),
        "the gap loses its top"
    );

    let bundle = Family::new(2, [0, A | B]);
    assert_eq!(bundle.grades(), BUNDLE_ROW, "the bundle");
    assert_eq!(
        reach(&bundle),
        Family::new(2, [0]),
        "the bundle admits no run"
    );

    let chain = Family::new(2, [0, A, A | B]);
    assert_eq!(chain.grades(), CHAIN_ROW, "the chain");
    assert!(
        chain.is_prime_binary() && chain.union_closed(),
        "the chain is prime"
    );

    let conf = Family::new(2, [0, A, B]);
    assert_eq!(conf.grades(), CONF_ROW, "the conflict pair");
    assert!(conf.is_prime_binary(), "the conflict pair is prime");
    assert!(!conf.union_closed(), "a conflict blocks the union");
    assert!(
        !conf.contains(A | B) && !conf.is_moore(),
        "it omits the universe"
    );

    let alt = Family::new(3, [0, B, C, A | B, A | C]);
    assert_eq!(alt.grades(), ALT_ROW, "the alternative family");
    assert!(
        alt.is_stable() && !alt.inter_closed(),
        "stable, not intersection-closed"
    );
    assert!(
        !majority_closed(&alt),
        "the alternative family is not majority-closed"
    );
    assert_eq!(
        min_ext(&alt, A),
        alloc::vec![A | B, A | C],
        "two minimal extensions of the shared event"
    );

    let triangle = Family::new(3, [0, A, B, A | B, A | C, B | C]);
    assert_eq!(triangle.grades(), TRIANGLE_ROW, "the triangle");
    assert!(triangle.coherent(), "the triangle is coherent");
    assert!(
        !triangle.pairwise_consistent_union() && !triangle.binary_conflict(),
        "coherence carries neither pairwise-consistent union nor binary conflict"
    );

    let hyper = Family::subsets(3, |x| x != A | B | C);
    let skel = Family::subsets(4, |x| x.count_ones() <= 2);
    assert_eq!(hyper.grades(), HYPER_ROW, "the punctured power set");
    assert_eq!(skel.grades(), HYPER_ROW, "the two-skeleton");
    assert_eq!(hyper.grades(), skel.grades(), "one profile between them");
    assert!(
        !majority_closed(&hyper) && !majority_closed(&skel),
        "neither is majority-closed"
    );
}
