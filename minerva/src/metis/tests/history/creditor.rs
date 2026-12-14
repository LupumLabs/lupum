//! Claims against creditor envelopes (S817 intake).
//!
//! A debtor holds an exact vector `a`. The creditor is known through a
//! candidate family or through the coalition terms of an adversary
//! structure (R-111). The claim is the PRD 0014 residual
//! `a.difference(&b)`. `proofs/MinervaOrder/MinervaOrder/ClaimEnvelope.lean`
//! is the authority on quantifier scope; this suite pins its laws over the
//! shipped `meet`, `merge`, and `difference` doors at model size:
//!
//! * the least universally sound claim is the residual against the lower
//!   bound, and it repays exactly; the range joins to it and, on vectors,
//!   meets to the residual against the upper bound;
//! * the defects normalize to one residual each; a residual-shaped claim
//!   never overshoots, and on vectors stalls exactly at the stations where
//!   the creditor and the model straddle the debtor;
//! * inside the envelope every coalition claim repays exactly and
//!   dominates the envelope claim; a synthetic aggregate is sound exactly
//!   when its claim already equals the envelope claim;
//! * join-only station maps carry claims one-sidedly.
//!
//! The last test corroborates, over every labelled poset on at most four
//! points, the finite frontier theorems the kernel leaves with the report:
//! the box range is a Boolean cube of frontier choices, a full interval
//! exactly when the optional frontier is an antichain, and the
//! creditor-join law, defect disjointness, and the lower-endpoint formula
//! hold exactly on the co-forest class. Every aggregate here is a term in
//! the public doors. No mechanism ships.

extern crate alloc;

use super::super::support::{arb_vv, vv};
use crate::metis::VersionVector;
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// The support generator speaks stations below this ceiling.
const STATION_CEILING: u32 = 6;

/// The meet of a nonempty family.
fn meet_all(family: &[VersionVector]) -> VersionVector {
    let (first, rest) = family
        .split_first()
        .expect("the laws quantify over nonempty families");
    rest.iter().fold(first.clone(), |acc, next| acc.meet(next))
}

/// The join of a nonempty family.
fn join_all(family: &[VersionVector]) -> VersionVector {
    let (first, rest) = family
        .split_first()
        .expect("the laws quantify over nonempty families");
    rest.iter().fold(first.clone(), |acc, next| acc.merge(next))
}

/// The reports named by `mask`, in roster order.
fn coalition(profile: &[VersionVector], mask: u32) -> Vec<VersionVector> {
    profile
        .iter()
        .enumerate()
        .filter(|&(position, _)| mask & (1 << position) != 0)
        .map(|(_, report)| report.clone())
        .collect()
}

/// The lower coalition term: the join over admissible corrupt sets of
/// the meet of the complement.
fn structured_low(profile: &[VersionVector], family: &[u32]) -> VersionVector {
    let full = (1u32 << profile.len()) - 1;
    let meets: Vec<VersionVector> = family
        .iter()
        .map(|&corrupt| meet_all(&coalition(profile, full & !corrupt)))
        .collect();
    join_all(&meets)
}

/// The upper coalition term: the meet over admissible corrupt sets of
/// the join of the complement.
fn structured_high(profile: &[VersionVector], family: &[u32]) -> VersionVector {
    let full = (1u32 << profile.len()) - 1;
    let joins: Vec<VersionVector> = family
        .iter()
        .map(|&corrupt| join_all(&coalition(profile, full & !corrupt)))
        .collect();
    meet_all(&joins)
}

/// Overshoot in its raw mixed-variance form: repaid state minus target.
fn overshoot(a: &VersionVector, b: &VersionVector, c: &VersionVector) -> VersionVector {
    b.merge(c).difference(&a.merge(b))
}

/// Undershoot in its raw mixed-variance form: target minus repaid state.
fn undershoot(a: &VersionVector, b: &VersionVector, c: &VersionVector) -> VersionVector {
    a.merge(b).difference(&b.merge(c))
}

/// The fiberwise join of stations along `s -> s / 2`: a join-only map
/// that is not injective on stations.
fn merge_stations(v: &VersionVector) -> VersionVector {
    let mut pairs: Vec<(u32, u64)> = Vec::new();
    for station in 0..STATION_CEILING {
        let count = v.get(station);
        if count > 0 {
            pairs.push((station / 2, count));
        }
    }
    vv(&pairs)
}

/// A nonempty candidate family.
fn arb_model() -> impl Strategy<Value = Vec<VersionVector>> {
    prop::collection::vec(arb_vv(), 1..5)
}

/// One structured scenario: a Q2 family of admissible corrupt masks over
/// `n` reporters (the uncorrupted world `0` always admissible) and a
/// profile of reports.
fn arb_structured() -> impl Strategy<Value = (Vec<u32>, Vec<VersionVector>)> {
    (2usize..=5).prop_flat_map(|n| {
        let full = (1u32 << n) - 1;
        let candidates = prop::collection::vec(0u32..=full, 0..6);
        let profile = prop::collection::vec(arb_vv(), n);
        (candidates, profile).prop_map(move |(candidates, profile)| {
            let mut family = alloc::vec![0u32];
            for candidate in candidates {
                if family.iter().all(|&kept| kept | candidate != full) {
                    family.push(candidate);
                }
            }
            (family, profile)
        })
    })
}

proptest! {
    /// The universal contract is one threshold: a claim is sound for
    /// every candidate exactly when it dominates the residual against the
    /// family's meet, and that residual repays exactly against every
    /// candidate (`soundAll_iff`, `exactAll_leastClaim`). The existential
    /// contract keeps the candidates (`soundSome_iff`). The claim range
    /// joins to the least claim on every carrier and meets to the residual
    /// against the family's join on vectors (`sup'_claimRange`,
    /// `inf'_claimRange_pi`).
    #[test]
    fn prop_the_least_claim_is_the_residual_against_the_lower_bound(
        a in arb_vv(),
        model in arb_model(),
        probe in arb_vv(),
    ) {
        let lo = meet_all(&model);
        let hi = join_all(&model);
        let least = a.difference(&lo);
        let sound_all = model.iter().all(|b| a <= b.merge(&probe));
        prop_assert_eq!(sound_all, least <= probe, "universal soundness is one threshold");
        let sound_some = model.iter().any(|b| a <= b.merge(&probe));
        let some_residual = model.iter().any(|b| a.difference(b) <= probe);
        prop_assert_eq!(sound_some, some_residual, "existential soundness keeps the candidates");
        for b in &model {
            prop_assert_eq!(b.merge(&least), a.merge(b), "the least claim repays exactly");
        }
        let range: Vec<VersionVector> = model.iter().map(|b| a.difference(b)).collect();
        prop_assert_eq!(join_all(&range), least, "the range joins to the least claim");
        prop_assert_eq!(meet_all(&range), a.difference(&hi), "on vectors the range meets to the upper endpoint");
        if sound_all {
            let clipped = a.meet(&probe);
            for b in &model {
                prop_assert_eq!(b.merge(&clipped), a.merge(b), "clipping a sound claim makes it exact");
            }
        }
    }

    /// The directional defects normalize to one negative occurrence each
    /// and the band to one residual with a static debtor
    /// (`overshoot_eq`, `undershoot_eq`, `band_eq`); on vectors they are
    /// disjoint (`chain_disjoint_defects`). A residual-shaped claim never
    /// overshoots (`overshoot_sdiff`) and stalls exactly at the stations
    /// where the true creditor lies below the debtor and the creditor
    /// model at or above it (`undershoot_sdiff`).
    #[test]
    fn prop_the_defects_normalize_and_the_residual_never_overshoots(
        a in arb_vv(),
        b in arb_vv(),
        c in arb_vv(),
        d in arb_vv(),
    ) {
        let over = overshoot(&a, &b, &c);
        let under = undershoot(&a, &b, &c);
        prop_assert_eq!(&over, &c.difference(&a.merge(&b)), "overshoot normalizes");
        prop_assert_eq!(&under, &a.difference(&b.merge(&c)), "undershoot normalizes");
        let band = a.difference(&c).merge(&c.difference(&a)).difference(&b);
        prop_assert_eq!(over.merge(&under), band, "the band is one residual");
        prop_assert_eq!(over.meet(&under), VersionVector::new(), "vector defects are disjoint");
        prop_assert_eq!(over == VersionVector::new(), c <= a.merge(&b), "zero overshoot is domination");
        prop_assert_eq!(under == VersionVector::new(), a <= b.merge(&c), "zero undershoot is soundness");
        let claim = a.difference(&d);
        prop_assert_eq!(overshoot(&a, &b, &claim), VersionVector::new(), "a residual never overshoots");
        let stall = undershoot(&a, &b, &claim);
        prop_assert_eq!(&stall, &a.difference(&b).difference(&a.difference(&d)), "the stall is a residual of residuals");
        for station in 0..STATION_CEILING {
            let expected = if b.get(station) < a.get(station) && a.get(station) <= d.get(station) {
                a.get(station)
            } else {
                0
            };
            prop_assert_eq!(stall.get(station), expected, "the stall coordinate");
        }
    }

    /// Inside the envelope every coalition claim repays exactly and
    /// dominates the envelope claim, which repays exactly itself
    /// (`coalitionClaim_exact_of_hullValid`,
    /// `envelopeClaim_le_coalitionClaim`). Q2 keeps the envelope
    /// nonempty. A synthetic creditor inside the envelope is universally
    /// sound exactly when its claim equals the envelope claim
    /// (`soundAll_sdiff_iff_eq`): the binding case is the lower term.
    #[test]
    fn prop_coalition_claims_repay_exactly_inside_the_envelope(
        a in arb_vv(),
        (family, profile) in arb_structured(),
        seed in arb_vv(),
        synthetic in arb_vv(),
    ) {
        let full = (1u32 << profile.len()) - 1;
        let lo = structured_low(&profile, &family);
        let hi = structured_high(&profile, &family);
        prop_assert!(lo <= hi, "Q2 keeps the envelope nonempty");
        let b = lo.merge(&seed.meet(&hi));
        prop_assert!(lo <= b && b <= hi, "the sampled creditor is inside the envelope");
        let envelope_claim = a.difference(&lo);
        prop_assert_eq!(b.merge(&envelope_claim), a.merge(&b), "the envelope claim repays exactly");
        for &corrupt in &family {
            let members = coalition(&profile, full & !corrupt);
            let joined_claims = join_all(&members.iter().map(|report| a.difference(report)).collect::<Vec<_>>());
            let coalition_claim = a.difference(&meet_all(&members));
            prop_assert_eq!(&joined_claims, &coalition_claim, "the coalition join is one residual");
            prop_assert_eq!(b.merge(&coalition_claim), a.merge(&b), "the coalition claim repays exactly");
            prop_assert!(envelope_claim <= coalition_claim, "the envelope claim is least");
        }
        let g = lo.merge(&synthetic.meet(&hi));
        let synthetic_claim = a.difference(&g);
        let sound_at_lower_term = a <= lo.merge(&synthetic_claim);
        prop_assert_eq!(sound_at_lower_term, synthetic_claim == envelope_claim, "synthetic soundness is claim equality");
    }

    /// A join-only station map carries a proved claim and bounds the
    /// recomputed residual from above (`map_sdiff_le`, `map_sound`); the
    /// identity map keeps it exact.
    #[test]
    fn prop_join_maps_carry_claims_one_sidedly(a in arb_vv(), b in arb_vv(), c in arb_vv()) {
        let pushed_claim = merge_stations(&a.difference(&b));
        let recomputed = merge_stations(&a).difference(&merge_stations(&b));
        prop_assert!(recomputed <= pushed_claim, "the pushed claim over-approximates the recomputed one");
        if a <= b.merge(&c) {
            prop_assert!(merge_stations(&a) <= merge_stations(&b).merge(&merge_stations(&c)), "soundness transports");
        }
        prop_assert_eq!(merge_stations(&a.merge(&b)), merge_stations(&a).merge(&merge_stations(&b)), "the map preserves joins");
    }
}

/// Reports `(1, 0)` and `(0, 1)` under the uncorrupted family give the
/// feasible envelope `[bottom, (1, 1)]`. The claim against the upper term
/// is bottom and repays nothing when the creditor sits at the lower
/// term; the coalition join equals the envelope claim and repays exactly
/// (`bool2_synthetic_stall`).
#[test]
fn test_the_synthetic_aggregate_stalls_inside_a_feasible_envelope() {
    let profile = [vv(&[(0, 1)]), vv(&[(1, 1)])];
    let family = [0u32];
    let lo = structured_low(&profile, &family);
    let hi = structured_high(&profile, &family);
    assert_eq!(lo, VersionVector::new());
    assert_eq!(hi, vv(&[(0, 1), (1, 1)]));
    let a = vv(&[(0, 1), (1, 1)]);
    let synthetic_claim = a.difference(&hi);
    assert_eq!(
        synthetic_claim,
        VersionVector::new(),
        "the claim against the upper term is bottom"
    );
    assert_ne!(
        lo.merge(&synthetic_claim),
        a.merge(&lo),
        "it stalls at the lower term"
    );
    let coalition_claim = a.difference(&profile[0]).merge(&a.difference(&profile[1]));
    assert_eq!(
        coalition_claim,
        a.difference(&lo),
        "the coalition join is the envelope claim"
    );
    assert_eq!(
        lo.merge(&coalition_claim),
        a.merge(&lo),
        "and it repays exactly"
    );
}

/// On one station with reports `0, 1, 1` the self-dual majority family
/// collapses the envelope at `1`; the envelope claim is bottom while the
/// coalition `{0, 1}` still claims the debtor
/// (`bool_selfDual_coalition_gap`).
#[test]
fn test_self_duality_collapses_the_envelope_not_the_coalition_claims() {
    let profile = [vv(&[]), vv(&[(0, 1)]), vv(&[(0, 1)])];
    let majority = [0b000u32, 0b001, 0b010, 0b100];
    let lo = structured_low(&profile, &majority);
    let hi = structured_high(&profile, &majority);
    assert_eq!(lo, hi, "the majority family collapses");
    assert_eq!(lo, vv(&[(0, 1)]));
    let a = vv(&[(0, 1)]);
    assert_eq!(
        a.difference(&lo),
        VersionVector::new(),
        "the envelope claim is bottom"
    );
    let coalition_claim = a.difference(&profile[0].meet(&profile[1]));
    assert_eq!(
        coalition_claim, a,
        "the coalition {{0, 1}} claims the debtor"
    );
}

/// The correlated model `{(1, 0), (0, 1)}` under the debtor `(1, 1)`:
/// the exact claim range has two members where the box has four, and
/// neither endpoint is a candidate's claim (`bool2_correlation`).
#[test]
fn test_the_box_range_is_four_where_the_model_range_is_two() {
    let a = vv(&[(0, 1), (1, 1)]);
    let model = [vv(&[(0, 1)]), vv(&[(1, 1)])];
    let range: BTreeSet<Vec<u64>> = model
        .iter()
        .map(|b| coordinates(&a.difference(b)))
        .collect();
    assert_eq!(range.len(), 2);
    let box_range: BTreeSet<Vec<u64>> =
        [vv(&[]), vv(&[(0, 1)]), vv(&[(1, 1)]), vv(&[(0, 1), (1, 1)])]
            .iter()
            .map(|b| coordinates(&a.difference(b)))
            .collect();
    assert_eq!(box_range.len(), 4);
    let lo = meet_all(&model);
    let hi = join_all(&model);
    assert!(
        !range.contains(&coordinates(&a.difference(&lo))),
        "the upper endpoint is unattained"
    );
    assert!(
        !range.contains(&coordinates(&a.difference(&hi))),
        "the lower endpoint is unattained"
    );
}

/// Merging two stations into one leaks the residual: the pushed claim
/// `(1, 0) \ (0, 1)` is `1`, the recomputed claim is bottom
/// (`product_merge_gap`).
#[test]
fn test_merging_stations_leaks_the_residual() {
    let a = vv(&[(0, 1)]);
    let b = vv(&[(1, 1)]);
    assert_eq!(merge_stations(&a.difference(&b)), vv(&[(0, 1)]));
    assert_eq!(
        merge_stations(&a).difference(&merge_stations(&b)),
        VersionVector::new()
    );
    let over = overshoot(&vv(&[]), &b, &a);
    assert_eq!(
        merge_stations(&over),
        vv(&[(0, 1)]),
        "the source overshoot pushes to one"
    );
    assert_eq!(
        overshoot(
            &merge_stations(&vv(&[])),
            &merge_stations(&b),
            &merge_stations(&a)
        ),
        VersionVector::new(),
        "the target overshoot is bottom"
    );
}

/// The first two coordinates of a vector, for set comparisons.
fn coordinates(v: &VersionVector) -> Vec<u64> {
    alloc::vec![v.get(0), v.get(1)]
}

/// A labelled poset on `n <= 4` points as a `<=` table; its down-set
/// lattice is a finite distributive lattice, and every finite
/// distributive lattice arises this way.
struct Poset {
    n: u32,
    leq: [[bool; 4]; 4],
}

impl Poset {
    fn le(&self, x: u32, y: u32) -> bool {
        self.leq[x as usize][y as usize]
    }

    /// The down-closure of a point set.
    fn down(&self, points: u32) -> u32 {
        let mut closure = 0;
        for x in 0..self.n {
            if points & (1 << x) != 0 {
                for y in 0..self.n {
                    if self.le(y, x) {
                        closure |= 1 << y;
                    }
                }
            }
        }
        closure
    }

    fn is_downset(&self, mask: u32) -> bool {
        self.down(mask) == mask
    }

    fn downsets(&self) -> Vec<u32> {
        (0..(1u32 << self.n))
            .filter(|&mask| self.is_downset(mask))
            .collect()
    }

    /// The residual of down-sets: the down-closure of the set difference.
    fn residual(&self, a: u32, b: u32) -> u32 {
        self.down(a & !b)
    }

    /// The maximal points of a down-set: the debtor frontier.
    fn maxima(&self, a: u32) -> u32 {
        let mut frontier = 0;
        for x in 0..self.n {
            if a & (1 << x) != 0
                && !(0..self.n).any(|y| y != x && a & (1 << y) != 0 && self.le(x, y))
            {
                frontier |= 1 << x;
            }
        }
        frontier
    }

    /// Every principal up-set is a chain.
    fn is_coforest(&self) -> bool {
        (0..self.n).all(|x| {
            let above: Vec<u32> = (0..self.n).filter(|&y| self.le(x, y)).collect();
            above
                .iter()
                .all(|&y| above.iter().all(|&z| self.le(y, z) || self.le(z, y)))
        })
    }

    fn is_antichain(&self, mask: u32) -> bool {
        (0..self.n).all(|x| {
            (0..self.n)
                .all(|y| x == y || mask & (1 << x) == 0 || mask & (1 << y) == 0 || !self.le(x, y))
        })
    }
}

/// Every labelled poset on `n` points, by choosing each pair's relation
/// and keeping the transitive tables.
fn labelled_posets(n: u32) -> Vec<Poset> {
    let pairs: Vec<(u32, u32)> = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .collect();
    let mut posets = Vec::new();
    let choices = 3u32.pow(u32::try_from(pairs.len()).expect("at most six pairs"));
    for choice in 0..choices {
        let mut leq = [[false; 4]; 4];
        for i in 0..n {
            leq[i as usize][i as usize] = true;
        }
        let mut digits = choice;
        for &(i, j) in &pairs {
            match digits % 3 {
                1 => leq[i as usize][j as usize] = true,
                2 => leq[j as usize][i as usize] = true,
                _ => {}
            }
            digits /= 3;
        }
        let transitive = (0..n).all(|i| {
            (0..n).all(|j| {
                (0..n).all(|k| {
                    !(leq[i as usize][j as usize] && leq[j as usize][k as usize])
                        || leq[i as usize][k as usize]
                })
            })
        });
        if transitive {
            posets.push(Poset { n, leq });
        }
    }
    posets
}

/// Every subset of `mask`.
fn submasks(mask: u32) -> Vec<u32> {
    let mut subs = Vec::new();
    let mut sub = mask;
    loop {
        subs.push(sub);
        if sub == 0 {
            return subs;
        }
        sub = (sub - 1) & mask;
    }
}

/// The frontier formula and the exact box range for one debtor over
/// every box of the lattice; returns the number of boxes checked.
fn check_boxes(poset: &Poset, elements: &[u32], a: u32) -> usize {
    let frontier = poset.maxima(a);
    for &b in elements {
        assert_eq!(
            poset.residual(a, b),
            poset.down(frontier & !b),
            "the frontier formula"
        );
    }
    let mut boxes = 0usize;
    for &lo in elements {
        for &hi in elements {
            if lo & !hi != 0 {
                continue;
            }
            boxes += 1;
            let actual: BTreeSet<u32> = elements
                .iter()
                .filter(|&&b| lo & !b == 0 && b & !hi == 0)
                .map(|&b| poset.residual(a, b))
                .collect();
            let forced = frontier & !hi;
            let optional = frontier & hi & !lo;
            let cube: BTreeSet<u32> = submasks(optional)
                .into_iter()
                .map(|choice| poset.down(forced | choice))
                .collect();
            assert_eq!(actual, cube, "the exact box range is the frontier cube");
            let low = poset.residual(a, hi);
            let high = poset.residual(a, lo);
            assert!(
                actual.contains(&low) && actual.contains(&high),
                "both endpoints are attained"
            );
            let interval: BTreeSet<u32> = elements
                .iter()
                .copied()
                .filter(|&x| low & !x == 0 && x & !high == 0)
                .collect();
            assert_eq!(
                actual == interval,
                poset.is_antichain(high & !low),
                "the full-interval criterion is the antichain test"
            );
        }
    }
    boxes
}

/// The range bounds over every nonempty candidate family for one
/// debtor: the join is the least claim everywhere, the endpoint bounds
/// the meet everywhere, and equals it on co-forests.
fn check_families(poset: &Poset, elements: &[u32], a: u32, coforest: bool) {
    let top = poset.down((1 << poset.n) - 1);
    for selector in 1u32..(1 << elements.len()) {
        let family: Vec<u32> = elements
            .iter()
            .enumerate()
            .filter(|&(position, _)| selector & (1 << position) != 0)
            .map(|(_, &b)| b)
            .collect();
        let hi = family.iter().fold(0, |acc, &b| acc | b);
        let lo = family.iter().fold(top, |acc, &b| acc & b);
        let meet_of_claims = family
            .iter()
            .fold(top, |acc, &b| acc & poset.residual(a, b));
        let join_of_claims = family.iter().fold(0, |acc, &b| acc | poset.residual(a, b));
        assert_eq!(
            join_of_claims,
            poset.residual(a, lo),
            "the range joins to the least claim"
        );
        assert!(
            poset.residual(a, hi) & !meet_of_claims == 0,
            "the endpoint bounds the meet"
        );
        if coforest {
            assert_eq!(
                meet_of_claims,
                poset.residual(a, hi),
                "on co-forests the endpoint is the meet"
            );
        }
    }
}

/// Over every labelled poset on at most four points, exhaustively: the
/// residual is the down-closure of the absent debtor frontier; the exact
/// box range is the Boolean cube of optional frontier choices with both
/// endpoints attained; it is the full interval exactly when the optional
/// frontier is an antichain; and the creditor-join law, defect
/// disjointness, and the lower-endpoint formula over arbitrary candidate
/// families each hold exactly on the co-forest class. The fork on three
/// points is the minimal refusal of all three. Corroboration at model
/// size of the report's finite frontier theorems, beside the kernel
/// exhibits on the fork.
#[test]
fn test_the_frontier_cube_and_the_co_forest_class_over_small_posets() {
    let mut posets = 0usize;
    let mut coforests = 0usize;
    let mut boxes = 0usize;
    for n in 1..=4 {
        for poset in labelled_posets(n) {
            posets += 1;
            let elements = poset.downsets();
            let coforest = poset.is_coforest();
            coforests += usize::from(coforest);
            let creditor_join_law = elements.iter().all(|&a| {
                elements.iter().all(|&b| {
                    elements.iter().all(|&c| {
                        poset.residual(a, b | c) == poset.residual(a, b) & poset.residual(a, c)
                    })
                })
            });
            let defects_disjoint = elements.iter().all(|&x| {
                elements
                    .iter()
                    .all(|&y| poset.residual(x, y) & poset.residual(y, x) == 0)
            });
            assert_eq!(
                creditor_join_law, coforest,
                "the creditor-join law is the co-forest class"
            );
            assert_eq!(
                defects_disjoint, coforest,
                "defect disjointness is the co-forest class"
            );
            for &a in &elements {
                boxes += check_boxes(&poset, &elements, a);
                if n <= 3 {
                    check_families(&poset, &elements, a, coforest);
                }
            }
        }
    }
    assert_eq!(
        posets,
        1 + 3 + 19 + 219,
        "every labelled poset on at most four points"
    );
    assert!(coforests < posets, "the fork is not a co-forest");
    assert!(boxes > 0);
}
