//! The structured-adversary envelope and the coterie collapse (ruling
//! R-111).
//!
//! The laws generalize the S391 envelope from the symmetric fault budget
//! to arbitrary adversary structures, pinning the 2026-08-08
//! structured-adversary brief's verdicts. Feasibility is exactly the Q2
//! condition (no two admissible corrupt sets cover the roster); the
//! envelope between the coalition terms is exact for operations of any
//! kind; and the envelope collapses to one forced aggregate exactly when
//! the honest winning function is self-dual, which the symmetric family
//! achieves only at odd `n = 2f + 1` while structured families achieve
//! it at even arity (a weighted quorum) and beyond weights entirely (the
//! Fano coterie, which tolerates four corruptions among seven reporters
//! where the symmetric budget prices that at nine). Distributivity is
//! what lifts the Boolean collapse to a lattice-term identity; the `M3`
//! exhibit pins its necessity. The last three laws pin the other two
//! canonicity axes over the same family: order statistics are medians
//! with phantom reports and are strategy-proof on every chain (the
//! incentive axis), and the distance-median set is the middle rung of
//! the envelope (the consensus axis). No mechanism ships: every
//! aggregate here is a term in the public `meet` and `merge` doors, and
//! the quorum-median note owns the derivations and the gate.

extern crate alloc;

use super::median::{STATION_CEILING, arb_cut, leq, statistic_term, threshold_table};
use crate::metis::Cut;
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

use super::super::support::vv;

/// The meet of the profile positions named by `mask`, `None` on the
/// empty coalition (the meet over nothing is the top the cut lattice
/// does not have).
fn coalition_meet(profile: &[Cut], mask: u32) -> Option<Cut> {
    let mut held: Option<Cut> = None;
    for (position, cut) in profile.iter().enumerate() {
        if mask & (1 << position) != 0 {
            held = Some(held.map_or_else(|| cut.clone(), |meet| meet.meet(cut)));
        }
    }
    held
}

/// The join of the profile positions named by `mask`, `None` on the
/// empty coalition.
fn coalition_join(profile: &[Cut], mask: u32) -> Option<Cut> {
    let mut held: Option<Cut> = None;
    for (position, cut) in profile.iter().enumerate() {
        if mask & (1 << position) != 0 {
            held = Some(held.map_or_else(|| cut.clone(), |join| join.merge(cut)));
        }
    }
    held
}

/// The lower coalition term: the join over every admissible corrupt set
/// of the meet of its honest complement. The structured generalization
/// of the `(f+1)`-th smallest statistic.
fn structured_low(profile: &[Cut], family: &[u32]) -> Cut {
    let full = (1u32 << profile.len()) - 1;
    let mut held: Option<Cut> = None;
    for &corrupt in family {
        let honest =
            coalition_meet(profile, full & !corrupt).expect("Q2 keeps every honest set nonempty");
        held = Some(held.map_or_else(|| honest.clone(), |join| join.merge(&honest)));
    }
    held.expect("the laws quantify over nonempty families")
}

/// The upper coalition term: the meet over every admissible corrupt set
/// of the join of its honest complement, the dual of [`structured_low`].
fn structured_high(profile: &[Cut], family: &[u32]) -> Cut {
    let full = (1u32 << profile.len()) - 1;
    let mut held: Option<Cut> = None;
    for &corrupt in family {
        let honest =
            coalition_join(profile, full & !corrupt).expect("Q2 keeps every honest set nonempty");
        held = Some(held.map_or_else(|| honest.clone(), |meet| meet.meet(&honest)));
    }
    held.expect("the laws quantify over nonempty families")
}

/// The lower coalition term per station coordinate, blind to the
/// lattice operations: for each station, the largest count some honest
/// complement wholly supports.
fn structured_low_by_coordinate(profile: &[Cut], family: &[u32]) -> Cut {
    let full = (1u32 << profile.len()) - 1;
    let mut pairs = Vec::new();
    for station in 0..STATION_CEILING {
        let mut best = 0u64;
        for &corrupt in family {
            let honest = full & !corrupt;
            let supported = profile
                .iter()
                .enumerate()
                .filter(|&(position, _)| honest & (1 << position) != 0)
                .map(|(_, cut)| cut.as_vector().get(station))
                .min()
                .expect("Q2 keeps every honest set nonempty");
            best = best.max(supported);
        }
        pairs.push((station, best));
    }
    Cut::from_witnessed(vv(&pairs))
}

/// The lower envelope's Boolean-corner table over `arity` reporters
/// (at most six, so the table fits `u64`): corner `S` outputs 1 exactly
/// when `S` contains some honest complement.
fn family_low_table(arity: u32, family: &[u32]) -> u64 {
    let full = (1u32 << arity) - 1;
    let mut table = 0u64;
    for corner in 0..=full {
        if family.iter().any(|&corrupt| {
            let honest = full & !corrupt;
            corner & honest == honest
        }) {
            table |= 1u64 << corner;
        }
    }
    table
}

/// The upper envelope's Boolean-corner table: corner `S` outputs 1
/// exactly when `S` meets every honest complement.
fn family_high_table(arity: u32, family: &[u32]) -> u64 {
    let full = (1u32 << arity) - 1;
    let mut table = 0u64;
    for corner in 0..=full {
        if family.iter().all(|&corrupt| {
            let honest = full & !corrupt;
            corner & honest != 0
        }) {
            table |= 1u64 << corner;
        }
    }
    table
}

/// The Boolean dual of a corner table: complement the inputs, then the
/// output. The `u64` twin of the S391 helper, sized for six reporters.
fn dual_corners(table: u64, arity: u32) -> u64 {
    let full = (1u32 << arity) - 1;
    let mut dual = 0u64;
    for corner in 0..=full {
        if table & (1u64 << (full & !corner)) == 0 {
            dual |= 1u64 << corner;
        }
    }
    dual
}

/// The Q2 condition: no two admissible corrupt sets cover the roster,
/// pairs of one set with itself included.
fn q2(arity: u32, family: &[u32]) -> bool {
    let full = (1u32 << arity) - 1;
    family
        .iter()
        .all(|&left| family.iter().all(|&right| left | right != full))
}

/// Whether `table` keeps every corner inside its honest hull when the
/// corrupt set may be any member of `family`: the structured
/// generalization of the S391 symmetric validity check.
fn is_hull_valid_structured(table: u32, arity: u32, family: &[u32]) -> bool {
    let full = (1u32 << arity) - 1;
    (0..=full).all(|corner| {
        let output = table & (1 << corner) != 0;
        family.iter().all(|&corrupt| {
            let honest = full & !corrupt;
            let honest_meet = corner & honest == honest;
            let honest_join = corner & honest != 0;
            (!honest_meet || output) && (honest_join || !output)
        })
    })
}

/// The seven lines of the Fano plane over reporters `0..7`: a pairwise
/// intersecting antichain whose up-closure is self-dual, the classical
/// nondominated coterie beyond weighted representation.
const FANO_LINES: [u32; 7] = [
    0b000_0111, // {0, 1, 2}
    0b001_1001, // {0, 3, 4}
    0b110_0001, // {0, 5, 6}
    0b010_1010, // {1, 3, 5}
    0b101_0010, // {1, 4, 6}
    0b100_1100, // {2, 3, 6}
    0b011_0100, // {2, 4, 5}
];

/// Whether `set` contains a Fano line: the Fano coterie's winning
/// predicate.
fn fano_wins(set: u32) -> bool {
    FANO_LINES.iter().any(|&line| line & !set == 0)
}

/// The generating winning coalitions of the six-reporter clutter from
/// the report: a pairwise intersecting antichain whose up-closure
/// is self-dual, one reporter below the Fano roster and likewise beyond
/// weighted representation.
const C6_WINNERS: [u32; 7] = [
    0b11_0000, // {4, 5}
    0b10_0011, // {0, 1, 5}
    0b10_0101, // {0, 2, 5}
    0b01_1001, // {0, 3, 4}
    0b01_0110, // {1, 2, 4}
    0b10_1010, // {1, 3, 5}
    0b10_1100, // {2, 3, 5}
];

/// Whether `set` contains a generating coalition: the six-reporter
/// clutter's winning predicate.
fn c6_wins(set: u32) -> bool {
    C6_WINNERS.iter().any(|&winner| winner & !set == 0)
}

/// The `k`-th smallest of a chain profile, 1-based, by sorting.
fn chain_statistic(values: &[u64], k: usize) -> u64 {
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    sorted[k - 1]
}

/// The meet table of `M3`, the five-element nondistributive lattice:
/// `0` the bottom, `1..=3` the atoms, `4` the top.
fn m3_meet(a: u8, b: u8) -> u8 {
    if a == b || b == 4 {
        a
    } else if a == 4 {
        b
    } else {
        0
    }
}

/// The join table of `M3`.
fn m3_join(a: u8, b: u8) -> u8 {
    if a == b || b == 0 {
        a
    } else if a == 0 {
        b
    } else {
        4
    }
}

/// One structured-adversary scenario: `n` reporters, a Q2 family of
/// admissible corrupt masks (the honest world `0` always admissible),
/// the index of the actual corrupt set, a profile of honest reports,
/// and the liars' replacements.
fn arb_structured() -> impl Strategy<Value = (Vec<u32>, usize, Vec<Cut>, Vec<Cut>)> {
    (3usize..=6).prop_flat_map(|n| {
        let full = (1u32 << n) - 1;
        let candidates = prop::collection::vec(0u32..=full, 0..6);
        let profile = prop::collection::vec(arb_cut(), n);
        let liars = prop::collection::vec(arb_cut(), n);
        (candidates, any::<prop::sample::Index>(), profile, liars).prop_map(
            move |(candidates, pick, profile, liars)| {
                let mut family = alloc::vec![0u32];
                for candidate in candidates {
                    // The honest world `0` is a member, so the pairwise
                    // check also refuses the all-corrupt roster.
                    if family.iter().all(|&kept| kept | candidate != full) {
                        family.push(candidate);
                    }
                }
                let corrupt = pick.index(family.len());
                (family, corrupt, profile, liars)
            },
        )
    })
}

/// The structured envelope theorem at Boolean-corner grade, exact by
/// enumeration over *every* adversary structure on three reporters: an
/// operation of any kind is hull-valid exactly when it sits pointwise
/// between the two coalition tables; the upper table is always the
/// Boolean dual of the lower; validity is satisfiable exactly under Q2
/// (no two admissible corrupt sets cover the roster), where the lower
/// table is dominated by its dual; and the envelope is one point
/// exactly when the lower table is self-dual. The symmetric trilogy's
/// `n = 3, f = 1` corner is re-derived as the instance whose family is
/// the singletons.
#[test]
fn test_the_structured_envelope_is_exact_over_every_family() {
    let arity = 3u32;
    let corrupt_sets = 1u32 << arity;
    for selector in 1u32..(1 << corrupt_sets) {
        let family: Vec<u32> = (0..corrupt_sets)
            .filter(|&corrupt| selector & (1 << corrupt) != 0)
            .collect();
        let low = family_low_table(arity, &family);
        let high = family_high_table(arity, &family);
        assert_eq!(
            high,
            dual_corners(low, arity),
            "the upper table is the dual"
        );

        let survivors: Vec<u32> = (0u32..(1 << (1 << arity)))
            .filter(|&table| is_hull_valid_structured(table, arity, &family))
            .collect();
        let envelope: Vec<u32> = (0u32..(1 << (1 << arity)))
            .filter(|&table| {
                let table = u64::from(table);
                table & low == low && table & high == table
            })
            .collect();
        assert_eq!(survivors, envelope, "validity is exactly the envelope");

        let feasible = q2(arity, &family);
        assert_eq!(
            !survivors.is_empty(),
            feasible,
            "satisfiability is exactly Q2"
        );
        if feasible {
            assert_eq!(
                low & !high,
                0,
                "under Q2 the lower table sits below its dual"
            );
        }
        assert_eq!(
            survivors.len() == 1,
            low == high,
            "the envelope is one point exactly at self-duality"
        );
    }

    // The symmetric budget is the instance whose family is the
    // singletons plus the honest world: the S391 trilogy's middle case.
    let symmetric = alloc::vec![0b000, 0b001, 0b010, 0b100];
    let majority = u64::from(threshold_table(3, 2));
    assert_eq!(family_low_table(arity, &symmetric), majority);
    assert_eq!(family_high_table(arity, &symmetric), majority);
}

/// The four-reporter roster, exhaustive over every adversary structure:
/// uniform feasibility is exactly Q2, and the envelope is one point
/// exactly at self-duality. Two named instances bracket the symmetric
/// theory: the symmetric `f = 1` family reproduces the trilogy's
/// 64-operation interval, while the weighted family that hardens one
/// reporter (weights `2, 1, 1, 1`, quota 3) is self-dual at arity four,
/// so its envelope collapses to one forced aggregate at an even roster
/// where the duality law already proved no symmetric threshold can be
/// self-dual --- and the forced aggregate is no threshold, so the
/// collapse is genuinely nonanonymous.
#[test]
fn test_q2_and_self_duality_price_the_four_reporter_roster() {
    let arity = 4u32;
    let corners = 1u32 << arity;
    let full = corners - 1;

    // Per-corrupt-set corner tables and cover partners, precomputed.
    let mut low_bits = [0u64; 16];
    let mut high_bits = [0u64; 16];
    let mut covers = [0u32; 16];
    for corrupt in 0..corners {
        low_bits[usize::try_from(corrupt).expect("small model")] =
            family_low_table(arity, &[corrupt]);
        high_bits[usize::try_from(corrupt).expect("small model")] =
            family_high_table(arity, &[corrupt]);
        for other in 0..corners {
            if corrupt | other == full {
                covers[usize::try_from(corrupt).expect("small model")] |= 1 << other;
            }
        }
    }

    for selector in 1u32..(1 << corners) {
        let mut low = 0u64;
        let mut high = (1u64 << corners) - 1;
        let mut feasible = true;
        for corrupt in 0..corners {
            if selector & (1 << corrupt) == 0 {
                continue;
            }
            let index = usize::try_from(corrupt).expect("small model");
            low |= low_bits[index];
            high &= high_bits[index];
            if selector & covers[index] != 0 {
                feasible = false;
            }
        }
        assert_eq!(
            low & !high == 0,
            feasible,
            "uniform feasibility is exactly Q2"
        );
        let survivors = if low & !high == 0 {
            1u64 << (high & !low).count_ones()
        } else {
            0
        };
        assert_eq!(
            survivors == 1,
            low == high,
            "the envelope is one point exactly at self-duality"
        );
    }

    // Instance one: the symmetric budget `f = 1` is the trilogy's
    // 64-operation interval between the second and third statistics.
    let symmetric = alloc::vec![0b0000, 0b0001, 0b0010, 0b0100, 0b1000];
    let low = family_low_table(arity, &symmetric);
    let high = family_high_table(arity, &symmetric);
    assert_eq!(low, u64::from(threshold_table(4, 3)));
    assert_eq!(high, u64::from(threshold_table(4, 2)));
    assert_eq!(1u64 << (high & !low).count_ones(), 64);

    // Instance two: reporter 0 carries weight 2, the rest weight 1,
    // quota 3 of 5. The admissible corrupt sets are those of weight at
    // most 2; the envelope collapses at arity four.
    let weighted = alloc::vec![
        0b0000, 0b0001, 0b0010, 0b0100, 0b1000, 0b0110, 0b1010, 0b1100
    ];
    let low = family_low_table(arity, &weighted);
    let high = family_high_table(arity, &weighted);
    assert_eq!(low, high, "the weighted family is self-dual");
    let weight = |set: u32| 2 * (set & 1) + (set >> 1).count_ones();
    for corner in 0..corners {
        assert_eq!(
            low & (1u64 << corner) != 0,
            weight(corner) >= 3,
            "the forced aggregate is the weighted majority"
        );
    }
    for threshold in 1..=arity {
        assert_ne!(
            low,
            u64::from(threshold_table(arity, threshold)),
            "the forced aggregate is no symmetric threshold"
        );
    }
}

/// The Fano coterie: seven reporters, the winning coalitions the seven
/// lines of the projective plane of order two. The lines are a pairwise
/// intersecting antichain; the up-closure is self-dual by full
/// enumeration, so the envelope collapses to one forced aggregate; the
/// admissible corrupt sets are the four-member line complements, so the
/// structure tolerates four corruptions among seven reporters where the
/// symmetric budget needs `n >= 2f + 1 = 9`; and no weight assignment
/// represents the family: two winning lines and two losing sets share
/// one coordinate sum, so weights would force `2T <= w(L1) + w(L2) =
/// w(C) + w(D) < 2T`. The literature calls such a family a
/// nondominated coterie beyond vote assignment; the pin re-derives it
/// whole.
#[test]
fn test_the_fano_coterie_is_self_dual_and_beyond_weights() {
    let full = 0b111_1111u32;

    // A pairwise intersecting antichain of equal-size coalitions.
    for &left in &FANO_LINES {
        assert_eq!(left.count_ones(), 3);
        for &right in &FANO_LINES {
            assert!(left & right != 0, "two lines always intersect");
            assert!(
                left == right || left & right != left,
                "no line contains another"
            );
        }
    }

    // Self-duality by enumeration: exactly one of a set and its
    // complement contains a line.
    for set in 0..=full {
        assert!(
            fano_wins(set) != fano_wins(full & !set),
            "exactly one of a set and its complement wins"
        );
    }

    // The adversary reading: the admissible corrupt sets are the line
    // complements, four corruptions among seven reporters. Q2 holds
    // because two lines intersect; the symmetric budget would price
    // four corruptions at `n >= 2f + 1 = 9`, two reporters more than
    // this roster holds.
    let complements: Vec<u32> = FANO_LINES.iter().map(|&line| full & !line).collect();
    assert!(q2(7, &complements));
    for &corrupt in &complements {
        assert_eq!(corrupt.count_ones(), 4);
    }

    // Beyond weights: the two-summability certificate. Lines {0,1,2}
    // and {0,3,4} win; {0,1,3} and {0,2,4} lose; the coordinate sums
    // agree pairwise, so no weight-and-quota assignment separates them.
    let winners = [0b000_0111u32, 0b001_1001];
    let losers = [0b000_1011u32, 0b001_0101];
    for &winner in &winners {
        assert!(fano_wins(winner));
    }
    for &loser in &losers {
        assert!(!fano_wins(loser));
    }
    for reporter in 0..7 {
        let winner_sum: u32 = winners.iter().map(|set| (set >> reporter) & 1).sum();
        let loser_sum: u32 = losers.iter().map(|set| (set >> reporter) & 1).sum();
        assert_eq!(winner_sum, loser_sum, "the certificate's sums agree");
    }
}

/// The six-reporter clutter: the second structured family beyond
/// weights, one reporter below the Fano roster. The generating
/// coalitions are a pairwise intersecting antichain with no
/// containment; the up-closure is self-dual by full enumeration, so
/// the envelope collapses to one forced aggregate at corner grade; and
/// the two-trade `{2,3,5} + {1,2,4} = {2,3,4} + {1,2,5}` shares one
/// coordinate sum between two winners and two losers, so no
/// weight-and-quota assignment separates them. The kernel owns the
/// same facts at arbitrary carrier: `MinervaOrder.c6Adv_selfDual` and
/// `MinervaOrder.c6Adv_not_weighted` in
/// `proofs/MinervaOrder/MinervaOrder/QuorumCollapseExhibits.lean`;
/// this pin instantiates them at model size, and the quorum-median
/// note's section 6 records the family (S811 intake).
#[test]
fn test_the_six_reporter_clutter_is_self_dual_and_beyond_weights() {
    let arity = 6u32;
    let full = 0b11_1111u32;

    // A pairwise intersecting antichain, sizes mixed: one doubleton
    // beside six triples, no coalition inside another.
    for &left in &C6_WINNERS {
        for &right in &C6_WINNERS {
            assert!(left & right != 0, "two winners always intersect");
            assert!(
                left == right || left & !right != 0,
                "no winner contains another"
            );
        }
    }

    // Self-duality by enumeration: exactly one of a set and its
    // complement wins.
    for set in 0..=full {
        assert!(
            c6_wins(set) != c6_wins(full & !set),
            "exactly one of a set and its complement wins"
        );
    }

    // The adversary reading: the admissible corrupt sets are the
    // winner complements; Q2 holds because two winners intersect, and
    // the corner tables agree, the collapse at corner grade. The upper
    // table is the Boolean dual of the lower, as always.
    let complements: Vec<u32> = C6_WINNERS.iter().map(|&winner| full & !winner).collect();
    assert!(q2(arity, &complements));
    let low = family_low_table(arity, &complements);
    let high = family_high_table(arity, &complements);
    assert_eq!(low, high, "the self-dual envelope is one point");
    assert_eq!(dual_corners(low, arity), high);
    for corner in 0..=full {
        assert_eq!(
            low & (1u64 << corner) != 0,
            c6_wins(corner),
            "the lower table is the winning predicate"
        );
    }

    // Beyond weights: the two-summability certificate. Coalitions
    // {2,3,5} and {1,2,4} win; {2,3,4} and {1,2,5} lose; the
    // coordinate sums agree pairwise, so no weight-and-quota
    // assignment separates them.
    let winners = [0b10_1100u32, 0b01_0110];
    let losers = [0b01_1100u32, 0b10_0110];
    for &winner in &winners {
        assert!(c6_wins(winner));
    }
    for &loser in &losers {
        assert!(!c6_wins(loser));
    }
    for reporter in 0..6 {
        let winner_sum: u32 = winners.iter().map(|set| (set >> reporter) & 1).sum();
        let loser_sum: u32 = losers.iter().map(|set| (set >> reporter) & 1).sum();
        assert_eq!(winner_sum, loser_sum, "the certificate's sums agree");
    }
}

/// The collapse lift needs distributivity: on `M3`, the five-element
/// nondistributive lattice, the self-dual Boolean majority's two term
/// spellings disagree on the atoms (the join-of-meets evaluates to the
/// bottom, the meet-of-joins to the top), so Boolean self-duality alone
/// does not force one aggregate. The cut lattice is a product of
/// chains, where the S391 median law pins the two spellings equal; this
/// exhibit pins why that hypothesis is load-bearing.
#[test]
fn test_the_collapse_lift_needs_distributivity() {
    let (x, y, z) = (1u8, 2, 3);

    // M3 is not distributive: an atom against the join of the others.
    assert_eq!(m3_meet(x, m3_join(y, z)), x);
    assert_eq!(m3_join(m3_meet(x, y), m3_meet(x, z)), 0);

    // The majority term's two spellings, evaluated on the atoms.
    let dnf = m3_join(m3_join(m3_meet(x, y), m3_meet(y, z)), m3_meet(x, z));
    let cnf = m3_meet(m3_meet(m3_join(x, y), m3_join(y, z)), m3_join(x, z));
    assert_eq!(dnf, 0, "the join-of-meets falls to the bottom");
    assert_eq!(cnf, 4, "the meet-of-joins rises to the top");
}

/// Order statistics are strategy-proof on the chain, exhaustively: for
/// every profile, reporter, misreport, and rank, the truthful outcome
/// lies weakly between the reporter's peak and the deviation's outcome,
/// so no single-peaked preference of any shape prefers the lie. The
/// converse (strategy-proof rules are exactly the generalized medians)
/// stays cited in the quorum-median note, never suite-pinned.
#[test]
fn test_order_statistics_are_strategy_proof_on_the_chain() {
    for n in [3usize, 4] {
        let profiles = 4u64.pow(u32::try_from(n).expect("small model"));
        for encoded in 0..profiles {
            let mut profile = alloc::vec![0u64; n];
            let mut rest = encoded;
            for value in &mut profile {
                *value = rest % 4;
                rest /= 4;
            }
            for k in 1..=n {
                let truthful = chain_statistic(&profile, k);
                for reporter in 0..n {
                    let peak = profile[reporter];
                    for misreport in 0..4u64 {
                        let mut deviated = profile.clone();
                        deviated[reporter] = misreport;
                        let outcome = chain_statistic(&deviated, k);
                        assert!(
                            truthful >= peak.min(outcome) && truthful <= peak.max(outcome),
                            "the truthful outcome sits between peak and deviation"
                        );
                    }
                }
            }
        }
    }
}

/// The distance median is the middle of the envelope, exhaustively on
/// the chain: the minimizers of the summed distance to a profile are
/// exactly the closed interval between the two middle order statistics,
/// a single point at odd arity. The consensus literature's median
/// procedure is set-valued at even arity; the set is the middle rung of
/// the quorum family, and any deterministic even-arity read is a
/// selection the axioms do not make.
#[test]
fn test_the_distance_median_is_the_middle_of_the_envelope() {
    for n in 2usize..=5 {
        let profiles = 5u64.pow(u32::try_from(n).expect("small model"));
        for encoded in 0..profiles {
            let mut profile = alloc::vec![0u64; n];
            let mut rest = encoded;
            for value in &mut profile {
                *value = rest % 5;
                rest /= 5;
            }
            let cost = |candidate: u64| -> u64 {
                profile.iter().map(|&value| candidate.abs_diff(value)).sum()
            };
            let best = (0..5u64).map(cost).min().expect("candidates exist");
            let minimizers: BTreeSet<u64> = (0..5u64)
                .filter(|&candidate| cost(candidate) == best)
                .collect();
            let low = chain_statistic(&profile, n.div_ceil(2));
            let high = chain_statistic(&profile, n / 2 + 1);
            let interval: BTreeSet<u64> = (low..=high).collect();
            assert_eq!(
                minimizers, interval,
                "the median set is the middle interval"
            );
            if n % 2 == 1 {
                assert_eq!(interval.len(), 1, "odd arity has one median");
            }
        }
    }
}

proptest! {
    /// The structured envelope at cut grade: over a generated Q2 family
    /// with the actual corrupt set drawn from it, the two coalition
    /// terms bracket the honest hull whatever the liars say, the lower
    /// term agrees with its per-station coordinatewise read, and the
    /// envelope collapses on the profile exactly when the family's
    /// Boolean-corner data is self-dual --- with the surviving gap
    /// exhibited on an embedded corner otherwise. The quorum-median
    /// note carries the lifting proof (ruling R-111).
    #[test]
    fn prop_the_structured_envelope_brackets_the_honest_hull(
        (family, corrupt_pick, mut profile, liars) in arb_structured(),
    ) {
        let n = profile.len();
        let full = (1u32 << n) - 1;
        let arity = u32::try_from(n).expect("small model");
        let corrupt = family[corrupt_pick];

        let honest_meet = coalition_meet(&profile, full & !corrupt)
            .expect("Q2 keeps every honest set nonempty");
        let honest_join = coalition_join(&profile, full & !corrupt)
            .expect("Q2 keeps every honest set nonempty");
        for (position, liar) in liars.iter().enumerate() {
            if corrupt & (1 << position) != 0 {
                profile[position] = liar.clone();
            }
        }

        let low = structured_low(&profile, &family);
        let high = structured_high(&profile, &family);
        prop_assert!(leq(&honest_meet, &low), "the lower term dominates the honest meet");
        prop_assert!(leq(&low, &high), "Q2 keeps the envelope nonempty");
        prop_assert!(leq(&high, &honest_join), "the upper term stays below the honest join");
        prop_assert_eq!(&low, &structured_low_by_coordinate(&profile, &family));

        let low_table = family_low_table(arity, &family);
        let high_table = family_high_table(arity, &family);
        if low_table == high_table {
            prop_assert_eq!(&low, &high, "self-duality collapses the envelope");
        } else {
            // The gap survives at an embedded corner: Q2 makes the
            // failure one-sided (the dual dominates), so some corner
            // separates bottom from a nonbottom report.
            let witness = (0..=full)
                .find(|&corner| low_table & (1 << corner) == 0 && high_table & (1 << corner) != 0)
                .expect("a non-self-dual family separates at some corner");
            let unit = Cut::from_witnessed(vv(&[(0, 1)]));
            let nonbottom = profile[0].merge(&unit);
            let embedded: Vec<Cut> = (0..n)
                .map(|position| {
                    if witness & (1 << position) != 0 {
                        nonbottom.clone()
                    } else {
                        Cut::bottom()
                    }
                })
                .collect();
            prop_assert_eq!(&structured_low(&embedded, &family), &Cut::bottom());
            prop_assert_eq!(&structured_high(&embedded, &family), &nonbottom);
        }
    }

    /// The Fano aggregate at cut grade: over any seven reports the two
    /// coalition spellings agree (the collapse, over the shipped
    /// doors), and for every line taken as the honest set the forced
    /// aggregate sits inside that line's hull --- four arbitrary
    /// corruptions priced by structure alone.
    #[test]
    fn prop_the_fano_aggregate_collapses_inside_the_honest_hull(
        profile in prop::collection::vec(arb_cut(), 7),
    ) {
        let full = 0b111_1111u32;
        let complements: Vec<u32> = FANO_LINES.iter().map(|&line| full & !line).collect();
        let low = structured_low(&profile, &complements);
        let high = structured_high(&profile, &complements);
        prop_assert_eq!(&low, &high, "the Fano envelope is one point");
        for &line in &FANO_LINES {
            let honest_meet =
                coalition_meet(&profile, line).expect("a line is nonempty");
            let honest_join =
                coalition_join(&profile, line).expect("a line is nonempty");
            prop_assert!(leq(&honest_meet, &low));
            prop_assert!(leq(&low, &honest_join));
        }
    }

    /// The phantom representation at cut grade: the `k`-th smallest of
    /// `n` cuts is the middle statistic of the profile padded with
    /// `n - k` bottoms and `k - 1` copies of the profile's join.
    #[test]
    fn prop_order_statistics_are_medians_with_phantoms(
        profile in prop::collection::vec(arb_cut(), 1..=5),
    ) {
        let n = profile.len();
        let top = profile
            .iter()
            .skip(1)
            .fold(profile[0].clone(), |held, cut| held.merge(cut));
        for k in 1..=n {
            let mut padded = profile.clone();
            padded.extend(core::iter::repeat_n(Cut::bottom(), n - k));
            padded.extend(core::iter::repeat_n(top.clone(), k - 1));
            let statistic = statistic_term(&profile, k);
            let median = statistic_term(&padded, n);
            prop_assert_eq!(&median, &statistic, "phantoms shift the middle to rank k");
        }
    }
}
