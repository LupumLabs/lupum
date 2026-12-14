//! Receiver-descent audit (S822).
//!
//! `proofs/MinervaOrder/MinervaOrder/ReceiverDescent.lean` owns the
//! theorems at arbitrary size: a family is determined by its
//! `k`-skeleton exactly when every minimal nonface has at most `k`
//! stations; determination by the `2`-skeleton is majority closure;
//! candidate descent at arity `k` is skeleton determination; pair-row
//! descent under complete delivery is `2`-skeleton determination; the
//! symmetric budget `f` has detection arity `f + 1`; a world exists
//! exactly when the conflict set is admissible; a certificate is an
//! inadmissible set of divergent stations; and any unanimity-preserving
//! coordinatewise read mismatches only at conflict stations. This suite
//! is the bounded audit over explicit bitmask families and small
//! receiver matrices:
//!
//! * exhaustive over every downward-closed family on at most four
//!   stations: skeleton determination is the minimal-nonface bound and
//!   the `2`-skeleton is majority closure; over at most three stations
//!   with four receivers, union descent at every arity is skeleton
//!   determination;
//! * exhaustive over every downward-closed family on at most four
//!   stations with complete Boolean receivers: row descent at arity
//!   two is `2`-skeleton determination, and arity three agrees with the
//!   `3`-skeleton over four receivers and at most three stations;
//! * the symmetric budget: minimal nonfaces are the `f + 1`-sets,
//!   skeleton determination at arity `k` is `f + 1 ≤ k`, `Q2` is
//!   `n ≥ 2f + 1`, and the `n = 5, f = 2` roster has three
//!   pairwise-consistent receivers with no world;
//! * the four report carriers and the covering-condition
//!   incomparability, recomputed station by station;
//! * exhaustive over every hearing relation, Boolean value matrix, and
//!   downward family on at most two stations with three receivers:
//!   fixed-hearing pair descent is active cut compactness;
//! * exhaustive over active listener-support tuples with at most four
//!   stations and four receivers: pair compactness is exact support
//!   equality, with larger obstructions confined to one receiver pair;
//! * exhaustive over every downward-closed family on at most four
//!   stations and every admissible evidence face: residual policy links
//!   are downward closed, their minimal nonfaces trace to original
//!   minimal nonfaces, and skeleton arity does not increase;
//! * exhaustive over all 22,848 active-evidence link cases on three
//!   stations and three receivers: restricted raw-row arity cannot
//!   increase, while the named inactive-evidence carrier does increase;
//! * exhaustive over every downward-closed family through four stations:
//!   a self-dual `2`-determined complex presents exactly one dictatorship
//!   or one three-station majority with dummies, and the
//!   ghost/forbidden-graph encoding reaches exactly the rooted
//!   `2`-determined families. At five and six stations the same
//!   classification is checked over all 41,519 encoded presentations,
//!   with encoding completeness verified only at the exhaustive widths.
//!   Each shape is checked to carry the complex invariants, its own
//!   forbidden-graph law, and its singleton-determination verdict, and
//!   both branches are exhibited on three stations;
//! * exhaustive over every downward-closed family through four stations:
//!   skeleton determination at every arity is one inequality on the
//!   candidate arity, and the raw-row arity differs from it exactly by
//!   repricing singleton obstructions at two;
//! * the named decisive exhibits of the arity table: the weighted quota
//!   `[3; 2, 1, 1, 1]` and the Fano game, both decisive, both
//!   of arity three, and both outside the pair-determined classification.
//!   The Fano line set is checked to put every two stations on exactly
//!   one line, and its minimal obstructions to be exactly its seven
//!   lines;
//! * sampled partial-delivery matrices over two or three values and
//!   sampled downward-closed families: a world found by literal search
//!   exists exactly when the conflict set is admissible, the shrunk
//!   certificate is a minimal nonface of divergent stations, and the
//!   coordinatewise meet and majority reads mismatch only at conflict
//!   stations.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::family_audit::Family;
use super::median_audit::majority_closed;
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// The indices set in `mask`.
fn bits(mask: u32) -> impl Iterator<Item = u32> {
    (0..u32::BITS).filter(move |&i| mask & (1 << i) != 0)
}

/// Every submask of `mask`, the empty one included.
fn submasks(mask: u32) -> impl Iterator<Item = u32> {
    let mut next = Some(mask);
    core::iter::from_fn(move || {
        let current = next?;
        next = (current != 0).then(|| (current - 1) & mask);
        Some(current)
    })
}

fn full(width: u32) -> u32 {
    (1u32 << width) - 1
}

/// `ReceiverDescent.Downward`.
fn downward(family: &Family) -> bool {
    family
        .members
        .iter()
        .all(|&m| submasks(m).all(|c| family.contains(c)))
}

/// Every downward-closed family on `width` stations.
fn downward_families(width: u32) -> Vec<Family> {
    let masks = 1u32 << width;
    (0..1u64 << masks)
        .map(|code| Family::new(width, (0..masks).filter(|&m| code & (1u64 << m) != 0)))
        .filter(downward)
        .collect()
}

/// `ReceiverDescent.MinNonface`: the inadmissible sets whose proper
/// subsets are all admissible.
fn minimal_nonfaces(family: &Family) -> Vec<u32> {
    submasks(full(family.width))
        .filter(|&c| !family.contains(c) && submasks(c).all(|d| d == c || family.contains(d)))
        .collect()
}

/// `ReceiverDescent.Skeleton k`.
fn skeleton(family: &Family, k: u32) -> bool {
    submasks(full(family.width)).all(|b| {
        family.contains(b) || submasks(b).any(|c| c.count_ones() <= k && !family.contains(c))
    })
}

/// `ReceiverDescent.Q q`: no `q` members, repetition allowed, cover the
/// roster.
fn q_holds(family: &Family, q: u32) -> bool {
    let mut unions: BTreeSet<u32> = BTreeSet::from([0]);
    for _ in 0..q {
        unions = unions
            .iter()
            .flat_map(|&u| family.members.iter().map(move |&m| u | m))
            .collect();
    }
    !unions.contains(&full(family.width))
}

fn winning(family: &Family, coalition: u32) -> bool {
    family
        .members
        .iter()
        .any(|&corrupt| full(family.width) & !corrupt & !coalition == 0)
}

fn face_self_dual(family: &Family) -> bool {
    submasks(full(family.width))
        .all(|face| family.contains(face) != family.contains(full(family.width) & !face))
}

fn dictatorship_shape(family: &Family, dictator: u32) -> bool {
    submasks(full(family.width)).all(|face| family.contains(face) == (face & (1 << dictator) == 0))
}

fn majority_shape(family: &Family, first: u32, second: u32, third: u32) -> bool {
    let triangle = (1 << first) | (1 << second) | (1 << third);
    submasks(full(family.width))
        .all(|face| family.contains(face) == ((face & triangle).count_ones() <= 1))
}

fn pair_determined_family(width: u32, ghosts: u32, graph_code: u64) -> Family {
    let live: Vec<u32> = (0..width)
        .filter(|&station| ghosts & (1 << station) == 0)
        .collect();
    let edges: Vec<u32> = live
        .iter()
        .enumerate()
        .flat_map(|(i, &left)| {
            live.iter()
                .skip(i + 1)
                .map(move |&right| (1 << left) | (1 << right))
        })
        .enumerate()
        .filter(|(index, _)| graph_code & (1 << index) != 0)
        .map(|(_, edge)| edge)
        .collect();
    Family::subsets(width, |face| {
        face & ghosts == 0 && edges.iter().all(|&edge| face & edge != edge)
    })
}

/// Every ghost/forbidden-graph presentation on `width` stations, paired
/// with its code. Ghost stations are forbidden alone; the graph forbids
/// pairs of live stations.
fn pair_determined_families(width: u32) -> impl Iterator<Item = (Family, (u32, u64))> {
    (0..=full(width)).flat_map(move |ghosts| {
        let live = width - ghosts.count_ones();
        let edges = live * live.saturating_sub(1) / 2;
        (0..1_u64 << edges)
            .map(move |code| (pair_determined_family(width, ghosts, code), (ghosts, code)))
    })
}

/// The symmetric budget `f` on `width` stations (`symmFamily`).
fn budget(width: u32, f: u32) -> Family {
    Family::subsets(width, |b| b.count_ones() <= f)
}

/// Expand a compact residual mask into its original station positions.
fn expand_residual(mask: u32, remaining: &[u32]) -> u32 {
    bits(mask).fold(0, |expanded, index| {
        expanded | (1 << remaining[index as usize])
    })
}

/// `ReceiverResidual.link`, with evidence stations removed from the
/// residual carrier rather than retained as ghosts.
fn link(family: &Family, evidence: u32) -> Family {
    let remaining: Vec<u32> = bits(full(family.width) & !evidence).collect();
    let residual_width = u32::try_from(remaining.len()).expect("the residual width fits u32");
    Family::subsets(residual_width, |residual| {
        family.contains(evidence | expand_residual(residual, &remaining))
    })
}

fn restrict_hearing(heard: &[u32], evidence: u32, width: u32) -> Vec<u32> {
    let remaining: Vec<u32> = bits(full(width) & !evidence).collect();
    heard
        .iter()
        .map(|stations| {
            remaining
                .iter()
                .enumerate()
                .filter(|(_, station)| *stations & (1 << **station) != 0)
                .fold(0, |residual, (index, _)| residual | (1 << index))
        })
        .collect()
}

/// A receiver matrix with partial delivery: per receiver, the heard
/// station mask and one value per station (`ReceiverDescent.Scenario`).
#[derive(Clone, Debug)]
struct Matrix {
    width: u32,
    heard: Vec<u32>,
    view: Vec<Vec<u8>>,
}

impl Matrix {
    /// Complete Boolean delivery: each row is the mask of its `1`s.
    fn complete(width: u32, rows: &[u32]) -> Self {
        Self {
            width,
            heard: rows.iter().map(|_| full(width)).collect(),
            view: rows
                .iter()
                .map(|&row| (0..width).map(|s| u8::from(row & (1 << s) != 0)).collect())
                .collect(),
        }
    }

    fn receivers(&self) -> u32 {
        full(u32::try_from(self.heard.len()).expect("at most four receivers"))
    }

    fn hears(&self, r: u32, s: u32) -> bool {
        self.heard[r as usize] & (1 << s) != 0
    }

    /// `Scenario.conflict`: the stations two receivers of the coalition
    /// both heard with unequal values.
    fn conflict(&self, coalition: u32) -> u32 {
        (0..self.width)
            .filter(|&s| {
                let values: BTreeSet<u8> = bits(coalition)
                    .filter(|&r| self.hears(r, s))
                    .map(|r| self.view[r as usize][s as usize])
                    .collect();
                values.len() >= 2
            })
            .fold(0, |acc, s| acc | (1 << s))
    }

    /// `Scenario.mismatch`: the stations some receiver of the coalition
    /// heard with a value other than the candidate's.
    fn mismatch(&self, coalition: u32, candidate: &[u8]) -> u32 {
        (0..self.width)
            .filter(|&s| {
                bits(coalition).any(|r| {
                    self.hears(r, s) && self.view[r as usize][s as usize] != candidate[s as usize]
                })
            })
            .fold(0, |acc, s| acc | (1 << s))
    }

    /// `Scenario.Divergent`: two receivers heard the station with
    /// unequal values.
    fn divergent(&self, s: u32) -> bool {
        bits(self.receivers()).any(|r| {
            bits(self.receivers()).any(|t| {
                self.hears(r, s)
                    && self.hears(t, s)
                    && self.view[r as usize][s as usize] != self.view[t as usize][s as usize]
            })
        })
    }

    /// Literal search over `values` per station: some latent vector
    /// agrees with every delivered value outside `corrupt`
    /// (`Scenario.ExplainsCandidate`, existentially over the candidate).
    fn explained_by(&self, corrupt: u32, values: u8) -> bool {
        let total = u64::from(values).pow(self.width);
        (0..total).any(|code| {
            let latent = decode(code, values, self.width);
            bits(self.receivers()).all(|r| {
                (0..self.width).all(|s| {
                    !self.hears(r, s)
                        || corrupt & (1 << s) != 0
                        || self.view[r as usize][s as usize] == latent[s as usize]
                })
            })
        })
    }

    /// Literal world search: some admissible set explains the matrix
    /// (`Scenario.Explained`).
    fn world_exists(&self, family: &Family, values: u8) -> bool {
        family
            .members
            .iter()
            .any(|&corrupt| self.explained_by(corrupt, values))
    }

    /// The values heard at a station across all receivers.
    fn heard_values(&self, s: u32) -> Vec<u8> {
        bits(self.receivers())
            .filter(|&r| self.hears(r, s))
            .map(|r| self.view[r as usize][s as usize])
            .collect()
    }

    /// The coordinatewise read under an aggregate of heard values.
    fn aggregate(&self, f: impl Fn(&[u8]) -> u8) -> Vec<u8> {
        (0..self.width).map(|s| f(&self.heard_values(s))).collect()
    }
}

/// The `code`-th vector of `width` digits below `values`.
fn decode(mut code: u64, values: u8, width: u32) -> Vec<u8> {
    (0..width)
        .map(|_| {
            let digit = u8::try_from(code % u64::from(values)).expect("a digit below `values`");
            code /= u64::from(values);
            digit
        })
        .collect()
}

/// The report's certificate algorithm: delete stations while the rest
/// stays inadmissible.
fn shrink(family: &Family, mut core: u32) -> u32 {
    while let Some(s) = bits(core).find(|&s| !family.contains(core & !(1 << s))) {
        core &= !(1 << s);
    }
    core
}

/// Unanimity-preserving meet of a chain of digits; `0` on nothing heard.
fn chain_meet(values: &[u8]) -> u8 {
    values.iter().copied().min().unwrap_or(0)
}

/// Unanimity-preserving majority with the least value winning ties;
/// `0` on nothing heard.
fn plurality(values: &[u8]) -> u8 {
    let mut best: Option<(usize, u8)> = None;
    for &v in values {
        let count = values.iter().filter(|&&w| w == v).map(|_| 1).sum::<usize>();
        best = match best {
            Some((c, w)) if (c, u8::MAX - w) >= (count, u8::MAX - v) => Some((c, w)),
            _ => Some((count, v)),
        };
    }
    best.map_or(0, |(_, v)| v)
}

/// Whether pairwise coalition admissibility of `local` implies total
/// admissibility, over every family of `receivers` sets drawn from
/// `choices` (`ReceiverDescent.UnionDescent`).
fn union_descent(family: &Family, receivers: u32, k: u32) -> bool {
    let masks = 1u64 << family.width;
    (0..masks.pow(receivers)).all(|code| {
        let sets: Vec<u32> = (0..receivers)
            .map(|i| u32::try_from((code / masks.pow(i)) % masks).expect("a station mask"))
            .collect();
        let union = |coalition: u32| bits(coalition).fold(0, |acc, r| acc | sets[r as usize]);
        let local =
            submasks(full(receivers)).all(|u| u.count_ones() > k || family.contains(union(u)));
        !local || family.contains(union(full(receivers)))
    })
}

/// Whether arity-`k` row admissibility implies total admissibility over
/// every complete Boolean matrix with `receivers` rows.
fn row_descent(family: &Family, receivers: u32, k: u32) -> bool {
    let masks = 1u64 << family.width;
    (0..masks.pow(receivers)).all(|code| {
        let rows: Vec<u32> = (0..receivers)
            .map(|i| u32::try_from((code / masks.pow(i)) % masks).expect("a station mask"))
            .collect();
        let matrix = Matrix::complete(family.width, &rows);
        let local = submasks(full(receivers))
            .all(|u| u.count_ones() > k || family.contains(matrix.conflict(u)));
        !local || family.contains(matrix.conflict(full(receivers)))
    })
}

fn listener_support(heard: &[u32], station: u32) -> u32 {
    heard
        .iter()
        .enumerate()
        .filter(|(_, stations)| **stations & (1 << station) != 0)
        .fold(0, |support, (receiver, _)| support | (1 << receiver))
}

fn active(heard: &[u32], core: u32) -> bool {
    bits(core).all(|station| listener_support(heard, station).count_ones() >= 2)
}

fn cut_choices_compact(
    receiver_mask: u32,
    supports: &[u32],
    index: usize,
    cuts: &mut Vec<u32>,
    k: u32,
) -> bool {
    if index == supports.len() {
        return submasks(receiver_mask).any(|coalition| {
            coalition.count_ones() <= k
                && supports.iter().zip(cuts.iter()).all(|(&support, &cut)| {
                    coalition & cut != 0 && coalition & (support & !cut) != 0
                })
        });
    }

    let support = supports[index];
    submasks(support)
        .filter(|&cut| cut != 0 && cut != support)
        .all(|cut| {
            cuts.push(cut);
            let compact = cut_choices_compact(receiver_mask, supports, index + 1, cuts, k);
            let _ = cuts.pop();
            compact
        })
}

/// `ReceiverDescent.CutCompact`, by literal supported-cut search.
fn cut_compact(heard: &[u32], core: u32, k: u32) -> bool {
    let supports: Vec<u32> = bits(core)
        .map(|station| listener_support(heard, station))
        .collect();
    let receivers = u32::try_from(heard.len()).expect("the audit receiver count fits u32");
    cut_choices_compact(full(receivers), &supports, 0, &mut Vec::new(), k)
}

/// The largest supported-cut arity among active minimal nonfaces.
fn raw_row_arity(family: &Family, heard: &[u32]) -> u32 {
    let receivers = u32::try_from(heard.len()).expect("the audit receiver count fits u32");
    minimal_nonfaces(family)
        .into_iter()
        .filter(|&core| active(heard, core))
        .map(|core| {
            (0..=receivers)
                .find(|&k| cut_compact(heard, core, k))
                .expect("the full receiver coalition crosses every supported cut")
        })
        .max()
        .unwrap_or(0)
}

/// `ReceiverDescent.PairSupportShape` on an explicit support tuple.
fn pair_support_shape(supports: &[u32]) -> bool {
    supports.windows(2).all(|pair| pair[0] == pair[1])
        && (supports.len() < 3
            || supports
                .first()
                .is_none_or(|support| support.count_ones() == 2))
}

fn hearing_rows(supports: &[u32], receivers: u32) -> Vec<u32> {
    (0..receivers)
        .map(|receiver| {
            supports
                .iter()
                .enumerate()
                .filter(|(_, support)| **support & (1 << receiver) != 0)
                .fold(0, |heard, (station, _)| heard | (1 << station))
        })
        .collect()
}

/// `ReceiverDescent.PartialRowDescent` for a fixed hearing relation and
/// every compatible Boolean value assignment.
fn partial_row_descent(family: &Family, heard: &[u32], k: u32) -> bool {
    let masks = 1u64 << family.width;
    let receivers = u32::try_from(heard.len()).expect("the audit receiver count fits u32");
    (0..masks.pow(receivers)).all(|code| {
        let rows: Vec<u32> = (0..receivers)
            .map(|i| u32::try_from((code / masks.pow(i)) % masks).expect("a station mask"))
            .collect();
        let mut matrix = Matrix::complete(family.width, &rows);
        matrix.heard.clone_from_slice(heard);
        let local = submasks(full(receivers))
            .all(|u| u.count_ones() > k || family.contains(matrix.conflict(u)));
        !local || family.contains(matrix.conflict(full(receivers)))
    })
}

const A: u32 = 1;
const B: u32 = 2;
const C: u32 = 4;
const D: u32 = 8;

/// `skeleton_iff_minNonface_card_le`, `skeleton_two_iff_majorityClosed`,
/// and `unionDescent_iff_skeleton`, exhaustively.
#[test]
fn test_skeleton_is_the_minimal_nonface_bound() {
    for width in 1..=4 {
        for family in downward_families(width) {
            let bound = minimal_nonfaces(&family)
                .iter()
                .map(|c| c.count_ones())
                .max()
                .unwrap_or(0);
            for k in 0..=width + 1 {
                assert_eq!(skeleton(&family, k), bound <= k, "{family:?} at arity {k}");
            }
            assert_eq!(skeleton(&family, 2), majority_closed(&family), "{family:?}");
            assert!(
                skeleton(&family, width),
                "the full skeleton determines {family:?}"
            );
            if width <= 3 {
                for k in 1..=width {
                    assert_eq!(
                        union_descent(&family, width + 1, k),
                        skeleton(&family, k),
                        "{family:?} union descent at arity {k}"
                    );
                }
            }
        }
    }
}

/// `rowDescent_iff_skeleton`, exhaustively over complete Boolean matrices.
#[test]
fn test_row_descent_is_the_matching_skeleton_under_complete_delivery() {
    for width in 1..=4 {
        for family in downward_families(width) {
            assert_eq!(
                row_descent(&family, 3, 2),
                skeleton(&family, 2),
                "{family:?} with three receivers"
            );
            if width <= 3 {
                assert_eq!(
                    row_descent(&family, 4, 2),
                    skeleton(&family, 2),
                    "{family:?} with four receivers"
                );
                assert_eq!(
                    row_descent(&family, 4, 3),
                    skeleton(&family, 3),
                    "{family:?} at arity three"
                );
            }
        }
    }
}

/// `partialRowDescent_iff_cutCompact`, exhaustive over every hearing
/// relation and Boolean value matrix on at most two stations and three
/// receivers.
#[test]
fn test_partial_row_descent_is_active_cut_compactness() {
    let receivers = 3;
    for width in 1..=2 {
        let station_masks = 1u64 << width;
        for family in downward_families(width) {
            for hearing_code in 0..station_masks.pow(receivers) {
                let heard: Vec<u32> = (0..receivers)
                    .map(|i| {
                        u32::try_from((hearing_code / station_masks.pow(i)) % station_masks)
                            .expect("a hearing mask")
                    })
                    .collect();
                let condition = minimal_nonfaces(&family)
                    .into_iter()
                    .all(|core| !active(&heard, core) || cut_compact(&heard, core, 2));
                assert_eq!(
                    partial_row_descent(&family, &heard, 2),
                    condition,
                    "{family:?} with hearing {heard:?}"
                );
            }
        }
    }
}

/// `cutCompact_two_iff_pairSupportShape`, exhaustive over the report's
/// bounded listener-support carrier.
#[test]
fn test_pair_compactness_is_exact_listener_support_shape() {
    let mut cases = 0_u32;
    for receivers in 2_u32..=4 {
        let supports: Vec<u32> = submasks(full(receivers))
            .filter(|support| support.count_ones() >= 2)
            .collect();
        let radix = u64::try_from(supports.len()).expect("the support count fits u64");
        for stations in 1_u32..=4 {
            for mut code in 0..radix.pow(stations) {
                let tuple: Vec<u32> = (0..stations)
                    .map(|_| {
                        let support = supports
                            [usize::try_from(code % radix).expect("the support index fits usize")];
                        code /= radix;
                        support
                    })
                    .collect();
                let heard = hearing_rows(&tuple, receivers);
                assert_eq!(
                    cut_compact(&heard, full(stations), 2),
                    pair_support_shape(&tuple),
                    "listener supports {tuple:?}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 16_448);
}

/// `minNonface_link_trace` and `skeleton_link`, exhaustively over
/// bounded policy complexes and all their evidence faces.
#[test]
fn test_policy_links_trace_obstructions_and_preserve_skeleton_arity() {
    for width in 1..=4 {
        for family in downward_families(width) {
            for &evidence in &family.members {
                let remaining: Vec<u32> = bits(full(width) & !evidence).collect();
                let residual = link(&family, evidence);
                assert!(residual.contains(0));
                assert!(downward(&residual));

                for k in 0..=width + 1 {
                    assert!(
                        !skeleton(&family, k) || skeleton(&residual, k),
                        "{family:?}, evidence {evidence:#b}, arity {k}"
                    );
                }

                for trace in minimal_nonfaces(&residual) {
                    let expanded = expand_residual(trace, &remaining);
                    assert!(minimal_nonfaces(&family).into_iter().any(|original| {
                        original & !(evidence | expanded) == 0 && original & !evidence == expanded
                    }));
                }
            }
        }
    }
}

/// `partialRowDescent_link`, including the necessity of active evidence.
#[test]
fn test_actual_evidence_links_do_not_increase_raw_row_arity() {
    let width = 3;
    let receivers = 3;
    let station_masks = 1u64 << width;
    let mut cases = 0_u32;
    for family in downward_families(width) {
        for hearing_code in 0..station_masks.pow(receivers) {
            let heard: Vec<u32> = (0..receivers)
                .map(|i| {
                    u32::try_from((hearing_code / station_masks.pow(i)) % station_masks)
                        .expect("a hearing mask")
                })
                .collect();
            let before = raw_row_arity(&family, &heard);
            for &evidence in &family.members {
                if active(&heard, evidence) {
                    let residual = link(&family, evidence);
                    let residual_heard = restrict_hearing(&heard, evidence, width);
                    assert!(
                        raw_row_arity(&residual, &residual_heard) <= before,
                        "{family:?}, hearing {heard:?}, evidence {evidence:#b}"
                    );
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 22_848);

    let family = budget(2, 1);
    let heard = hearing_rows(&[0, A | B], 2);
    let evidence = A;
    assert!(family.contains(evidence));
    assert!(!active(&heard, evidence));
    assert_eq!(raw_row_arity(&family, &heard), 0);
    assert_eq!(
        raw_row_arity(
            &link(&family, evidence),
            &restrict_hearing(&heard, evidence, 2)
        ),
        2
    );
}

/// A family as one bitmask over its member masks, for set comparison.
fn family_code(family: &Family) -> u32 {
    family.members.iter().fold(0, |code, &m| code | 1 << m)
}

/// Every triple of distinct stations below `width`, in order.
fn triples(width: u32) -> impl Iterator<Item = (u32, u32, u32)> {
    (0..width).flat_map(move |first| {
        (first + 1..width)
            .flat_map(move |second| (second + 1..width).map(move |third| (first, second, third)))
    })
}

/// The number of shapes the family presents: `DictatorshipShape` at any
/// station, `MajorityShape` at any triangle.
fn shape_count(family: &Family) -> usize {
    let width = family.width;
    (0..width)
        .filter(|&station| dictatorship_shape(family, station))
        .count()
        + triples(width)
            .filter(|&(first, second, third)| majority_shape(family, first, second, third))
            .count()
}

/// `winning_iff_compl_mem` at every coalition.
fn winning_is_complement_admissible(family: &Family) -> bool {
    submasks(full(family.width)).all(|coalition| {
        winning(family, coalition) == family.contains(full(family.width) & !coalition)
    })
}

/// One dictatorship or one three-station majority per roster width.
fn expected_shapes(width: u32) -> u32 {
    width + width * width.saturating_sub(1) * width.saturating_sub(2) / 6
}

/// `selfDual_and_skeleton_two_iff_shapes` and `winning_iff_compl_mem`,
/// exhaustively over *every* downward-closed family through four
/// stations, where the ghost/forbidden-graph encoding is also checked to
/// reach exactly the rooted `2`-determined families. At five and six
/// stations only the encoded presentations are swept: completeness of
/// the encoding is not rechecked there, so that half corroborates the
/// classification over the encoding rather than over an independent
/// family enumeration.
#[test]
fn test_self_dual_pair_determined_complexes_are_dictator_or_majority() {
    for width in 1_u32..=4 {
        let families = downward_families(width);
        let mut classified = 0_u32;
        for family in &families {
            assert!(winning_is_complement_admissible(family));
            let shapes = shape_count(family);
            if !family.rooted() {
                // An unrooted downward family is empty, so neither side
                // holds: it is not decisive and presents no shape.
                assert!(family.members.is_empty());
                assert!(!face_self_dual(family));
                assert_eq!(shapes, 0);
                continue;
            }
            assert_eq!(face_self_dual(family) && skeleton(family, 2), shapes == 1);
            if shapes == 1 {
                classified += 1;
            }
        }
        assert_eq!(classified, expected_shapes(width));

        // The ghost/forbidden-graph encoding reaches exactly the rooted
        // downward `2`-determined families, so the wider sweep below
        // quantifies over the same families the theorem does.
        let presented: BTreeSet<u32> = families
            .iter()
            .filter(|family| family.rooted() && skeleton(family, 2))
            .map(family_code)
            .collect();
        let encoded: BTreeSet<u32> = pair_determined_families(width)
            .map(|(family, _)| {
                assert!(downward(&family));
                assert!(family.rooted());
                assert!(skeleton(&family, 2));
                family_code(&family)
            })
            .collect();
        assert_eq!(encoded, presented);
    }

    let mut cases = 0_u32;
    for width in 5_u32..=6 {
        let mut classified = 0_u32;
        for (family, _) in pair_determined_families(width) {
            assert!(downward(&family));
            assert!(skeleton(&family, 2));
            assert!(winning_is_complement_admissible(&family));
            let shapes = shape_count(&family);
            assert_eq!(face_self_dual(&family), shapes == 1, "{family:?}");
            if shapes == 1 {
                classified += 1;
            }
            cases += 1;
        }
        assert_eq!(classified, expected_shapes(width));
    }
    assert_eq!(cases, 41_519);
}

/// The forbidden pairs of a family, as a mask per station of the
/// stations it shares an inadmissible pair with.
fn forbidden_neighbours(family: &Family, station: u32) -> u32 {
    (0..family.width)
        .filter(|&other| other != station && !family.contains((1 << station) | (1 << other)))
        .fold(0, |mask, other| mask | 1 << other)
}

/// `DictatorshipShape.downward`, `.nonempty`, `.faceSelfDual`,
/// `.skeleton_two`, `.unique`, `.not_majorityShape`, and their
/// `MajorityShape` counterparts including `mem_triangle_iff` and
/// `triangle_unique`. Each family here is built from the shape predicate
/// alone, so the complex invariants are conclusions rather than
/// construction artifacts, and the one-shape count is the twin of both
/// rigidity laws together with branch disjointness.
#[test]
fn test_decisive_shapes_carry_the_complex_invariants() {
    for width in 1_u32..=6 {
        for dictator in 0..width {
            let family = Family::subsets(width, |face| face & (1 << dictator) == 0);
            assert_shape_invariants(&family);

            // The forbidden graph is the star at the dictator, so no
            // triangle is available and the majority branch is excluded.
            for station in 0..width {
                let expected = if station == dictator {
                    full(width) & !(1 << dictator)
                } else {
                    1 << dictator
                };
                assert_eq!(forbidden_neighbours(&family, station), expected);
            }
        }

        for (first, second, third) in triples(width) {
            let triangle = (1 << first) | (1 << second) | (1 << third);
            let family = Family::subsets(width, |face| (face & triangle).count_ones() <= 1);
            assert_shape_invariants(&family);

            // `mem_triangle_iff`: the triangle is exactly the stations
            // that share a forbidden pair, so it is recoverable from the
            // family and cannot differ between two majority shapes.
            for station in 0..width {
                let neighbours = forbidden_neighbours(&family, station);
                assert_eq!(neighbours != 0, triangle & (1 << station) != 0);
                if neighbours != 0 {
                    assert_eq!(neighbours, triangle & !(1 << station));
                }
            }
        }
    }
}

/// `ReceiverArity.candidateArity`: the largest minimal obstruction.
fn candidate_arity(family: &Family) -> u32 {
    minimal_nonfaces(family)
        .iter()
        .map(|c| c.count_ones())
        .max()
        .unwrap_or(0)
}

/// `ReceiverArity.rowArity`: the same, with singleton obstructions
/// repriced at two because one receiver conflicts with nobody.
fn row_arity(family: &Family) -> u32 {
    minimal_nonfaces(family)
        .iter()
        .map(|c| {
            let stations = c.count_ones();
            if stations == 1 { 2 } else { stations }
        })
        .max()
        .unwrap_or(0)
}

/// `skeleton_iff_candidateArity_le`, `candidateArity_le_rowArity`,
/// `rowArity_le_max`, `rowArity_le_iff_candidateArity_le`, and
/// `two_le_rowArity`, over every downward-closed family through four
/// stations.
#[test]
fn test_detection_arity_is_the_least_determining_skeleton() {
    for width in 1_u32..=4 {
        for family in downward_families(width) {
            let candidate = candidate_arity(&family);
            let row = row_arity(&family);

            for k in 0..=width + 1 {
                assert_eq!(skeleton(&family, k), candidate <= k);
                if k >= 2 {
                    assert_eq!(row <= k, candidate <= k);
                }
            }

            assert!(candidate <= row);
            assert!(row <= candidate.max(2));

            // The singleton correction bites exactly on a rooted family
            // that has something to detect.
            let has_nonface = submasks(full(width)).any(|c| !family.contains(c));
            if family.rooted() && has_nonface {
                assert!(row >= 2);
            }
            if !family.rooted() {
                assert_eq!(row, 0);
                assert_eq!(candidate, 0);
            }
        }
    }
}

/// `candidateArity_of_dictatorshipShape` = 1 against
/// `rowArity_of_dictatorshipShape` = 2, and both majority numbers at 2:
/// the classified shapes differ only by the singleton correction.
#[test]
fn test_the_classified_shapes_split_only_at_the_singleton_correction() {
    for width in 1_u32..=6 {
        for dictator in 0..width {
            let family = Family::subsets(width, |face| face & (1 << dictator) == 0);
            assert_eq!(candidate_arity(&family), 1);
            assert_eq!(row_arity(&family), 2);
        }
        for (first, second, third) in triples(width) {
            let triangle = (1 << first) | (1 << second) | (1 << third);
            let family = Family::subsets(width, |face| (face & triangle).count_ones() <= 1);
            assert_eq!(candidate_arity(&family), 2);
            assert_eq!(row_arity(&family), 2);
        }
    }
}

/// The seven lines of the Fano plane, on the labelling `fanoLines` fixes.
const FANO_LINES: [u32; 7] = [
    0b000_0111, // 0 1 2
    0b001_1001, // 0 3 4
    0b110_0001, // 0 5 6
    0b010_1010, // 1 3 5
    0b101_0010, // 1 4 6
    0b100_1100, // 2 3 6
    0b011_0100, // 2 4 5
];

/// `quota3211` and `fano`: two decisive structures of arity three, one
/// weighted and one not. Both lie beyond the pair-determined
/// classification, which is what makes that classification sharp.
#[test]
fn test_named_decisive_exhibits_have_arity_three() {
    // `[3; 2, 1, 1, 1]`: admissible exactly at weight two or less.
    let weights = [2_u32, 1, 1, 1];
    let quota = Family::subsets(4, |face| {
        bits(face).map(|s| weights[s as usize]).sum::<u32>() <= 2
    });
    assert_eq!(
        quota.members,
        [
            0b0000, 0b0001, 0b0010, 0b0100, 0b1000, 0b0110, 0b1010, 0b1100
        ]
        .into_iter()
        .collect()
    );

    // Every two distinct stations lie on exactly one Fano line.
    for p in 0..7_u32 {
        for q in 0..7_u32 {
            if p != q {
                let through = FANO_LINES
                    .iter()
                    .filter(|&&line| line & (1 << p) != 0 && line & (1 << q) != 0)
                    .count();
                assert_eq!(through, 1);
            }
        }
    }
    let fano = Family::subsets(7, |face| FANO_LINES.iter().all(|&line| face & line != line));
    assert_eq!(
        minimal_nonfaces(&fano).into_iter().collect::<BTreeSet<_>>(),
        FANO_LINES.iter().copied().collect::<BTreeSet<_>>()
    );

    for family in [&quota, &fano] {
        assert!(downward(family));
        assert!(family.rooted());
        assert!(face_self_dual(family));
        assert!(winning_is_complement_admissible(family));
        assert!(!skeleton(family, 2));
        assert!(skeleton(family, 3));
        assert_eq!(candidate_arity(family), 3);
        assert_eq!(row_arity(family), 3);
        // Decisive, but neither classified shape: the classification
        // really does stop at arity two.
        assert_eq!(shape_count(family), 0);
    }
}

/// `majority3`, `dictator3`, and `majority3_ne_dictator3`: the two
/// branches are realized on three stations and are distinct families.
#[test]
fn test_both_decisive_branches_are_realized_on_three_stations() {
    let majority3 = Family::new(3, [0b000, 0b001, 0b010, 0b100]);
    let dictator3 = Family::new(3, [0b000, 0b010, 0b100, 0b110]);

    assert!(majority_shape(&majority3, 0, 1, 2));
    assert!(dictatorship_shape(&dictator3, 0));
    assert_ne!(majority3.members, dictator3.members);

    for family in [&majority3, &dictator3] {
        assert_shape_invariants(family);
    }
}

/// Every standing complex invariant, plus the one-shape count.
fn assert_shape_invariants(family: &Family) {
    assert!(downward(family));
    assert!(family.rooted());
    assert!(face_self_dual(family));
    assert!(skeleton(family, 2));
    assert!(winning_is_complement_admissible(family));
    assert_eq!(shape_count(family), 1);
}

/// `DictatorshipShape.skeleton_one`, `MajorityShape.not_skeleton_one`,
/// and `skeleton_one_iff_dictatorship`: singleton determination among
/// decisive complexes is exactly the dictatorship branch.
#[test]
fn test_singleton_determination_is_exactly_dictatorship() {
    for width in 1_u32..=4 {
        for family in downward_families(width) {
            if !family.rooted() || !face_self_dual(&family) || !skeleton(&family, 2) {
                continue;
            }
            let dictatorship = (0..width).any(|station| dictatorship_shape(&family, station));
            assert_eq!(skeleton(&family, 1), dictatorship);
        }
    }
}

/// `minNonface_symmFamily_iff`, `skeleton_symmFamily_iff`,
/// `rowDescent_two_symmFamily_iff`, and `q2_symmFamily_iff`, with the
/// five-station budget-two carrier.
#[test]
fn test_the_symmetric_budget_has_detection_arity_f_plus_one() {
    for width in 1..=6 {
        for f in 0..=width {
            let family = budget(width, f);
            assert!(downward(&family));
            assert_eq!(q_holds(&family, 2), width > 2 * f);
            let nonfaces = minimal_nonfaces(&family);
            if f < width {
                assert!(nonfaces.iter().all(|c| c.count_ones() == f + 1));
                assert_ne!(nonfaces, [] as [u32; 0]);
                for k in 0..=width + 1 {
                    assert_eq!(skeleton(&family, k), f < k, "budget {f} on {width} at {k}");
                }
                assert_eq!(skeleton(&family, 2), f <= 1);
            } else {
                assert_eq!(nonfaces, [] as [u32; 0]);
            }
        }
    }

    let family = budget(5, 2);
    let matrix = Matrix::complete(5, &[0, A | B, A | C]);
    assert!(q_holds(&family, 2));
    assert_eq!(matrix.conflict(A | B), A | B);
    assert_eq!(matrix.conflict(A | C), A | C);
    assert_eq!(matrix.conflict(B | C), B | C);
    assert!(
        submasks(A | B | C)
            .filter(|u| u.count_ones() <= 2)
            .all(|u| family.contains(matrix.conflict(u)))
    );
    assert_eq!(matrix.conflict(A | B | C), A | B | C);
    assert!(!family.contains(A | B | C));
    assert!(!matrix.world_exists(&family, 2));
    assert_eq!(shrink(&family, A | B | C), A | B | C);
}

/// `carrier322_row`, `carrier332_row`, `carrier232_row`, `carrier432_row`,
/// `carrier432_q`, `skeleton_not_q3`, and `skeleton_not_q2`, recomputed.
#[test]
fn test_the_four_carriers_and_the_incomparable_conditions() {
    let adv322 = Family::new(3, [0, A, B]);
    let carrier322 = Matrix::complete(3, &[A, B]);
    let zero = [0u8; 3];
    assert!(downward(&adv322) && q_holds(&adv322, 2));
    assert!(adv322.contains(carrier322.mismatch(A, &zero)));
    assert!(adv322.contains(carrier322.mismatch(B, &zero)));
    assert!(!adv322.contains(carrier322.mismatch(A | B, &zero)));
    assert!(!adv322.contains(carrier322.conflict(A | B)));
    assert!(!carrier322.world_exists(&adv322, 2));

    let budget_one = budget(3, 1);
    let carrier332 = Matrix {
        width: 3,
        heard: alloc::vec![A | B, A | C, B | C],
        view: alloc::vec![
            alloc::vec![0, 0, 0],
            alloc::vec![1, 0, 0],
            alloc::vec![0, 1, 1]
        ],
    };
    assert!(skeleton(&budget_one, 2) && q_holds(&budget_one, 2));
    assert_eq!(
        [
            carrier332.conflict(A | B),
            carrier332.conflict(A | C),
            carrier332.conflict(B | C)
        ],
        [A, B, C]
    );
    assert_eq!(carrier332.conflict(A | B | C), A | B | C);
    assert!(!budget_one.contains(A | B | C));
    assert!(!carrier332.world_exists(&budget_one, 2));

    let pair_family = Family::new(2, [0, A, B]);
    let carrier232 = Matrix {
        width: 2,
        heard: alloc::vec![A | B, A | B, A],
        view: alloc::vec![alloc::vec![0, 0], alloc::vec![0, 1], alloc::vec![1, 1]],
    };
    assert_eq!(carrier232.heard[0], full(2));
    assert_eq!(carrier232.heard[1], full(2));
    assert!(
        submasks(A | B | C)
            .filter(|u| u.count_ones() <= 2)
            .all(|u| pair_family.contains(carrier232.conflict(u)))
    );
    assert_eq!(carrier232.conflict(A | B | C), A | B);
    assert!(!pair_family.contains(A | B));

    check_four_station_carrier();

    assert!(skeleton(&budget_one, 2) && !q_holds(&budget_one, 3));
    let two = Family::new(2, [0, A, B]);
    assert!(skeleton(&two, 2) && !q_holds(&two, 2));

    let rowwise = Matrix::complete(3, &[A | B, A | B | C]);
    let one_corrupt = Family::new(3, [0, C]);
    assert!(one_corrupt.contains(rowwise.conflict(A | B)));
    assert_ne!(rowwise.view[0].iter().min(), rowwise.view[1].iter().min());
}

fn check_four_station_carrier() {
    let adv432 = Family::subsets(4, |b| b.count_ones() <= 2 && b & D == 0);
    let carrier432 = Matrix::complete(4, &[0, A | B, A | C]);
    assert!(downward(&adv432) && !skeleton(&adv432, 2));
    assert!((0..8).all(|q| q_holds(&adv432, q)));
    assert_eq!(
        [
            carrier432.conflict(A | B),
            carrier432.conflict(A | C),
            carrier432.conflict(B | C)
        ],
        [A | B, A | C, B | C]
    );
    assert!(!adv432.contains(carrier432.conflict(A | B | C)));
    let candidate = [1u8, 0, 0, 0];
    assert!(
        submasks(A | B | C)
            .filter(|u| u.count_ones() <= 2)
            .all(|u| adv432.contains(carrier432.mismatch(u, &candidate)))
    );
    assert!(!adv432.contains(carrier432.mismatch(A | B | C, &candidate)));
    assert_eq!(
        minimal_nonfaces(&adv432)
            .into_iter()
            .collect::<BTreeSet<u32>>(),
        BTreeSet::from([A | B | C, D])
    );
}

fn arb_downward(width: u32) -> impl Strategy<Value = Family> {
    prop::collection::vec(0..1u32 << width, 0..4).prop_map(move |generators| {
        Family::new(
            width,
            generators
                .into_iter()
                .chain(core::iter::once(0))
                .flat_map(submasks),
        )
    })
}

fn arb_matrix(width: u32, values: u8) -> impl Strategy<Value = Matrix> {
    prop::collection::vec(
        (
            0..1u32 << width,
            prop::collection::vec(0..values, width as usize),
        ),
        1..=4,
    )
    .prop_map(move |rows| Matrix {
        width,
        heard: rows.iter().map(|(heard, _)| *heard).collect(),
        view: rows.into_iter().map(|(_, view)| view).collect(),
    })
}

fn arb_case() -> impl Strategy<Value = (Family, Matrix, u8)> {
    (2..=5u32, 2..=3u8).prop_flat_map(|(width, values)| {
        (arb_downward(width), arb_matrix(width, values), Just(values))
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// `explained_iff_conflict_mem`, `exists_certificate`,
    /// `Certificate.sound`, `Atom.mem_corrupt`, and
    /// `mismatch_aggregate_subset_conflict`.
    #[test]
    fn prop_worlds_certificates_and_reads((family, matrix, values) in arb_case()) {
        let all = matrix.receivers();
        let conflict = matrix.conflict(all);
        prop_assert!(downward(&family));
        prop_assert_eq!(matrix.world_exists(&family, values), family.contains(conflict));
        for s in bits(conflict) {
            prop_assert!(matrix.divergent(s));
            let forced = family
                .members
                .iter()
                .all(|&b| !matrix.explained_by(b, values) || b & (1 << s) != 0);
            prop_assert!(forced, "a divergent station lies in every explaining set");
        }
        if !family.contains(conflict) {
            let core = shrink(&family, conflict);
            prop_assert!(!family.contains(core));
            prop_assert!(submasks(core).all(|d| d == core || family.contains(d)));
            prop_assert!(bits(core).all(|s| matrix.divergent(s)));
            prop_assert_eq!(core & !conflict, 0);
        }
        for read in [matrix.aggregate(chain_meet), matrix.aggregate(plurality)] {
            prop_assert_eq!(matrix.mismatch(all, &read) & !conflict, 0);
            if family.contains(conflict) {
                prop_assert!(family.contains(matrix.mismatch(all, &read)));
            }
        }
    }
}
