//! The coordination boundary (S415, ruling R-127).
//!
//! The brief separates three properties that one phrase,
//! "coordination-free", conflates. Schedule invariance: one cut, any
//! schedule, one value (the R-106 certificate's conclusion). Extension
//! monotonicity: the observation never moves against a declared order as
//! the cut grows. Merge morphism: the observation of a join of cuts is
//! the join of the observations. The pins below inscribe the separations
//! as exact deductions on the shipped type. The parity fold is a
//! station-local product fold in R-125's coordination-free class, yet no
//! declared order makes its extension inflationary (checked
//! exhaustively over every partial order on its observation set). The
//! event count is extension-monotone, yet no combine makes it a merge
//! morphism (idempotence refuses the disjoint pair). The deficit fold,
//! R-123's pilot, passes all three, which is what placed it in the
//! lattice-morphism class before any theory was consulted. And an
//! irrevocable read is refused at the model boundary: two valid
//! histories share a reachable cut and disagree at their tips, so
//! revision tolerance, not monotonicity, is what replication-only
//! evaluation buys.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget, HistoryWalk};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

/// The exhibits' evidence budget: generous beside every interval here.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// The two-station roster every exhibit lives on.
const STATIONS: [u32; 2] = [1, 2];

/// The deficit thresholds, R-123's pilot shape.
const THETA: [u64; 2] = [2, 2];

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)]) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload: 0,
    }
}

/// The cross-dependent interval every positive exhibit walks: two
/// openers, station 2 merges station 1's opener, station 1 closes its
/// own chain. Five reachable cuts beyond bottom, two schedules.
fn cross_dependent() -> [Event<u32>; 4] {
    [
        event(1, 1, &[(1, 1)]),
        event(2, 2, &[(2, 1)]),
        event(3, 2, &[(1, 1), (2, 2)]),
        event(4, 1, &[(1, 2)]),
    ]
}

/// Every schedule of the interval, by exhaustive walk descent.
fn collect_schedules<T: Clone>(
    walk: &HistoryWalk<'_, '_, T>,
    prefix: &mut Vec<Dot>,
    schedules: &mut Vec<Vec<Dot>>,
) {
    let frontier: Vec<Dot> = walk.frontier().collect();
    if frontier.is_empty() {
        schedules.push(prefix.clone());
        return;
    }
    for dot in frontier {
        let mut next = walk.clone();
        let _ = next.deliver(dot).expect("a frontier step is deliverable");
        prefix.push(dot);
        collect_schedules(&next, prefix, schedules);
        let _ = prefix.pop();
    }
}

/// All schedules of a validated interval.
fn schedules_of(history: &CausalHistory<'_, u32>) -> Vec<Vec<Dot>> {
    let mut schedules = Vec::new();
    collect_schedules(&history.walk(), &mut Vec::new(), &mut schedules);
    schedules
}

/// A cut's coordinates on the two-station roster.
fn coordinates(cut: &ClosedCut) -> [u64; 2] {
    [
        cut.as_vector().get(STATIONS[0]),
        cut.as_vector().get(STATIONS[1]),
    ]
}

/// The event count at a cut: the fold whose observation is monotone.
fn count(cut: &ClosedCut) -> u64 {
    let [first, second] = coordinates(cut);
    first + second
}

/// The parity fold: the global observation is the delivered count mod 2.
fn parity(cut: &ClosedCut) -> u64 {
    count(cut) % 2
}

/// The deficit fold, R-123's pilot: how far each station's coordinate
/// sits below its threshold.
fn deficit(cut: &ClosedCut) -> [u64; 2] {
    let [first, second] = coordinates(cut);
    [
        THETA[0].saturating_sub(first),
        THETA[1].saturating_sub(second),
    ]
}

/// One per-station parity machine: a local evaluator that sees only the
/// dots its own station authored and holds one bit of state.
struct ParityEvaluator {
    station: u32,
    bit: u64,
}

impl ParityEvaluator {
    const fn new(station: u32) -> Self {
        Self { station, bit: 0 }
    }

    /// Feeds one dot of this station's own chain: the toggle.
    fn observe(&mut self, dot: Dot) {
        assert_eq!(
            dot.station(),
            self.station,
            "a local machine sees only its own chain"
        );
        self.bit ^= 1;
    }
}

/// The parity fold is a station-local product fold in R-125's
/// coordination-free class. Two per-station toggle machines, each blind
/// to every foreign dot, compose to the global fold at every reachable
/// cut along every schedule of a cross-dependent interval: the XOR of
/// the local bits is the delivered count's parity, and the observation
/// set has two states. This is the same product-over-stations shape as
/// the deficit exhibit, so every property pinned for it below is a
/// property of the shipped coordination-free class, not of a fold the
/// class excludes.
#[test]
fn test_the_parity_fold_is_a_station_local_product() {
    let events = cross_dependent();
    let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
        .expect("the cross-dependent interval validates");

    for schedule in schedules_of(&history) {
        let mut locals = [
            ParityEvaluator::new(STATIONS[0]),
            ParityEvaluator::new(STATIONS[1]),
        ];
        let mut walk = history.walk();
        for &dot in &schedule {
            let _ = walk.deliver(dot).expect("a schedule step is deliverable");
            // Only the authoring station's machine observes the dot; the
            // other machine is not even notified.
            locals[usize::from(dot.station() == STATIONS[1])].observe(dot);
            let observed = locals[0].bit ^ locals[1].bit;
            assert!(observed <= 1, "the observation set has two states");
            assert_eq!(
                observed,
                parity(&walk.cut()),
                "the composed local bits are the global fold at every cut"
            );
        }
    }
}

/// Schedule invariance does not imply extension monotonicity, on one
/// interval. The parity fold is cut-invariant: across every schedule,
/// each reachable cut carries one value, which is the R-106
/// certificate's conclusion. Yet along every schedule the observation
/// flips in both directions, while the deficit fold's observation moves
/// only down its declared order on the same walks. Certificate A
/// ("same cut, different schedule") and certificate B ("different
/// cuts, one extends the other") are therefore orthogonal, and B is
/// never inferred from A.
#[test]
fn test_schedule_invariance_does_not_imply_extension_monotonicity() {
    let events = cross_dependent();
    let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
        .expect("the cross-dependent interval validates");
    let schedules = schedules_of(&history);
    assert!(schedules.len() > 1, "the interval has a genuine diamond");

    // Certificate A passes: one value per reachable cut, every schedule.
    let mut values: BTreeMap<[u64; 2], u64> = BTreeMap::new();
    for schedule in &schedules {
        let mut walk = history.walk();
        for &dot in schedule {
            let _ = walk.deliver(dot).expect("a schedule step is deliverable");
            let cut = walk.cut();
            let previous = values.insert(coordinates(&cut), parity(&cut));
            assert!(
                previous.is_none_or(|value| value == parity(&cut)),
                "one cut, any schedule, one value"
            );
        }
    }

    // Certificate B fails for parity: both directions occur on every
    // schedule. It holds for the deficit on the same walks: the
    // observation never moves against its declared order.
    for schedule in &schedules {
        let mut walk = history.walk();
        let mut flips: BTreeSet<(u64, u64)> = BTreeSet::new();
        let mut previous_parity = parity(&walk.cut());
        let mut previous_deficit = deficit(&walk.cut());
        for &dot in schedule {
            let _ = walk.deliver(dot).expect("a schedule step is deliverable");
            let cut = walk.cut();
            let _ = flips.insert((previous_parity, parity(&cut)));
            previous_parity = parity(&cut);
            let next_deficit = deficit(&cut);
            assert!(
                next_deficit[0] <= previous_deficit[0] && next_deficit[1] <= previous_deficit[1],
                "the deficit moves one way under extension"
            );
            previous_deficit = next_deficit;
        }
        assert!(flips.contains(&(0, 1)) && flips.contains(&(1, 0)));
    }
}

/// Whether the encoded relation on `{0, 1}` holds the ordered pair. The
/// bit for `(a, b)` is `a * 2 + b`.
const fn holds(relation: u8, a: u64, b: u64) -> bool {
    relation & (1 << (a * 2 + b)) != 0
}

/// No declared order makes the parity extension inflationary,
/// exhaustively. The witnessed one-event extensions require both
/// `0 <= 1` and `1 <= 0`. Of the sixteen relations on the two-point
/// observation set, exactly three are partial orders, each missing one
/// required pair on a witnessed step; the one reflexive relation
/// holding both pairs fails antisymmetry, so admitting it identifies
/// the two values and forgets the fold. This is the brief's
/// antisymmetry collapse, checked rather than argued: the parity fold
/// is outside every inflationary reading, not outside a chosen one.
#[test]
fn test_no_declared_order_makes_the_parity_extension_inflationary() {
    // The witnessed extension steps, from a real walk: each delivery
    // is a one-event ideal extension, and parity alternates.
    let events = cross_dependent();
    let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
        .expect("the cross-dependent interval validates");
    let mut required: BTreeSet<(u64, u64)> = BTreeSet::new();
    let mut walk = history.walk();
    let mut previous = parity(&walk.cut());
    for &dot in &history.normal_schedule() {
        let _ = walk.deliver(dot).expect("a schedule step is deliverable");
        let _ = required.insert((previous, parity(&walk.cut())));
        previous = parity(&walk.cut());
    }
    assert_eq!(required, BTreeSet::from([(0, 1), (1, 0)]));

    let reflexive = |relation: u8| holds(relation, 0, 0) && holds(relation, 1, 1);
    let antisymmetric = |relation: u8| !(holds(relation, 0, 1) && holds(relation, 1, 0));
    let transitive = |relation: u8| {
        [0u64, 1].iter().all(|&a| {
            [0u64, 1].iter().all(|&b| {
                [0u64, 1].iter().all(|&c| {
                    !(holds(relation, a, b) && holds(relation, b, c)) || holds(relation, a, c)
                })
            })
        })
    };

    let mut partial_orders = 0usize;
    for relation in 0..16u8 {
        if reflexive(relation) && antisymmetric(relation) && transitive(relation) {
            partial_orders += 1;
            assert!(
                required.iter().any(|&(a, b)| !holds(relation, a, b)),
                "every partial order refuses a witnessed step"
            );
        }
        if reflexive(relation) && holds(relation, 0, 1) && holds(relation, 1, 0) {
            // Inflationary over every witnessed step, and exactly there
            // antisymmetry fails: the values collapse.
            assert!(!antisymmetric(relation));
        }
    }
    assert_eq!(partial_orders, 3, "discrete, and one chain each way");
}

/// An irrevocable read at a reachable cut is refused at the model
/// boundary. The empty interval and the one-foreign-event interval are
/// both valid above bottom, and bottom is a reachable cut of both, so a
/// replica's knowledge at that cut is one object while the tips
/// disagree. Any answer at the shared cut that later knowledge may not
/// revise is therefore wrong on one of the two histories; this is the
/// reading the emptiness example attacks, and the only one. The
/// revisable read stays exact at every cut of both histories, which is
/// what replication-only evaluation promises.
#[test]
fn test_an_irrevocable_read_at_a_shared_reachable_cut_is_refused() {
    let none: [Event<u32>; 0] = [];
    let empty = CausalHistory::try_new(ClosedCut::bottom(), &none, BUDGET)
        .expect("the empty interval validates");
    let foreign = [event(1, 2, &[(2, 1)])];
    let occupied = CausalHistory::try_new(ClosedCut::bottom(), &foreign, BUDGET)
        .expect("the one-event interval validates");

    // One shared reachable cut: the replica's knowledge is one object.
    assert_eq!(empty.walk().cut(), occupied.walk().cut());
    // Two terminal verdicts: the histories disagree above it.
    assert!(empty.is_empty());
    assert!(!occupied.is_empty());
    assert_ne!(count(empty.tip()), count(occupied.tip()));
    // The revisable read is exact at every cut it is asked at.
    assert_eq!(count(&empty.walk().cut()), 0);
    assert_eq!(count(&occupied.walk().cut()), 0);
}

/// The monotone event count is no merge morphism, for any combine. The
/// count grows by exactly one at every delivery, so certificate B holds
/// under the numeric order. But a morphism's combine is a join, and a
/// join is idempotent: merging a cut with itself returns the cut, so
/// the combine must send `(1, 1)` to `1`, while the merge of the two
/// disjoint one-event cuts has count `2` and forces `(1, 1)` to `2`.
/// No candidate satisfies both, so certificate C fails while B holds:
/// C is never inferred from B. This is the size example from the
/// lattice-programming literature, landed on the shipped join.
#[test]
fn test_the_monotone_count_is_no_merge_morphism() {
    let concurrent = [event(1, 1, &[(1, 1)]), event(2, 2, &[(2, 1)])];
    let history = CausalHistory::try_new(ClosedCut::bottom(), &concurrent, BUDGET)
        .expect("the concurrent interval validates");

    // Certificate B: the count grows by one at every delivery.
    for schedule in schedules_of(&history) {
        let mut walk = history.walk();
        let mut previous = count(&walk.cut());
        for &dot in &schedule {
            let _ = walk.deliver(dot).expect("a schedule step is deliverable");
            assert_eq!(count(&walk.cut()), previous + 1);
            previous = count(&walk.cut());
        }
    }

    // Certificate C, refused for every combine at once: the two
    // one-event cuts carry equal counts, their merge counts both, and
    // the self-merge counts one, so one argument pair demands two
    // values.
    let mut first = history.walk();
    let _ = first
        .deliver(history.dots().next().expect("the interval is occupied"))
        .expect("an opener is deliverable");
    let mut second = history.walk();
    let _ = second
        .deliver(history.dots().nth(1).expect("the interval holds two dots"))
        .expect("an opener is deliverable");
    let (left, right) = (first.cut(), second.cut());

    assert_eq!(count(&left), 1);
    assert_eq!(count(&right), 1);
    assert_eq!(count(&left.merge(&right)), 2);
    assert_eq!(left.merge(&left), left, "the merge is idempotent");
    assert_eq!(count(&left.merge(&left)), 1);
}

/// The deficit fold is a merge morphism, over every reachable pair. The
/// observation of a join of cuts is the componentwise minimum of the
/// observations, and of a meet the maximum, for all reachable cut
/// pairs of the cross-dependent interval. R-123's pilot therefore
/// passes all three certificates: schedule invariance (R-106),
/// extension monotonicity (pinned above), and the morphism law, which
/// is what placed it in the lattice-morphism class and made R-125's
/// coordination-free realization compose. The hierarchy is strict and
/// executable: parity passes A alone, the count passes A and B, the
/// deficit passes A, B, and C.
#[test]
fn test_the_deficit_fold_is_a_merge_morphism() {
    let events = cross_dependent();
    let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
        .expect("the cross-dependent interval validates");

    let mut cuts: Vec<ClosedCut> = Vec::new();
    let mut seen: BTreeSet<[u64; 2]> = BTreeSet::new();
    for schedule in schedules_of(&history) {
        let mut walk = history.walk();
        if seen.insert(coordinates(&walk.cut())) {
            cuts.push(walk.cut());
        }
        for &dot in &schedule {
            let _ = walk.deliver(dot).expect("a schedule step is deliverable");
            if seen.insert(coordinates(&walk.cut())) {
                cuts.push(walk.cut());
            }
        }
    }
    assert!(cuts.len() > 4, "the reachable family is not a chain");

    for left in &cuts {
        for right in &cuts {
            let (ours, theirs) = (deficit(left), deficit(right));
            assert_eq!(
                deficit(&left.merge(right)),
                [ours[0].min(theirs[0]), ours[1].min(theirs[1])],
                "the join's observation is the observations' join"
            );
            assert_eq!(
                deficit(&left.meet(right)),
                [ours[0].max(theirs[0]), ours[1].max(theirs[1])],
                "the meet's observation is the observations' meet"
            );
        }
    }
}
