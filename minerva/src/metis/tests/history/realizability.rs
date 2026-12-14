//! The distributed-realizability boundary (S407, ruling R-125).
//!
//! The brief answers the Zielonka question for the station-chain
//! presentation. Classical trace theory starts from one fixed finite
//! distributed alphabet: a label relation, declared once, that every
//! admissible interval must obey. The crate's independence is an
//! occurrence relation, re-derived from each interval's testimony. The
//! pins below inscribe the boundary as exact deductions on the shipped
//! type: no fixed owner alphabet presents every valid interval as a
//! trace, no assignment of roster domains presents the crossing-receive
//! interval (checked exhaustively, so the escape is synchronization
//! structure beyond the roster), the reachable-commutation certificate
//! is interval-scoped where the classical premise is alphabet-scoped,
//! and a station-local fold realizes distributively today, with no
//! coordination, because its quotient is a product over stations. The
//! theorem-level transfer (state bounds, the construction menu) stays
//! outside the tree until its loci are verified at source.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget, HistoryWalk};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// The exhibits' evidence budget: generous beside every interval here.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// Builds a directed event literal.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// Whether the first event's testimony strictly precedes the second's.
fn precedes(left: &Event<u32>, right: &Event<u32>) -> bool {
    left.deps.happens_before(&right.deps)
}

/// Whether two events are concurrent by testimony alone.
fn concurrent(left: &Event<u32>, right: &Event<u32>) -> bool {
    !precedes(left, right) && !precedes(right, left)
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

/// The two classical trace-poset conditions for one two-event interval
/// whose events carry classes with a declared label relation: dependent
/// labels force comparable occurrences, and an immediate order edge
/// forces dependent labels. For a two-event interval the cover is the
/// order, so the conditions reduce to one equation.
fn trace_conditions_hold(occurrences_ordered: bool, labels_dependent: bool) -> bool {
    let dependent_implies_comparable = !labels_dependent || occurrences_ordered;
    let edge_implies_dependent = !occurrences_ordered || labels_dependent;
    dependent_implies_comparable && edge_implies_dependent
}

/// No fixed owner alphabet presents every valid interval as a trace. The
/// same cross-station class pair is an immediate causal edge in one valid
/// interval and concurrent in another, so each declared verdict for the
/// pair violates one classical condition on one interval: independence
/// breaks the edge condition on the ordered interval, dependence breaks
/// the comparability condition on the concurrent one. The crate's
/// independence is an occurrence relation; Zielonka's is a label
/// relation. This is the brief's two-process dichotomy, landed on the
/// shipped type.
#[test]
fn test_no_fixed_owner_alphabet_presents_both_intervals() {
    let ordered = [event(1, 1, &[(1, 1)], 0), event(2, 2, &[(1, 1), (2, 1)], 0)];
    let concurrent_pair = [event(1, 1, &[(1, 1)], 0), event(2, 2, &[(2, 1)], 0)];
    let _ = CausalHistory::try_new(ClosedCut::bottom(), &ordered, BUDGET)
        .expect("the ordered interval validates");
    let _ = CausalHistory::try_new(ClosedCut::bottom(), &concurrent_pair, BUDGET)
        .expect("the concurrent interval validates");

    assert!(precedes(&ordered[0], &ordered[1]));
    assert!(concurrent(&concurrent_pair[0], &concurrent_pair[1]));

    for labels_dependent in [false, true] {
        let holds_on_ordered = trace_conditions_hold(true, labels_dependent);
        let holds_on_concurrent = trace_conditions_hold(false, labels_dependent);
        assert!(
            holds_on_ordered != holds_on_concurrent,
            "each fixed verdict fails exactly one interval"
        );
    }
}

/// No assignment of roster domains presents the crossing interval as a
/// trace, exhaustively. Take the crossing-receive interval: two openers,
/// then each station merges the other's opener while authoring its own
/// second event. Its four events fall in four distinct classes under any
/// classifier at least as fine as author-plus-sources, so a domain
/// assignment is one nonempty station subset per event, and the roster
/// offers three. All eighty-one assignments are enumerated; every one
/// violates a trace-poset condition on this single interval. The forced
/// shape explains why: the concurrent openers need disjoint domains,
/// each receive is an immediate effect of both openers and so needs a
/// domain meeting both sides of that partition, hence the full roster;
/// and then the two receives share a domain while lying concurrent. The
/// escape is auxiliary synchronization structure beyond the roster ---
/// channels or transport reified as processes of their own --- which is
/// precisely the architectural premise the log presentation does not
/// carry: static factorization must be enforced, never derived.
#[test]
fn test_no_roster_domain_assignment_presents_the_crossing_interval() {
    // Crossing receives: neither station knows the other's merge.
    let crossing = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 2, &[(2, 1)], 0),
        event(3, 1, &[(1, 2), (2, 1)], 0),
        event(4, 2, &[(1, 1), (2, 2)], 0),
    ];
    let _ = CausalHistory::try_new(ClosedCut::bottom(), &crossing, BUDGET)
        .expect("the crossing interval validates");
    assert!(concurrent(&crossing[2], &crossing[3]));

    // The interval's order facts, from testimony alone: `order[i][j]`
    // says event `i` strictly precedes event `j`.
    let order: Vec<Vec<bool>> = (0..4)
        .map(|i| {
            (0..4)
                .map(|j| i != j && precedes(&crossing[i], &crossing[j]))
                .collect()
        })
        .collect();
    // An immediate edge is a strict precedence with no event between.
    let immediate = |i: usize, j: usize| {
        order[i][j] && !(0..4).any(|k| k != i && k != j && order[i][k] && order[k][j])
    };

    // Every function from the four events to the three nonempty station
    // subsets, encoded per event as `{1}`, `{2}`, or `{1, 2}`.
    let domains: [BTreeSet<u32>; 3] = [
        BTreeSet::from([1]),
        BTreeSet::from([2]),
        BTreeSet::from([1, 2]),
    ];
    let mut satisfying = 0usize;
    for assignment in 0..81usize {
        let chosen: Vec<&BTreeSet<u32>> = (0..4u32)
            .map(|slot| &domains[(assignment / 3usize.pow(slot)) % 3])
            .collect();
        let dependent = |i: usize, j: usize| !chosen[i].is_disjoint(chosen[j]);
        let comparable = |i: usize, j: usize| order[i][j] || order[j][i];
        let presents = (0..4).all(|i| {
            (0..4).filter(|&j| j != i).all(|j| {
                let dependent_implies_comparable = !dependent(i, j) || comparable(i, j);
                let edge_implies_dependent = !immediate(i, j) || dependent(i, j);
                dependent_implies_comparable && edge_implies_dependent
            })
        });
        satisfying += usize::from(presents);
    }
    assert_eq!(satisfying, 0, "no roster domain assignment presents it");
}

/// The payload word after one schedule: the order-sensitive raw fold.
fn word_along(history: &CausalHistory<'_, u32>, schedule: &[Dot]) -> Vec<u32> {
    schedule
        .iter()
        .map(|&dot| {
            history
                .event_of(dot)
                .expect("a schedule step is retained")
                .payload
        })
        .collect()
}

/// The reachable-commutation certificate is interval-scoped where the
/// classical premise is alphabet-scoped. The order-sensitive word fold
/// passes the certificate vacuously on the ordered interval, whose walk
/// never enables a swap, and fails it on the concurrent interval over the
/// same class pair. A per-interval pass therefore proves per-interval cut
/// invariance (R-106) and nothing across the alphabet's other intervals;
/// the classical diamond premise quantifies over every trace of the fixed
/// alphabet at once. This is the brief's under-testing caveat, made
/// exact.
#[test]
fn test_the_certificate_is_interval_scoped() {
    let ordered = [
        event(1, 1, &[(1, 1)], 10),
        event(2, 2, &[(1, 1), (2, 1)], 20),
    ];
    let concurrent_pair = [event(1, 1, &[(1, 1)], 10), event(2, 2, &[(2, 1)], 20)];

    let ordered_history = CausalHistory::try_new(ClosedCut::bottom(), &ordered, BUDGET)
        .expect("the ordered interval validates");
    let concurrent_history = CausalHistory::try_new(ClosedCut::bottom(), &concurrent_pair, BUDGET)
        .expect("the concurrent interval validates");

    let ordered_schedules = schedules_of(&ordered_history);
    let ordered_words: BTreeSet<Vec<u32>> = ordered_schedules
        .iter()
        .map(|schedule| word_along(&ordered_history, schedule))
        .collect();
    let concurrent_words: BTreeSet<Vec<u32>> = schedules_of(&concurrent_history)
        .iter()
        .map(|schedule| word_along(&concurrent_history, schedule))
        .collect();

    // The ordered walk never enables a swap: every frontier is a point.
    let mut walk = ordered_history.walk();
    loop {
        let frontier: Vec<Dot> = walk.frontier().collect();
        assert!(frontier.len() <= 1, "no diamond is ever enabled");
        match frontier.first() {
            Some(&dot) => {
                let _ = walk.deliver(dot).expect("a frontier step is deliverable");
            }
            None => break,
        }
    }

    // One schedule, one word: the certificate has no enabled diamond to
    // check and passes; the fold is order-sensitive all the same.
    assert_eq!(ordered_schedules.len(), 1);
    assert_eq!(ordered_words.len(), 1);
    // The same fold, the same class pair, one enabled diamond: two words.
    assert_eq!(concurrent_words.len(), 2);
}

/// One per-station evaluator: a local machine that sees only the dots
/// its own station authored, in their delivery order, and holds one
/// word of state. It never observes the other station's dots, the
/// interval's cross-edges, or any global object.
struct StationEvaluator {
    station: u32,
    count: u64,
}

impl StationEvaluator {
    const fn new(station: u32) -> Self {
        Self { station, count: 0 }
    }

    /// Feeds one dot of this station's own chain.
    fn observe(&mut self, dot: Dot) {
        assert_eq!(
            dot.station(),
            self.station,
            "a local machine sees only its own chain"
        );
        self.count += 1;
    }

    /// The local deficit read, from local state alone.
    const fn deficit(&self, theta: u64) -> u64 {
        theta.saturating_sub(self.count)
    }
}

/// A station-local fold realizes distributively today. The threshold
/// deficit (R-123's pilot interface) reads only each station's own
/// coordinate, so its quotient is a product over stations: two
/// per-station evaluators, each blind to every foreign dot, compose to
/// the global fold at every reachable cut of a cross-dependent
/// interval, along every schedule, and their terminal reads equal the
/// global deficits. Cross-station testimony narrows the schedule
/// family; it never enters the fold. This is the locally-decomposable
/// case: coordination-free per-replica evaluation with no alphabet
/// premise at all.
#[test]
fn test_a_station_local_fold_realizes_distributively() {
    const STATIONS: [u32; 2] = [1, 2];
    const THETA: [u64; 2] = [2, 2];

    // Cross-dependent: station 2's closer merges station 1's opener.
    let events = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 2, &[(2, 1)], 0),
        event(3, 2, &[(1, 1), (2, 2)], 0),
        event(4, 1, &[(1, 2)], 0),
    ];
    let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
        .expect("the cross-dependent interval validates");

    for schedule in schedules_of(&history) {
        let mut locals = [
            StationEvaluator::new(STATIONS[0]),
            StationEvaluator::new(STATIONS[1]),
        ];
        let mut global = [0u64; 2];
        for &dot in &schedule {
            let author = usize::from(dot.station() == STATIONS[1]);
            global[author] += 1;
            // Only the authoring station's machine observes the dot; the
            // other machine is not even notified.
            locals[author].observe(dot);
            // At every reachable cut the composed local states equal the
            // global fold: the quotient is a product over stations.
            assert_eq!([locals[0].count, locals[1].count], global);
        }
        // The terminal reads, each from one station's state alone.
        assert_eq!(locals[0].deficit(THETA[0]), 0);
        assert_eq!(locals[1].deficit(THETA[1]), 0);
        assert_eq!(
            [
                THETA[0].saturating_sub(global[0]),
                THETA[1].saturating_sub(global[1])
            ],
            [locals[0].deficit(THETA[0]), locals[1].deficit(THETA[1])],
            "the global fold equals the composed local reads"
        );
    }
}
