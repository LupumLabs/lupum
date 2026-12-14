//! The concatenation-context interface laws (S405, ruling R-123).
//!
//! R-122 requires a right-congruent coverage kernel. Extension-closed
//! contexts suffice. This suite binds that premise to interval
//! concatenation at a witnessed cut. Under R-95's caller-declared
//! shared-history premise, the unbounded family is closed. A foreign tail
//! can validate above the tip, but its union returns `UndominatedClaim`.
//! A fixed evidence budget is not closed; the graded kernel carries the
//! residual budget.
//!
//! The suite also pins the exact threshold-deficit interface, the fold
//! criterion modulo observation, the symmetry boundary, and the
//! exception meta-graph.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{
    CausalHistory, ClosedCut, Dot, Event, HistoryBudget, HistoryError, HistoryWalk,
};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// A budget above every exhibit's retained event count.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// The monitor exhibits' roster.
const STATIONS: [u32; 2] = [1, 2];

/// The per-station monitor threshold.
const THETA: [u64; 2] = [2, 2];

/// Builds an event fixture.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
    }
}

/// Builds one station-local chain over `start + 1..=start + length`.
fn chain(station: u32, start: u64, length: u64, rank_base: u64) -> Vec<Event<u32>> {
    (1..=length)
        .map(|step| event(rank_base + step, station, &[(station, start + step)], 0))
        .collect()
}

/// Two independent per-station chains above bottom: tip `(first, second)`.
fn two_chain_events(first: u64, second: u64) -> Vec<Event<u32>> {
    let mut events = chain(STATIONS[0], 0, first, 100);
    events.extend(chain(STATIONS[1], 0, second, 200));
    events
}

/// One scripted two-station run: each step authors one event on the
/// chosen station, first merging the other station's knowledge when the
/// script says so, so generated intervals carry genuine cross-station
/// dependence and are valid by construction.
fn scripted_events(script: &[(bool, bool)]) -> Vec<Event<u32>> {
    let mut counters = [0u64; 2];
    let mut knowledge = [vv(&[]), vv(&[])];
    let mut events = Vec::new();
    let mut rank = 0u64;
    for &(second, sync) in script {
        let author = usize::from(second);
        if sync {
            knowledge[author] = knowledge[author].merge(&knowledge[1 - author]);
        }
        counters[author] += 1;
        knowledge[author].observe(STATIONS[author], counters[author]);
        rank += 1;
        events.push(Event {
            stamp: Kairos::new(rank, 0, STATIONS[author], 0u16),
            deps: knowledge[author].clone(),
            payload: 0,
        });
    }
    events
}

/// The tip in roster coordinates.
fn tip_coordinates<T>(history: &CausalHistory<'_, T>) -> [u64; 2] {
    [
        history.tip().as_vector().get(STATIONS[0]),
        history.tip().as_vector().get(STATIONS[1]),
    ]
}

/// Every reachable cut of the interval in roster coordinates, by
/// exhaustive walk descent.
fn collect_cuts<T: Clone>(walk: &HistoryWalk<'_, '_, T>, cuts: &mut BTreeSet<[u64; 2]>) {
    let position = walk.cut();
    let _ = cuts.insert([
        position.as_vector().get(STATIONS[0]),
        position.as_vector().get(STATIONS[1]),
    ]);
    let frontier: Vec<Dot> = walk.frontier().collect();
    for dot in frontier {
        let mut next = walk.clone();
        let _ = next.deliver(dot).expect("a frontier step is deliverable");
        collect_cuts(&next, cuts);
    }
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

/// The payload words of every schedule of the interval: the raw fold.
fn schedule_words(history: &CausalHistory<'_, u32>) -> BTreeSet<Vec<u32>> {
    let mut schedules = Vec::new();
    collect_schedules(&history.walk(), &mut Vec::new(), &mut schedules);
    schedules
        .iter()
        .map(|schedule| {
            schedule
                .iter()
                .map(|&dot| {
                    history
                        .event_of(dot)
                        .expect("a schedule step is retained")
                        .payload
                })
                .collect()
        })
        .collect()
}

/// One schedule word beside another: concatenation through the fixed cut.
fn joined(prefix: &[u32], suffix: &[u32]) -> Vec<u32> {
    let mut word = prefix.to_vec();
    word.extend_from_slice(suffix);
    word
}

mod congruence;
mod deficit;
mod fold;
mod order;
mod symmetry;
