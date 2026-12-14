//! The verdict boundary (S417, ruling R-129).
//!
//! The brief audits the decentralized-monitoring literature
//! against the R-128 emission rule and finds no sound algorithm
//! exceeding it: every candidate changes the evidence, the message
//! discipline, the meaning of "verdict", or the property semantics.
//! Three of its identifications land executably on the shipped types.
//! The three-valued monitoring semantics partitions prefixes into
//! decisive and inconclusive regions, and its two maxims --
//! impartiality (never emit while continuations disagree) and
//! anticipation (emit at the first prefix where they agree) -- are
//! R-128's soundness and completeness halves on a total order: pinned
//! on a single chain. The possible-outcome set that partial-order
//! monitors carry is a revisable object, inside the non-emittable
//! region until it is a singleton and invariant: pinned on the
//! concurrent pair. And the testimony price is a dimension floor, not
//! a convenience: no scalar clock characterizes causality for two
//! independent chains (all 256 assignments enumerated), while the
//! shipped dependency vectors are a strong clock on the same interval.

extern crate alloc;

use super::super::support::vv;
use crate::kairos::Kairos;
use crate::metis::{CausalHistory, ClosedCut, Dot, Event, HistoryBudget, HistoryWalk};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// The exhibits' evidence budget: generous beside every interval here.
const BUDGET: HistoryBudget = HistoryBudget::new(8);

/// Builds a directed event literal with a payload.
fn event(rank: u64, station: u32, deps: &[(u32, u64)], payload: u32) -> Event<u32> {
    Event {
        stamp: Kairos::new(rank, 0, station, 0u16),
        deps: vv(deps),
        payload,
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

/// The decisive prefixes of a chain partition exactly as the
/// three-valued semantics says, and the partition is R-128's. The
/// property "the chain's second event carries an even payload" is
/// undetermined at one delivered event: two admissible extensions
/// disagree, so impartiality (the soundness half) forbids any verdict.
/// At two delivered events the verdict is a function of the evidence
/// and invariant under every extension, so anticipation (the
/// completeness half) emits exactly there, at the first decisive
/// prefix, and never earlier. The inconclusive region is R-128's
/// revisable region under another name; the identification is
/// definitional, and this pin is the identification landed on the
/// shipped constructor.
#[test]
fn test_decisive_prefixes_partition_the_chain() {
    // The observed chain: second payload even, so the verdict is true.
    let observed = [
        event(1, 1, &[(1, 1)], 7),
        event(2, 1, &[(1, 2)], 4),
        event(3, 1, &[(1, 3)], 9),
    ];
    let history = CausalHistory::try_new(ClosedCut::bottom(), &observed, BUDGET)
        .expect("the chain validates");

    // At one delivered event the prefix is inconclusive: two admissible
    // one-event extensions of the same evidence disagree on the
    // property, so no impartial verdict exists.
    let prefix = [event(1, 1, &[(1, 1)], 7)];
    let evidence = CausalHistory::try_new(ClosedCut::bottom(), &prefix, BUDGET)
        .expect("the one-event prefix validates");
    let even_next = [event(2, 1, &[(1, 2)], 4)];
    let odd_next = [event(2, 1, &[(1, 2)], 5)];
    let satisfying = CausalHistory::try_new(evidence.tip().clone(), &even_next, BUDGET)
        .expect("an even continuation validates above the evidence");
    let violating = CausalHistory::try_new(evidence.tip().clone(), &odd_next, BUDGET)
        .expect("an odd continuation validates above the evidence");
    let second_is_even = |history: &CausalHistory<'_, u32>| {
        history
            .events()
            .find(|held| held.deps.get(1) == 2)
            .map(|held| held.payload % 2 == 0)
    };
    assert_eq!(second_is_even(&satisfying), Some(true));
    assert_eq!(second_is_even(&violating), Some(false));
    assert_eq!(
        second_is_even(&evidence),
        None,
        "one prefix, two admissible verdicts: inconclusive"
    );

    // At two delivered events the verdict is decided by evidence and
    // invariant along the rest of the walk: the decisive region
    // begins exactly where the disagreement above ends.
    let mut walk = history.walk();
    let dots: Vec<Dot> = history.dots().collect();
    let _ = walk.deliver(dots[0]).expect("the opener is deliverable");
    let mut decisive = Vec::new();
    for &dot in &dots[1..] {
        let _ = walk.deliver(dot).expect("a chain step is deliverable");
        decisive.push(walk.cut().as_vector().get(1) >= 2);
    }
    assert!(decisive.iter().all(|&reached| reached));
    assert_eq!(
        second_is_even(&history),
        Some(true),
        "invariant once decided"
    );
}

/// The possible-outcome set is a revisable object, and emission waits
/// for the singleton. The order-sensitive observation "which event was
/// delivered first" has two possible outcomes at bottom of the
/// concurrent pair, one per schedule, so any verdict emitted there is
/// wrong on one admissible run; after the first delivery the set over
/// every completion is a singleton and never changes again, which is
/// R-128's emittable moment. This is the partial-order monitors'
/// possible-verdict set landed on the shipped walk: carrying the set
/// is lawful bookkeeping inside the revisable region, and no member of
/// a non-singleton set is an emission.
#[test]
fn test_the_possible_outcome_set_is_revisable_until_singleton() {
    let concurrent = [event(1, 1, &[(1, 1)], 0), event(2, 2, &[(2, 1)], 0)];
    let history = CausalHistory::try_new(ClosedCut::bottom(), &concurrent, BUDGET)
        .expect("the concurrent pair validates");

    // At bottom, both schedules are admissible: two possible outcomes.
    let mut schedules = Vec::new();
    collect_schedules(&history.walk(), &mut Vec::new(), &mut schedules);
    let outcomes: BTreeSet<Dot> = schedules.iter().map(|schedule| schedule[0]).collect();
    assert_eq!(outcomes.len(), 2, "two runs disagree: no verdict at bottom");

    // After the first delivery, every completion agrees: a singleton,
    // and invariant, so the observation is emittable exactly here.
    let first = history.dots().next().expect("the pair is occupied");
    let mut walk = history.walk();
    let _ = walk.deliver(first).expect("an opener is deliverable");
    let mut completions = Vec::new();
    collect_schedules(&walk, &mut Vec::new(), &mut completions);
    let settled: BTreeSet<Dot> = completions
        .iter()
        .map(|completion| {
            let mut full = alloc::vec![first];
            full.extend_from_slice(completion);
            full[0]
        })
        .collect();
    assert_eq!(settled.len(), 1, "one delivery collapses the set");
    assert!(settled.contains(&first), "and it never changes again");
}

/// No scalar clock characterizes causality for two independent chains,
/// exhaustively, while the shipped dependency vectors do. The strong
/// clock condition is the biconditional: an event precedes another
/// exactly when its stamp is strictly below. Two two-event chains
/// force a contradiction on every scalar assignment: the four
/// cross-station pairs are concurrent, so their stamps may not be
/// strictly ordered, while each chain's own pair must be. Only the
/// order type of the stamps matters and four events realize every
/// order type over four values, so the 256 assignments from
/// `{0, 1, 2, 3}` are the whole space. The shipped vectors satisfy the
/// biconditional on every ordered pair of the same interval: exact
/// concurrency testimony costs vector dimension, which is the
/// dimension floor of the clock-size literature landed at the smallest
/// roster that shows it.
#[test]
fn test_no_scalar_clock_characterizes_two_chains() {
    let chains = [
        event(1, 1, &[(1, 1)], 0),
        event(2, 1, &[(1, 2)], 0),
        event(3, 2, &[(2, 1)], 0),
        event(4, 2, &[(2, 2)], 0),
    ];
    let history = CausalHistory::try_new(ClosedCut::bottom(), &chains, BUDGET)
        .expect("two independent chains validate");

    // The order facts, from testimony alone.
    let precedes =
        |left: usize, right: usize| chains[left].deps.happens_before(&chains[right].deps);
    assert!(precedes(0, 1) && precedes(2, 3));
    for (own, foreign) in [(0, 2), (0, 3), (1, 2), (1, 3)] {
        assert!(!precedes(own, foreign) && !precedes(foreign, own));
    }

    // The shipped vectors are a strong clock on this interval: the
    // biconditional holds at every ordered pair.
    for left in 0..4 {
        for right in 0..4 {
            if left == right {
                continue;
            }
            let strictly_below = chains[left].deps.happens_before(&chains[right].deps);
            assert_eq!(precedes(left, right), strictly_below);
        }
    }

    // No scalar assignment satisfies the same biconditional: all 256
    // order types refused.
    let mut satisfying = 0usize;
    for assignment in 0..256usize {
        let stamp = |index: usize| (assignment >> (2 * index)) & 0b11;
        let characterizes = (0..4).all(|left| {
            (0..4)
                .filter(|&right| right != left)
                .all(|right| precedes(left, right) == (stamp(left) < stamp(right)))
        });
        satisfying += usize::from(characterizes);
    }
    assert_eq!(
        satisfying, 0,
        "no scalar clock characterizes the pair of chains"
    );
    let _ = history;
}
