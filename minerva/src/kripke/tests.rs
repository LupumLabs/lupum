extern crate alloc;

use core::convert::Infallible;

use core::cell::Cell;

use proptest::prelude::*;

use super::{
    AnyTerminal, Final, Limits, Model, NoTerminal, Outcome, Resource, Statistics, Stop, Successor,
    Terminated, Trace, TraceStep, check_with,
};

const ROOM: Limits = Limits {
    states: 32,
    edges: 128,
    work: 10_000,
    trace_links: 31,
};

struct Graph<'a> {
    roots: &'a [u8],
    edges: &'a [(u8, u8, u8)],
}

impl Model for Graph<'_> {
    type State = u8;
    type Action = u8;
    type Error = Infallible;

    fn initial(&self, index: usize) -> Result<Option<u8>, Infallible> {
        Ok(self.roots.get(index).copied())
    }

    fn successor(&self, state: &u8, index: usize) -> Result<Successor<u8, u8>, Infallible> {
        Ok(self
            .edges
            .get(index)
            .map_or(Successor::End, |&(source, action, target)| {
                if source == *state {
                    Successor::Step {
                        action,
                        state: target,
                    }
                } else {
                    Successor::Disabled
                }
            }))
    }
}

/// Accepts the terminal states whose bit is set; refuses the others with their value.
struct FinalSet(u8);

impl Final<u8> for FinalSet {
    type Refusal = u8;

    fn accepts(&self, state: &u8) -> Result<(), u8> {
        if (self.0 >> state) & 1 == 1 {
            Ok(())
        } else {
            Err(*state)
        }
    }
}

fn replay(graph: &Graph<'_>, trace: &Trace<u8, u8>) {
    assert!(graph.roots.contains(trace.initial()));
    let mut source = *trace.initial();
    for step in trace.steps() {
        assert!(graph.edges.contains(&(source, step.action, step.state)));
        source = step.state;
    }
    assert_eq!(source, *trace.last());
}

#[test]
fn every_three_state_graph_agrees_with_independent_reachability() {
    // The oracle closes a Boolean adjacency matrix, independently of BFS,
    // discovery parents, slot enumeration, and resource accounting.
    for mask in 0_u16..512 {
        let mut edges = super::Vec::new();
        let mut reach = [[false; 3]; 3];
        for (s, row) in reach.iter_mut().enumerate() {
            row[s] = true;
            for (t, cell) in row.iter_mut().enumerate() {
                if mask & (1 << (s * 3 + t)) != 0 {
                    *cell = true;
                    edges.push((u8::try_from(s).unwrap(), 0, u8::try_from(t).unwrap()));
                }
            }
        }
        for k in 0..3 {
            for s in 0..3 {
                for t in 0..3 {
                    reach[s][t] |= reach[s][k] && reach[k][t];
                }
            }
        }
        for roots_mask in 0_u8..8 {
            let roots: super::Vec<_> = (0..3).filter(|s| roots_mask & (1 << s) != 0).collect();
            let graph = Graph {
                roots: &roots,
                edges: &edges,
            };
            let reachable = |s: u8| roots.iter().any(|&r| reach[usize::from(r)][usize::from(s)]);
            let terminal = |s: u8| !edges.iter().any(|&(src, _, _)| src == s);
            for accepted in 0_u8..8 {
                let stuck = |s: u8| reachable(s) && terminal(s) && (accepted >> s) & 1 == 0;
                for bad in 0..4 {
                    let violated = bad < 3 && reachable(bad);
                    match check_with(
                        &graph,
                        &FinalSet(accepted),
                        ROOM,
                        |s| if *s == bad { Err(bad) } else { Ok(()) },
                        || false,
                    ) {
                        Outcome::Complete(stats) => {
                            assert!(!violated && !(0..3).any(stuck));
                            assert_eq!(stats.states, (0..3).filter(|&s| reachable(s)).count());
                            assert_eq!(
                                stats.edges,
                                edges.iter().filter(|&&(s, _, _)| reachable(s)).count()
                            );
                            assert_eq!(stats.expanded, stats.states);
                            assert_eq!(
                                stats.terminals,
                                (0..3).filter(|&s| reachable(s) && terminal(s)).count()
                            );
                        }
                        Outcome::Violation {
                            violation, trace, ..
                        } => {
                            assert!(violated);
                            assert_eq!(violation, bad);
                            assert_eq!(*trace.last(), bad);
                            replay(&graph, &trace);
                            let shortest = if roots.contains(&bad) {
                                0
                            } else if edges
                                .iter()
                                .any(|&(s, _, t)| roots.contains(&s) && t == bad)
                            {
                                1
                            } else {
                                2
                            };
                            assert_eq!(trace.steps().len(), shortest);
                        }
                        Outcome::Stuck { refusal, trace, .. } => {
                            assert!(stuck(*trace.last()));
                            assert_eq!(refusal, *trace.last());
                            replay(&graph, &trace);
                        }
                        result @ Outcome::Incomplete { .. } => panic!("unexpected {result:?}"),
                    }
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn terminal_verdict_matches_brute_force(
        size in 1_u8..=6,
        raw_edges in prop::collection::vec((0_u8..8, 0_u8..3, 0_u8..6), 0..16),
        raw_roots in prop::collection::vec(0_u8..6, 0..4),
        accepted in 0_u8..64,
    ) {
        // Sources at or above `size` are never states, so their slots stay disabled.
        let edges: super::Vec<_> = raw_edges.iter().map(|&(s, a, t)| (s, a, t % size)).collect();
        let roots: super::Vec<_> = raw_roots.iter().map(|&r| r % size).collect();
        let n = usize::from(size);
        let mut reach = [[false; 6]; 6];
        for (s, row) in reach.iter_mut().enumerate().take(n) {
            row[s] = true;
        }
        for &(s, _, t) in &edges {
            if s < size {
                reach[usize::from(s)][usize::from(t)] = true;
            }
        }
        for k in 0..n {
            for s in 0..n {
                for t in 0..n {
                    reach[s][t] |= reach[s][k] && reach[k][t];
                }
            }
        }
        let reachable = |s: u8| roots.iter().any(|&r| reach[usize::from(r)][usize::from(s)]);
        let terminal = |s: u8| !edges.iter().any(|&(src, _, _)| src == s);
        let stuck = |s: u8| reachable(s) && terminal(s) && (accepted >> s) & 1 == 0;
        let graph = Graph { roots: &roots, edges: &edges };
        match check_with(&graph, &FinalSet(accepted), ROOM, |_| Ok::<_, ()>(()), || false) {
            Outcome::Complete(stats) => {
                prop_assert!(!(0..size).any(stuck));
                prop_assert_eq!(stats.states, (0..size).filter(|&s| reachable(s)).count());
                prop_assert_eq!(stats.expanded, stats.states);
                prop_assert_eq!(
                    stats.terminals,
                    (0..size).filter(|&s| reachable(s) && terminal(s)).count()
                );
            }
            Outcome::Stuck { refusal, trace, .. } => {
                prop_assert!(stuck(*trace.last()));
                prop_assert_eq!(refusal, *trace.last());
                replay(&graph, &trace);
            }
            result => prop_assert!(false, "unexpected {:?}", result),
        }
    }
}

#[test]
fn stuck_root_has_empty_trace() {
    let graph = Graph {
        roots: &[0, 0],
        edges: &[],
    };
    let Outcome::Stuck {
        refusal,
        trace,
        statistics,
    } = check_with(&graph, &NoTerminal, ROOM, |_| Ok::<_, ()>(()), || false)
    else {
        panic!("a terminal root must be stuck")
    };
    assert_eq!(refusal, Terminated);
    assert_eq!(*trace.initial(), 0);
    assert_eq!(trace.steps(), []);
    assert_eq!(
        (statistics.states, statistics.expanded, statistics.terminals),
        (1, 1, 1)
    );
}

#[test]
fn self_loop_is_not_stuck() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 0, 0)],
    };
    assert!(matches!(
        check_with(&graph, &NoTerminal, ROOM, |_| Ok::<_, ()>(()), || false),
        Outcome::Complete(stats) if stats.expanded == 1 && stats.terminals == 0
    ));
}

#[test]
fn infinite_disabled_row_never_reports_stuck() {
    let Outcome::Incomplete { reason, statistics } = check_with(
        &Unfinished {
            initial_forever: false,
            error: false,
        },
        &NoTerminal,
        ROOM,
        |()| Ok::<_, ()>(()),
        || false,
    ) else {
        panic!("an endless disabled row must stay incomplete")
    };
    assert_eq!(reason, Stop::Budget(Resource::Work));
    assert_eq!((statistics.expanded, statistics.terminals), (0, 0));
}

#[test]
fn every_work_cut_before_stuck_is_incomplete() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 1, 1)],
    };
    let run = |limits| check_with(&graph, &NoTerminal, limits, |_| Ok::<_, ()>(()), || false);
    let Outcome::Stuck { statistics, .. } = run(ROOM) else {
        panic!("expected a stuck state")
    };
    for work in 0..statistics.work {
        assert!(matches!(
            run(Limits { work, ..ROOM }),
            Outcome::Incomplete {
                reason: Stop::Budget(Resource::Work),
                ..
            }
        ));
    }
    assert!(matches!(
        run(Limits {
            work: statistics.work,
            ..ROOM
        }),
        Outcome::Stuck { .. }
    ));
}

/// Refuses every terminal state and records the cancellation probes made before it.
struct Witness<'a> {
    probes: &'a Cell<usize>,
    seen: &'a Cell<Option<usize>>,
}

impl Final<u8> for Witness<'_> {
    type Refusal = u8;

    fn accepts(&self, state: &u8) -> Result<(), u8> {
        assert!(self.seen.replace(Some(self.probes.get())).is_none());
        Err(*state)
    }
}

#[test]
fn cancellation_at_every_checkpoint_including_acceptance() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 1, 1)],
    };
    let probes = Cell::new(0);
    let seen = Cell::new(None);
    let run = |cut: usize| {
        probes.set(0);
        seen.set(None);
        let witness = Witness {
            probes: &probes,
            seen: &seen,
        };
        check_with(
            &graph,
            &witness,
            ROOM,
            |_| Ok::<_, ()>(()),
            || {
                probes.set(probes.get() + 1);
                probes.get() > cut
            },
        )
    };
    let Outcome::Stuck { statistics, .. } = run(usize::MAX) else {
        panic!("expected a stuck state")
    };
    // The acceptance call follows its own checkpoint; trace extraction follows it.
    // Nine units reach the terminal row's end marker, the tenth is its acceptance,
    // and four more count and extract the one-step trace.
    let acceptance = seen.get().expect("the terminal state was tested");
    assert_eq!((acceptance, statistics.work), (10, 14));
    for cut in 0..statistics.work {
        assert!(
            matches!(run(cut), Outcome::Incomplete { reason: Stop::Cancelled, statistics }
            if statistics.work == cut)
        );
        assert_eq!(seen.get().is_some(), cut >= acceptance);
    }
    // A stop at the acceptance checkpoint follows the count of the terminal row.
    let Outcome::Incomplete { statistics, .. } = run(acceptance - 1) else {
        panic!("expected a stop at the acceptance checkpoint")
    };
    assert_eq!((statistics.expanded, statistics.terminals), (2, 1));
}

#[test]
fn stuck_trace_replays_to_a_terminal_state() {
    // State 1 is a final terminal; state 3 is a terminal that is not final.
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 1, 1), (0, 2, 2), (2, 3, 3)],
    };
    let Outcome::Stuck {
        refusal,
        trace,
        statistics,
    } = check_with(
        &graph,
        &FinalSet(0b0010),
        ROOM,
        |_| Ok::<_, ()>(()),
        || false,
    )
    else {
        panic!("expected a stuck state")
    };
    replay(&graph, &trace);
    assert_eq!((refusal, *trace.last()), (3, 3));
    assert_eq!(
        trace
            .steps()
            .iter()
            .map(|step| (step.action, step.state))
            .collect::<super::Vec<_>>(),
        [(2, 2), (3, 3)]
    );
    assert!(!graph.edges.iter().any(|&(source, _, _)| source == 3));
    assert_eq!(statistics.terminals, 2);
}

#[test]
fn first_counterexample_wins_when_the_violation_comes_first() {
    // Row 0 discovers terminal state 1, then violating state 2. The violation is
    // found at discovery, before row 1 settles, so stuck state 1 is not reported.
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 0, 1), (0, 1, 2)],
    };
    let outcome = check_with(
        &graph,
        &NoTerminal,
        ROOM,
        |s| if *s == 2 { Err(*s) } else { Ok(()) },
        || false,
    );
    let Outcome::Violation {
        violation,
        trace,
        statistics,
    } = outcome
    else {
        panic!("expected the violation, found {outcome:?}")
    };
    assert_eq!(violation, 2);
    assert_eq!(*trace.initial(), 0);
    assert_eq!(
        trace.steps(),
        [TraceStep {
            action: 1,
            state: 2
        }]
    );
    assert_eq!(
        statistics,
        Statistics {
            states: 3,
            edges: 2,
            work: 14,
            trace_links: 2,
            expanded: 0,
            terminals: 0,
        }
    );
}

#[test]
fn first_counterexample_wins_when_the_stuck_state_comes_first() {
    // Row 1 is terminal and settles before row 2 discovers violating state 3,
    // so the stuck state is reported and state 3 is never examined.
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 0, 1), (0, 1, 2), (2, 2, 3)],
    };
    let outcome = check_with(
        &graph,
        &NoTerminal,
        ROOM,
        |s| if *s == 3 { Err(*s) } else { Ok(()) },
        || false,
    );
    let Outcome::Stuck {
        refusal,
        trace,
        statistics,
    } = outcome
    else {
        panic!("expected the stuck state, found {outcome:?}")
    };
    assert_eq!(refusal, Terminated);
    assert_eq!(*trace.initial(), 0);
    assert_eq!(
        trace.steps(),
        [TraceStep {
            action: 0,
            state: 1
        }]
    );
    assert_eq!(
        statistics,
        Statistics {
            states: 3,
            edges: 2,
            work: 21,
            trace_links: 2,
            expanded: 2,
            terminals: 1,
        }
    );
}

#[test]
fn invariant_violation_wins_at_a_terminal_state() {
    // A violating terminal state is reported at discovery, before its row settles.
    let cases = [
        (
            Graph {
                roots: &[0],
                edges: &[],
            },
            0,
            0,
        ),
        (
            Graph {
                roots: &[0],
                edges: &[(0, 0, 1)],
            },
            1,
            1,
        ),
    ];
    for (graph, bad, steps) in cases {
        let Outcome::Violation {
            violation,
            trace,
            statistics,
        } = check_with(
            &graph,
            &NoTerminal,
            ROOM,
            |s| if *s == bad { Err(*s) } else { Ok(()) },
            || false,
        )
        else {
            panic!("expected a violation")
        };
        assert_eq!(
            (violation, *trace.last(), trace.steps().len()),
            (bad, bad, steps)
        );
        assert_eq!(statistics.terminals, 0);
    }
}

/// Accepts every terminal state and counts the calls per state.
struct Counted<'a>(&'a [Cell<usize>; 4]);

impl Final<u8> for Counted<'_> {
    type Refusal = Infallible;

    fn accepts(&self, state: &u8) -> Result<(), Infallible> {
        let calls = &self.0[usize::from(*state)];
        calls.set(calls.get() + 1);
        Ok(())
    }
}

#[test]
fn acceptance_runs_once_per_terminal_record() {
    // Duplicate roots and edges reach terminals 1 and 2 more than once; 3 loops.
    let graph = Graph {
        roots: &[0, 0],
        edges: &[
            (0, 0, 1),
            (0, 1, 1),
            (0, 2, 2),
            (0, 3, 3),
            (3, 4, 3),
            (0, 2, 2),
        ],
    };
    let calls = [Cell::new(0), Cell::new(0), Cell::new(0), Cell::new(0)];
    let Outcome::Complete(stats) = check_with(
        &graph,
        &Counted(&calls),
        ROOM,
        |_| Ok::<_, ()>(()),
        || false,
    ) else {
        panic!("every terminal is accepted")
    };
    assert_eq!(calls.each_ref().map(Cell::get), [0, 1, 1, 0]);
    assert_eq!((stats.expanded, stats.terminals), (4, 2));
}

#[test]
fn distinct_targets_shared_label_duplicate_edges_and_cycles() {
    let graph = Graph {
        roots: &[0, 0],
        edges: &[(0, 7, 1), (0, 7, 2), (0, 7, 1), (1, 8, 0)],
    };
    assert!(
        matches!(check_with(&graph, &AnyTerminal, ROOM, |_| Ok::<_, ()>(()), || false),
        Outcome::Complete(stats) if stats.states == 3 && stats.edges == 4 && stats.trace_links == 2)
    );
    let Outcome::Violation { trace, .. } = check_with(
        &graph,
        &AnyTerminal,
        ROOM,
        |s| {
            if *s == 2 {
                Err("bad second outcome")
            } else {
                Ok(())
            }
        },
        || false,
    ) else {
        panic!("missed nondeterministic target")
    };
    replay(&graph, &trace);
    assert_eq!(trace.steps().len(), 1);
    assert_eq!(trace.steps()[0].action, 7);
}

#[test]
fn shortest_trace_uses_all_roots_and_preserves_ancestors_after_swap_remove() {
    let graph = Graph {
        roots: &[0, 8],
        edges: &[(0, 0, 1), (0, 1, 2), (1, 2, 3), (8, 3, 4), (4, 4, 3)],
    };
    let Outcome::Violation { trace, .. } = check_with(
        &graph,
        &AnyTerminal,
        ROOM,
        |s| if *s == 3 { Err(()) } else { Ok(()) },
        || false,
    ) else {
        panic!("expected bad state")
    };
    replay(&graph, &trace);
    assert_eq!(*trace.initial(), 0);
    assert_eq!(
        trace
            .steps()
            .iter()
            .map(|s| s.state)
            .collect::<super::Vec<_>>(),
        [1, 3]
    );

    let graph = Graph {
        roots: &[0, 3],
        ..graph
    };
    let Outcome::Violation { trace, .. } = check_with(
        &graph,
        &AnyTerminal,
        ROOM,
        |s| if *s == 3 { Err(()) } else { Ok(()) },
        || false,
    ) else {
        panic!("expected bad root")
    };
    assert_eq!(*trace.initial(), 3);
    assert_eq!(trace.steps(), []);
}

#[test]
fn disabled_only_row_is_terminal() {
    // The root reads two disabled slots, then its end marker.
    let graph = Graph {
        roots: &[0],
        edges: &[(1, 0, 2), (1, 0, 3)],
    };
    let Outcome::Complete(stats) =
        check_with(&graph, &AnyTerminal, ROOM, |_| Ok::<_, ()>(()), || false)
    else {
        panic!("a disabled-only row must complete")
    };
    assert_eq!(
        (stats.states, stats.edges, stats.expanded, stats.terminals),
        (1, 0, 1, 1)
    );
}

#[test]
fn terminal_root_is_counted_once() {
    // A duplicate root adds no state; the one expanded root leaves no pending source.
    let graph = Graph {
        roots: &[0, 0],
        edges: &[],
    };
    let Outcome::Complete(stats) =
        check_with(&graph, &AnyTerminal, ROOM, |_| Ok::<_, ()>(()), || false)
    else {
        panic!("a terminal root must complete")
    };
    assert_eq!(
        (
            stats.states,
            stats.edges,
            stats.trace_links,
            stats.expanded,
            stats.terminals
        ),
        (1, 0, 0, 1, 1)
    );
}

#[test]
fn self_loop_is_not_terminal() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 0, 0)],
    };
    let Outcome::Complete(stats) =
        check_with(&graph, &AnyTerminal, ROOM, |_| Ok::<_, ()>(()), || false)
    else {
        panic!("a self-loop must complete")
    };
    assert_eq!(
        (stats.states, stats.edges, stats.expanded, stats.terminals),
        (1, 1, 1, 0)
    );
}

#[test]
fn infinite_disabled_row_stays_incomplete() {
    // An endless disabled row never reaches its end marker, so it is never counted.
    let Outcome::Incomplete { reason, statistics } = check_with(
        &Unfinished {
            initial_forever: false,
            error: false,
        },
        &AnyTerminal,
        ROOM,
        |()| Ok::<_, ()>(()),
        || false,
    ) else {
        panic!("an endless disabled row must stay incomplete")
    };
    assert_eq!(reason, Stop::Budget(Resource::Work));
    assert_eq!(
        (statistics.states, statistics.expanded, statistics.terminals),
        (1, 0, 0)
    );
}

#[test]
fn each_limit_refuses_without_claiming_completion() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 0, 1)],
    };
    for (limits, expected) in [
        (Limits { states: 1, ..ROOM }, Resource::States),
        (Limits { edges: 0, ..ROOM }, Resource::Edges),
        (Limits { work: 0, ..ROOM }, Resource::Work),
        (
            Limits {
                trace_links: 0,
                ..ROOM
            },
            Resource::TraceLinks,
        ),
    ] {
        assert!(
            matches!(check_with(&graph, &AnyTerminal, limits, |_| Ok::<_, ()>(()), || false),
            Outcome::Incomplete { reason: Stop::Budget(resource), statistics }
                if resource == expected
                    && statistics.expanded <= statistics.states
                    && statistics.terminals <= statistics.expanded)
        );
    }
    let Outcome::Complete(stats) =
        check_with(&graph, &AnyTerminal, ROOM, |_| Ok::<_, ()>(()), || false)
    else {
        panic!("small graph must complete")
    };
    let exact = Limits {
        states: stats.states,
        edges: stats.edges,
        work: stats.work,
        trace_links: stats.trace_links,
    };
    assert!(matches!(
        check_with(&graph, &AnyTerminal, exact, |_| Ok::<_, ()>(()), || false),
        Outcome::Complete(_)
    ));
    for work in 0..stats.work {
        assert!(matches!(
            check_with(
                &graph,
                &AnyTerminal,
                Limits { work, ..exact },
                |_| Ok::<_, ()>(()),
                || false
            ),
            Outcome::Incomplete {
                reason: Stop::Budget(Resource::Work),
                ..
            }
        ));
    }
}

#[test]
fn cancellation_at_every_work_checkpoint_including_trace_extraction() {
    let graph = Graph {
        roots: &[0],
        edges: &[(0, 1, 1), (1, 2, 2)],
    };
    let invariant = |s: &u8| if *s == 2 { Err(()) } else { Ok(()) };
    let Outcome::Violation { statistics, .. } =
        check_with(&graph, &AnyTerminal, ROOM, invariant, || false)
    else {
        panic!("expected counterexample")
    };
    for cut in 0..statistics.work {
        let calls = Cell::new(0);
        assert!(
            matches!(check_with(&graph, &AnyTerminal, ROOM, invariant, || {
            calls.set(calls.get() + 1);
            calls.get() > cut
        }), Outcome::Incomplete { reason: Stop::Cancelled, statistics } if statistics.work == cut)
        );
        assert!(matches!(
            check_with(
                &graph,
                &AnyTerminal,
                Limits { work: cut, ..ROOM },
                invariant,
                || false
            ),
            Outcome::Incomplete {
                reason: Stop::Budget(Resource::Work),
                ..
            }
        ));
    }
    assert!(matches!(
        check_with(
            &graph,
            &AnyTerminal,
            Limits {
                work: statistics.work,
                ..ROOM
            },
            invariant,
            || false
        ),
        Outcome::Violation { .. }
    ));
}

struct Unfinished {
    initial_forever: bool,
    error: bool,
}

impl Model for Unfinished {
    type State = ();
    type Action = ();
    type Error = &'static str;

    fn initial(&self, index: usize) -> Result<Option<()>, Self::Error> {
        if self.error && self.initial_forever {
            return Err("initial");
        }
        Ok((index == 0 || self.initial_forever).then_some(()))
    }

    fn successor(&self, (): &(), _: usize) -> Result<Successor<(), ()>, Self::Error> {
        if self.error {
            Err("successor")
        } else {
            Ok(Successor::Disabled)
        }
    }
}

#[test]
fn endless_duplicate_roots_and_disabled_slots_are_bounded() {
    for initial_forever in [false, true] {
        assert!(
            matches!(check_with(&Unfinished { initial_forever, error: false }, &AnyTerminal, ROOM, |()| Ok::<_, ()>(()), || false),
            Outcome::Incomplete { reason: Stop::Budget(Resource::Work), statistics } if statistics.work == ROOM.work)
        );
    }
}

#[test]
fn model_errors_are_incomplete_and_empty_roots_are_explicitly_vacuous() {
    for initial_forever in [false, true] {
        assert!(matches!(
            check_with(
                &Unfinished {
                    initial_forever,
                    error: true
                },
                &AnyTerminal,
                ROOM,
                |()| Ok::<_, ()>(()),
                || false
            ),
            Outcome::Incomplete {
                reason: Stop::Model(_),
                ..
            }
        ));
    }
    let empty = Graph {
        roots: &[],
        edges: &[],
    };
    let zero = Limits {
        states: 0,
        edges: 0,
        work: 1,
        trace_links: 0,
    };
    assert!(
        matches!(check_with(&empty, &AnyTerminal, zero, |_| Err::<(), _>("must never run"), || false),
        Outcome::Complete(stats) if stats.states == 0 && stats.work == 1)
    );
}

#[test]
fn nonclone_states_and_actions_move_into_the_trace() {
    #[derive(Debug, PartialEq, Eq)]
    struct State(u8);
    struct ModelWithOwnedValues;
    impl Model for ModelWithOwnedValues {
        type State = State;
        type Action = alloc::boxed::Box<str>;
        type Error = Infallible;
        fn initial(&self, i: usize) -> Result<Option<State>, Infallible> {
            Ok((i == 0).then_some(State(0)))
        }
        fn successor(
            &self,
            s: &State,
            i: usize,
        ) -> Result<Successor<State, Self::Action>, Infallible> {
            Ok(if i == 0 && s.0 == 0 {
                Successor::Step {
                    action: "move".into(),
                    state: State(1),
                }
            } else {
                Successor::End
            })
        }
    }
    let Outcome::Violation { trace, .. } = check_with(
        &ModelWithOwnedValues,
        &AnyTerminal,
        ROOM,
        |s| if s.0 == 1 { Err(()) } else { Ok(()) },
        || false,
    ) else {
        panic!("expected owned trace")
    };
    assert_eq!(&*trace.steps()[0].action, "move");
    assert_eq!(trace.last(), &State(1));
}
