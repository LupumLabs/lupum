extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use proptest::prelude::*;

use crate::kripke::{Final, Invariant, Limits, Model, Outcome, Resource, Stop, Successor, Trace};

use super::{
    Balance, FinalRefusal, Holder, JoinLinearity, JoinState, JoinTarget, LockId, MAX_LENGTH,
    MAX_LOCKS, MAX_THREADS, Malformed, Op, ProgramError, Programs, Site, ThreadId, check_mixed,
};

const ROOM: Limits = Limits {
    states: 4096,
    edges: 16_384,
    work: 2_000_000,
    trace_links: 4095,
};

const A: LockId = LockId::new(0);
const B: LockId = LockId::new(1);

fn join(index: u8) -> Op {
    Op::Join(JoinTarget::new(index))
}

fn site(thread: u8, position: u16) -> Site {
    Site {
        thread: ThreadId(thread),
        position,
    }
}

fn root(programs: &Programs) -> JoinState {
    programs.initial(0).unwrap().unwrap()
}

fn step(programs: &Programs, state: &JoinState, thread: usize) -> JoinState {
    match programs.successor(state, thread).unwrap() {
        Successor::Step { action, state } => {
            assert_eq!(action.index(), thread);
            assert_eq!(programs.holds(&state), Ok(()));
            state
        }
        other => panic!("expected thread {thread} enabled, found {other:?}"),
    }
}

fn replay(programs: &Programs, trace: &Trace<JoinState, ThreadId>) {
    let mut current = root(programs);
    assert_eq!(&current, trace.initial());
    for edge in trace.steps() {
        current = step(programs, &current, edge.action.index());
        assert_eq!(&current, &edge.state);
    }
    assert_eq!(&current, trace.last());
}

#[test]
fn holding_a_mutex_while_joining_its_waiter_deadlocks() {
    let programs = Programs::new(
        1,
        vec![
            vec![Op::Acquire(A), join(1), Op::Release(A)],
            vec![Op::Acquire(A), Op::Release(A)],
        ],
    )
    .unwrap();
    assert_eq!(programs.balance(), Balance::Balanced);
    assert_eq!(programs.join_linearity(), JoinLinearity::Linear);
    let Outcome::Stuck { refusal, trace, .. } = check_mixed(&programs, ROOM) else {
        panic!("the mutex/join dependency must be stuck")
    };
    assert_eq!(
        refusal,
        FinalRefusal::Unfinished {
            thread: ThreadId(0)
        }
    );
    assert_eq!(trace.steps().len(), 1);
    assert_eq!(trace.last().next, [1, 0]);
    assert_eq!(trace.last().holder(A), Some(ThreadId(0)));
    assert_eq!(trace.last().joined, [false, false]);
    replay(&programs, &trace);
}

#[test]
fn release_before_join_repairs_every_interleaving() {
    let scripts = vec![
        vec![Op::Acquire(A), Op::Release(A), join(1)],
        vec![Op::Acquire(A), Op::Release(A)],
    ];
    let programs = Programs::new(1, scripts.clone()).unwrap();
    let Outcome::Complete(statistics) = check_mixed(&programs, ROOM) else {
        panic!("every interleaving of the repair must finish")
    };
    assert_eq!(statistics.terminals, 1);
    assert!(
        !reachable(&scripts, 1)
            .iter()
            .any(|world| stuck(&scripts, world))
    );
    let mut state = root(&programs);
    for thread in [0, 0, 1, 1, 0] {
        state = step(&programs, &state, thread);
    }
    assert_eq!(state.next, [3, 2]);
    assert_eq!(state.holder(A), None);
    assert_eq!(state.joined, [false, true]);
    assert_eq!(programs.accepts(&state), Ok(()));
}

#[test]
fn self_join_is_stuck_at_the_model_root() {
    let programs = Programs::new(0, vec![vec![join(0)]]).unwrap();
    let Outcome::Stuck { trace, .. } = check_mixed(&programs, ROOM) else {
        panic!("a prestarted script cannot finish while joining itself")
    };
    assert_eq!(trace.steps(), []);
    assert_eq!(trace.last().joined(JoinTarget::new(0)), Some(false));
    assert_eq!(programs.join_linearity(), JoinLinearity::Linear);
}

#[test]
fn initially_empty_target_is_available_without_an_administrative_step() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)]]).unwrap();
    let initial = root(&programs);
    assert_eq!(programs.successor(&initial, 0), Ok(Successor::Disabled));
    let state = step(&programs, &initial, 1);
    assert_eq!(state.next, [0, 1]);
    assert_eq!(state.joined, [true, false]);
    assert_eq!(programs.accepts(&state), Ok(()));
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn last_join_consumes_target_and_finishes_caller_atomically() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)], vec![join(1)]]).unwrap();
    let initial = root(&programs);
    assert_eq!(programs.successor(&initial, 2), Ok(Successor::Disabled));
    let first = step(&programs, &initial, 1);
    assert_eq!(first.next, [0, 1, 0]);
    assert_eq!(first.joined, [true, false, false]);
    let last = step(&programs, &first, 2);
    assert_eq!(last.next, [0, 1, 1]);
    assert_eq!(last.joined, [true, true, false]);
    assert_eq!(programs.accepts(&last), Ok(()));
}

#[test]
fn repeated_join_is_admitted_then_refuses_spent_completion() {
    let programs = Programs::new(0, vec![vec![], vec![join(0), join(0)]]).unwrap();
    assert_eq!(
        programs.join_linearity(),
        JoinLinearity::Conflict {
            target: JoinTarget::new(0),
            first: site(1, 0),
            second: site(1, 1),
        }
    );
    let state = step(&programs, &root(&programs), 1);
    assert_eq!(state.next, [0, 1]);
    assert_eq!(state.joined, [true, false]);
    assert_eq!(programs.successor(&state, 1), Ok(Successor::Disabled));
    let Outcome::Stuck { trace, .. } = check_mixed(&programs, ROOM) else {
        panic!("a repeated join must refuse the spent completion")
    };
    assert_eq!(trace.last(), &state);
    replay(&programs, &trace);
}

#[test]
fn competing_joins_admit_either_first_consumer_and_refuse_the_other() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)], vec![join(0)]]).unwrap();
    assert_eq!(
        programs.join_linearity(),
        JoinLinearity::Conflict {
            target: JoinTarget::new(0),
            first: site(1, 0),
            second: site(2, 0),
        }
    );
    let initial = root(&programs);
    for (first, second) in [(1, 2), (2, 1)] {
        let state = step(&programs, &initial, first);
        assert_eq!(state.joined, [true, false, false]);
        assert_eq!(programs.successor(&state, second), Ok(Successor::Disabled));
        assert_eq!(
            programs.accepts(&state),
            Err(FinalRefusal::Unfinished {
                thread: ThreadId(u8::try_from(second).unwrap()),
            })
        );
    }
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn first_linearity_conflict_uses_thread_then_operation_order() {
    let programs = Programs::new(
        0,
        vec![vec![join(2), join(1), join(2)], vec![join(1)], vec![]],
    )
    .unwrap();
    assert_eq!(
        programs.join_linearity(),
        JoinLinearity::Conflict {
            target: JoinTarget::new(2),
            first: site(0, 0),
            second: site(0, 2),
        }
    );
}

#[test]
fn mutex_and_target_namespaces_do_not_alias_equal_numeric_indices() {
    let programs = Programs::new(
        1,
        vec![vec![], vec![Op::Acquire(A), join(0), Op::Release(A)]],
    )
    .unwrap();
    let held = step(&programs, &root(&programs), 1);
    assert_eq!(held.holder(A), Some(ThreadId(1)));
    assert_eq!(held.joined, [false, false]);
    let joined = step(&programs, &held, 1);
    assert_eq!(joined.holder, held.holder);
    assert_eq!(joined.joined, [true, false]);
    let released = step(&programs, &joined, 1);
    assert_eq!(released.holder(A), None);
    assert_eq!(released.joined, joined.joined);
}

#[test]
fn joins_preserve_static_held_sets_and_runtime_release_checks_owner() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A), join(1), Op::Release(A)], vec![]],
    )
    .unwrap();
    assert_eq!(programs.balance(), Balance::Balanced);
    assert_eq!(
        Programs::new(1, vec![vec![join(1), Op::Release(A)], vec![]]),
        Err(ProgramError::UnheldRelease {
            site: site(0, 1),
            lock: A,
        })
    );
    let mut state = root(&programs);
    state.next[0] = 2;
    for holder in [Holder::Free, Holder::Held(ThreadId(1))] {
        state.holder[0] = holder;
        assert_eq!(programs.holds(&state), Ok(()));
        assert_eq!(programs.successor(&state, 0), Ok(Successor::Disabled));
    }
    state.holder[0] = Holder::Held(ThreadId(0));
    let released = step(&programs, &state, 0);
    assert_eq!(released.next, [3, 0]);
    assert_eq!(released.holder[0], Holder::Free);
    assert_eq!(released.joined, state.joined);
}

#[test]
fn constructor_checks_actual_target_count_and_deterministic_first_refusal() {
    assert_eq!(JoinTarget::new(u8::MAX).index(), usize::from(u8::MAX));
    assert_eq!(
        Programs::new(0, vec![vec![join(1)]]),
        Err(ProgramError::UnknownTarget {
            site: site(0, 0),
            target: JoinTarget::new(1),
        })
    );
    assert_eq!(
        Programs::new(1, vec![vec![join(2), Op::Release(A)], vec![]]),
        Err(ProgramError::UnknownTarget {
            site: site(0, 0),
            target: JoinTarget::new(2),
        })
    );
    assert_eq!(
        Programs::new(1, vec![vec![Op::Release(B), join(u8::MAX)]]),
        Err(ProgramError::UnknownLock {
            site: site(0, 0),
            lock: B,
        })
    );
    assert_eq!(
        Programs::new(1, vec![vec![Op::Release(A)], vec![join(2); MAX_LENGTH + 1]]),
        Err(ProgramError::UnheldRelease {
            site: site(0, 0),
            lock: A,
        })
    );
    assert_eq!(
        Programs::new(1, vec![vec![Op::Release(A); MAX_LENGTH + 1]]),
        Err(ProgramError::TooLong {
            thread: ThreadId(0),
            length: MAX_LENGTH + 1,
        })
    );
}

#[test]
fn constructor_limits_precede_scanning_and_accept_exact_boundaries() {
    assert_eq!(
        Programs::new(MAX_LOCKS + 1, vec![vec![join(u8::MAX)]; MAX_THREADS + 1]),
        Err(ProgramError::TooManyThreads {
            count: MAX_THREADS + 1
        })
    );
    for count in [MAX_LOCKS + 1, usize::from(u16::MAX) + 2] {
        assert_eq!(
            Programs::new(count, vec![vec![Op::Release(A)]]),
            Err(ProgramError::TooManyLocks { count })
        );
    }
    let mut rows = vec![Vec::new(); MAX_THREADS];
    rows[0] = vec![join(u8::try_from(MAX_THREADS - 1).unwrap()); MAX_LENGTH];
    let programs = Programs::new(MAX_LOCKS, rows).unwrap();
    assert_eq!(programs.threads(), MAX_THREADS);
    assert_eq!(programs.locks(), MAX_LOCKS);
    assert_eq!(programs.balance(), Balance::Balanced);
    assert!(matches!(
        programs.join_linearity(),
        JoinLinearity::Conflict { .. }
    ));
}

#[test]
fn retained_guard_is_admitted_and_final_when_every_script_finished() {
    let programs = Programs::new(2, vec![vec![Op::Acquire(B), Op::Acquire(A)]]).unwrap();
    assert_eq!(
        programs.balance(),
        Balance::Leaks {
            thread: ThreadId(0),
            lock: A
        }
    );
    let state = step(&programs, &step(&programs, &root(&programs), 0), 0);
    assert_eq!(state.holder, [Holder::Held(ThreadId(0)); 2]);
    assert_eq!(state.joined, [false]);
    assert_eq!(programs.accepts(&state), Ok(()));
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn retained_guard_blocks_a_waiter_without_rejecting_the_program() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A)], vec![Op::Acquire(A), Op::Release(A)]],
    )
    .unwrap();
    assert_eq!(
        programs.balance(),
        Balance::Leaks {
            thread: ThreadId(0),
            lock: A
        }
    );
    let Outcome::Stuck { trace, .. } = check_mixed(&programs, ROOM) else {
        panic!("the retained guard must block the unfinished waiter")
    };
    assert_eq!(trace.last().next, [1, 0]);
    assert_eq!(trace.last().holder(A), Some(ThreadId(0)));
    replay(&programs, &trace);
}

#[test]
fn empty_scripts_and_an_empty_program_set_are_final_with_unspent_completions() {
    for scripts in [vec![], vec![vec![], vec![]]] {
        let programs = Programs::new(1, scripts).unwrap();
        let state = root(&programs);
        assert_eq!(programs.accepts(&state), Ok(()));
        assert_eq!(programs.initial(1), Ok(None));
        assert_eq!(programs.initial(usize::MAX), Ok(None));
        assert!(
            matches!(check_mixed(&programs, ROOM), Outcome::Complete(statistics) if statistics.terminals == 1)
        );
    }
}

#[test]
fn every_explorer_resource_limit_reports_incomplete() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)]]).unwrap();
    for (limits, resource) in [
        (Limits { states: 0, ..ROOM }, Resource::States),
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
        assert!(matches!(
            check_mixed(&programs, limits),
            Outcome::Incomplete { reason: Stop::Budget(found), .. } if found == resource
        ));
    }
}

#[test]
fn malformed_shapes_bounds_and_completion_lifetimes_refuse_all_callbacks() {
    let programs = Programs::new(1, vec![vec![Op::Acquire(A), Op::Release(A)]]).unwrap();
    let initial = root(&programs);
    let mut malformed = Vec::new();
    let mut state = initial.clone();
    state.next.clear();
    malformed.push(state);
    let mut state = initial.clone();
    state.next.push(0);
    malformed.push(state);
    let mut state = initial.clone();
    state.holder.clear();
    malformed.push(state);
    let mut state = initial.clone();
    state.holder.push(Holder::Free);
    malformed.push(state);
    let mut state = initial.clone();
    state.joined.clear();
    malformed.push(state);
    let mut state = initial.clone();
    state.joined.push(false);
    malformed.push(state);
    let mut state = initial.clone();
    state.next[0] = 3;
    malformed.push(state);
    let mut state = initial.clone();
    state.holder[0] = Holder::Held(ThreadId(1));
    malformed.push(state);
    let mut state = initial;
    state.joined[0] = true;
    malformed.push(state);
    for state in malformed {
        let before = state.clone();
        assert_eq!(programs.holds(&state), Err(Malformed));
        assert_eq!(programs.successor(&state, 0), Err(Malformed));
        assert_eq!(programs.successor(&state, usize::MAX), Err(Malformed));
        assert_eq!(programs.accepts(&state), Err(FinalRefusal::Malformed));
        assert_eq!(state, before);
    }
}

#[test]
fn states_from_other_programs_are_refused_when_shape_or_lifetime_does_not_fit() {
    let empty = Programs::new(0, vec![vec![], vec![join(0)]]).unwrap();
    let joined = step(&empty, &root(&empty), 1);
    let running = Programs::new(0, vec![vec![join(1)], vec![join(0)]]).unwrap();
    assert_eq!(running.holds(&joined), Err(Malformed));
    assert_eq!(running.successor(&joined, 1), Err(Malformed));
    assert_eq!(running.accepts(&joined), Err(FinalRefusal::Malformed));
    let fewer = Programs::new(0, vec![vec![]]).unwrap();
    assert_eq!(fewer.successor(&joined, 0), Err(Malformed));
    let more_locks = Programs::new(1, vec![vec![], vec![join(0)]]).unwrap();
    assert_eq!(more_locks.holds(&joined), Err(Malformed));
}

#[test]
fn state_equality_and_accessors_include_consumed_completion_bits() {
    let programs = Programs::new(1, vec![vec![]]).unwrap();
    let initial = root(&programs);
    let mut spent = initial.clone();
    spent.joined[0] = true;
    assert_ne!(initial, spent);
    assert_eq!(programs.holds(&spent), Ok(()));
    let mut held = initial.clone();
    held.holder[0] = Holder::Held(ThreadId(0));
    assert_ne!(initial, held);
    let mut moved = initial.clone();
    moved.next[0] = 1;
    assert_ne!(initial, moved);
    assert_eq!(initial.position(ThreadId(1)), None);
    assert_eq!(initial.joined(JoinTarget::new(1)), None);
    assert_eq!(initial.holder(B), None);
}

#[test]
fn errors_name_the_refused_target_and_site() {
    use alloc::string::ToString;

    assert_eq!(
        ProgramError::UnknownTarget {
            site: site(2, 5),
            target: JoinTarget::new(9)
        }
        .to_string(),
        "thread 2 at position 5 names join target 9, outside the thread range"
    );
    assert_eq!(
        Malformed.to_string(),
        "mutex/join state does not fit the programs"
    );
}

// Independent oracle: different state carriers, direct transition checks, and
// depth-first enumeration share no implementation of the model or explorer.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct World {
    at: Vec<usize>,
    holder: Vec<Option<usize>>,
    joined: Vec<bool>,
}

fn oracle_root(scripts: &[Vec<Op>], locks: usize) -> World {
    World {
        at: vec![0; scripts.len()],
        holder: vec![None; locks],
        joined: vec![false; scripts.len()],
    }
}

fn after(scripts: &[Vec<Op>], world: &World, thread: usize) -> Option<World> {
    let op = *scripts[thread].get(world.at[thread])?;
    let mut next = world.clone();
    match op {
        Op::Acquire(lock) if world.holder[lock.index()].is_none() => {
            next.holder[lock.index()] = Some(thread);
        }
        Op::Release(lock) if world.holder[lock.index()] == Some(thread) => {
            next.holder[lock.index()] = None;
        }
        Op::Join(target)
            if world.at[target.index()] == scripts[target.index()].len()
                && !world.joined[target.index()] =>
        {
            next.joined[target.index()] = true;
        }
        _ => return None,
    }
    next.at[thread] += 1;
    Some(next)
}

fn final_world(scripts: &[Vec<Op>], world: &World) -> bool {
    scripts
        .iter()
        .enumerate()
        .all(|(thread, ops)| world.at[thread] == ops.len())
}

fn stuck(scripts: &[Vec<Op>], world: &World) -> bool {
    !final_world(scripts, world)
        && (0..scripts.len()).all(|thread| after(scripts, world, thread).is_none())
}

fn reachable(scripts: &[Vec<Op>], locks: usize) -> BTreeSet<World> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![oracle_root(scripts, locks)];
    while let Some(world) = pending.pop() {
        if seen.insert(world.clone()) {
            for thread in 0..scripts.len() {
                if let Some(next) = after(scripts, &world, thread) {
                    pending.push(next);
                }
            }
        }
    }
    seen
}

fn state_of(world: &World) -> JoinState {
    JoinState {
        next: world
            .at
            .iter()
            .map(|&at| u16::try_from(at).unwrap())
            .collect(),
        holder: world
            .holder
            .iter()
            .map(|owner| match owner {
                Some(thread) => Holder::Held(ThreadId(u8::try_from(*thread).unwrap())),
                None => Holder::Free,
            })
            .collect(),
        joined: world.joined.clone(),
    }
}

fn world_of(state: &JoinState) -> World {
    World {
        at: state.next.iter().map(|&at| usize::from(at)).collect(),
        holder: state
            .holder
            .iter()
            .map(|holder| match holder {
                Holder::Free => None,
                Holder::Held(thread) => Some(thread.index()),
            })
            .collect(),
        joined: state.joined.clone(),
    }
}

fn shape(raw: &[(u8, usize)], close: bool, locks: usize, threads: usize) -> Vec<Op> {
    let mut held = vec![false; locks];
    let mut ops = Vec::new();
    for &(kind, index) in raw {
        if kind == 2 || locks == 0 {
            ops.push(join(u8::try_from(index % threads).unwrap()));
        } else {
            let lock = index % locks;
            let id = LockId::new(u16::try_from(lock).unwrap());
            if kind == 1 && held[lock] {
                ops.push(Op::Release(id));
                held[lock] = false;
            } else {
                ops.push(Op::Acquire(id));
                held[lock] = true;
            }
        }
    }
    if close {
        for (lock, &value) in held.iter().enumerate() {
            if value {
                ops.push(Op::Release(LockId::new(u16::try_from(lock).unwrap())));
            }
        }
    }
    ops
}

fn mixed_scripts() -> impl Strategy<Value = (usize, Vec<Vec<Op>>)> {
    (1_usize..=3, 0_usize..=2).prop_flat_map(|(threads, locks)| {
        let raw = prop::collection::vec((0_u8..3, 0_usize..3), 0..=4);
        prop::collection::vec((raw, any::<bool>()), threads).prop_map(move |rows| {
            let scripts = rows
                .iter()
                .map(|(raw, close)| shape(raw, *close, locks, threads))
                .collect();
            (locks, scripts)
        })
    })
}

fn metadata(scripts: &[Vec<Op>], locks: usize) -> (Balance, JoinLinearity) {
    let mut balance = Balance::Balanced;
    let mut linearity = JoinLinearity::Linear;
    let mut first = vec![None; scripts.len()];
    for (thread, ops) in scripts.iter().enumerate() {
        let mut held = vec![false; locks];
        for (position, &op) in ops.iter().enumerate() {
            match op {
                Op::Acquire(lock) => held[lock.index()] = true,
                Op::Release(lock) => held[lock.index()] = false,
                Op::Join(target) => {
                    let second = site(
                        u8::try_from(thread).unwrap(),
                        u16::try_from(position).unwrap(),
                    );
                    match first[target.index()] {
                        Some(first) if linearity == JoinLinearity::Linear => {
                            linearity = JoinLinearity::Conflict {
                                target,
                                first,
                                second,
                            };
                        }
                        None => first[target.index()] = Some(second),
                        _ => {}
                    }
                }
            }
        }
        if balance == Balance::Balanced
            && let Some(lock) = held.iter().position(|&value| value)
        {
            balance = Balance::Leaks {
                thread: ThreadId(u8::try_from(thread).unwrap()),
                lock: LockId::new(u16::try_from(lock).unwrap()),
            };
        }
    }
    (balance, linearity)
}

fn first_fault(scripts: &[Vec<Op>], locks: usize) -> Option<ProgramError> {
    for (thread, ops) in scripts.iter().enumerate() {
        let mut held = vec![false; locks];
        for (position, &op) in ops.iter().enumerate() {
            let site = site(
                u8::try_from(thread).unwrap(),
                u16::try_from(position).unwrap(),
            );
            match op {
                Op::Join(target) if target.index() >= scripts.len() => {
                    return Some(ProgramError::UnknownTarget { site, target });
                }
                Op::Acquire(lock) | Op::Release(lock) if lock.index() >= locks => {
                    return Some(ProgramError::UnknownLock { site, lock });
                }
                Op::Acquire(lock) => held[lock.index()] = true,
                Op::Release(lock) if held[lock.index()] => held[lock.index()] = false,
                Op::Release(lock) => return Some(ProgramError::UnheldRelease { site, lock }),
                Op::Join(_) => {}
            }
        }
    }
    None
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn explorer_verdicts_and_traces_match_independent_mixed_interleavings(
        (locks, scripts) in mixed_scripts(),
    ) {
        let programs = Programs::new(locks, scripts.clone()).unwrap();
        let expected = metadata(&scripts, locks);
        prop_assert_eq!((programs.balance(), programs.join_linearity()), expected);
        let worlds = reachable(&scripts, locks);
        let any_stuck = worlds.iter().any(|world| stuck(&scripts, world));
        match check_mixed(&programs, ROOM) {
            Outcome::Complete(statistics) => {
                prop_assert!(!any_stuck);
                prop_assert_eq!(statistics.states, worlds.len());
            }
            Outcome::Stuck { trace, .. } => {
                prop_assert!(any_stuck);
                let mut world = oracle_root(&scripts, locks);
                prop_assert_eq!(&world_of(trace.initial()), &world);
                for edge in trace.steps() {
                    world = after(&scripts, &world, edge.action.index()).unwrap();
                    prop_assert_eq!(&world_of(&edge.state), &world);
                }
                prop_assert!(stuck(&scripts, &world));
            }
            other => prop_assert!(false, "unexpected outcome {other:?}"),
        }
        for world in &worlds {
            prop_assert_eq!(programs.holds(&state_of(world)), Ok(()));
        }
    }

    #[test]
    fn all_shaped_lifetime_valid_states_match_the_independent_step_rule(
        (locks, scripts) in mixed_scripts(),
        at in prop::collection::vec(0_usize..7, 3),
        holder in prop::collection::vec(prop::option::of(0_usize..3), 2),
        spent in prop::collection::vec(any::<bool>(), 3),
    ) {
        let programs = Programs::new(locks, scripts.clone()).unwrap();
        let positions: Vec<usize> = scripts.iter().enumerate()
            .map(|(thread, ops)| at[thread] % (ops.len() + 1)).collect();
        let world = World {
            joined: scripts.iter().enumerate()
                .map(|(thread, ops)| spent[thread] && positions[thread] == ops.len()).collect(),
            at: positions,
            holder: (0..locks).map(|lock| holder[lock].map(|owner| owner % scripts.len())).collect(),
        };
        let state = state_of(&world);
        prop_assert_eq!(programs.holds(&state), Ok(()));
        for slot in 0..=scripts.len() {
            let expected = if slot == scripts.len() {
                Successor::End
            } else {
                match after(&scripts, &world, slot) {
                    Some(next) => Successor::Step {
                        action: ThreadId(u8::try_from(slot).unwrap()),
                        state: state_of(&next),
                    },
                    None => Successor::Disabled,
                }
            };
            prop_assert_eq!(programs.successor(&state, slot), Ok(expected));
        }
        prop_assert_eq!(programs.accepts(&state).is_ok(), final_world(&scripts, &world));
    }

    #[test]
    fn constructor_faults_match_an_independent_first_error_scan(
        (locks, scripts) in mixed_scripts(),
        thread in 0_usize..3,
        position in 0_usize..7,
        kind in 0_u8..3,
        index in 0_u8..5,
    ) {
        let mut scripts = scripts;
        let thread = thread % scripts.len();
        let position = position.min(scripts[thread].len());
        let op = match kind {
            0 => Op::Acquire(LockId::new(u16::from(index))),
            1 => Op::Release(LockId::new(u16::from(index))),
            _ => join(index),
        };
        scripts[thread].insert(position, op);
        match first_fault(&scripts, locks) {
            Some(error) => prop_assert_eq!(Programs::new(locks, scripts), Err(error)),
            None => prop_assert!(Programs::new(locks, scripts).is_ok()),
        }
    }
}
