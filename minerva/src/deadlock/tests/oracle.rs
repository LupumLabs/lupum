//! An independent interleaving oracle for lock programs: explicit positions and
//! holders, explored depth-first, with no code shared with the explorer or the
//! model's step rule.

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use proptest::prelude::*;

use crate::kripke::{Final, Limits, Model, Outcome, Successor};

use super::super::{
    Balance, Diagnosis, LockId, LockState, Op, ProgramError, Programs, Site, ThreadId, check_locks,
    check_order, diagnose,
};

const ROOM: Limits = Limits {
    states: 4096,
    edges: 16_384,
    work: 1_000_000,
    trace_links: 4095,
};

/// Positions and holders of the oracle.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct World {
    at: Vec<usize>,
    holder: Vec<Option<usize>>,
}

fn root(programs: &[Vec<Op>], locks: usize) -> World {
    World {
        at: vec![0; programs.len()],
        holder: vec![None; locks],
    }
}

fn after(programs: &[Vec<Op>], world: &World, thread: usize) -> Option<World> {
    let op = *programs[thread].get(world.at[thread])?;
    let mut next = world.clone();
    next.at[thread] += 1;
    match op {
        Op::Acquire(lock) if world.holder[lock.index()].is_none() => {
            next.holder[lock.index()] = Some(thread);
            Some(next)
        }
        Op::Release(lock) if world.holder[lock.index()] == Some(thread) => {
            next.holder[lock.index()] = None;
            Some(next)
        }
        _ => None,
    }
}

fn terminal(programs: &[Vec<Op>], world: &World) -> bool {
    (0..programs.len()).all(|thread| after(programs, world, thread).is_none())
}

fn finished(programs: &[Vec<Op>], world: &World, thread: usize) -> bool {
    world.at[thread] == programs[thread].len()
}

fn stuck(programs: &[Vec<Op>], world: &World) -> bool {
    terminal(programs, world)
        && (0..programs.len()).any(|thread| !finished(programs, world, thread))
}

fn reachable(programs: &[Vec<Op>], locks: usize) -> BTreeSet<World> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root(programs, locks)];
    while let Some(world) = stack.pop() {
        if seen.insert(world.clone()) {
            for thread in 0..programs.len() {
                if let Some(next) = after(programs, &world, thread) {
                    stack.push(next);
                }
            }
        }
    }
    seen
}

fn world_of(state: &LockState) -> World {
    World {
        at: state
            .next
            .iter()
            .map(|&position| usize::from(position))
            .collect(),
        holder: (0..state.holder.len())
            .map(|lock| {
                state
                    .holder(LockId::new(u16::try_from(lock).unwrap()))
                    .map(ThreadId::index)
            })
            .collect(),
    }
}

fn state_of(world: &World) -> LockState {
    LockState {
        next: world
            .at
            .iter()
            .map(|&position| u16::try_from(position).unwrap())
            .collect(),
        holder: world
            .holder
            .iter()
            .map(|holder| match holder {
                Some(thread) => {
                    super::super::Holder::Held(ThreadId(u8::try_from(*thread).unwrap()))
                }
                None => super::super::Holder::Free,
            })
            .collect(),
    }
}

/// Thread `thread` waits at an acquire of `lock`, and `lock` is held by `holder`.
fn waits(programs: &[Vec<Op>], world: &World, thread: usize, lock: LockId, holder: usize) -> bool {
    programs[thread].get(world.at[thread]) == Some(&Op::Acquire(lock))
        && world.holder[lock.index()] == Some(holder)
}

fn sound(programs: &[Vec<Op>], world: &World, diagnosis: &Diagnosis) -> bool {
    match diagnosis {
        Diagnosis::Cycle(cycle) => {
            let edges = cycle.edges();
            !edges.is_empty()
                && (0..edges.len()).all(|k| {
                    let next = edges[(k + 1) % edges.len()].waiter.index();
                    waits(
                        programs,
                        world,
                        edges[k].waiter.index(),
                        edges[k].lock,
                        next,
                    )
                })
        }
        Diagnosis::Leak {
            waiter,
            lock,
            holder,
        } => {
            waits(programs, world, waiter.index(), *lock, holder.index())
                && finished(programs, world, holder.index())
        }
    }
}

/// Well-formed programs from raw choices: a release is kept only for a held lock,
/// otherwise it becomes an acquire. Closing releases are dropped on request, and
/// every program is cut to five operations.
fn shape(raw: &[(bool, usize)], dropped: bool, locks: usize) -> Vec<Op> {
    let mut held = vec![false; locks];
    let mut ops = Vec::new();
    for &(release, lock) in raw {
        let id = LockId::new(u16::try_from(lock).unwrap());
        if release && held[lock] {
            ops.push(Op::Release(id));
            held[lock] = false;
        } else {
            ops.push(Op::Acquire(id));
            held[lock] = true;
        }
    }
    if !dropped {
        for (lock, &value) in held.iter().enumerate() {
            if value {
                ops.push(Op::Release(LockId::new(u16::try_from(lock).unwrap())));
            }
        }
    }
    ops.truncate(5);
    ops
}

fn lock_programs() -> impl Strategy<Value = (usize, Vec<Vec<Op>>)> {
    (1_usize..=3, 1_usize..=3).prop_flat_map(|(threads, locks)| {
        let raw = prop::collection::vec((any::<bool>(), 0..locks), 0..=5);
        prop::collection::vec((raw, any::<bool>()), threads).prop_map(move |rows| {
            let programs = rows
                .iter()
                .map(|(raw, dropped)| shape(raw, *dropped, locks))
                .collect();
            (locks, programs)
        })
    })
}

/// The first constructor fault, computed independently of the constructor.
fn first_fault(programs: &[Vec<Op>], locks: usize) -> Option<ProgramError> {
    for (thread, ops) in programs.iter().enumerate() {
        let mut held = vec![false; locks];
        for (position, &op) in ops.iter().enumerate() {
            let site = Site {
                thread: ThreadId(u8::try_from(thread).unwrap()),
                position: u16::try_from(position).unwrap(),
            };
            let (Op::Acquire(lock) | Op::Release(lock)) = op;
            if lock.index() >= locks {
                return Some(ProgramError::UnknownLock { site, lock });
            }
            match op {
                Op::Acquire(_) => held[lock.index()] = true,
                Op::Release(_) if held[lock.index()] => held[lock.index()] = false,
                Op::Release(_) => return Some(ProgramError::UnheldRelease { site, lock }),
            }
        }
    }
    None
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn lock_verdicts_match_the_interleaving_oracle(
        (locks, threads) in lock_programs(),
        ranks in prop::collection::vec(0_u32..4, 3),
    ) {
        let programs = Programs::new(locks, threads.clone()).unwrap();
        let worlds = reachable(&threads, locks);
        let any_stuck = worlds.iter().any(|world| stuck(&threads, world));
        match check_locks(&programs, ROOM) {
            Outcome::Complete(statistics) => {
                prop_assert!(!any_stuck);
                prop_assert_eq!(statistics.states, worlds.len());
            }
            Outcome::Stuck { trace, .. } => {
                prop_assert!(any_stuck);
                let mut world = root(&threads, locks);
                prop_assert_eq!(&world_of(trace.initial()), &world);
                for step in trace.steps() {
                    world = after(&threads, &world, step.action.index()).unwrap();
                    prop_assert_eq!(&world_of(&step.state), &world);
                }
                prop_assert!(stuck(&threads, &world));
            }
            outcome => prop_assert!(false, "unexpected {:?}", outcome),
        }
        let balanced = programs.balance() == Balance::Balanced;
        for world in &worlds {
            let diagnosis = diagnose(&programs, &state_of(world));
            prop_assert_eq!(diagnosis.is_some(), stuck(&threads, world));
            if let Some(diagnosis) = diagnosis {
                prop_assert!(sound(&threads, world, &diagnosis));
                let leaked = matches!(diagnosis, Diagnosis::Leak { .. });
                prop_assert!(!(balanced && leaked));
            }
        }
        if check_order(&programs, &ranks[..locks]).is_ok() {
            prop_assert!(!any_stuck);
        }
    }

    #[test]
    fn successor_and_acceptance_mirror_the_step_rule_on_every_shaped_state(
        (locks, threads) in lock_programs(),
        at in prop::collection::vec(0_usize..6, 3),
        holder in prop::collection::vec(prop::option::of(0_usize..3), 3),
    ) {
        // Shaped, not reachable: positions within each program and any holders.
        let programs = Programs::new(locks, threads.clone()).unwrap();
        let world = World {
            at: (0..threads.len()).map(|thread| at[thread] % (threads[thread].len() + 1)).collect(),
            holder: (0..locks).map(|lock| holder[lock].map(|thread| thread % threads.len())).collect(),
        };
        let state = state_of(&world);
        for slot in 0..=threads.len() {
            let expected = if slot == threads.len() {
                Successor::End
            } else {
                match after(&threads, &world, slot) {
                    Some(next) => Successor::Step {
                        action: ThreadId(u8::try_from(slot).unwrap()),
                        state: state_of(&next),
                    },
                    None => Successor::Disabled,
                }
            };
            prop_assert_eq!(programs.successor(&state, slot), Ok(expected));
        }
        let finals = (0..threads.len()).all(|thread| finished(&threads, &world, thread));
        prop_assert_eq!(programs.accepts(&state).is_ok(), finals);
    }

    #[test]
    fn constructor_faults_report_the_exact_site(
        (locks, threads) in lock_programs(),
        thread in 0_usize..3,
        position in 0_usize..6,
        lock in 0_u16..4,
        release in any::<bool>(),
    ) {
        let mut threads = threads;
        let thread = thread % threads.len();
        let position = position.min(threads[thread].len());
        let op = if release { Op::Release(LockId::new(lock)) } else { Op::Acquire(LockId::new(lock)) };
        threads[thread].insert(position, op);
        match first_fault(&threads, locks) {
            Some(fault) => prop_assert_eq!(Programs::new(locks, threads), Err(fault)),
            None => prop_assert!(Programs::new(locks, threads).is_ok()),
        }
    }
}
