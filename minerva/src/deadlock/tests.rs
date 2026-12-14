extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

use crate::kripke::{Limits, Outcome};

use super::{
    Balance, Diagnosis, Holder, LockId, LockState, MAX_LENGTH, MAX_LOCKS, MAX_THREADS, Op,
    OrderRefusal, ProgramError, Programs, Site, ThreadId, WaitEdge, check_locks, check_order,
    diagnose,
};

mod oracle;

const ROOM: Limits = Limits {
    states: 256,
    edges: 1024,
    work: 100_000,
    trace_links: 255,
};

const A: LockId = LockId::new(0);
const B: LockId = LockId::new(1);
const C: LockId = LockId::new(2);

fn acquire(lock: LockId) -> Op {
    Op::Acquire(lock)
}

fn release(lock: LockId) -> Op {
    Op::Release(lock)
}

#[test]
fn constructor_refuses_each_limit_and_fault_at_its_site() {
    assert_eq!(
        Programs::new(1, vec![Vec::new(); MAX_THREADS + 1]),
        Err(ProgramError::TooManyThreads {
            count: MAX_THREADS + 1
        })
    );
    assert_eq!(
        Programs::new(MAX_LOCKS + 1, Vec::new()),
        Err(ProgramError::TooManyLocks {
            count: MAX_LOCKS + 1
        })
    );
    assert_eq!(
        Programs::new(1, vec![Vec::new(), vec![acquire(A); MAX_LENGTH + 1]]),
        Err(ProgramError::TooLong {
            thread: ThreadId(1),
            length: MAX_LENGTH + 1
        })
    );
    let site = Site {
        thread: ThreadId(0),
        position: 1,
    };
    assert_eq!(
        Programs::new(1, vec![vec![acquire(A), acquire(B)]]),
        Err(ProgramError::UnknownLock { site, lock: B })
    );
    assert_eq!(
        Programs::new(2, vec![vec![acquire(A), release(B)]]),
        Err(ProgramError::UnheldRelease { site, lock: B })
    );
}

#[test]
fn lock_count_above_the_limit_is_refused_before_any_scan() {
    // `lock_count` would truncate 65537 to 1, and both programs would fail the scan.
    // The count is refused first, so no helper sees a bitmap above `MAX_LOCKS`.
    for count in [MAX_LOCKS + 1, usize::from(u16::MAX) + 2] {
        assert_eq!(
            Programs::new(
                count,
                vec![vec![release(A)], vec![acquire(LockId::new(u16::MAX))]]
            ),
            Err(ProgramError::TooManyLocks { count })
        );
    }
}

#[test]
fn forgotten_guard_is_recorded_not_refused() {
    let programs = Programs::new(2, vec![vec![acquire(A)], vec![acquire(B), release(B)]]).unwrap();
    assert_eq!(
        programs.balance(),
        Balance::Leaks {
            thread: ThreadId(0),
            lock: A
        }
    );
    assert_eq!(
        check_order(&programs, &[0, 1]),
        Err(OrderRefusal::Unbalanced {
            thread: ThreadId(0),
            lock: A
        })
    );
}

#[test]
fn opposite_orders_are_stuck_on_a_two_cycle() {
    let programs = Programs::new(
        2,
        vec![
            vec![acquire(A), acquire(B), release(B), release(A)],
            vec![acquire(B), acquire(A), release(A), release(B)],
        ],
    )
    .unwrap();
    let Outcome::Stuck { trace, .. } = check_locks(&programs, ROOM) else {
        panic!("opposite orders must be stuck")
    };
    let Some(Diagnosis::Cycle(cycle)) = diagnose(&programs, trace.last()) else {
        panic!("expected a wait-for cycle")
    };
    assert_eq!(cycle.edges().len(), 2);
    assert!(matches!(
        check_order(&programs, &[0, 1]),
        Err(OrderRefusal::OutOfOrder { requested, .. }) if requested == A
    ));
}

#[test]
fn one_order_completes_and_passes_the_order_check() {
    let programs = Programs::new(
        2,
        vec![
            vec![acquire(A), acquire(B), release(B), release(A)],
            vec![acquire(A), acquire(B), release(B), release(A)],
        ],
    )
    .unwrap();
    assert_eq!(check_order(&programs, &[0, 1]), Ok(()));
    assert!(
        matches!(check_locks(&programs, ROOM), Outcome::Complete(stats) if stats.terminals == 1)
    );
}

#[test]
fn reacquire_is_a_one_cycle() {
    let programs = Programs::new(1, vec![vec![acquire(A), acquire(A), release(A)]]).unwrap();
    let Outcome::Stuck { trace, .. } = check_locks(&programs, ROOM) else {
        panic!("a re-acquire must be stuck")
    };
    assert_eq!(
        diagnose(&programs, trace.last()).map(|diagnosis| match diagnosis {
            Diagnosis::Cycle(cycle) => cycle.edges().to_vec(),
            Diagnosis::Leak { .. } => Vec::new(),
        }),
        Some(vec![WaitEdge {
            waiter: ThreadId(0),
            lock: A
        }])
    );
    assert!(matches!(
        check_order(&programs, &[0]),
        Err(OrderRefusal::OutOfOrder { held, requested, .. }) if held == A && requested == A
    ));
}

#[test]
fn errors_name_the_offending_value() {
    use alloc::string::ToString;

    use super::Malformed;

    let site = Site {
        thread: ThreadId(2),
        position: 5,
    };
    assert_eq!(
        ProgramError::UnheldRelease { site, lock: B }.to_string(),
        "thread 2 at position 5 releases lock 1, which it does not hold"
    );
    assert_eq!(
        ProgramError::TooLong {
            thread: ThreadId(3),
            length: 9
        }
        .to_string(),
        "thread 3 has 9 operations, above the length limit"
    );
    assert_eq!(
        OrderRefusal::OutOfOrder {
            site,
            held: B,
            requested: A
        }
        .to_string(),
        "thread 2 at position 5 acquires lock 0 while it holds lock 1, which is not ranked below it"
    );
    assert_eq!(
        Malformed.to_string(),
        "lock state does not fit the programs"
    );
}

fn edges(diagnosis: Option<Diagnosis>) -> Vec<WaitEdge> {
    match diagnosis {
        Some(Diagnosis::Cycle(cycle)) => cycle.edges().to_vec(),
        other => panic!("expected a wait-for cycle, found {other:?}"),
    }
}

fn edge(waiter: u8, lock: LockId) -> WaitEdge {
    WaitEdge {
        waiter: ThreadId(waiter),
        lock,
    }
}

fn abba() -> Vec<Vec<Op>> {
    vec![
        vec![acquire(A), acquire(B), release(B), release(A)],
        vec![acquire(B), acquire(A), release(A), release(B)],
    ]
}

#[test]
fn ab_ba_two_cycle() {
    let programs = Programs::new(2, abba()).unwrap();
    assert_eq!(programs.balance(), Balance::Balanced);
    let Outcome::Stuck { refusal, trace, .. } = check_locks(&programs, ROOM) else {
        panic!("AB/BA must be stuck")
    };
    assert_eq!(refusal.thread, ThreadId(0));
    let last = trace.last();
    assert_eq!(
        (last.position(ThreadId(0)), last.position(ThreadId(1))),
        (Some(1), Some(1))
    );
    assert_eq!(
        (last.holder(A), last.holder(B)),
        (Some(ThreadId(0)), Some(ThreadId(1)))
    );
    assert_eq!(edges(diagnose(&programs, last)), [edge(0, B), edge(1, A)]);
}

#[test]
fn ab_ab_ordered_complete() {
    let order = vec![acquire(A), acquire(B), release(B), release(A)];
    let programs = Programs::new(2, vec![order.clone(), order]).unwrap();
    assert_eq!(check_order(&programs, &[0, 1]), Ok(()));
    assert_eq!(
        check_order(&programs, &[1, 0]),
        Err(OrderRefusal::OutOfOrder {
            site: Site {
                thread: ThreadId(0),
                position: 1
            },
            held: A,
            requested: B
        })
    );
    assert!(matches!(
        check_locks(&programs, ROOM),
        Outcome::Complete(stats) if stats.terminals == 1 && stats.expanded == stats.states
    ));
}

#[test]
fn self_reacquire_one_cycle() {
    let programs = Programs::new(1, vec![vec![acquire(A), acquire(A), release(A)]]).unwrap();
    assert_eq!(programs.balance(), Balance::Balanced);
    let Outcome::Stuck { trace, .. } = check_locks(&programs, ROOM) else {
        panic!("a re-acquire must be stuck")
    };
    assert_eq!(trace.steps().len(), 1);
    assert_eq!(edges(diagnose(&programs, trace.last())), [edge(0, A)]);
}

#[test]
fn leaked_guard_finished_holder() {
    let programs = Programs::new(1, vec![vec![acquire(A)], vec![acquire(A), release(A)]]).unwrap();
    assert_eq!(
        programs.balance(),
        Balance::Leaks {
            thread: ThreadId(0),
            lock: A
        }
    );
    assert_eq!(
        check_order(&programs, &[0]),
        Err(OrderRefusal::Unbalanced {
            thread: ThreadId(0),
            lock: A
        })
    );
    let Outcome::Stuck { refusal, trace, .. } = check_locks(&programs, ROOM) else {
        panic!("a leaked guard must be stuck")
    };
    assert_eq!(refusal.thread, ThreadId(1));
    assert_eq!(
        diagnose(&programs, trace.last()),
        Some(Diagnosis::Leak {
            waiter: ThreadId(1),
            lock: A,
            holder: ThreadId(0)
        })
    );
}

#[test]
fn bystander_partial_deadlock() {
    let mut threads = abba();
    threads.push(vec![acquire(C), release(C)]);
    let programs = Programs::new(3, threads).unwrap();
    let Outcome::Stuck { trace, .. } = check_locks(&programs, ROOM) else {
        panic!("the AB/BA pair must leave a stuck state")
    };
    let last = trace.last();
    assert_eq!(last.position(ThreadId(2)), Some(2));
    assert_eq!(edges(diagnose(&programs, last)), [edge(0, B), edge(1, A)]);
}

#[test]
fn unheld_release_refused() {
    assert_eq!(
        Programs::new(1, vec![vec![release(A)]]),
        Err(ProgramError::UnheldRelease {
            site: Site {
                thread: ThreadId(0),
                position: 0
            },
            lock: A
        })
    );
}

#[test]
fn wait_chain_entering_a_cycle_reports_only_the_cycle() {
    // Thread 0 waits for thread 1, which is on a cycle with thread 2.
    let programs = Programs::new(
        2,
        vec![
            vec![acquire(A), release(A)],
            vec![acquire(A), acquire(B), release(B), release(A)],
            vec![acquire(B), acquire(A), release(A), release(B)],
        ],
    )
    .unwrap();
    let state = LockState {
        next: vec![0, 1, 1],
        holder: vec![Holder::Held(ThreadId(1)), Holder::Held(ThreadId(2))],
    };
    assert_eq!(edges(diagnose(&programs, &state)), [edge(1, B), edge(2, A)]);
}

#[test]
fn empty_programs_complete_at_the_root() {
    let programs = Programs::new(0, Vec::new()).unwrap();
    assert!(matches!(
        check_locks(&programs, ROOM),
        Outcome::Complete(stats) if stats.states == 1 && stats.terminals == 1
    ));
    let programs = Programs::new(1, vec![Vec::new(), Vec::new()]).unwrap();
    assert_eq!(check_order(&programs, &[7]), Ok(()));
    let Outcome::Complete(stats) = check_locks(&programs, ROOM) else {
        panic!("empty programs must complete")
    };
    assert_eq!((stats.states, stats.edges, stats.terminals), (1, 0, 1));
    assert_eq!(diagnose(&programs, &programs_root(&programs)), None);
}

fn programs_root(programs: &Programs) -> LockState {
    use crate::kripke::Model;
    programs.initial(0).unwrap().unwrap()
}
