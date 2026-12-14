extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

use proptest::prelude::*;

use crate::kripke::{Limits, Outcome};

use super::super::check_mixed;
use super::{
    JoinTarget, LockId, Op, OrderRefusal, Programs, Resource, Site, ThreadId, check_order,
    check_request, requested_rank,
};

const A: LockId = LockId::new(0);
const B: LockId = LockId::new(1);
const C: LockId = LockId::new(2);

// The generated families have at most three threads and six operations per
// thread. Their positions alone bound reachable states by 7^3; these budgets
// also cover the explorer's linear equality comparisons and all outgoing rows.
const ROOM: Limits = Limits {
    states: 4096,
    edges: 16_384,
    work: 2_000_000,
    trace_links: 4095,
};

fn join(index: u8) -> Op {
    Op::Join(JoinTarget::new(index))
}

fn site(thread: usize, position: usize) -> Site {
    Site {
        thread: ThreadId(u8::try_from(thread).unwrap()),
        position: u16::try_from(position).unwrap(),
    }
}

fn lock_at(index: usize) -> LockId {
    LockId::new(u16::try_from(index).unwrap())
}

#[test]
fn held_across_join_rejects_the_mutex_completion_deadlock() {
    let programs = Programs::new(
        1,
        vec![
            vec![Op::Acquire(A), join(1), Op::Release(A)],
            vec![Op::Acquire(A), Op::Release(A)],
        ],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[3], &[0, 2]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 1),
            held: A,
            requested: Resource::Completion(JoinTarget::new(1)),
        })
    );
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn release_before_join_accepts_and_completes_every_interleaving() {
    let programs = Programs::new(
        1,
        vec![
            vec![Op::Acquire(A), Op::Release(A), join(1)],
            vec![Op::Acquire(A), Op::Release(A)],
        ],
    )
    .unwrap();
    assert_eq!(check_order(&programs, &[3], &[0, 2]), Ok(()));
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn self_join_refuses_its_own_completion_tie() {
    let programs = Programs::new(0, vec![vec![join(0)]]).unwrap();
    for rank in [0, 1, u32::MAX] {
        assert_eq!(
            check_order(&programs, &[], &[rank]),
            Err(OrderRefusal::CompletionOrder {
                site: site(0, 0),
                requested: Resource::Completion(JoinTarget::new(0)),
            })
        );
    }
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn reacquire_refuses_the_already_held_mutex() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A), Op::Acquire(A), Op::Release(A)]],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[1], &[0]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 1),
            held: A,
            requested: Resource::Mutex(A),
        })
    );
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn own_completion_must_be_strictly_below_each_acquire_and_join() {
    let acquire = Programs::new(1, vec![vec![Op::Acquire(A), Op::Release(A)]]).unwrap();
    for own in [1, 2] {
        assert_eq!(
            check_order(&acquire, &[1], &[own]),
            Err(OrderRefusal::CompletionOrder {
                site: site(0, 0),
                requested: Resource::Mutex(A),
            })
        );
    }
    let joining = Programs::new(0, vec![vec![join(1)], vec![]]).unwrap();
    for own in [1, 2] {
        assert_eq!(
            check_order(&joining, &[], &[own, 1]),
            Err(OrderRefusal::CompletionOrder {
                site: site(0, 0),
                requested: Resource::Completion(JoinTarget::new(1)),
            })
        );
    }
}

#[test]
fn held_mutex_ties_reject_both_mutex_and_completion_requests() {
    let mutex = Programs::new(
        2,
        vec![vec![
            Op::Acquire(A),
            Op::Acquire(B),
            Op::Release(B),
            Op::Release(A),
        ]],
    )
    .unwrap();
    assert_eq!(
        check_order(&mutex, &[1, 1], &[0]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 1),
            held: A,
            requested: Resource::Mutex(B),
        })
    );
    let completion = Programs::new(
        1,
        vec![vec![Op::Acquire(A), join(1), Op::Release(A)], vec![]],
    )
    .unwrap();
    assert_eq!(
        check_order(&completion, &[1], &[0, 1]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 1),
            held: A,
            requested: Resource::Completion(JoinTarget::new(1)),
        })
    );
}

#[test]
fn completion_refusal_precedes_a_held_mutex_refusal_at_the_same_site() {
    let acquire = Programs::new(
        2,
        vec![vec![
            Op::Acquire(A),
            Op::Acquire(B),
            Op::Release(B),
            Op::Release(A),
        ]],
    )
    .unwrap();
    assert_eq!(
        check_order(&acquire, &[3, 2], &[2]),
        Err(OrderRefusal::CompletionOrder {
            site: site(0, 1),
            requested: Resource::Mutex(B),
        })
    );
    let joining = Programs::new(
        1,
        vec![vec![Op::Acquire(A), join(1), Op::Release(A)], vec![]],
    )
    .unwrap();
    assert_eq!(
        check_order(&joining, &[3], &[2, 1]),
        Err(OrderRefusal::CompletionOrder {
            site: site(0, 1),
            requested: Resource::Completion(JoinTarget::new(1)),
        })
    );
}

#[test]
fn least_held_lock_is_chosen_by_index_instead_of_acquisition_order() {
    let programs = Programs::new(
        2,
        vec![
            vec![
                Op::Acquire(B),
                Op::Acquire(A),
                join(1),
                Op::Release(A),
                Op::Release(B),
            ],
            vec![],
        ],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[2, 1], &[0, 1]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 2),
            held: A,
            requested: Resource::Completion(JoinTarget::new(1)),
        })
    );
}

#[test]
fn least_violating_held_lock_skips_lower_ranked_mutexes() {
    let programs = Programs::new(
        3,
        vec![vec![
            Op::Acquire(A),
            Op::Acquire(B),
            Op::Acquire(C),
            Op::Release(C),
            Op::Release(B),
            Op::Release(A),
        ]],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[1, 2, 2], &[0]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 2),
            held: B,
            requested: Resource::Mutex(C),
        })
    );
}

#[test]
fn first_failing_site_uses_thread_order_before_position_order() {
    let programs = Programs::new(
        3,
        vec![
            vec![
                Op::Acquire(B),
                Op::Release(B),
                Op::Acquire(A),
                Op::Acquire(A),
                Op::Release(A),
            ],
            vec![Op::Acquire(C), Op::Release(C)],
        ],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[1, 2, 0], &[0, 2]),
        Err(OrderRefusal::HeldOrder {
            site: site(0, 3),
            held: A,
            requested: Resource::Mutex(A),
        })
    );
}

#[test]
fn both_rank_shapes_precede_leaks_linearity_and_request_refusals() {
    let programs = Programs::new(
        2,
        vec![
            vec![Op::Acquire(B), Op::Acquire(A), join(1), join(1)],
            vec![],
        ],
    )
    .unwrap();
    for ranks in [vec![], vec![0], vec![0, 0, 0]] {
        assert_eq!(
            check_order(&programs, &ranks, &[]),
            Err(OrderRefusal::MutexRankCount {
                expected: 2,
                found: ranks.len(),
            })
        );
    }
    for ranks in [vec![], vec![0], vec![0, 0, 0]] {
        assert_eq!(
            check_order(&programs, &[0, 0], &ranks),
            Err(OrderRefusal::CompletionRankCount {
                expected: 2,
                found: ranks.len(),
            })
        );
    }
    assert_eq!(
        check_order(&programs, &[0, 0], &[0, 0]),
        Err(OrderRefusal::Leaks {
            thread: ThreadId(0),
            lock: A,
        })
    );
}

#[test]
fn first_recorded_leak_precedes_a_duplicate_consumer_and_rank_failure() {
    let programs = Programs::new(
        2,
        vec![
            vec![Op::Acquire(B), Op::Acquire(A), join(1), join(1)],
            vec![Op::Acquire(B)],
        ],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[0, 0], &[0, 0]),
        Err(OrderRefusal::Leaks {
            thread: ThreadId(0),
            lock: A,
        })
    );
}

#[test]
fn leaking_guard_is_rejected_even_when_every_request_is_ranked() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A)], vec![Op::Acquire(A), Op::Release(A)]],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[1], &[0, 0]),
        Err(OrderRefusal::Leaks {
            thread: ThreadId(0),
            lock: A,
        })
    );
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn repeated_consumer_is_rejected_even_when_both_joins_are_ranked() {
    let programs = Programs::new(0, vec![vec![], vec![join(0), join(0)]]).unwrap();
    assert_eq!(
        check_order(&programs, &[], &[1, 0]),
        Err(OrderRefusal::Nonlinear {
            target: JoinTarget::new(0),
            first: site(1, 0),
            second: site(1, 1),
        })
    );
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn shared_consumers_are_rejected_even_when_each_join_is_ranked() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)], vec![join(0)]]).unwrap();
    assert_eq!(
        check_order(&programs, &[], &[2, 0, 1]),
        Err(OrderRefusal::Nonlinear {
            target: JoinTarget::new(0),
            first: site(1, 0),
            second: site(2, 0),
        })
    );
    assert!(matches!(
        check_mixed(&programs, ROOM),
        Outcome::Stuck { .. }
    ));
}

#[test]
fn recorded_first_duplicate_precedes_request_failures() {
    let programs = Programs::new(
        0,
        vec![vec![join(2), join(1), join(2)], vec![join(1)], vec![]],
    )
    .unwrap();
    assert_eq!(
        check_order(&programs, &[], &[2, 1, 0]),
        Err(OrderRefusal::Nonlinear {
            target: JoinTarget::new(2),
            first: site(0, 0),
            second: site(0, 2),
        })
    );
}

#[test]
fn empty_programs_and_zero_mutex_ranges_need_no_default_resource() {
    for (locks, scripts, mutex, completion) in [
        (0, vec![], vec![], vec![]),
        (2, vec![], vec![u32::MAX, 0], vec![]),
        (0, vec![vec![], vec![]], vec![], vec![u32::MAX, 0]),
    ] {
        let programs = Programs::new(locks, scripts).unwrap();
        assert_eq!(check_order(&programs, &mutex, &completion), Ok(()));
        assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
    }
}

#[test]
fn an_empty_target_can_be_ranked_above_its_caller_without_mutexes() {
    let programs = Programs::new(0, vec![vec![], vec![join(0)]]).unwrap();
    assert_eq!(check_order(&programs, &[], &[1, 0]), Ok(()));
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn a_safe_held_across_join_and_its_release_are_accepted() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A), join(1), Op::Release(A)], vec![]],
    )
    .unwrap();
    assert_eq!(check_order(&programs, &[1], &[0, 2]), Ok(()));
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn equal_numeric_mutex_and_completion_indices_have_independent_ranks() {
    let programs = Programs::new(
        1,
        vec![vec![], vec![Op::Acquire(A), join(0), Op::Release(A)]],
    )
    .unwrap();
    assert_ne!(Resource::Mutex(A), Resource::Completion(JoinTarget::new(0)));
    assert_eq!(check_order(&programs, &[1], &[2, 0]), Ok(()));
    assert_eq!(
        check_order(&programs, &[1], &[1, 0]),
        Err(OrderRefusal::HeldOrder {
            site: site(1, 1),
            held: A,
            requested: Resource::Completion(JoinTarget::new(0)),
        })
    );
    assert!(matches!(check_mixed(&programs, ROOM), Outcome::Complete(_)));
}

#[test]
fn rank_extremes_use_strict_comparison_without_arithmetic() {
    let programs = Programs::new(1, vec![vec![Op::Acquire(A), Op::Release(A)]]).unwrap();
    assert_eq!(check_order(&programs, &[u32::MAX], &[u32::MAX - 1]), Ok(()));
    assert_eq!(
        check_order(&programs, &[u32::MAX], &[u32::MAX]),
        Err(OrderRefusal::CompletionOrder {
            site: site(0, 0),
            requested: Resource::Mutex(A),
        })
    );
}

#[test]
fn missing_helper_lookups_refuse_instead_of_accepting() {
    let programs = Programs::new(
        1,
        vec![vec![Op::Acquire(A), Op::Release(A), join(1)], vec![]],
    )
    .unwrap();
    assert_eq!(
        requested_rank(&programs, &[], &[0, 2], Resource::Mutex(A)),
        Err(OrderRefusal::MutexRankCount {
            expected: 1,
            found: 0
        })
    );
    assert_eq!(
        requested_rank(
            &programs,
            &[1],
            &[0],
            Resource::Completion(JoinTarget::new(1))
        ),
        Err(OrderRefusal::CompletionRankCount {
            expected: 2,
            found: 1
        })
    );
    assert_eq!(
        check_request(
            &programs,
            site(0, 0),
            &[false],
            Resource::Mutex(A),
            &[1],
            &[]
        ),
        Err(OrderRefusal::CompletionRankCount {
            expected: 2,
            found: 0
        })
    );
}

// Independent prefix oracle: membership is reconstructed from the last
// matching acquire/release in each prefix, not a bitmap updated by record.
fn prefix_holds(ops: &[Op], position: usize, lock: LockId) -> bool {
    ops[..position]
        .iter()
        .rev()
        .find_map(|&op| match op {
            Op::Acquire(candidate) if candidate == lock => Some(true),
            Op::Release(candidate) if candidate == lock => Some(false),
            _ => None,
        })
        .unwrap_or(false)
}

fn prefix_oracle(
    locks: usize,
    scripts: &[Vec<Op>],
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    if mutex_ranks.len() != locks {
        return Err(OrderRefusal::MutexRankCount {
            expected: locks,
            found: mutex_ranks.len(),
        });
    }
    if completion_ranks.len() != scripts.len() {
        return Err(OrderRefusal::CompletionRankCount {
            expected: scripts.len(),
            found: completion_ranks.len(),
        });
    }
    for (thread, ops) in scripts.iter().enumerate() {
        if let Some(lock) = (0..locks).find(|&lock| prefix_holds(ops, ops.len(), lock_at(lock))) {
            return Err(OrderRefusal::Leaks {
                thread: site(thread, 0).thread,
                lock: lock_at(lock),
            });
        }
    }
    let consumers: Vec<(JoinTarget, Site)> = scripts
        .iter()
        .enumerate()
        .flat_map(|(thread, ops)| {
            ops.iter()
                .enumerate()
                .filter_map(move |(position, &op)| match op {
                    Op::Join(target) => Some((target, site(thread, position))),
                    _ => None,
                })
        })
        .collect();
    for (index, &(target, second)) in consumers.iter().enumerate() {
        if let Some(&(_, first)) = consumers[..index]
            .iter()
            .find(|&&(earlier, _)| earlier == target)
        {
            return Err(OrderRefusal::Nonlinear {
                target,
                first,
                second,
            });
        }
    }
    for (thread, ops) in scripts.iter().enumerate() {
        for (position, &op) in ops.iter().enumerate() {
            let requested = match op {
                Op::Acquire(lock) => Resource::Mutex(lock),
                Op::Join(target) => Resource::Completion(target),
                Op::Release(_) => continue,
            };
            let rank = match requested {
                Resource::Mutex(lock) => mutex_ranks[lock.index()],
                Resource::Completion(target) => completion_ranks[target.index()],
            };
            if completion_ranks[thread] >= rank {
                return Err(OrderRefusal::CompletionOrder {
                    site: site(thread, position),
                    requested,
                });
            }
            if let Some(lock) = (0..locks).find(|&lock| {
                prefix_holds(ops, position, lock_at(lock)) && mutex_ranks[lock] >= rank
            }) {
                return Err(OrderRefusal::HeldOrder {
                    site: site(thread, position),
                    held: lock_at(lock),
                    requested,
                });
            }
        }
    }
    Ok(())
}

fn shape(raw: &[(u8, usize)], close: bool, locks: usize, threads: usize) -> Vec<Op> {
    let mut held = vec![false; locks];
    let mut ops = Vec::new();
    for &(kind, index) in raw {
        if kind == 2 || locks == 0 {
            ops.push(join(u8::try_from(index % threads).unwrap()));
        } else {
            let lock = index % locks;
            if kind == 1 && held[lock] {
                ops.push(Op::Release(lock_at(lock)));
                held[lock] = false;
            } else {
                ops.push(Op::Acquire(lock_at(lock)));
                held[lock] = true;
            }
        }
    }
    if close {
        for (lock, &held) in held.iter().enumerate() {
            if held {
                ops.push(Op::Release(lock_at(lock)));
            }
        }
    }
    ops
}

fn admitted_scripts() -> impl Strategy<Value = (usize, Vec<Vec<Op>>)> {
    (0_usize..=3, 0_usize..=2).prop_flat_map(|(threads, locks)| {
        let row = (
            prop::collection::vec((0_u8..3, 0_usize..3), 0..=4),
            any::<bool>(),
        );
        prop::collection::vec(row, threads).prop_map(move |rows| {
            let scripts = rows
                .iter()
                .map(|(raw, close)| shape(raw, *close, locks, threads))
                .collect();
            (locks, scripts)
        })
    })
}

type RankedScripts = (usize, Vec<Vec<Op>>, Vec<u32>, Vec<u32>);

fn arbitrary_rank_shapes() -> impl Strategy<Value = RankedScripts> {
    admitted_scripts().prop_flat_map(|(locks, scripts)| {
        let ranks = prop_oneof![4 => 0_u32..=6, 1 => Just(u32::MAX)];
        let mutex = prop::collection::vec(ranks.clone(), 0..=locks + 1);
        let completion = prop::collection::vec(ranks, 0..=scripts.len() + 1);
        (Just(locks), Just(scripts), mutex, completion)
    })
}

fn exact_rank_shapes() -> impl Strategy<Value = RankedScripts> {
    admitted_scripts().prop_flat_map(|(locks, scripts)| {
        let mutex = prop::collection::vec(0_u32..=6, locks);
        let completion = prop::collection::vec(0_u32..=6, scripts.len());
        (Just(locks), Just(scripts), mutex, completion)
    })
}

fn ordered_scripts() -> impl Strategy<Value = RankedScripts> {
    (
        2_usize..=3,
        0_usize..=3,
        0_u32..=8,
        1_u32..=4,
        prop::collection::vec((any::<bool>(), 0_usize..3), 3),
        prop::collection::vec((any::<bool>(), any::<bool>(), 0_usize..3, any::<bool>()), 3),
    )
        .prop_map(
            |(threads, locks, base, stride, join_choices, mutex_choices)| {
                // Completions and mutexes alternate in one strict order. Targets are
                // allocated once to a lower-ranked caller; each row acquires sorted
                // eligible mutexes, then either releases before all joins or holds only
                // mutexes below its lowest join. This gives non-vacuous admitted cases.
                let completion: Vec<u32> = (0..threads)
                    .map(|thread| base + stride * (2 * u32::try_from(thread).unwrap()))
                    .collect();
                let mutex: Vec<u32> = (0..locks)
                    .map(|lock| base + stride * (2 * u32::try_from(lock).unwrap() + 1))
                    .collect();
                let mut targets = vec![Vec::new(); threads];
                for target in 1..threads {
                    let (enabled, caller) = join_choices[target];
                    if enabled {
                        targets[caller % target].push(target);
                    }
                }
                let mut scripts = Vec::new();
                for thread in 0..threads {
                    let (enabled, nested, choice, hold) = mutex_choices[thread];
                    let mut acquired = Vec::new();
                    if enabled && thread < locks {
                        let first = thread + choice % (locks - thread);
                        acquired.push(first);
                        if nested && first + 1 < locks {
                            acquired.push(first + 1);
                        }
                    }
                    let keep = hold
                        && targets[thread]
                            .first()
                            .is_some_and(|&target| acquired.iter().all(|&lock| lock < target));
                    let mut ops: Vec<Op> = acquired
                        .iter()
                        .map(|&lock| Op::Acquire(lock_at(lock)))
                        .collect();
                    if !keep {
                        ops.extend(
                            acquired
                                .iter()
                                .rev()
                                .map(|&lock| Op::Release(lock_at(lock))),
                        );
                    }
                    ops.extend(
                        targets[thread]
                            .iter()
                            .map(|&target| join(u8::try_from(target).unwrap())),
                    );
                    if keep {
                        ops.extend(
                            acquired
                                .iter()
                                .rev()
                                .map(|&lock| Op::Release(lock_at(lock))),
                        );
                    }
                    scripts.push(ops);
                }
                if scripts.iter().all(Vec::is_empty) {
                    scripts[0].push(join(u8::try_from(threads - 1).unwrap()));
                }
                (locks, scripts, mutex, completion)
            },
        )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn checker_refusals_match_the_independent_prefix_oracle(
        (locks, scripts, mutex, completion) in arbitrary_rank_shapes(),
    ) {
        let programs = Programs::new(locks, scripts.clone()).unwrap();
        prop_assert_eq!(
            check_order(&programs, &mutex, &completion),
            prefix_oracle(locks, &scripts, &mutex, &completion),
        );
    }

    #[test]
    fn an_accepted_admitted_family_requires_explorer_complete(
        (locks, scripts, mutex, completion) in exact_rank_shapes(),
    ) {
        let programs = Programs::new(locks, scripts.clone()).unwrap();
        let result = check_order(&programs, &mutex, &completion);
        prop_assert_eq!(result, prefix_oracle(locks, &scripts, &mutex, &completion));
        if result.is_ok() {
            let outcome = check_mixed(&programs, ROOM);
            prop_assert!(matches!(outcome, Outcome::Complete(_)), "unexpected outcome {outcome:?}");
        }
    }

    #[test]
    fn constructed_balanced_linear_ordered_families_always_complete(
        (locks, scripts, mutex, completion) in ordered_scripts(),
    ) {
        let programs = Programs::new(locks, scripts.clone()).unwrap();
        prop_assert!(scripts.iter().any(|ops| !ops.is_empty()));
        prop_assert_eq!(prefix_oracle(locks, &scripts, &mutex, &completion), Ok(()));
        prop_assert_eq!(check_order(&programs, &mutex, &completion), Ok(()));
        let outcome = check_mixed(&programs, ROOM);
        prop_assert!(matches!(outcome, Outcome::Complete(_)), "unexpected outcome {outcome:?}");
    }
}
