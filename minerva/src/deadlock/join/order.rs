//! Static resource order for finite mutex and one-use completion scripts.
//!
//! Each request is strictly above its caller's completion and every mutex held
//! at that prefix. Balance and global join linearity are required separately:
//! a retained mutex or a spent completion can block without a wait cycle.

extern crate alloc;

use super::super::{first_unranked, rank_at};
use super::{
    Balance, JoinLinearity, JoinTarget, LockId, Op, Programs, Site, ThreadId, record, site_at,
    thread_at,
};

/// A requested mutex or a prestarted thread's one-use completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Resource {
    Mutex(LockId),
    Completion(JoinTarget),
}

/// Why the mixed resource-order policy does not apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub(crate) enum OrderRefusal {
    /// The mutex rank table must have one entry per mutex.
    #[error("{found} mutex ranks for {expected} mutexes")]
    MutexRankCount { expected: usize, found: usize },
    /// The completion rank table must have one entry per prestarted thread.
    #[error("{found} completion ranks for {expected} threads")]
    CompletionRankCount { expected: usize, found: usize },
    /// Every script must finish with no mutex held.
    #[error("thread {} ends holding mutex {}", .thread.0, .lock.0)]
    Leaks { thread: ThreadId, lock: LockId },
    /// A completion may have at most one consumer across all scripts.
    #[error(
        "completion {} is consumed at thread {} position {} and thread {} position {}",
        .target.0, .first.thread.0, .first.position, .second.thread.0, .second.position
    )]
    Nonlinear {
        target: JoinTarget,
        first: Site,
        second: Site,
    },
    /// The caller's completion is not strictly below this request.
    #[error(
        "thread {} at position {} requests {requested:?}, which is not ranked above its completion",
        .site.thread.0, .site.position
    )]
    CompletionOrder { site: Site, requested: Resource },
    /// A mutex held at the request prefix is not strictly below the request.
    #[error(
        "thread {} at position {} requests {requested:?} while holding mutex {}, which is not ranked below it",
        .site.thread.0, .site.position, .held.0
    )]
    HeldOrder {
        site: Site,
        held: LockId,
        requested: Resource,
    },
}

fn requested_rank(
    programs: &Programs,
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
    requested: Resource,
) -> Result<u32, OrderRefusal> {
    match requested {
        Resource::Mutex(lock) => match rank_at(mutex_ranks, lock.index()) {
            Some(rank) => Ok(rank),
            // Unreachable after the dimension check on constructor-validated programs.
            None => Err(OrderRefusal::MutexRankCount {
                expected: usize::from(programs.locks),
                found: mutex_ranks.len(),
            }),
        },
        Resource::Completion(target) => match rank_at(completion_ranks, target.index()) {
            Some(rank) => Ok(rank),
            None => Err(OrderRefusal::CompletionRankCount {
                expected: programs.threads.len(),
                found: completion_ranks.len(),
            }),
        },
    }
}

fn check_request(
    programs: &Programs,
    site: Site,
    held: &[bool],
    requested: Resource,
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    match requested_rank(programs, mutex_ranks, completion_ranks, requested) {
        Err(refusal) => Err(refusal),
        Ok(rank) => match rank_at(completion_ranks, site.thread.index()) {
            // The caller is one of the validated prestarted threads.
            None => Err(OrderRefusal::CompletionRankCount {
                expected: programs.threads.len(),
                found: completion_ranks.len(),
            }),
            Some(own) => {
                if own >= rank {
                    Err(OrderRefusal::CompletionOrder { site, requested })
                } else {
                    match first_unranked(held, mutex_ranks, rank) {
                        None => Ok(()),
                        Some(held) => Err(OrderRefusal::HeldOrder {
                            site,
                            held,
                            requested,
                        }),
                    }
                }
            }
        },
    }
}

fn check_op(
    programs: &Programs,
    site: Site,
    held: &[bool],
    op: Op,
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    match op {
        Op::Release(_) => Ok(()),
        Op::Acquire(lock) => check_request(
            programs,
            site,
            held,
            Resource::Mutex(lock),
            mutex_ranks,
            completion_ranks,
        ),
        Op::Join(target) => check_request(
            programs,
            site,
            held,
            Resource::Completion(target),
            mutex_ranks,
            completion_ranks,
        ),
    }
}

fn order_thread(
    programs: &Programs,
    thread: ThreadId,
    ops: &[Op],
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    let mut held = alloc::vec![false; usize::from(programs.locks)];
    let mut failure = None;
    let mut position = 0;
    while failure.is_none() && position < ops.len() {
        // Constructor validation bounds the operation and every resource it names.
        let op = ops[position];
        match check_op(
            programs,
            site_at(thread, position),
            &held,
            op,
            mutex_ranks,
            completion_ranks,
        ) {
            Ok(()) => record(&mut held, op),
            Err(refusal) => failure = Some(refusal),
        }
        position += 1;
    }
    match failure {
        None => Ok(()),
        Some(refusal) => Err(refusal),
    }
}

fn order_threads(
    programs: &Programs,
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    let mut failure = None;
    let mut index = 0;
    while failure.is_none() && index < programs.threads.len() {
        if let Err(refusal) = order_thread(
            programs,
            thread_at(index),
            &programs.threads[index],
            mutex_ranks,
            completion_ranks,
        ) {
            failure = Some(refusal);
        }
        index += 1;
    }
    match failure {
        None => Ok(()),
        Some(refusal) => Err(refusal),
    }
}

/// Check one strict rank order over the disjoint mutex and completion resources.
/// Each acquire or join must exceed its caller's completion and all mutexes held
/// before that operation. Releases have no rank condition. The constructor
/// supplies well-formedness; this policy also requires balance and join linearity.
///
/// # Errors
/// Refuses mutex rank shape, completion rank shape, the recorded first leak,
/// then the recorded first duplicate consumer, in that order. Request refusals
/// use thread and position order, checking the caller's completion before the
/// least held mutex that is not ranked below the requested resource.
pub(crate) fn check_order(
    programs: &Programs,
    mutex_ranks: &[u32],
    completion_ranks: &[u32],
) -> Result<(), OrderRefusal> {
    if mutex_ranks.len() != usize::from(programs.locks) {
        return Err(OrderRefusal::MutexRankCount {
            expected: usize::from(programs.locks),
            found: mutex_ranks.len(),
        });
    }
    if completion_ranks.len() != programs.threads.len() {
        return Err(OrderRefusal::CompletionRankCount {
            expected: programs.threads.len(),
            found: completion_ranks.len(),
        });
    }
    match programs.balance {
        Balance::Leaks { thread, lock } => Err(OrderRefusal::Leaks { thread, lock }),
        Balance::Balanced => match programs.join_linearity {
            JoinLinearity::Conflict {
                target,
                first,
                second,
            } => Err(OrderRefusal::Nonlinear {
                target,
                first,
                second,
            }),
            JoinLinearity::Linear => order_threads(programs, mutex_ranks, completion_ranks),
        },
    }
}

#[cfg(test)]
mod tests;
