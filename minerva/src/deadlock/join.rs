//! Finite, prestarted mutex and one-use completion scripts.
//!
//! [`Programs::new`] checks bounded indices and release ownership, then records
//! balance and global join linearity without requiring either. A join advances
//! its caller and consumes a finished target's completion in one step. Repeated
//! and competing joins are admitted; the spent completion disables later joins.
//! Finality means all scripts finished, including when guards or unjoined
//! completions remain. This model makes no native spawn, panic, unwind, or
//! `JoinHandle` claim, and supplies no mutex-order-only completion law.
#![allow(dead_code, clippy::redundant_pub_crate)]
#![allow(
    clippy::option_if_let_else,
    clippy::manual_map,
    clippy::single_match_else,
    reason = "explicit matches stay within the pinned Aeneas subset"
)]
extern crate alloc;

pub(crate) mod order;

use alloc::vec::Vec;

use crate::kripke::{Final, Invariant, Limits, Model, Outcome, Successor};

use super::{
    Balance, Holder, LockId, MAX_LENGTH, MAX_LOCKS, MAX_THREADS, Site, ThreadId, first_held,
    held_at, holder_at, lock_count, position_at, set_held, site_at, thread_at,
};

/// A raw join target. [`Programs::new`] checks it against the actual thread count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct JoinTarget(u8);

impl JoinTarget {
    pub(crate) const fn new(index: u8) -> Self {
        Self(index)
    }

    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// One operation in a fixed mutex/completion script, as `Join.Op`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Acquire(LockId),
    Release(LockId),
    Join(JoinTarget),
}

/// The first constructor refusal, in thread and operation order. A thread's
/// length refusal precedes its operation refusals; global limits precede scans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub(crate) enum ProgramError {
    #[error("{count} threads exceed the thread limit")]
    TooManyThreads { count: usize },
    #[error("{count} locks exceed the lock limit")]
    TooManyLocks { count: usize },
    #[error("thread {} has {length} operations, above the length limit", .thread.0)]
    TooLong { thread: ThreadId, length: usize },
    #[error(
        "thread {} at position {} names lock {}, outside the lock range",
        .site.thread.0, .site.position, .lock.0
    )]
    UnknownLock { site: Site, lock: LockId },
    #[error(
        "thread {} at position {} releases lock {}, which it does not hold",
        .site.thread.0, .site.position, .lock.0
    )]
    UnheldRelease { site: Site, lock: LockId },
    #[error(
        "thread {} at position {} names join target {}, outside the thread range",
        .site.thread.0, .site.position, .target.0
    )]
    UnknownTarget { site: Site, target: JoinTarget },
}

/// Whether every target occurs at most once across all scripts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum JoinLinearity {
    Linear,
    /// The first repeated target in scan order, with its first and conflicting sites.
    Conflict {
        target: JoinTarget,
        first: Site,
        second: Site,
    },
}

/// Validated indices and well-formed releases. All threads already exist at the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Programs {
    threads: Vec<Vec<Op>>,
    locks: u16,
    balance: Balance,
    join_linearity: JoinLinearity,
}

fn check_op(
    site: Site,
    held: &[bool],
    op: Op,
    locks: u16,
    threads: usize,
) -> Result<(), ProgramError> {
    match op {
        Op::Acquire(lock) => {
            if lock.index() < usize::from(locks) {
                Ok(())
            } else {
                Err(ProgramError::UnknownLock { site, lock })
            }
        }
        Op::Release(lock) => {
            if lock.index() >= usize::from(locks) {
                Err(ProgramError::UnknownLock { site, lock })
            } else if held_at(held, lock.index()) {
                Ok(())
            } else {
                Err(ProgramError::UnheldRelease { site, lock })
            }
        }
        Op::Join(target) => {
            if target.index() < threads {
                Ok(())
            } else {
                Err(ProgramError::UnknownTarget { site, target })
            }
        }
    }
}

fn record(held: &mut [bool], op: Op) {
    match op {
        Op::Acquire(lock) => set_held(held, lock.index(), true),
        Op::Release(lock) => set_held(held, lock.index(), false),
        Op::Join(_) => {}
    }
}

fn op_at(ops: &[Op], index: usize) -> Option<Op> {
    match ops.get(index) {
        Some(op) => Some(*op),
        None => None,
    }
}

fn validate_thread(
    thread: ThreadId,
    ops: &[Op],
    locks: u16,
    threads: usize,
) -> Result<Option<LockId>, ProgramError> {
    if ops.len() > MAX_LENGTH {
        return Err(ProgramError::TooLong {
            thread,
            length: ops.len(),
        });
    }
    let mut held = alloc::vec![false; usize::from(locks)];
    let mut position = 0;
    let mut failure = None;
    while failure.is_none() && position < ops.len() {
        // The position is below the length, and the length is bounded above.
        let op = ops[position];
        match check_op(site_at(thread, position), &held, op, locks, threads) {
            Ok(()) => record(&mut held, op),
            Err(refusal) => failure = Some(refusal),
        }
        position += 1;
    }
    match failure {
        None => Ok(first_held(&held)),
        Some(refusal) => Err(refusal),
    }
}

fn validate(threads: &[Vec<Op>], locks: u16) -> Result<Balance, ProgramError> {
    let mut balance = Balance::Balanced;
    let mut failure = None;
    let mut index = 0;
    while failure.is_none() && index < threads.len() {
        let thread = thread_at(index);
        match validate_thread(thread, &threads[index], locks, threads.len()) {
            Ok(None) => {}
            Ok(Some(lock)) => {
                if matches!(balance, Balance::Balanced) {
                    balance = Balance::Leaks { thread, lock };
                }
            }
            Err(error) => failure = Some(error),
        }
        index += 1;
    }
    match failure {
        None => Ok(balance),
        Some(error) => Err(error),
    }
}

// An explicit carrier avoids the pinned extractor's missing Option clone model.
#[derive(Clone, Copy)]
enum SeenJoin {
    Unseen,
    Seen(Site),
}

fn observe_join(seen: &mut [SeenJoin], target: JoinTarget, site: Site) -> JoinLinearity {
    match seen.get_mut(target.index()) {
        Some(slot) => {
            let previous = *slot;
            match previous {
                SeenJoin::Unseen => {
                    *slot = SeenJoin::Seen(site);
                    JoinLinearity::Linear
                }
                SeenJoin::Seen(first) => JoinLinearity::Conflict {
                    target,
                    first,
                    second: site,
                },
            }
        }
        // Validation has checked every target against this bitmap's length.
        None => JoinLinearity::Linear,
    }
}

fn thread_linearity(thread: ThreadId, ops: &[Op], seen: &mut [SeenJoin]) -> JoinLinearity {
    let mut linearity = JoinLinearity::Linear;
    let mut position = 0;
    while matches!(linearity, JoinLinearity::Linear) && position < ops.len() {
        let op = ops[position];
        match op {
            Op::Acquire(_) | Op::Release(_) => {}
            Op::Join(target) => {
                linearity = observe_join(seen, target, site_at(thread, position));
            }
        }
        position += 1;
    }
    linearity
}

fn global_linearity(threads: &[Vec<Op>]) -> JoinLinearity {
    let mut seen = alloc::vec![SeenJoin::Unseen; threads.len()];
    let mut linearity = JoinLinearity::Linear;
    let mut index = 0;
    while matches!(linearity, JoinLinearity::Linear) && index < threads.len() {
        linearity = thread_linearity(thread_at(index), &threads[index], &mut seen);
        index += 1;
    }
    linearity
}

impl Programs {
    /// Validate resource limits, target/lock bounds, and release ownership.
    /// Balance and global join linearity are observations, not admission conditions.
    ///
    /// # Errors
    /// Returns the first refusal in thread and operation order.
    pub(crate) fn new(locks: usize, threads: Vec<Vec<Op>>) -> Result<Self, ProgramError> {
        if threads.len() > MAX_THREADS {
            return Err(ProgramError::TooManyThreads {
                count: threads.len(),
            });
        }
        if locks > MAX_LOCKS {
            return Err(ProgramError::TooManyLocks { count: locks });
        }
        let count = lock_count(locks);
        match validate(&threads, count) {
            Ok(balance) => {
                let join_linearity = global_linearity(&threads);
                Ok(Self {
                    threads,
                    locks: count,
                    balance,
                    join_linearity,
                })
            }
            Err(error) => Err(error),
        }
    }

    pub(crate) const fn balance(&self) -> Balance {
        self.balance
    }

    pub(crate) const fn join_linearity(&self) -> JoinLinearity {
        self.join_linearity
    }

    pub(crate) const fn threads(&self) -> usize {
        self.threads.len()
    }

    pub(crate) fn locks(&self) -> usize {
        usize::from(self.locks)
    }
}

/// Complete modeled state; equality includes positions, holders, and consumed completions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct JoinState {
    next: Vec<u16>,
    holder: Vec<Holder>,
    joined: Vec<bool>,
}

impl JoinState {
    pub(crate) fn position(&self, thread: ThreadId) -> Option<u16> {
        position_at(&self.next, thread.index())
    }

    pub(crate) fn holder(&self, lock: LockId) -> Option<ThreadId> {
        match holder_at(&self.holder, lock.index()) {
            Some(Holder::Held(thread)) => Some(thread),
            _ => None,
        }
    }

    pub(crate) fn joined(&self, target: JoinTarget) -> Option<bool> {
        joined_at(&self.joined, target.index())
    }
}

/// State shape, bounds, or consumed-completion lifetime does not fit the scripts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("mutex/join state does not fit the programs")]
pub(crate) struct Malformed;

/// A designation refusal, separating unsupported states from unfinished scripts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FinalRefusal {
    Malformed,
    Unfinished { thread: ThreadId },
}

fn joined_at(joined: &[bool], index: usize) -> Option<bool> {
    match joined.get(index) {
        Some(value) => Some(*value),
        None => None,
    }
}

fn length_at(threads: &[Vec<Op>], index: usize) -> Option<usize> {
    match threads.get(index) {
        Some(ops) => Some(ops.len()),
        None => None,
    }
}

// Positions stay within each script; a consumed completion requires its target finished.
fn check_position(programs: &Programs, state: &JoinState, index: usize) -> Result<(), Malformed> {
    match (
        length_at(&programs.threads, index),
        position_at(&state.next, index),
        joined_at(&state.joined, index),
    ) {
        (Some(length), Some(position), Some(joined)) => {
            if usize::from(position) > length || (joined && usize::from(position) != length) {
                Err(Malformed)
            } else {
                Ok(())
            }
        }
        _ => Err(Malformed),
    }
}

fn check_positions(programs: &Programs, state: &JoinState) -> Result<(), Malformed> {
    let mut index = 0;
    let mut failure = None;
    while failure.is_none() && index < programs.threads.len() {
        if let Err(error) = check_position(programs, state, index) {
            failure = Some(error);
        }
        index += 1;
    }
    match failure {
        None => Ok(()),
        Some(error) => Err(error),
    }
}

// Holder identities stay within the prestarted thread namespace.
fn check_holders(programs: &Programs, state: &JoinState) -> Result<(), Malformed> {
    let mut index = 0;
    let mut failure = None;
    while failure.is_none() && index < state.holder.len() {
        match holder_at(&state.holder, index) {
            Some(Holder::Free) => {}
            Some(Holder::Held(thread)) => {
                if thread.index() >= programs.threads.len() {
                    failure = Some(Malformed);
                }
            }
            None => failure = Some(Malformed),
        }
        index += 1;
    }
    match failure {
        None => Ok(()),
        Some(error) => Err(error),
    }
}

// Shape requires one position/completion bit per thread and one holder per mutex.
fn validate_state(programs: &Programs, state: &JoinState) -> Result<(), Malformed> {
    if state.next.len() != programs.threads.len()
        || state.holder.len() != usize::from(programs.locks)
        || state.joined.len() != programs.threads.len()
    {
        return Err(Malformed);
    }
    match check_positions(programs, state) {
        Ok(()) => check_holders(programs, state),
        Err(error) => Err(error),
    }
}

/// The one resource change of an enabled operation, alongside its current position.
#[derive(Clone, Copy)]
enum Move {
    Mutex {
        position: u16,
        lock: LockId,
        holder: Holder,
    },
    Join {
        position: u16,
        target: JoinTarget,
    },
}

fn fire(
    programs: &Programs,
    state: &JoinState,
    thread: usize,
    ops: &[Op],
) -> Result<Option<Move>, Malformed> {
    let Some(position) = position_at(&state.next, thread) else {
        return Err(Malformed);
    };
    if usize::from(position) == ops.len() {
        return Ok(None);
    }
    let Some(op) = op_at(ops, usize::from(position)) else {
        return Err(Malformed);
    };
    let me = thread_at(thread);
    match op {
        Op::Acquire(lock) => match holder_at(&state.holder, lock.index()) {
            None => Err(Malformed),
            Some(Holder::Free) => Ok(Some(Move::Mutex {
                position,
                lock,
                holder: Holder::Held(me),
            })),
            Some(Holder::Held(_)) => Ok(None),
        },
        Op::Release(lock) => match holder_at(&state.holder, lock.index()) {
            None => Err(Malformed),
            Some(holder) => {
                if holder == Holder::Held(me) {
                    Ok(Some(Move::Mutex {
                        position,
                        lock,
                        holder: Holder::Free,
                    }))
                } else {
                    Ok(None)
                }
            }
        },
        Op::Join(target) => match (
            length_at(&programs.threads, target.index()),
            position_at(&state.next, target.index()),
            joined_at(&state.joined, target.index()),
        ) {
            (Some(length), Some(next), Some(false)) => {
                if usize::from(next) == length {
                    Ok(Some(Move::Join { position, target }))
                } else {
                    Ok(None)
                }
            }
            (Some(_), Some(_), Some(true)) => Ok(None),
            _ => Err(Malformed),
        },
    }
}

fn advance(state: &JoinState, thread: usize, step: Move) -> Result<JoinState, Malformed> {
    let position = match step {
        Move::Mutex { position, .. } | Move::Join { position, .. } => position,
    };
    let Some(following) = position.checked_add(1) else {
        return Err(Malformed);
    };
    let mut next = state.next.clone();
    let mut holder = state.holder.clone();
    let mut joined = state.joined.clone();
    match next.get_mut(thread) {
        Some(slot) => *slot = following,
        None => return Err(Malformed),
    }
    match step {
        Move::Mutex {
            lock,
            holder: owner,
            ..
        } => match holder.get_mut(lock.index()) {
            Some(slot) => *slot = owner,
            None => return Err(Malformed),
        },
        Move::Join { target, .. } => match joined.get_mut(target.index()) {
            Some(slot) => *slot = true,
            None => return Err(Malformed),
        },
    }
    Ok(JoinState {
        next,
        holder,
        joined,
    })
}

impl Model for Programs {
    type State = JoinState;
    type Action = ThreadId;
    type Error = Malformed;

    fn initial(&self, index: usize) -> Result<Option<JoinState>, Malformed> {
        if index == 0 {
            Ok(Some(JoinState {
                next: alloc::vec![0; self.threads.len()],
                holder: alloc::vec![Holder::Free; usize::from(self.locks)],
                joined: alloc::vec![false; self.threads.len()],
            }))
        } else {
            Ok(None)
        }
    }

    /// Slot `index` is that prestarted thread; unsupported states refuse even the end slot.
    fn successor(
        &self,
        state: &JoinState,
        index: usize,
    ) -> Result<Successor<JoinState, ThreadId>, Malformed> {
        match validate_state(self, state) {
            Err(error) => Err(error),
            Ok(()) => {
                let Some(ops) = self.threads.get(index) else {
                    return Ok(Successor::End);
                };
                match fire(self, state, index, ops) {
                    Err(error) => Err(error),
                    Ok(None) => Ok(Successor::Disabled),
                    Ok(Some(step)) => match advance(state, index, step) {
                        Ok(next) => Ok(Successor::Step {
                            action: thread_at(index),
                            state: next,
                        }),
                        Err(error) => Err(error),
                    },
                }
            }
        }
    }
}

/// Bounds and completion lifetime, without claiming that an arbitrary state is reachable.
impl Invariant<JoinState> for Programs {
    type Violation = Malformed;

    fn holds(&self, state: &JoinState) -> Result<(), Malformed> {
        validate_state(self, state)
    }
}

fn first_unfinished(threads: &[Vec<Op>], next: &[u16]) -> Option<ThreadId> {
    let mut index = 0;
    let mut found = None;
    while found.is_none() && index < threads.len() {
        match (length_at(threads, index), position_at(next, index)) {
            (Some(length), Some(position)) => {
                if usize::from(position) != length {
                    found = Some(thread_at(index));
                }
            }
            _ => found = Some(thread_at(index)),
        }
        index += 1;
    }
    found
}

/// All scripts finished, regardless of retained guard or completion tokens, as `Join.Final`.
impl Final<JoinState> for Programs {
    type Refusal = FinalRefusal;

    fn accepts(&self, state: &JoinState) -> Result<(), FinalRefusal> {
        match validate_state(self, state) {
            Err(_) => Err(FinalRefusal::Malformed),
            Ok(()) => match first_unfinished(&self.threads, &state.next) {
                None => Ok(()),
                Some(thread) => Err(FinalRefusal::Unfinished { thread }),
            },
        }
    }
}

/// Explore all enabled mixed-script interleavings within the existing structural limits.
pub(crate) fn check_mixed(
    programs: &Programs,
    limits: Limits,
) -> Outcome<JoinState, ThreadId, Malformed, FinalRefusal, Malformed> {
    crate::kripke::check(programs, programs, programs, limits)
}

// Charon selects inherent constructors through a free-function extraction root.
pub(crate) fn join_programs_extraction_root(
    locks: usize,
    threads: Vec<Vec<Op>>,
) -> Result<Programs, ProgramError> {
    Programs::new(locks, threads)
}

#[cfg(test)]
mod tests;
