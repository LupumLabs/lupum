//! Lock programs as a state model for the bounded explorer.
//!
//! Threads run fixed programs of `acquire` and `release` operations over dense
//! lock indices. A lock has at most one holder; an `acquire` needs the lock free,
//! so a re-acquire by the holder blocks. A state is final when every program is
//! finished. The step rule is `Minerva.Process.Deadlock.Locks.fire`, and the
//! explorer label of a step is the moving thread.
//!
//! [`Programs::new`] is the only constructor. It checks the limits, the lock
//! range, and `WF` (a thread releases only a lock it holds at that point), and it
//! records `Balanced` (every thread ends with no lock held) without requiring it:
//! a forgotten guard is safe Rust, so the model admits it and reports the leak.
//! [`check_locks`] runs the explorer with [`Programs`] as both the model and the
//! final designation. [`diagnose`] explains a stuck state once, after the run.
//! [`check_order`] decides the lock order law without exploration.
//!
//! This is a model of lock programs, not of Rust source. Positions are indices
//! into the supplied programs; a table from positions to source sites belongs to
//! the adapter that produces the programs. The code is written for extraction:
//! one loop per function with a stop flag, explicit matches on owned values, and
//! trait calls only.
#![allow(dead_code, clippy::redundant_pub_crate)]
#![allow(
    clippy::option_if_let_else,
    clippy::manual_map,
    reason = "explicit matches stay within the pinned Aeneas subset"
)]
extern crate alloc;

pub(crate) mod join;

use alloc::vec::Vec;
use core::convert::Infallible;

use crate::kripke::{Final, Invariant, Limits, Model, Outcome, Successor};

/// Maximum number of threads in one program set.
pub(crate) const MAX_THREADS: usize = 64;
/// Maximum number of locks in one program set.
pub(crate) const MAX_LOCKS: usize = 4096;
/// Maximum number of operations in one thread's program.
pub(crate) const MAX_LENGTH: usize = 4096;

/// A thread, identified by its position in the program set. Minted only here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ThreadId(u8);

impl ThreadId {
    /// Position of this thread's program.
    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// A dense lock index. [`Programs::new`] checks it against the lock count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LockId(u16);

impl LockId {
    pub(crate) const fn new(index: u16) -> Self {
        Self(index)
    }

    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// One program operation, as `Locks.Op`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Acquire(LockId),
    Release(LockId),
}

/// The position of one operation in one thread's program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Site {
    pub thread: ThreadId,
    pub position: u16,
}

/// Why a program set was refused. Thread and operation order decide the first
/// refusal; a length refusal precedes the operation refusals of that thread.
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
}

/// Whether every thread ends with no lock held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Balance {
    Balanced,
    /// The first thread, in thread order, that ends holding a lock, and the
    /// lowest such lock.
    Leaks {
        thread: ThreadId,
        lock: LockId,
    },
}

/// A validated program set: every lock index is in range and every program is
/// `WF`. The fields are private, so every value comes from [`Programs::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Programs {
    threads: Vec<Vec<Op>>,
    locks: u16,
    balance: Balance,
}

// The narrowing casts below take indices bounded by `MAX_THREADS`,
// `MAX_LENGTH`, or `MAX_LOCKS`, so each cast is exact.
#[allow(clippy::cast_possible_truncation)]
const fn thread_at(index: usize) -> ThreadId {
    ThreadId(index as u8)
}

#[allow(clippy::cast_possible_truncation)]
const fn site_at(thread: ThreadId, position: usize) -> Site {
    Site {
        thread,
        position: position as u16,
    }
}

#[allow(clippy::cast_possible_truncation)]
const fn lock_at(index: usize) -> LockId {
    LockId(index as u16)
}

// `count` is at most `MAX_LOCKS`, checked before the call, so the cast is exact.
#[allow(clippy::cast_possible_truncation)]
const fn lock_count(count: usize) -> u16 {
    count as u16
}

/// A per-operation condition checked along one program, from no lock held.
trait Rule {
    type Refusal;

    /// `Ok(())` when `op` at `site` meets the condition, given the locks held
    /// before it. `held` has one entry per lock.
    fn check(&self, site: Site, held: &[bool], op: Op) -> Result<(), Self::Refusal>;
}

/// `WF`, with the lock range: a release needs the lock held.
struct WellFormed {
    locks: u16,
}

impl Rule for WellFormed {
    type Refusal = ProgramError;

    fn check(&self, site: Site, held: &[bool], op: Op) -> Result<(), ProgramError> {
        match op {
            Op::Acquire(lock) => {
                if lock.0 < self.locks {
                    Ok(())
                } else {
                    Err(ProgramError::UnknownLock { site, lock })
                }
            }
            Op::Release(lock) => {
                if lock.0 >= self.locks {
                    Err(ProgramError::UnknownLock { site, lock })
                } else if held_at(held, lock.index()) {
                    Ok(())
                } else {
                    Err(ProgramError::UnheldRelease { site, lock })
                }
            }
        }
    }
}

fn held_at(held: &[bool], index: usize) -> bool {
    match held.get(index) {
        Some(value) => *value,
        None => false,
    }
}

fn set_held(held: &mut [bool], index: usize, value: bool) {
    // Unreachable miss: the rule refuses an out-of-range lock before the write,
    // and validated programs have none. Dropping it keeps the function total.
    if let Some(slot) = held.get_mut(index) {
        *slot = value;
    }
}

/// The held set after one operation, as `Locks.record`.
fn record(held: &mut [bool], op: Op) {
    match op {
        Op::Acquire(lock) => set_held(held, lock.index(), true),
        Op::Release(lock) => set_held(held, lock.index(), false),
    }
}

/// Check `rule` along one program and return the held set after it, or the
/// first refusal.
fn scan<R: Rule>(
    rule: &R,
    thread: ThreadId,
    ops: &[Op],
    locks: u16,
) -> Result<Vec<bool>, R::Refusal> {
    let mut held = alloc::vec![false; usize::from(locks)];
    let mut position = 0;
    let mut failure = None;
    while failure.is_none() && position < ops.len() {
        let op = ops[position];
        match rule.check(site_at(thread, position), &held, op) {
            Ok(()) => record(&mut held, op),
            Err(refusal) => failure = Some(refusal),
        }
        position += 1;
    }
    match failure {
        None => Ok(held),
        Some(refusal) => Err(refusal),
    }
}

/// The lowest held lock, if any. Callers pass one entry per lock, at most `MAX_LOCKS`.
const fn first_held(held: &[bool]) -> Option<LockId> {
    let mut index = 0;
    let mut found = None;
    while found.is_none() && index < held.len() {
        if held[index] {
            found = Some(lock_at(index));
        }
        index += 1;
    }
    found
}

/// One thread's contribution to validation.
fn validate_thread(
    thread: ThreadId,
    ops: &[Op],
    locks: u16,
) -> Result<Option<LockId>, ProgramError> {
    if ops.len() > MAX_LENGTH {
        return Err(ProgramError::TooLong {
            thread,
            length: ops.len(),
        });
    }
    match scan(&WellFormed { locks }, thread, ops, locks) {
        Ok(held) => Ok(first_held(&held)),
        Err(error) => Err(error),
    }
}

fn validate(threads: &[Vec<Op>], locks: u16) -> Result<Balance, ProgramError> {
    let mut balance = Balance::Balanced;
    let mut failure = None;
    let mut index = 0;
    while failure.is_none() && index < threads.len() {
        let thread = thread_at(index);
        match validate_thread(thread, &threads[index], locks) {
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

impl Programs {
    /// Validate a program set: at most [`MAX_THREADS`] threads, at most
    /// [`MAX_LOCKS`] locks, at most [`MAX_LENGTH`] operations per thread, every
    /// lock index below `locks`, and every release of a held lock.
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
            Ok(balance) => Ok(Self {
                threads,
                locks: count,
                balance,
            }),
            Err(error) => Err(error),
        }
    }

    pub(crate) const fn balance(&self) -> Balance {
        self.balance
    }

    pub(crate) const fn threads(&self) -> usize {
        self.threads.len()
    }

    pub(crate) fn locks(&self) -> usize {
        usize::from(self.locks)
    }
}

/// The holder of one lock. `Option` has no equality or clone model at the pin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Holder {
    Free,
    Held(ThreadId),
}

/// The next position of each thread and the holder of each lock. Equality is
/// exact over both fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LockState {
    next: Vec<u16>,
    holder: Vec<Holder>,
}

impl LockState {
    /// The next position of `thread`, if the state has it.
    pub(crate) fn position(&self, thread: ThreadId) -> Option<u16> {
        position_at(&self.next, thread.index())
    }

    /// The holder of `lock`, if the state has it and the lock is held.
    pub(crate) fn holder(&self, lock: LockId) -> Option<ThreadId> {
        match holder_at(&self.holder, lock.index()) {
            Some(Holder::Held(thread)) => Some(thread),
            _ => None,
        }
    }
}

/// A state whose shape does not fit the programs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("lock state does not fit the programs")]
pub(crate) struct Malformed;

/// The final-designation refusal: the first unfinished thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Unfinished {
    pub thread: ThreadId,
}

fn position_at(next: &[u16], index: usize) -> Option<u16> {
    match next.get(index) {
        Some(position) => Some(*position),
        None => None,
    }
}

fn holder_at(holder: &[Holder], index: usize) -> Option<Holder> {
    match holder.get(index) {
        Some(value) => Some(*value),
        None => None,
    }
}

fn op_at(ops: &[Op], index: usize) -> Option<Op> {
    match ops.get(index) {
        Some(op) => Some(*op),
        None => None,
    }
}

/// An enabled step: the moving thread's position and the lock's new holder.
#[derive(Clone, Copy)]
struct Move {
    position: u16,
    lock: LockId,
    holder: Holder,
}

/// The step of `thread` in `state`, as `Locks.fire`: `None` when the thread is
/// finished or blocked, including a re-acquire by the holder.
fn fire(state: &LockState, thread: usize, ops: &[Op]) -> Result<Option<Move>, Malformed> {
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
            Some(Holder::Free) => Ok(Some(Move {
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
                    Ok(Some(Move {
                        position,
                        lock,
                        holder: Holder::Free,
                    }))
                } else {
                    Ok(None)
                }
            }
        },
    }
}

/// The state after an enabled step.
fn advance(state: &LockState, thread: usize, step: Move) -> Result<LockState, Malformed> {
    let Some(following) = step.position.checked_add(1) else {
        return Err(Malformed);
    };
    let mut next = state.next.clone();
    let mut holder = state.holder.clone();
    match next.get_mut(thread) {
        Some(slot) => *slot = following,
        None => return Err(Malformed),
    }
    match holder.get_mut(step.lock.index()) {
        Some(slot) => *slot = step.holder,
        None => return Err(Malformed),
    }
    Ok(LockState { next, holder })
}

impl Model for Programs {
    type State = LockState;
    type Action = ThreadId;
    type Error = Malformed;

    fn initial(&self, index: usize) -> Result<Option<LockState>, Malformed> {
        if index == 0 {
            Ok(Some(LockState {
                next: alloc::vec![0; self.threads.len()],
                holder: alloc::vec![Holder::Free; usize::from(self.locks)],
            }))
        } else {
            Ok(None)
        }
    }

    /// Slot `index` is thread `index`; past the last thread the row ends.
    fn successor(
        &self,
        state: &LockState,
        index: usize,
    ) -> Result<Successor<LockState, ThreadId>, Malformed> {
        let Some(ops) = self.threads.get(index) else {
            return Ok(Successor::End);
        };
        match fire(state, index, ops) {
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

fn length_at(threads: &[Vec<Op>], index: usize) -> Option<usize> {
    match threads.get(index) {
        Some(ops) => Some(ops.len()),
        None => None,
    }
}

fn finished_at(threads: &[Vec<Op>], next: &[u16], index: usize) -> bool {
    match (length_at(threads, index), position_at(next, index)) {
        (Some(length), Some(position)) => usize::from(position) == length,
        _ => false,
    }
}

/// The first unfinished thread. Callers pass one program per thread, at most `MAX_THREADS`.
fn first_unfinished(threads: &[Vec<Op>], next: &[u16]) -> Option<ThreadId> {
    let mut index = 0;
    let mut found = None;
    while found.is_none() && index < threads.len() {
        if !finished_at(threads, next, index) {
            found = Some(thread_at(index));
        }
        index += 1;
    }
    found
}

/// A state is final when every program is finished, as `Locks.Final`.
impl Final<LockState> for Programs {
    type Refusal = Unfinished;

    fn accepts(&self, state: &LockState) -> Result<(), Unfinished> {
        match first_unfinished(&self.threads, &state.next) {
            None => Ok(()),
            Some(thread) => Err(Unfinished { thread }),
        }
    }
}

/// The empty invariant: a lock run checks only the final designation.
pub(crate) struct Unconstrained;

impl Invariant<LockState> for Unconstrained {
    type Violation = Infallible;

    fn holds(&self, _: &LockState) -> Result<(), Infallible> {
        Ok(())
    }
}

/// Explore every interleaving of `programs` within `limits`. `Complete` means
/// every reachable state without a step is final; `Stuck` returns a trace to a
/// reachable state that is terminal and not final.
pub(crate) fn check_locks(
    programs: &Programs,
    limits: Limits,
) -> Outcome<LockState, ThreadId, Infallible, Unfinished, Malformed> {
    crate::kripke::check(programs, &Unconstrained, programs, limits)
}

/// Thread `waiter` waits at an acquire of `lock`, which the next edge's waiter holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WaitEdge {
    pub waiter: ThreadId,
    pub lock: LockId,
}

/// A wait-for cycle: each edge's lock is held by the next edge's waiter, and the
/// last edge's lock by the first waiter. One edge is a re-acquire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WaitCycle {
    edges: Vec<WaitEdge>,
}

impl WaitCycle {
    pub(crate) fn edges(&self) -> &[WaitEdge] {
        &self.edges
    }
}

/// Why a stuck state is stuck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Diagnosis {
    /// Some threads wait for each other in a cycle.
    Cycle(WaitCycle),
    /// `waiter` waits for `lock`, which the finished thread `holder` still holds.
    Leak {
        waiter: ThreadId,
        lock: LockId,
        holder: ThreadId,
    },
}

fn enabled_at(threads: &[Vec<Op>], state: &LockState, index: usize) -> bool {
    match threads.get(index) {
        Some(ops) => matches!(fire(state, index, ops), Ok(Some(_))),
        None => false,
    }
}

fn any_enabled(threads: &[Vec<Op>], state: &LockState) -> bool {
    let mut index = 0;
    let mut found = false;
    while !found && index < threads.len() {
        found = enabled_at(threads, state, index);
        index += 1;
    }
    found
}

/// The lock that `thread` waits for and its holder, when the thread is at an
/// acquire of a held lock.
fn next_op(threads: &[Vec<Op>], next: &[u16], index: usize) -> Option<Op> {
    match threads.get(index) {
        Some(ops) => match position_at(next, index) {
            Some(position) => op_at(ops, usize::from(position)),
            None => None,
        },
        None => None,
    }
}

fn waits_for(
    threads: &[Vec<Op>],
    state: &LockState,
    thread: ThreadId,
) -> Option<(LockId, ThreadId)> {
    match next_op(threads, &state.next, thread.index()) {
        Some(Op::Acquire(lock)) => match holder_at(&state.holder, lock.index()) {
            Some(Holder::Held(owner)) => Some((lock, owner)),
            _ => None,
        },
        _ => None,
    }
}

fn mark_at(seen: &[u8], index: usize) -> u8 {
    match seen.get(index) {
        Some(mark) => *mark,
        None => 0,
    }
}

fn set_mark(seen: &mut [u8], index: usize, value: u8) {
    // Unreachable miss: `waits_for` found this thread's program, and `seen` has
    // one entry per program. Dropping it keeps the function total.
    if let Some(slot) = seen.get_mut(index) {
        *slot = value;
    }
}

/// The edges of `path` from `start` on.
fn cycle_from(path: &[WaitEdge], start: usize) -> WaitCycle {
    let mut edges = Vec::new();
    let mut index = start;
    while index < path.len() {
        edges.push(path[index]);
        index += 1;
    }
    WaitCycle { edges }
}

/// Follow holders from `start`. `seen` records each visited thread's position
/// in the path plus one, so a revisit closes the cycle.
#[allow(clippy::cast_possible_truncation)]
fn walk(programs: &Programs, state: &LockState, start: ThreadId) -> Option<Diagnosis> {
    let mut path: Vec<WaitEdge> = Vec::new();
    let mut seen: Vec<u8> = alloc::vec![0; programs.threads.len()];
    let mut current = start;
    let mut result = None;
    let mut stop = false;
    while !stop && path.len() < programs.threads.len() {
        match waits_for(&programs.threads, state, current) {
            None => stop = true,
            Some((lock, holder)) => {
                path.push(WaitEdge {
                    waiter: current,
                    lock,
                });
                // `path.len()` is at most `MAX_THREADS`, so the mark is exact.
                set_mark(&mut seen, current.index(), path.len() as u8);
                let earlier = mark_at(&seen, holder.index());
                if earlier > 0 {
                    result = Some(Diagnosis::Cycle(cycle_from(
                        &path,
                        usize::from(earlier) - 1,
                    )));
                    stop = true;
                } else if finished_at(&programs.threads, &state.next, holder.index()) {
                    result = Some(Diagnosis::Leak {
                        waiter: current,
                        lock,
                        holder,
                    });
                    stop = true;
                } else {
                    current = holder;
                }
            }
        }
    }
    result
}

/// Explain a stuck state. On a state reachable from the root, `None` means the
/// state is not stuck. On any state, `Some` is sound; `None` on an unreachable
/// state claims nothing.
pub(crate) fn diagnose(programs: &Programs, state: &LockState) -> Option<Diagnosis> {
    match first_unfinished(&programs.threads, &state.next) {
        None => None,
        Some(start) => {
            if any_enabled(&programs.threads, state) {
                None
            } else {
                walk(programs, state, start)
            }
        }
    }
}

/// Why the lock order law does not apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub(crate) enum OrderRefusal {
    /// The rank table does not have one rank per lock.
    #[error("{found} ranks for {expected} locks")]
    RankCount { expected: usize, found: usize },
    /// The law needs `Balanced`: this thread ends holding this lock.
    #[error("thread {} ends holding lock {}", .thread.0, .lock.0)]
    Unbalanced { thread: ThreadId, lock: LockId },
    /// The acquire at `site` is not above the held lock `held`.
    #[error(
        "thread {} at position {} acquires lock {} while it holds lock {}, which is not ranked below it",
        .site.thread.0, .site.position, .requested.0, .held.0
    )]
    OutOfOrder {
        site: Site,
        held: LockId,
        requested: LockId,
    },
}

fn rank_at(ranks: &[u32], index: usize) -> Option<u32> {
    match ranks.get(index) {
        Some(rank) => Some(*rank),
        None => None,
    }
}

fn below_at(held: &[bool], ranks: &[u32], index: usize, requested: u32) -> bool {
    if held_at(held, index) {
        match rank_at(ranks, index) {
            Some(rank) => rank < requested,
            None => false,
        }
    } else {
        true
    }
}

/// The lowest held lock not ranked below `requested`. `held` has at most `MAX_LOCKS` entries.
fn first_unranked(held: &[bool], ranks: &[u32], requested: u32) -> Option<LockId> {
    let mut index = 0;
    let mut found = None;
    while found.is_none() && index < held.len() {
        if !below_at(held, ranks, index, requested) {
            found = Some(lock_at(index));
        }
        index += 1;
    }
    found
}

/// `Ordered` for the strict order of ranks: an acquire is above every held lock.
struct Order<'a> {
    ranks: &'a [u32],
}

impl Rule for Order<'_> {
    type Refusal = OrderRefusal;

    fn check(&self, site: Site, held: &[bool], op: Op) -> Result<(), OrderRefusal> {
        match op {
            Op::Release(_) => Ok(()),
            Op::Acquire(lock) => match rank_at(self.ranks, lock.index()) {
                // Unreachable for validated programs after the count check.
                None => Err(OrderRefusal::RankCount {
                    expected: held.len(),
                    found: self.ranks.len(),
                }),
                Some(rank) => match first_unranked(held, self.ranks, rank) {
                    None => Ok(()),
                    Some(held) => Err(OrderRefusal::OutOfOrder {
                        site,
                        held,
                        requested: lock,
                    }),
                },
            },
        }
    }
}

fn order_threads(programs: &Programs, ranks: &[u32]) -> Result<(), OrderRefusal> {
    let rule = Order { ranks };
    let mut failure = None;
    let mut index = 0;
    while failure.is_none() && index < programs.threads.len() {
        if let Err(refusal) = scan(
            &rule,
            thread_at(index),
            &programs.threads[index],
            programs.locks,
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

/// Decide the lock order law for `ranks`, one rank per lock: every acquire is
/// strictly above every lock held at that point, and every thread ends with no
/// lock held. A re-acquire is out of order. `Ok` gives deadlock freedom without
/// exploration.
///
/// # Errors
/// Returns the rank-count mismatch, the first leak, or the first out-of-order
/// acquire in thread and operation order.
pub(crate) fn check_order(programs: &Programs, ranks: &[u32]) -> Result<(), OrderRefusal> {
    if ranks.len() != usize::from(programs.locks) {
        return Err(OrderRefusal::RankCount {
            expected: usize::from(programs.locks),
            found: ranks.len(),
        });
    }
    match programs.balance {
        Balance::Leaks { thread, lock } => Err(OrderRefusal::Unbalanced { thread, lock }),
        Balance::Balanced => order_threads(programs, ranks),
    }
}

// Private extraction roots for the deadlock assurance lane. Charon refuses
// inherent-impl roots, so the constructor is selected through a free function.
#[allow(dead_code)]
pub(super) fn deadlock_programs_extraction_root(
    locks: usize,
    threads: Vec<Vec<Op>>,
) -> Result<Programs, ProgramError> {
    Programs::new(locks, threads)
}

#[cfg(test)]
mod tests;
