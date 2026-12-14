//! Finite execution retaining the exact unfinished call and committed receipts.
//!
//! A pause returns the store borrow to the caller. Other calls may interleave;
//! the saved handle can become stale, and the next attempt validates it again.
//! Receipt order records this sequence's calls, not the entire store trace.
//! Dropping these owners releases storage without resuming or closing a resource.

use super::protected::{Invoker, Native};
use crate::{desc, primitive};
use desc::prepared::{Limits, PrepareError, Receipt};
use std::{collections::TryReserveError, fmt};
use vav::{owned::sequence as source, record::Record};

mod family;
pub use family::{ReceiptFamily, ReceiptNormal, StageError, SuccessfulStage};

struct Alternatives {
    when_false: desc::Program,
    when_true: desc::Program,
}

// Only the two upfront owned buffers cross this fallible construction boundary.
trait Storage {
    fn alternatives(&mut self, count: usize) -> Result<Vec<Alternatives>, TryReserveError>;
    fn receipts(&mut self, count: usize) -> Result<Vec<Option<Receipt>>, TryReserveError>;
}

struct Heap;

impl Storage for Heap {
    fn alternatives(&mut self, count: usize) -> Result<Vec<Alternatives>, TryReserveError> {
        let mut values = Vec::new();
        values.try_reserve_exact(count)?;
        Ok(values)
    }

    fn receipts(&mut self, count: usize) -> Result<Vec<Option<Receipt>>, TryReserveError> {
        let mut values = Vec::new();
        values.try_reserve_exact(count)?;
        Ok(values)
    }
}

/// An inert plan retaining the exact checked source and all possible primitives.
pub struct Prepared {
    source: source::Captured,
    first: desc::Program,
    tails: Vec<Alternatives>,
}

/// Preparation allocation refusal, retaining the complete source owner.
pub struct PreparationFailure {
    error: TryReserveError,
    source: source::Captured,
}

impl PreparationFailure {
    /// The actual allocation error.
    pub fn error(&self) -> &TryReserveError {
        &self.error
    }

    /// Recover the source and all captures for another preparation attempt.
    pub fn into_parts(self) -> (TryReserveError, source::Captured) {
        (self.error, self.source)
    }
}

impl Prepared {
    /// Compile each Boolean alternative before any runtime authority is supplied.
    ///
    /// # Errors
    /// Tail-plan reservation failure returns the original source. Primitive
    /// construction retains its existing allocator nonreturn boundary.
    pub fn new(source: source::Captured) -> Result<Self, PreparationFailure> {
        Self::new_with(source, &mut Heap)
    }

    fn new_with<S: Storage>(
        source: source::Captured,
        storage: &mut S,
    ) -> Result<Self, PreparationFailure> {
        let count = source.program().source().tails.len();
        let mut tails = match storage.alternatives(count) {
            Ok(values) => values,
            Err(error) => return Err(PreparationFailure { error, source }),
        };
        let (operation, bit) = source.first();
        let first = primitive(operation, bit);
        let mut index = 0;
        while index < count {
            let operation = source.program().source().tails[index].operation();
            tails.push(Alternatives {
                when_false: primitive(operation, false),
                when_true: primitive(operation, true),
            });
            index += 1;
        }
        Ok(Self {
            source,
            first,
            tails,
        })
    }

    /// The exact source and immutable captures that compiled this plan.
    pub fn source(&self) -> &source::Captured {
        &self.source
    }

    /// The admitted number of invocations.
    pub fn invocations(&self) -> usize {
        self.source.program().invocations()
    }

    /// Allocate every receipt slot, then begin at the first invocation.
    ///
    /// # Errors
    /// Journal allocation failure retains this source borrow and the original
    /// attempted handle, with no store change. Per-call preparation errors are
    /// returned as `Progress::Paused`, including foreign and stale handles.
    pub fn start<'p>(
        &'p self,
        store: &mut desc::Store,
        attempted: desc::Handle,
        limits: Limits,
    ) -> Result<Progress<'p>, StartFailure<'p>> {
        self.start_with(store, attempted, limits, &mut Native)
    }

    fn start_with<'p, I: Invoker>(
        &'p self,
        store: &mut desc::Store,
        attempted: desc::Handle,
        limits: Limits,
        invoker: &mut I,
    ) -> Result<Progress<'p, I::Error>, StartFailure<'p>> {
        self.start_backed(store, attempted, limits, &mut Heap, invoker)
    }

    fn start_backed<'p, S: Storage, I: Invoker>(
        &'p self,
        store: &mut desc::Store,
        attempted: desc::Handle,
        limits: Limits,
        storage: &mut S,
        invoker: &mut I,
    ) -> Result<Progress<'p, I::Error>, StartFailure<'p>> {
        let journal = match Journal::new_with(self.invocations(), storage) {
            Ok(journal) => journal,
            Err(error) => {
                return Err(StartFailure {
                    error,
                    prepared: self,
                    attempted,
                });
            }
        };
        Ok(Residual {
            prepared: self,
            next: 0,
            selected: false,
            attempted,
            journal,
        }
        .resume_with(store, limits, invoker))
    }

    fn selected(&self, tail: usize, receipt: &Receipt) -> bool {
        let view = match self.source.tail(tail) {
            Some(view) => view,
            None => panic!(),
        };
        let state = match &receipt.outcome().resource {
            Some(state) => state,
            None => unreachable!("a successful receipt returns its state"),
        };
        view.select(receipt, !state.prefix.len().is_multiple_of(2))
    }
}

/// Journal reservation refusal before any invocation can commit.
pub struct StartFailure<'p> {
    error: TryReserveError,
    prepared: &'p Prepared,
    attempted: desc::Handle,
}

impl<'p> StartFailure<'p> {
    /// The actual journal reservation error.
    pub fn error(&self) -> &TryReserveError {
        &self.error
    }

    /// Recover the unchanged source borrow and attempted handle.
    pub fn into_parts(self) -> (TryReserveError, &'p Prepared, desc::Handle) {
        (self.error, self.prepared, self.attempted)
    }
}

struct Journal {
    slots: Vec<Option<Receipt>>,
    filled: usize,
}

impl Journal {
    #[cfg(test)]
    fn new(count: usize) -> Result<Self, TryReserveError> {
        Self::new_with(count, &mut Heap)
    }

    fn new_with<S: Storage>(count: usize, storage: &mut S) -> Result<Self, TryReserveError> {
        let mut slots = storage.receipts(count)?;
        let mut index = 0;
        while index < count {
            slots.push(None);
            index += 1;
        }
        Ok(Self { slots, filled: 0 })
    }

    fn receipt(&self, index: usize) -> Option<&Receipt> {
        if index < self.filled {
            match &self.slots[index] {
                Some(receipt) => Some(receipt),
                None => unreachable!("every committed slot contains its receipt"),
            }
        } else {
            None
        }
    }

    fn last(&self) -> &Receipt {
        match self.receipt(self.filled - 1) {
            Some(receipt) => receipt,
            None => panic!(),
        }
    }
}

/// An unfinished invocation owning all earlier committed receipts.
///
/// Resumption consumes this value and cannot replace its source, captures or
/// attempted handle. Historical handles are not generation reservations.
///
/// ```compile_fail
/// use vave::{continuation::sequence::Residual, desc::{Store, prepared::Limits}};
/// fn twice(residual: Residual<'_>, store: &mut Store, limits: Limits) {
///     let _ = residual.resume(store, limits);
///     let _ = residual.resume(store, limits);
/// }
/// ```
///
/// ```compile_fail
/// use vave::continuation::sequence::Residual;
/// fn duplicate(residual: Residual<'_>) { let _ = residual.clone(); }
/// ```
#[must_use = "resume the unfinished call or retain its receipts and attempted handle"]
pub struct Residual<'p> {
    prepared: &'p Prepared,
    next: usize,
    selected: bool,
    attempted: desc::Handle,
    journal: Journal,
}

impl<'p> Residual<'p> {
    /// The same prepared source, including every immutable capture.
    pub fn prepared(&self) -> &'p Prepared {
        self.prepared
    }

    /// Zero-based index of the unfinished invocation.
    pub fn stage(&self) -> usize {
        self.next
    }

    /// The exact primitive selected before the preparation refusal.
    pub fn pending(&self) -> &'p desc::Program {
        if self.next == 0 {
            &self.prepared.first
        } else if self.selected {
            &self.prepared.tails[self.next - 1].when_true
        } else {
            &self.prepared.tails[self.next - 1].when_false
        }
    }

    /// The unchanged attempted handle. It may be stale or belong to another store.
    pub fn attempted(&self) -> desc::Handle {
        self.attempted
    }

    /// Number of actual committed receipts, excluding refused preparations.
    pub fn receipt_count(&self) -> usize {
        self.journal.filled
    }

    /// Borrow one complete committed receipt in invocation order.
    pub fn receipt(&self, index: usize) -> Option<&Receipt> {
        self.journal.receipt(index)
    }

    /// Bind a tail's actual preceding successful receipt as its immutable witness.
    pub fn record_for_tail(&self, tail: usize) -> Option<Record<'_, Receipt>> {
        bound_record(self.prepared, &self.journal, tail)
    }

    /// Borrow the successful producer for an admitted tail at this paused cut.
    ///
    /// # Errors
    /// An absent tail precedes a missing receipt, then a non-Ok tag, then a
    /// missing resource. Preparation refusal itself creates no receipt.
    pub fn successful_for_tail(&self, tail: usize) -> Result<SuccessfulStage<'_>, StageError> {
        family::successful(self.prepared, &self.journal, tail)
    }

    /// Retry this exact unfinished call with freshly checked operational ceilings.
    ///
    /// At a refused invocation the exact unfinished cut is retained. Earlier
    /// successful calls in this resume remain committed. A wrong store or stale
    /// alias supplies no progress promise; other owners may have extended the trace.
    pub fn resume(self, store: &mut desc::Store, limits: Limits) -> Progress<'p> {
        self.resume_with(store, limits, &mut Native)
    }

    fn resume_with<I: Invoker>(
        mut self,
        store: &mut desc::Store,
        limits: Limits,
        invoker: &mut I,
    ) -> Progress<'p, I::Error> {
        while self.next < self.prepared.invocations() {
            let program = if self.next == 0 {
                &self.prepared.first
            } else if self.selected {
                &self.prepared.tails[self.next - 1].when_true
            } else {
                &self.prepared.tails[self.next - 1].when_false
            };
            let receipt = match invoker.invoke(store, program, self.attempted, limits) {
                Ok(receipt) => receipt,
                Err(error) => {
                    return Progress::Paused {
                        error,
                        residual: self,
                    };
                }
            };
            // The cursor names an initialized empty slot; replacement cannot grow storage.
            self.journal.slots[self.next] = Some(receipt);
            self.journal.filled += 1;
            self.next += 1;
            let receipt = match &self.journal.slots[self.next - 1] {
                Some(receipt) => receipt,
                None => unreachable!("the current receipt was installed"),
            };
            match receipt.outcome().tag {
                desc::Tag::Fault => return Progress::Stopped(self.finish(Stop::Faulted)),
                desc::Tag::Refusal => return Progress::Stopped(self.finish(Stop::Refused)),
                desc::Tag::Ok => {
                    self.attempted = match receipt.owner() {
                        Some(owner) => owner,
                        None => panic!(),
                    };
                    if self.next < self.prepared.invocations() {
                        self.selected = self.prepared.selected(self.next - 1, receipt);
                    }
                }
            }
        }
        Progress::Stopped(self.finish(Stop::Completed))
    }

    fn finish(self, stop: Stop) -> Execution<'p> {
        Execution {
            prepared: self.prepared,
            journal: self.journal,
            stop,
        }
    }
}

/// The entered invocation that stopped a finite sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Every invocation returned successfully.
    Completed,
    /// An entered domain refusal, or an exhausted allowance or epoch, stopped sequencing.
    Refused,
    /// A committed fault stopped sequencing without returning authority.
    Faulted,
}

/// An entered stop retaining every complete committed receipt and original source.
///
/// ```compile_fail
/// use vave::continuation::sequence::Execution;
/// use vave::desc::prepared::Receipt;
/// fn escape(result: &Execution<'_>) -> vav::record::Record<'static, Receipt> {
///     result.record_for_tail(0).unwrap()
/// }
/// ```
#[must_use = "retain the execution through its reporting route"]
pub struct Execution<'p> {
    prepared: &'p Prepared,
    journal: Journal,
    stop: Stop,
}

impl<'p> Execution<'p> {
    /// The unchanged prepared source and captures.
    pub fn prepared(&self) -> &'p Prepared {
        self.prepared
    }

    /// Why the finite sequence stopped.
    pub fn stop(&self) -> Stop {
        self.stop
    }

    /// Zero-based index of the last entered invocation.
    pub fn stage(&self) -> usize {
        self.journal.filled - 1
    }

    /// Number of actual committed receipts.
    pub fn receipt_count(&self) -> usize {
        self.journal.filled
    }

    /// Borrow a complete committed receipt, including displaced buffers.
    pub fn receipt(&self, index: usize) -> Option<&Receipt> {
        self.journal.receipt(index)
    }

    /// The terminal invocation's complete actual receipt.
    pub fn last(&self) -> &Receipt {
        self.journal.last()
    }

    /// Returned owner metadata, validated by the store on subsequent use.
    /// Fault returns none. Later calls may make a nonfault owner stale.
    pub fn owner(&self) -> Option<desc::Handle> {
        match self.stop {
            Stop::Faulted => None,
            _ => self.last().owner(),
        }
    }

    /// Borrow the complete record bound by an actual successful producer.
    pub fn record_for_tail(&self, tail: usize) -> Option<Record<'_, Receipt>> {
        bound_record(self.prepared, &self.journal, tail)
    }

    /// Borrow the successful producer for an admitted tail at this entered stop.
    ///
    /// # Errors
    /// Preserves the same ordered errors as [`Residual::successful_for_tail`].
    /// A terminal refusal or fault supplies no successful view of that producer.
    pub fn successful_for_tail(&self, tail: usize) -> Result<SuccessfulStage<'_>, StageError> {
        family::successful(self.prepared, &self.journal, tail)
    }
}

fn bound_record<'a>(
    prepared: &'a Prepared,
    journal: &'a Journal,
    tail: usize,
) -> Option<Record<'a, Receipt>> {
    let view = prepared.source.tail(tail)?;
    let receipt = journal.receipt(tail)?;
    if receipt.outcome().tag != desc::Tag::Ok {
        return None;
    }
    let state = match &receipt.outcome().resource {
        Some(state) => state,
        None => unreachable!("a successful producer returns its state"),
    };
    Some(view.bind(receipt, !state.prefix.len().is_multiple_of(2)))
}

/// A preparation pause or an entered terminal result.
///
/// ```compile_fail
/// use vave::{continuation::sequence::{Prepared, Progress}, desc::{Store, Handle, prepared::Limits}};
/// fn escape(prepared: Prepared, store: &mut Store, owner: Handle, limits: Limits)
///     -> Progress<'static> {
///     prepared.start(store, owner, limits).unwrap()
/// }
/// ```
#[must_use = "inspect the stop or retain its consuming residual"]
pub enum Progress<'p, E = TryReserveError> {
    /// This invocation never committed; all earlier receipts remain owned.
    Paused {
        /// The actual preparation error.
        error: PrepareError<E>,
        /// The unfinished primitive, the handle it attempted and every committed receipt.
        residual: Residual<'p>,
    },
    /// An entered refusal, fault or complete successful execution.
    Stopped(Execution<'p>),
}

impl fmt::Debug for PreparationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparationFailure")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}
impl fmt::Display for PreparationFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}
impl std::error::Error for PreparationFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

impl fmt::Debug for StartFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StartFailure")
            .field("error", &self.error)
            .field("attempted", &self.attempted)
            .finish_non_exhaustive()
    }
}
impl fmt::Display for StartFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}
impl std::error::Error for StartFailure<'_> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

#[allow(dead_code)]
enum CallerError<'p> {
    Admission {
        error: source::AdmissionFailure,
        captures: Vec<bool>,
    },
    Capture(source::CaptureFailure),
    Preparation(PreparationFailure),
    Start(StartFailure<'p>),
}

// The caller-owned slot keeps the newly prepared source borrow explicit.
#[allow(dead_code)]
fn sequence_caller<'p>(
    raw: source::Source,
    max_invocations: usize,
    captures: Vec<bool>,
    slot: &'p mut Option<Prepared>,
    store: &mut desc::Store,
    attempted: desc::Handle,
    limits: Limits,
) -> Result<Progress<'p>, CallerError<'p>> {
    sequence_caller_with(
        raw,
        max_invocations,
        captures,
        slot,
        store,
        attempted,
        limits,
        &mut Heap,
        &mut Native,
    )
}

#[allow(dead_code, clippy::too_many_arguments)]
fn sequence_caller_with<'p, S: Storage, I: Invoker>(
    raw: source::Source,
    max_invocations: usize,
    captures: Vec<bool>,
    slot: &'p mut Option<Prepared>,
    store: &mut desc::Store,
    attempted: desc::Handle,
    limits: Limits,
    storage: &mut S,
    invoker: &mut I,
) -> Result<Progress<'p, I::Error>, CallerError<'p>> {
    let program = match source::Program::admit(raw, max_invocations) {
        Ok(program) => program,
        Err(error) => return Err(CallerError::Admission { error, captures }),
    };
    let captured = match program.capture(captures) {
        Ok(captured) => captured,
        Err(error) => return Err(CallerError::Capture(error)),
    };
    let prepared = match Prepared::new_with(captured, storage) {
        Ok(prepared) => prepared,
        Err(error) => return Err(CallerError::Preparation(error)),
    };
    *slot = Some(prepared);
    let prepared = match slot {
        Some(prepared) => prepared,
        None => unreachable!("the prepared source was installed"),
    };
    match prepared.start_backed(store, attempted, limits, storage, invoker) {
        Ok(progress) => Ok(progress),
        Err(error) => Err(CallerError::Start(error)),
    }
}

#[cfg(test)]
mod tests;

pub mod receipt_bind;
