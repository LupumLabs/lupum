//! Certified island execution over [`affectio::desc::prepared::bank::Bank`] and [`hce`].
//! Runs admitted [`vav::owned::sequence::Captured`] plans with cooperative cancellation,
//! history-scaled metering, `O(1)` bank selection, [`SummaryBuffer`] reuse, and [`PublicationSea`].

#![allow(clippy::missing_errors_doc)]

use std::{
    collections::{BTreeMap, TryReserveError},
    fmt,
    num::NonZeroU64,
};

use crate::{desc, owned, primitive};
use desc::prepared::{
    Limits, PrepareError,
    bank::{self, Bank, Buffers},
};
use hce::{
    BudgetExceeded, CancellationToken, CanonicalId, Checked, FixedCanonicalId, FixedFrameWriter,
    FrameError, FrameSink, FrameWriter, Verdict, WorkMeter, WorkUsage,
};
use minerva::metis::{Dot, DotSet, Vouched};
use vav::{owned::sequence as source, record::BodyToken};
/// Four-valued metered island execution outcome (`outcome.usage` = work billed this call).
pub type Outcome<'p> = Checked<Publication<'p>, ProtocolStop<'p>, Pause<'p>, IslandRefusal<'p>>;
struct Alternatives(desc::Program, desc::Program, Option<usize>);
macro_rules! impl_err {
    ($ty:ty, |$s:ident, $f:ident| $disp:expr $(, source: |$es:ident| $src:expr)?) => {
        impl fmt::Display for $ty {
            fn fmt(&self, $f: &mut fmt::Formatter<'_>) -> fmt::Result { let $s = self; $disp }
        }
        impl std::error::Error for $ty {
            $(fn source(&self) -> Option<&(dyn std::error::Error + 'static)> { let $es = self; $src })?
        }
    };
}
macro_rules! impl_reserve_error {
    ($ty:ty, $name:literal $(, $extra:ident)*) => {
        impl fmt::Debug for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct($name).field("error", &self.error)
                    $(.field(stringify!($extra), &self.$extra))*
                    .finish_non_exhaustive()
            }
        }
        impl_err!($ty, |s, f| s.error.fmt(f), source: |s| Some(&s.error));
    };
}
macro_rules! impl_ids {
    () => {
        /// Encode into a bounded heap buffer.
        pub fn canonical_id(&self, max_bytes: usize) -> Result<CanonicalId, FrameError> {
            let mut w = FrameWriter::new(Self::IDENTITY_TAG, max_bytes)?;
            self.write_identity(&mut w)?;
            Ok(w.finish())
        }
        /// Encode into a fixed-capacity stack buffer.
        pub fn fixed_canonical_id<const N: usize>(
            &self,
        ) -> Result<FixedCanonicalId<N>, FrameError> {
            let mut w = FixedFrameWriter::<N>::new(Self::IDENTITY_TAG)?;
            self.write_identity(&mut w)?;
            Ok(w.finish())
        }
    };
}
macro_rules! get {
    ($($(#[$d:meta])* fn $n:ident(&$s:ident $(, $a:ident : $at:ty)*) -> $t:ty = $b:expr;)*) => {
        $($(#[$d])* pub fn $n(&$s $(, $a: $at)*) -> $t { $b })*
    };
    (const $($(#[$d:meta])* fn $n:ident(&$s:ident) -> $t:ty = $b:expr;)*) => {
        $($(#[$d])* pub const fn $n(&$s) -> $t { $b })*
    };
}
/// Plan preparation allocation refusal retaining the admitted captured source.
pub struct PlanFailure {
    error: TryReserveError,
    source: source::Captured,
}
impl PlanFailure {
    get! {
        /// Underlying reservation error.
        fn error(&self) -> &TryReserveError = &self.error;
    }
    /// Recover the unchanged captured source.
    pub fn into_parts(self) -> (TryReserveError, source::Captured) {
        (self.error, self.source)
    }
}
impl_reserve_error!(PlanFailure, "PlanFailure");
/// Pre-allocated, reusable storage so the runner avoids heap allocation (with a non-allocating token).
#[derive(Debug)]
pub struct SummaryBuffer(Vec<StageSummary>, Vec<bool>);
impl SummaryBuffer {
    /// Reserve exact storage for `capacity` stage summaries (`# Errors`: [`TryReserveError`]).
    pub fn try_new(capacity: usize) -> Result<Self, TryReserveError> {
        Self::try_new_with_prefix(capacity, 0)
    }
    /// Reserve exact storage for `stages` summaries and `prefix_capacity` starting-prefix bits.
    pub fn try_new_with_prefix(stages: usize, prefix_cap: usize) -> Result<Self, TryReserveError> {
        let (mut entries, mut initial_prefix) = (Vec::new(), Vec::new());
        entries.try_reserve_exact(stages)?;
        initial_prefix.try_reserve_exact(prefix_cap)?;
        Ok(Self(entries, initial_prefix))
    }
    fn from_cleared(mut entries: Vec<StageSummary>, mut initial_prefix: Vec<bool>) -> Self {
        entries.clear();
        initial_prefix.clear();
        Self(entries, initial_prefix)
    }
    get! {
        /// Capacity in stage summaries without reallocating.
        fn capacity(&self) -> usize = self.0.capacity();
        /// Capacity in starting-prefix bits without reallocating.
        fn prefix_capacity(&self) -> usize = self.1.capacity();
    }
    /// Clear retained entries while keeping capacities.
    pub fn clear(&mut self) {
        self.0.clear();
        self.1.clear();
    }
}
/// Failure starting an island with a caller-supplied [`SummaryBuffer`].
pub struct BufferStartFailure<'p> {
    /// Required stage count.
    pub required: usize,
    /// Actual stage summary capacity.
    pub available: usize,
    /// Required starting-prefix bit capacity.
    pub required_prefix: usize,
    /// Actual starting-prefix bit capacity.
    pub available_prefix: usize,
    /// Unchanged plan borrow.
    pub plan: &'p Plan,
    /// Unchanged attempted handle.
    pub attempted: desc::Handle,
    /// Unchanged caller buffer.
    pub buffer: SummaryBuffer,
}
impl fmt::Debug for BufferStartFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "BufferStartFailure {{ required: {}, available: {}, required_prefix: {}, available_prefix: {}, .. }}",
            self.required, self.available, self.required_prefix, self.available_prefix
        )
    }
}
impl_err!(BufferStartFailure<'_>, |s, f| write!(
    f,
    "summary buffer requires {} stages and {} prefix bits, has {} and {}",
    s.required, s.required_prefix, s.available, s.available_prefix
));
/// Summary-buffer reservation refusal before any invocation can start.
pub struct StartFailure<'p> {
    error: TryReserveError,
    plan: &'p Plan,
    attempted: desc::Handle,
}
impl<'p> StartFailure<'p> {
    get! {
        /// The underlying allocation error.
        fn error(&self) -> &TryReserveError = &self.error;
    }
    /// Recover the unchanged plan borrow and attempted handle.
    pub fn into_parts(self) -> (TryReserveError, &'p Plan, desc::Handle) {
        (self.error, self.plan, self.attempted)
    }
}
impl_reserve_error!(StartFailure<'_>, "StartFailure", attempted);
enum BankSlot {
    Ready(Bank),
    Depleted,
}
/// Double-buffered [`Bank`] wrapper for allocation-free runner staging (`O(1)` admission, commit-gated promotion).
pub struct IslandBank(BankSlot, Option<BankSlot>);
impl IslandBank {
    /// Wrap a single caller-supplied [`Bank`] without a standby swap slot.
    #[must_use]
    pub const fn from_single(bank: Bank) -> Self {
        Self(BankSlot::Ready(bank), None)
    }
    /// Wrap an explicit `(primary, standby)` bank pair for multi-stage ping-pong execution.
    #[must_use]
    pub const fn from_pair(primary: Bank, standby: Bank) -> Self {
        Self(BankSlot::Ready(primary), Some(BankSlot::Ready(standby)))
    }
    /// Pre-allocate a two-bank pool sized for one episode within `limits` (call [`Self::reprime`] before another fresh owner).
    pub fn try_for_limits(l: Limits) -> Result<Self, TryReserveError> {
        Ok(Self::from_pair(
            try_bank_for_limits(l)?,
            try_bank_for_limits(l)?,
        ))
    }
    /// Re-top capacities of retained bank slots to at least `limits`.
    pub fn reprime(&mut self, limits: Limits) -> Result<(), ReprimeError> {
        reprime_slot(&mut self.0, limits)?;
        if let Some(standby) = &mut self.1 {
            reprime_slot(standby, limits)?;
        }
        Ok(())
    }
    fn promote_standby(&mut self) {
        if let Some(standby) = &mut self.1 {
            core::mem::swap(&mut self.0, standby);
        }
    }
}
fn stage_deltas(
    store: &desc::Store,
    op: owned::Operation,
    s: &desc::State,
) -> Result<(bool, usize, usize), PrepareError<bank::Error>> {
    let refusal = s.allowance == 0 || s.epoch == u64::MAX;
    let next_p = if refusal {
        s.prefix.len()
    } else {
        s.prefix
            .len()
            .checked_add(1)
            .ok_or(PrepareError::PrefixLimit)?
    };
    let ev = usize::from(!(refusal || op == owned::Operation::Append)) + 1;
    let next_t = store
        .trace()
        .len()
        .checked_add(ev)
        .ok_or(PrepareError::TraceLimit)?;
    Ok((refusal, next_p, next_t))
}
fn admit_before_unavailable(
    store: &desc::Store,
    op: owned::Operation,
    handle: desc::Handle,
    limits: Limits,
) -> Result<(), PrepareError<bank::Error>> {
    let s = store.view(handle).map_err(PrepareError::Refused)?;
    let (_, next_p, next_t) = stage_deltas(store, op, s)?;
    if next_p > limits.prefix {
        Err(PrepareError::PrefixLimit)
    } else if next_t > limits.trace {
        Err(PrepareError::TraceLimit)
    } else {
        Ok(())
    }
}
fn precheck_stage(
    store: &desc::Store,
    op: owned::Operation,
    handle: desc::Handle,
    limits: Limits,
    cancel: &dyn CancellationToken,
) -> Result<(), PauseReason> {
    match poll_cancel(cancel) {
        Ok(false) => {}
        Ok(true) => return Err(PauseReason::CancelledBeforePrepare),
        Err(()) => return Err(PauseReason::CancelCallbackPanicked),
    }
    if let Err(e) = admit_before_unavailable(store, op, handle, limits)
        && is_operational_limit(&e)
    {
        return Err(PauseReason::Limits(e));
    }
    Ok(())
}
fn prepare_slot<'s, 'b>(
    slot: &'b mut BankSlot,
    store: &'s mut desc::Store,
    program: &desc::Program,
    op: owned::Operation,
    handle: desc::Handle,
    limits: Limits,
) -> Result<bank::Prepared<'s, 'b>, PrepareError<bank::Error>> {
    match slot {
        BankSlot::Ready(bank) => bank.prepare(store, program, handle, &[], limits),
        BankSlot::Depleted => {
            admit_before_unavailable(store, op, handle, limits)?;
            Err(PrepareError::Storage(bank::Error::Unavailable))
        }
    }
}
/// Error returned by [`IslandBank::reprime`].
#[derive(Debug)]
pub enum ReprimeError {
    /// A bank slot's backing was previously lost (dropped without cancel/retire).
    Unavailable,
    /// Reserving capacity for `limits` failed.
    Reserve(TryReserveError),
}
impl_err!(ReprimeError, |s, f| match s {
    Self::Unavailable => f.write_str("island bank backing was not returned"),
    Self::Reserve(e) => e.fmt(f),
}, source: |s| match s { Self::Reserve(e) => Some(e), Self::Unavailable => None });
fn reprime_slot(slot: &mut BankSlot, limits: Limits) -> Result<(), ReprimeError> {
    let BankSlot::Ready(bank) = core::mem::replace(slot, BankSlot::Depleted) else {
        return Err(ReprimeError::Unavailable);
    };
    let Some(mut buffers) = bank.into_buffers() else {
        return Err(ReprimeError::Unavailable);
    };
    let result = reserve_buffers(&mut buffers, limits);
    *slot = BankSlot::Ready(Bank::new(buffers));
    result.map_err(ReprimeError::Reserve)
}
fn top<T>(v: &mut Vec<T>, cap: usize) -> Result<(), TryReserveError> {
    if v.capacity() < cap {
        v.try_reserve_exact(cap - v.len())
    } else {
        Ok(())
    }
}
fn reserve_buffers(b: &mut Buffers, l: Limits) -> Result<(), TryReserveError> {
    top(&mut b.prefix, l.prefix)?;
    top(&mut b.view, l.prefix)?;
    top(&mut b.resource, l.prefix)?;
    top(&mut b.trace, 2)?;
    top(&mut b.history, 1)?;
    top(&mut b.cumulative, l.trace)
}
/// Pre-allocate a single [`Bank`] sized for one transition within `limits`.
pub fn try_bank_for_limits(limits: Limits) -> Result<Bank, TryReserveError> {
    let mut b = Buffers {
        prefix: vec![],
        trace: vec![],
        history: vec![],
        view: vec![],
        resource: vec![],
        cumulative: vec![],
    };
    reserve_buffers(&mut b, limits)?;
    Ok(Bank::new(b))
}
/// Fixed-size, allocation-free record of one committed stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageSummary {
    /// Zero-based invocation index.
    pub stage: usize,
    /// Operation executed at this stage.
    pub operation: owned::Operation,
    /// Boolean argument supplied to the primitive.
    pub argument: bool,
    /// Committed store outcome tag.
    pub tag: desc::Tag,
    /// Terminal prefix length (`None` on fault).
    pub cursor: Option<usize>,
    /// Renewed handle (`None` on fault).
    pub owner: Option<desc::Handle>,
    /// Next stage argument if succeeded and a tail follows.
    pub next_selected: Option<bool>,
}
impl StageSummary {
    /// Parity of the observed cursor on non-fault outcomes.
    pub fn cursor_is_odd(&self) -> Option<bool> {
        self.cursor.map(|len| !len.is_multiple_of(2))
    }
    /// Encode this stage's store-independent facts into `sink` (omitting `owner`).
    pub fn write_identity<W: FrameSink>(&self, sink: &mut W) -> Result<(), FrameError> {
        write_usize(sink, self.stage)?;
        sink.write_u8(operation_tag(self.operation))?;
        sink.write_bool(self.argument)?;
        sink.write_u8(outcome_tag(self.tag))?;
        sink.write_bool(self.cursor.is_some())?;
        if let Some(c) = self.cursor {
            write_usize(sink, c)?;
        }
        sink.write_bool(self.next_selected.is_some())?;
        if let Some(b) = self.next_selected {
            sink.write_bool(b)?;
        }
        Ok(())
    }
}
/// Admitted, inert island plan retaining its checked source and precompiled primitives.
pub struct Plan {
    source: source::Captured,
    first: desc::Program,
    tails: Vec<Alternatives>,
}
impl Plan {
    /// Versioned domain tag for canonical plan identities.
    pub const IDENTITY_TAG: &'static str = "issy.vave.island.plan.v1";
    /// Precompile every stage alternative and cache checked tail read bounds (tail-vector reservation failure returns [`PlanFailure`]; primitives allocate via `vec!`).
    pub fn new(source: source::Captured) -> Result<Self, PlanFailure> {
        let mut tails = Vec::new();
        if let Err(error) = tails.try_reserve_exact(source.program().source().tails.len()) {
            return Err(PlanFailure { error, source });
        }
        let (op, bit) = source.first();
        let first = primitive(op, bit);
        for t in &source.program().source().tails {
            let op = t.operation();
            tails.push(Alternatives(
                primitive(op, false),
                primitive(op, true),
                compute_tail_reads(t),
            ));
        }
        Ok(Self {
            source,
            first,
            tails,
        })
    }
    get! {
        /// The exact captured source that compiled this plan.
        fn source(&self) -> &source::Captured = &self.source;
        /// Total number of admitted invocations (first plus tails).
        fn invocations(&self) -> usize = self.source.program().invocations();
    }
    /// Exact checked [`WorkUsage`] reserved before preparing `stage` in `O(1)` (`None` on OOB or `u64` overflow).
    pub fn stage_work_for(
        &self,
        stage: usize,
        store: &desc::Store,
        h: desc::Handle,
    ) -> Option<WorkUsage> {
        if stage >= self.invocations() {
            return None;
        }
        let op = self.stage_program(stage, false).1;
        let (read_words, rounds) = match store.view(h) {
            Err(_) => (1, 0),
            Ok(s) => {
                let (refusal, prefix, cum) = stage_deltas(store, op, s).ok()?;
                let snap = if refusal || op != owned::Operation::FaultAfterAppend {
                    prefix
                } else {
                    0
                };
                let init_copy = if stage == 0 { s.prefix.len() } else { 0 };
                let selects_tail =
                    !refusal && op == owned::Operation::Append && stage + 1 < self.invocations();
                let tail_reads = if selects_tail {
                    self.tails[stage].2?
                } else {
                    0
                };
                let words = prefix
                    .checked_add(snap)?
                    .checked_add(snap)?
                    .checked_add(cum)?
                    .checked_add(init_copy)?
                    .checked_add(tail_reads)?;
                (
                    1u64.checked_add(u64::try_from(words).ok()?)?,
                    u64::from(selects_tail),
                )
            }
        };
        Some(WorkUsage {
            read_words,
            rounds,
            actions: 1,
        })
    }
    /// Write this plan's canonical payload into `sink` (opened with [`Self::IDENTITY_TAG`]).
    pub fn write_identity<W: FrameSink>(&self, sink: &mut W) -> Result<(), FrameError> {
        let (raw, captures) = (self.source.program().source(), self.source.captures());
        sink.write_u8(raw.parameters)?;
        for &bit in captures {
            sink.write_bool(bit)?;
        }
        write_usize(sink, self.invocations())?;
        sink.write_u8(operation_tag(raw.first.operation))?;
        match raw.first.argument {
            owned::Pure::Constant(b) => sink.write_u8(0).and_then(|()| sink.write_bool(b))?,
            owned::Pure::Parameter(i) => sink.write_u8(1).and_then(|()| sink.write_u8(i))?,
        }
        for tail in &raw.tails {
            sink.write_u8(operation_tag(tail.operation()))?;
            let d = tail.template().assignment().declaration();
            write_usize(sink, d.lengths().when_false)?;
            write_usize(sink, d.lengths().when_true)?;
            write_chunked_bytes(sink, d.condition().as_bytes())?;
            sink.write_bool(tail.consumer().empty())?;
            write_chunked_bytes(sink, tail.consumer().nonempty().checked_bytes().as_bytes())?;
            let body = tail.template().body();
            write_usize(sink, body.arity())?;
            body.visit_preorder(&mut |tok| match tok {
                BodyToken::Literal(b) => sink.write_u8(0).and_then(|()| sink.write_bool(b)),
                BodyToken::Parameter(i) => sink.write_u8(1).and_then(|()| write_usize(sink, i)),
                BodyToken::Choose => sink.write_u8(2),
                BodyToken::First => sink.write_u8(3),
                BodyToken::Last => sink.write_u8(4),
                BodyToken::Branch => sink.write_u8(5),
            })?;
        }
        Ok(())
    }
    impl_ids!();
    /// Allocate summary storage (reserving starting-prefix storage only after cancel, limit, and stage-0 budget checks), then run.
    pub fn start<'p>(
        &'p self,
        store: &mut desc::Store,
        bank: &mut IslandBank,
        attempted: desc::Handle,
        limits: Limits,
        meter: &mut WorkMeter,
        cancel: &dyn CancellationToken,
    ) -> Result<Outcome<'p>, StartFailure<'p>> {
        let fail = |error| StartFailure {
            error,
            plan: self,
            attempted,
        };
        let (b, mut s, mut p) = (meter.used(), Vec::new(), Vec::new());
        s.try_reserve_exact(self.invocations()).map_err(fail)?;
        if let Err(r) = precheck_stage(store, self.source.first().0, attempted, limits, cancel) {
            return Ok(Residual::new(self, s, p, attempted).pause(r, store, meter, b));
        }
        let Some(sw) = self.stage_work_for(0, store, attempted) else {
            return Ok(Residual::new(self, s, p, attempted).refuse(
                RefusalReason::WorkOverflow,
                meter,
                b,
            ));
        };
        let mut probe = *meter;
        if let Err(e) = probe.charge(sw) {
            return Ok(Residual::new(self, s, p, attempted).refuse(
                RefusalReason::Budget(e),
                meter,
                b,
            ));
        }
        p.try_reserve_exact(view_prefix_len(store, attempted))
            .map_err(fail)?;
        Ok(Residual::new(self, s, p, attempted)
            .resume_inner(store, bank, limits, meter, cancel, true))
    }
    /// Run with a caller-supplied [`SummaryBuffer`] without runner heap allocation (assuming a non-allocating `cancel`).
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_buffer<'p>(
        &'p self,
        store: &mut desc::Store,
        bank: &mut IslandBank,
        attempted: desc::Handle,
        limits: Limits,
        meter: &mut WorkMeter,
        cancel: &dyn CancellationToken,
        mut buffer: SummaryBuffer,
    ) -> Result<Outcome<'p>, BufferStartFailure<'p>> {
        let required = self.invocations();
        let required_prefix =
            if admit_before_unavailable(store, self.source.first().0, attempted, limits).is_ok() {
                view_prefix_len(store, attempted)
            } else {
                0
            };
        let (avail, avail_p) = (buffer.capacity(), buffer.prefix_capacity());
        if avail < required || avail_p < required_prefix {
            return Err(BufferStartFailure {
                required,
                available: avail,
                required_prefix,
                available_prefix: avail_p,
                plan: self,
                attempted,
                buffer,
            });
        }
        buffer.clear();
        Ok(Residual::new(self, buffer.0, buffer.1, attempted)
            .resume(store, bank, limits, meter, cancel))
    }
    fn stage_program(&self, stage: usize, selected: bool) -> (&desc::Program, owned::Operation) {
        if stage == 0 {
            return (&self.first, self.source.first().0);
        }
        let op = self.source.program().source().tails[stage - 1].operation();
        let alt = &self.tails[stage - 1];
        (if selected { &alt.1 } else { &alt.0 }, op)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct InitialSnapshot(u64, u64);
/// An unfinished island cut retaining committed stage summaries and live handle.
/// ```compile_fail,E0382
/// use vave::{desc::{Store, prepared::Limits}, hce::{NeverCancelled, WorkMeter}, island::{IslandBank, Residual}};
/// fn f(r: Residual<'_>, s: &mut Store, b: &mut IslandBank, l: Limits, m: &mut WorkMeter) {
///     let _ = r.resume(s, b, l, m, &NeverCancelled);
///     let _ = r.resume(s, b, l, m, &NeverCancelled);
/// }
/// ```
/// ```compile_fail
/// fn f(r: vave::island::Residual<'_>) { let _ = r.clone(); }
/// ```
#[must_use = "resume the unfinished island or recover its summary buffer"]
pub struct Residual<'p> {
    plan: &'p Plan,
    next: usize,
    selected: bool,
    attempted: desc::Handle,
    initial: Option<InitialSnapshot>,
    initial_prefix: Vec<bool>,
    summaries: Vec<StageSummary>,
    billed: WorkUsage,
}
impl<'p> Residual<'p> {
    fn new(
        plan: &'p Plan,
        summaries: Vec<StageSummary>,
        initial_prefix: Vec<bool>,
        attempted: desc::Handle,
    ) -> Self {
        Self {
            plan,
            next: 0,
            selected: plan.source.first().1,
            attempted,
            initial: None,
            initial_prefix,
            summaries,
            billed: WorkUsage::ZERO,
        }
    }
    get! {
        /// The admitted plan being executed.
        fn plan(&self) -> &'p Plan = self.plan;
        /// Zero-based index of the next unfinished stage.
        fn stage(&self) -> usize = self.next;
        /// Argument selected for the next unfinished stage.
        fn pending_argument(&self) -> bool = self.selected;
        /// The primitive that will run next.
        fn pending(&self) -> &'p desc::Program = self.plan.stage_program(self.next, self.selected).0;
        /// Active handle to attempt next (subject to store lease validation on resume).
        fn attempted(&self) -> desc::Handle = self.attempted;
        /// Summaries of all stages already committed before this cut.
        fn summaries(&self) -> &[StageSummary] = &self.summaries;
        /// Starting-prefix snapshot bit capacity currently reserved for stage 0.
        fn snapshot_capacity(&self) -> usize = self.initial_prefix.capacity();
    }
    get! { const
        /// Cumulative work billed across all attempts of this island run so far.
        fn billed(&self) -> WorkUsage = self.billed;
    }
    /// Abandon this paused run and recover the cleared [`SummaryBuffer`] for zero-alloc reuse.
    pub fn into_summary_buffer(self) -> SummaryBuffer {
        SummaryBuffer::from_cleared(self.summaries, self.initial_prefix)
    }
    fn pause(
        self,
        reason: PauseReason,
        store: &desc::Store,
        meter: &WorkMeter,
        before: WorkUsage,
    ) -> Outcome<'p> {
        let snapshot_required = if self.next == 0 && self.initial.is_none() {
            view_prefix_len(store, self.attempted)
        } else {
            0
        };
        let pause = Pause {
            reason,
            snapshot_required,
            residual: self,
        };
        Checked::new(Verdict::Inconclusive(pause), diff_usage(meter, before))
    }
    fn refuse(self, reason: RefusalReason, meter: &WorkMeter, before: WorkUsage) -> Outcome<'p> {
        let refusal = IslandRefusal {
            reason,
            residual: self,
        };
        Checked::new(Verdict::Refused(refusal), diff_usage(meter, before))
    }
    fn fail_prepare(
        self,
        e: PrepareError<bank::Error>,
        store: &desc::Store,
        meter: &WorkMeter,
        before: WorkUsage,
    ) -> Outcome<'p> {
        if is_operational_limit(&e) {
            self.pause(PauseReason::Limits(e), store, meter, before)
        } else {
            self.refuse(RefusalReason::Preparation(e), meter, before)
        }
    }
    /// Provision starting-prefix snapshot storage (bounded by `limits`) before resuming.
    pub fn reserve_snapshot(
        &mut self,
        store: &desc::Store,
        limits: Limits,
    ) -> Result<(), TryReserveError> {
        if self.next == 0
            && self.initial.is_none()
            && admit_before_unavailable(store, self.plan.source.first().0, self.attempted, limits)
                .is_ok()
            && let Ok(s) = store.view(self.attempted)
            && self.initial_prefix.capacity() < s.prefix.len()
        {
            self.initial_prefix
                .try_reserve_exact(s.prefix.len() - self.initial_prefix.len())?;
        }
        Ok(())
    }
    /// Resume from this cut without runner heap allocation (assuming a non-allocating `cancel`; unwinding panics and pre-commit cancels restore `bank`).
    pub fn resume(
        self,
        store: &mut desc::Store,
        bank: &mut IslandBank,
        limits: Limits,
        meter: &mut WorkMeter,
        cancel: &dyn CancellationToken,
    ) -> Outcome<'p> {
        self.resume_inner(store, bank, limits, meter, cancel, false)
    }
    fn attempt(
        &self,
        slot: &mut BankSlot,
        store: &mut desc::Store,
        program: &desc::Program,
        operation: owned::Operation,
        limits: Limits,
        cancel: &dyn CancellationToken,
    ) -> Result<StageSummary, Result<PauseReason, PrepareError<bank::Error>>> {
        let prepared =
            prepare_slot(slot, store, program, operation, self.attempted, limits).map_err(Err)?;
        let mut guard = CancelOnDrop(Some(prepared));
        match poll_cancel(cancel) {
            Ok(false) => {}
            Ok(true) => return Err(Ok(PauseReason::CancelledBeforeCommit)),
            Err(()) => return Err(Ok(PauseReason::CancelCallbackPanicked)),
        }
        let receipt = guard.0.take().expect("guarded").commit();
        drop(guard);
        let (tag, owner) = (receipt.outcome().tag, receipt.owner());
        let cursor = receipt.outcome().resource.as_ref().map(|r| r.prefix.len());
        let next_selected =
            (tag == desc::Tag::Ok && self.next + 1 < self.plan.invocations()).then(|| {
                let len = cursor.expect("Ok receipt carries resource snapshot");
                self.plan
                    .source
                    .tail(self.next)
                    .expect("admitted tail")
                    .select(&receipt, !len.is_multiple_of(2))
            });
        receipt.retire();
        Ok(StageSummary {
            stage: self.next,
            operation,
            argument: self.selected,
            tag,
            cursor,
            owner,
            next_selected,
        })
    }
    fn resume_inner(
        mut self,
        store: &mut desc::Store,
        bank: &mut IslandBank,
        limits: Limits,
        meter: &mut WorkMeter,
        cancel: &dyn CancellationToken,
        mut skip_first_poll: bool,
    ) -> Outcome<'p> {
        let before = meter.used();
        while self.next < self.plan.invocations() {
            let (program, op) = self.plan.stage_program(self.next, self.selected);
            if skip_first_poll {
                skip_first_poll = false;
            } else if let Err(reason) = precheck_stage(store, op, self.attempted, limits, cancel) {
                return self.pause(reason, store, meter, before);
            }
            let Some(sw) = self.plan.stage_work_for(self.next, store, self.attempted) else {
                return self.refuse(RefusalReason::WorkOverflow, meter, before);
            };
            let Some(next_billed) = self.billed.checked_add(sw) else {
                return self.refuse(RefusalReason::WorkOverflow, meter, before);
            };
            let mut probe = *meter;
            if let Err(e) = probe.charge(sw) {
                return self.refuse(RefusalReason::Budget(e), meter, before);
            }
            if self.next == 0
                && self.initial.is_none()
                && let Ok(st) = store.view(self.attempted)
                && self.initial_prefix.capacity() < st.prefix.len()
            {
                let (required, available) = (st.prefix.len(), self.initial_prefix.capacity());
                let r = RefusalReason::SnapshotCapacity {
                    required,
                    available,
                };
                return self.refuse(r, meter, before);
            }
            meter.charge(sw).expect("previewed stage budget fits");
            self.billed = next_billed;
            let staged_initial = (self.next == 0 && self.initial.is_none())
                .then(|| store.view(self.attempted).ok())
                .flatten()
                .map(|s| {
                    self.initial_prefix.clear();
                    self.initial_prefix.extend_from_slice(&s.prefix);
                    InitialSnapshot(s.allowance, s.epoch)
                });
            let tried = match self.attempt(&mut bank.0, store, program, op, limits, cancel) {
                Err(Err(PrepareError::Storage(bank::Error::Capacity { .. })))
                    if bank.1.is_some() =>
                {
                    let sb = bank.1.as_mut().expect("standby");
                    self.attempt(sb, store, program, op, limits, cancel)
                        .map(|s| (s, true))
                }
                other => other.map(|s| (s, false)),
            };
            let (summary, used_standby) = match tried {
                Ok(pair) => pair,
                Err(Ok(r)) => return self.pause(r, store, meter, before),
                Err(Err(e)) => return self.fail_prepare(e, store, meter, before),
            };
            if used_standby {
                bank.promote_standby();
            }
            if let Some(snap) = staged_initial {
                self.initial = Some(snap);
            }
            debug_assert!(self.summaries.len() < self.summaries.capacity());
            self.summaries.push(summary);
            let committed_stage = self.next;
            self.next += 1;
            if summary.tag == desc::Tag::Ok {
                self.attempted = summary.owner.expect("Ok receipt returns renewed handle");
                if let Some(bit) = summary.next_selected {
                    self.selected = bit;
                }
            } else {
                let kind = if summary.tag == desc::Tag::Refusal {
                    StopKind::DomainRefusal {
                        owner: summary.owner.expect("Refusal receipt retains handle"),
                        cursor: summary.cursor.expect("Refusal receipt retains snapshot"),
                    }
                } else {
                    StopKind::Fault
                };
                let stop = ProtocolStop(
                    self.plan,
                    committed_stage,
                    kind,
                    self.initial_prefix,
                    self.summaries,
                    self.billed,
                );
                return Checked::new(Verdict::Refuted(stop), diff_usage(meter, before));
            }
        }
        let last = *self.summaries.last().expect("plan has >= 1 invocation");
        let publication = Publication(
            self.plan,
            self.initial.expect("stage 0 captured initial snapshot"),
            self.initial_prefix,
            self.summaries,
            last.owner.expect("completed final stage returns handle"),
            last.cursor.expect("completed final stage returns cursor"),
            self.billed,
        );
        Checked::new(Verdict::Certified(publication), diff_usage(meter, before))
    }
}
/// Complete, certified island publication produced when every stage commits [`desc::Tag::Ok`].
#[must_use = "publish, pass downstream, or recover the summary buffer"]
pub struct Publication<'p>(
    &'p Plan,
    InitialSnapshot,
    Vec<bool>,
    Vec<StageSummary>,
    desc::Handle,
    usize,
    WorkUsage,
);
impl<'p> Publication<'p> {
    /// Versioned domain tag for canonical publication identities.
    pub const IDENTITY_TAG: &'static str = "issy.vave.island.publication.v1";
    get! {
        /// The admitted plan that produced this publication.
        fn plan(&self) -> &'p Plan = self.0;
        /// Starting prefix observed before stage 0 committed.
        fn initial_prefix(&self) -> &[bool] = &self.2;
        /// Complete stage summaries in invocation order.
        fn summaries(&self) -> &[StageSummary] = &self.3;
    }
    get! { const
        /// Starting allowance observed before stage 0 committed.
        fn initial_allowance(&self) -> u64 = self.1.0;
        /// Starting epoch observed before stage 0 committed.
        fn initial_epoch(&self) -> u64 = self.1.1;
        /// Renewed handle returned by the final stage.
        fn final_owner(&self) -> desc::Handle = self.4;
        /// Final prefix length observed at completion.
        fn final_cursor(&self) -> usize = self.5;
        /// Parity of the final cursor.
        fn final_cursor_is_odd(&self) -> bool = !self.5.is_multiple_of(2);
        /// Cumulative work billed across the entire run (omitted from publication ID).
        fn billed(&self) -> WorkUsage = self.6;
    }
    /// Write this publication's retry-invariant, store-independent canonical payload.
    pub fn write_identity<W: FrameSink>(&self, sink: &mut W) -> Result<(), FrameError> {
        self.0.write_identity(sink)?;
        sink.write_u64(self.1.0)?;
        sink.write_u64(self.1.1)?;
        write_usize(sink, self.2.len())?;
        for &bit in &self.2 {
            sink.write_bool(bit)?;
        }
        write_usize(sink, self.3.len())?;
        for s in &self.3 {
            s.write_identity(sink)?;
        }
        write_usize(sink, self.5)
    }
    impl_ids!();
    /// Extract a frozen sequential passage witness for feeding a downstream island.
    pub fn passage_witness(&self, max_id_bytes: usize) -> Result<PassageWitness, FrameError> {
        Ok(PassageWitness(
            self.canonical_id(max_id_bytes)?,
            self.5,
            self.6,
        ))
    }
    /// Publish this certified island's canonical identity into `sea`.
    pub fn publish_to(
        &self,
        sea: &mut PublicationSea,
        max_id_bytes: usize,
    ) -> Result<PublishedDelta, PublishError> {
        sea.publish(self, max_id_bytes)
    }
    /// Release this publication and recover the cleared [`SummaryBuffer`] for zero-alloc reuse.
    pub fn into_summary_buffer(self) -> SummaryBuffer {
        SummaryBuffer::from_cleared(self.3, self.2)
    }
}
/// Failure publishing a certified [`Publication`] into a [`PublicationSea`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublishError {
    /// Canonical framing failed before any causal dot was assigned.
    Frame(FrameError),
    /// This station's causal dot counter reached `u64::MAX`.
    CounterExhausted {
        /// Exhausted station identifier.
        station: u32,
    },
}
impl_err!(PublishError, |s, f| match s {
    Self::Frame(e) => e.fmt(f),
    Self::CounterExhausted { station } => write!(f, "publication sea station {station} dot counter exhausted"),
}, source: |s| match s { Self::Frame(e) => Some(e), Self::CounterExhausted { .. } => None });
/// Add-only causal replication delta minted exclusively from a certified [`Publication`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishedDelta(Dot, CanonicalId, WorkUsage);
impl PublishedDelta {
    get! {
        /// Stable canonical identity of the published certified result.
        fn publication_id(&self) -> &CanonicalId = &self.1;
    }
    get! { const
        /// Fresh causal dot assigned to this publication.
        fn dot(&self) -> Dot = self.0;
        /// Cumulative work billed by the publishing run (excluded from [`Self::publication_id`]).
        fn billed(&self) -> WorkUsage = self.2;
    }
}
/// Failure absorbing a vouched [`PublishedDelta`] into a [`PublicationSea`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbsorbError {
    /// Vouched station did not match the delta's dot station; state is untouched.
    StationMismatch {
        /// Station recorded on the `Vouched` wrapper.
        vouched: u32,
        /// Dot carried by the delta.
        dot: Dot,
    },
    /// Incoming `dot` is already in causal context under another publication.
    DotConflict {
        /// Conflicting causal dot.
        dot: Dot,
    },
}
impl_err!(AbsorbError, |s, f| match s {
    Self::StationMismatch { vouched, dot } =>
        write!(f, "vouched station {vouched} mismatches dot {dot:?}"),
    Self::DotConflict { dot } => write!(f, "conflicting publication for dot {dot:?}"),
});
/// Add-only monotone causal sea storing certified island publications (single writer per station, `!Clone`).
/// ```compile_fail
/// fn f(s: &mut vave::island::PublicationSea, id: vave::hce::CanonicalId) { let _ = (s.entries, id); }
/// ```
/// ```compile_fail
/// fn f(s: vave::island::PublicationSea) { let _ = s.clone(); }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct PublicationSea {
    station: u32,
    entries: BTreeMap<CanonicalId, DotSet>,
    context: DotSet,
}
impl PublicationSea {
    /// Create an empty add-only sea for a fresh `station` that has never issued
    /// dots in this replication group (dropped writers leave dots in peer replicas).
    #[must_use]
    pub fn new(station: u32) -> Self {
        Self {
            station,
            entries: BTreeMap::new(),
            context: DotSet::new(),
        }
    }
    get! { const
        /// Station identifier that mints fresh dots for local publications.
        fn station(&self) -> u32 = self.station;
    }
    get! {
        /// Number of distinct certified publication identities held in this replica.
        fn len(&self) -> usize = self.entries.len();
        /// Whether this replica holds no publications.
        fn is_empty(&self) -> bool = self.entries.is_empty();
        /// Exact causal context of all dots seen by this replica.
        fn context(&self) -> &DotSet = &self.context;
        /// Whether `id` has been published or absorbed into this replica.
        fn contains(&self, id: &CanonicalId) -> bool = self.entries.contains_key(id);
        /// Causal dots witnessing `id` in this replica, if present.
        fn dots_for(&self, id: &CanonicalId) -> Option<&DotSet> = self.entries.get(id);
        /// Whether two replicas hold the exact same set of publications and witness dots.
        fn entries_eq(&self, other: &Self) -> bool = self.entries == other.entries;
    }
    fn insert_dot(&mut self, id: CanonicalId, dot: Dot) {
        let _ = self.context.insert(dot);
        let _ = self.entries.entry(id).or_default().insert(dot);
    }
    /// Publish a certified [`Publication`] and return its add-only [`PublishedDelta`].
    pub fn publish(
        &mut self,
        pub_: &Publication<'_>,
        max_id_bytes: usize,
    ) -> Result<PublishedDelta, PublishError> {
        let Some(next) = self
            .context
            .high_water_of(self.station)
            .checked_add(1)
            .and_then(NonZeroU64::new)
        else {
            return Err(PublishError::CounterExhausted {
                station: self.station,
            });
        };
        let id = pub_
            .canonical_id(max_id_bytes)
            .map_err(PublishError::Frame)?;
        let dot = Dot::new(self.station, next);
        self.insert_dot(id.clone(), dot);
        Ok(PublishedDelta(dot, id, pub_.billed()))
    }
    /// Absorb a vouched add-only [`PublishedDelta`].
    pub fn absorb(&mut self, incoming: Vouched<&PublishedDelta>) -> Result<(), AbsorbError> {
        let (vouched, delta) = (incoming.by(), incoming.claim());
        let dot = delta.0;
        if vouched != dot.station() {
            return Err(AbsorbError::StationMismatch { vouched, dot });
        }
        if self.context.contains(dot) {
            return if self.dots_for(&delta.1).is_some_and(|ds| ds.contains(dot)) {
                Ok(())
            } else {
                Err(AbsorbError::DotConflict { dot })
            };
        }
        self.insert_dot(delta.1.clone(), dot);
        Ok(())
    }
}
/// Immutable sequential passage witness derived exclusively from a certified [`Publication`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassageWitness(CanonicalId, usize, WorkUsage);
impl PassageWitness {
    get! {
        /// Canonical identity of the upstream certified publication.
        fn publication_id(&self) -> &CanonicalId = &self.0;
    }
    get! { const
        /// Terminal cursor observed at upstream completion.
        fn final_cursor(&self) -> usize = self.1;
        /// Boolean parity observation suitable for capture by a downstream island.
        fn final_cursor_is_odd(&self) -> bool = !self.1.is_multiple_of(2);
        /// Exact work billed by the upstream island.
        fn billed(&self) -> WorkUsage = self.2;
    }
}
/// Classification of an entered protocol stop (`Verdict::Refuted`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopKind {
    /// Entered domain refusal (or allowance/epoch exhaustion) retaining handle and cursor.
    DomainRefusal {
        /// Renewed handle returned by the refusing stage.
        owner: desc::Handle,
        /// Prefix length observed at refusal.
        cursor: usize,
    },
    /// Committed fault; partial writes persist privately and no handle is returned.
    Fault,
}
/// Entered protocol refusal or fault that prevented island completion.
#[must_use = "inspect the protocol stop or recover the summary buffer"]
pub struct ProtocolStop<'p>(
    &'p Plan,
    usize,
    StopKind,
    Vec<bool>,
    Vec<StageSummary>,
    WorkUsage,
);
impl<'p> ProtocolStop<'p> {
    get! {
        /// The admitted plan that stopped.
        fn plan(&self) -> &'p Plan = self.0;
        /// Summaries of every committed stage up through and including [`Self::stage`].
        fn summaries(&self) -> &[StageSummary] = &self.4;
    }
    get! { const
        /// Zero-based index of the stage that stopped.
        fn stage(&self) -> usize = self.1;
        /// Whether the stop was a domain refusal (retaining a handle) or a fault.
        fn kind(&self) -> StopKind = self.2;
        /// Cumulative work billed across the island run up to this stop.
        fn billed(&self) -> WorkUsage = self.5;
    }
    /// Renewed handle if the stop was a domain refusal; `None` on fault.
    pub const fn owner(&self) -> Option<desc::Handle> {
        match self.2 {
            StopKind::DomainRefusal { owner, .. } => Some(owner),
            StopKind::Fault => None,
        }
    }
    /// Release this stop report and recover the cleared [`SummaryBuffer`] for zero-alloc reuse.
    pub fn into_summary_buffer(self) -> SummaryBuffer {
        SummaryBuffer::from_cleared(self.4, self.3)
    }
}
/// Why an island paused cleanly before completing (`Verdict::Inconclusive`).
#[derive(Debug)]
pub enum PauseReason {
    /// Cooperative cancellation fired before starting the stage (0 work billed).
    CancelledBeforePrepare,
    /// Cooperative cancellation fired after prepare and before commit (bank restored).
    CancelledBeforeCommit,
    /// Caller's [`CancellationToken`] unwound on panic (`catch_unwind`; aborts cannot be caught); bank is restored and residual preserved.
    CancelCallbackPanicked,
    /// Operational prefix, trace, or bank-capacity ceiling paused preparation.
    Limits(PrepareError<bank::Error>),
}
impl_err!(PauseReason, |s, f| match s {
    Self::CancelledBeforePrepare => f.write_str("cancelled before prepare"),
    Self::CancelledBeforeCommit => f.write_str("cancelled before commit"),
    Self::CancelCallbackPanicked => f.write_str("cancellation callback panicked"),
    Self::Limits(e) => write!(f, "operational limit: {e}"),
}, source: |s| match s { Self::Limits(e) => Some(e), _ => None });
/// Clean pre-commit pause retaining the resumable [`Residual`].
/// Call [`Residual::reserve_snapshot`] before [`Residual::resume`] whenever [`Self::needs_snapshot`] is `true`
/// (e.g. [`Plan::start`] paused before stage 0 on a non-empty prefix).
#[must_use = "resume the paused island or recover its summary buffer"]
pub struct Pause<'p> {
    /// Cause of the pause.
    pub reason: PauseReason,
    /// Starting-prefix snapshot bit capacity required at stage 0 (`0` once captured).
    pub snapshot_required: usize,
    /// Unfinished cut ready for resumption (provision first if [`Self::needs_snapshot`] is `true`).
    pub residual: Residual<'p>,
}
impl Pause<'_> {
    get! {
        /// Whether [`Residual::reserve_snapshot`] must be called before [`Residual::resume`].
        fn needs_snapshot(&self) -> bool = self.snapshot_required > self.residual.snapshot_capacity();
    }
}
/// Why an island refused entry before committing (`Verdict::Refused`).
#[derive(Debug)]
pub enum RefusalReason {
    /// Caller's [`WorkMeter`] did not cover this stage's reservation.
    Budget(BudgetExceeded),
    /// Work accounting overflowed `u64`.
    WorkOverflow,
    /// Starting-prefix snapshot buffer lacked capacity without allocating.
    SnapshotCapacity {
        /// Required starting-prefix bit capacity.
        required: usize,
        /// Available starting-prefix bit capacity.
        available: usize,
    },
    /// Authority or structural pre-entry refusal.
    Preparation(PrepareError<bank::Error>),
}
impl_err!(RefusalReason, |s, f| match s {
    Self::Budget(e) => write!(f, "budget refused stage: {e}"),
    Self::WorkOverflow => f.write_str("work accounting overflowed u64"),
    Self::SnapshotCapacity { required, available } => write!(f, "snapshot prefix buffer requires {required} bits, has {available}"),
    Self::Preparation(e) => write!(f, "preparation refused stage: {e}"),
}, source: |s| match s { Self::Budget(e) => Some(e), Self::Preparation(e) => Some(e), _ => None });
/// Pre-entry refusal retaining the untouched [`Residual`].
#[must_use = "inspect the refusal or recover the retained residual"]
pub struct IslandRefusal<'p> {
    /// Cause of the refusal.
    pub reason: RefusalReason,
    /// Exact unfinished cut at the refused stage.
    pub residual: Residual<'p>,
}
struct CancelOnDrop<'store, 'bank>(Option<bank::Prepared<'store, 'bank>>);
impl Drop for CancelOnDrop<'_, '_> {
    fn drop(&mut self) {
        if let Some(p) = self.0.take() {
            p.cancel();
        }
    }
}
fn poll_cancel(cancel: &dyn CancellationToken) -> Result<bool, ()> {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    match catch_unwind(AssertUnwindSafe(|| cancel.is_cancelled())) {
        Ok(flag) => Ok(flag),
        Err(p) => {
            if let Err(n) = catch_unwind(AssertUnwindSafe(move || drop(p))) {
                core::mem::forget(n);
            }
            Err(())
        }
    }
}
fn is_operational_limit(e: &PrepareError<bank::Error>) -> bool {
    use PrepareError as PE;
    matches!(
        e,
        PE::PrefixLimit | PE::TraceLimit | PE::Storage(bank::Error::Capacity { .. })
    )
}
fn compute_tail_reads(tail: &source::Tail) -> Option<usize> {
    let d = tail.template().assignment().declaration();
    let cond = d.condition().term().node_count()?;
    if d.lengths().when_false.max(d.lengths().when_true) == 0 {
        return Some(cond);
    }
    let body = tail.template().body().node_count();
    let cons = tail
        .consumer()
        .nonempty()
        .checked_bytes()
        .term()
        .node_count()?;
    cond.checked_add(body)?.checked_add(body)?.checked_add(cons)
}
fn view_prefix_len(store: &desc::Store, handle: desc::Handle) -> usize {
    store.view(handle).map(|s| s.prefix.len()).unwrap_or(0)
}
fn diff_usage(meter: &WorkMeter, before: WorkUsage) -> WorkUsage {
    meter.used().checked_sub(before).expect("monotonic meter")
}
const fn operation_tag(op: owned::Operation) -> u8 {
    match op {
        owned::Operation::Append => 0,
        owned::Operation::RefuseAfterAppend => 1,
        owned::Operation::FaultAfterAppend => 2,
    }
}
const fn outcome_tag(tag: desc::Tag) -> u8 {
    match tag {
        desc::Tag::Ok => 0,
        desc::Tag::Refusal => 1,
        desc::Tag::Fault => 2,
    }
}
fn write_usize<W: FrameSink>(sink: &mut W, value: usize) -> Result<(), FrameError> {
    sink.write_u64(u64::try_from(value).map_err(|_| FrameError::CapacityExceeded)?)
}
// FrameSink::write_bytes enforces a u16 length prefix; framing total byte count
// plus <= u16::MAX chunks keeps framing injective across checked Agda encodings.
fn write_chunked_bytes<W: FrameSink>(sink: &mut W, bytes: &[u8]) -> Result<(), FrameError> {
    write_usize(sink, bytes.len())?;
    for chunk in bytes.chunks(usize::from(u16::MAX)) {
        sink.write_bytes(chunk)?;
    }
    Ok(())
}
#[cfg(test)]
mod tests;
