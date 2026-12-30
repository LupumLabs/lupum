//! Freestanding WebAssembly bindings for Rhapsode in-memory CRDTs.
//!
//! Communicates across Wasm linear memory via Rust-owned scratch buffers and
//! non-repeating generation-tagged handles, avoiding raw allocator pointer
//! handoff and `core::fmt` formatting bloat.
//!
//! # Host responsibilities
//!
//! - **Exclusive station ownership.** Every constructor calls
//!   `Writer::assume_exclusive` with the caller-supplied station ID. The host
//!   must ensure no two active writers for the same document or collection
//!   scope ever share a station ID.
//! - **Safe restoration.** Restoring a replica under a previously used station
//!   ID is valid only from a snapshot covering all prior writes of that station.
//!   When restoring from unverified client caches (such as browser IndexedDB or
//!   OPFS), always allocate a fresh station ID.
//! - **Peer authentication.** Incoming frames for `restore`, `changes_since`,
//!   `receive`, and `receive_delta` are validated structurally and checked for
//!   CRC-32 integrity (`peek` intentionally reads an unverified header without
//!   verifying the checksum). This binding performs no cryptographic
//!   authentication or authorization; the host must authenticate peers before
//!   delivering frames.
//! - **Generation rollover (`op 14`, `compact_snapshot`).** Before publishing a
//!   compacted snapshot for a fresh generation, the host must freeze writes on
//!   the old generation, drain every participating writer's acknowledged
//!   frontier via `claim()` / `changes_since()`, fence or reconcile unreachable
//!   writers, restore every peer from that single shared compacted base built
//!   with a reserved non-writing `seed_station` (independent compaction under
//!   different stations duplicates text on merge), and invalidate or re-anchor
//!   all old-generation anchors.
//! - **Trap recovery.** Because the `wasm32` build uses `panic = "abort"`, any
//!   Wasm trap (including an allocation trap inside core CRDT structures) does
//!   not unwind borrows. Treat a trapped `WebAssembly.Instance` as poisoned and
//!   instantiate a fresh module restored from durable snapshots or peer state.
//! - **ABI status codes and scratch lifetimes.** `rhapsode_call` returns
//!   `0` (OK), `1` (domain refusal: `[code, field_kind, fields...]`), `2` (type
//!   error), or `3` (range error). `ChangeUnavailable` (code 28) and
//!   `DeltaUnavailable` (code 29) indicate that the local edit or remote merge
//!   already committed to replica state, so callers must not retry the edit or
//!   rely on an incremental mirror patch. Pointers from `rhapsode_in_prepare`
//!   remain valid only until the next `rhapsode_in_prepare` or `rhapsode_call`;
//!   pointers from `rhapsode_out_ptr` remain valid only until the next
//!   `rhapsode_call` or `rhapsode_in_prepare`.

#![cfg_attr(not(test), no_std)]

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
compile_error!("rhapsode-wasm requires single-threaded wasm32 without atomics");

#[cfg(all(not(target_arch = "wasm32"), not(test)))]
compile_error!(
    "rhapsode-wasm targets single-threaded wasm32-unknown-unknown; native builds are test-only"
);

extern crate alloc;

#[cfg(any(target_arch = "wasm32", test))]
mod allocator;
mod codec;
mod error;

use alloc::boxed::Box;
use alloc::vec::Vec;

use rhapsode::collections::{
    self, Change as CollChange, Claim as CollClaim, CollectionLimits, Frame as _, FrameLimits,
    MapEdit, RegisterEdit, SetEdit, Snapshot as CollSnapshot,
};
use rhapsode::domain::Run;
use rhapsode::text::coords::{self, LineCol};
use rhapsode::text::{
    Anchor, Bias, Change as TextChange, Claim as TextClaim, DocumentId, Snapshot as TextSnapshot,
    TextDelta, TextLimits,
};
use rhapsode::{Family, FrameError, Kind, Writer};

use crate::codec::{Reader, Writer as OutWriter};

#[cfg(all(target_arch = "wasm32", not(test)))]
#[global_allocator]
static ALLOCATOR: allocator::WasmAllocator = allocator::WasmAllocator::new();

#[cfg(all(target_arch = "wasm32", not(test)))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

type Bytes = Box<[u8]>;
type Register = collections::MultiValueRegister<Bytes>;
type Set = collections::ObservedSet<Bytes>;
type Map = collections::ObservedMap<Bytes, Bytes>;

// Slightly above the largest collection frame (70,336,571 bytes) plus binary header.
const MAX_IN_BYTES: usize = 72 << 20;
const SCRATCH_RETAIN_BYTES: usize = 64 << 10;
// Minimum retained capacity on `out_buf`: exceeds the largest refusal (ScopeMismatch, 82 B)
// and every fixed-size response (<= 42 B) so writing errors after a mutation never allocates.
const MIN_OUT_CAP: usize = 128;
// Bounds per-batch edit vectors and prepared event receipts.
const MAX_BATCH_EDITS: usize = 131_072;

// Generation bits (top 12 bits, 1..=4095, retired permanently on exhaustion so handles never repeat)
// + slot index (bottom 20 bits, up to 1,048,575 slots).
const INDEX_MASK: u32 = (1 << 20) - 1;
const GEN_SHIFT: u32 = 20;
const MAX_GENERATION: u16 = 0x0fff;

enum Replica {
    Text {
        owner: rhapsode::Text,
        limits: TextLimits,
    },
    Register(Register),
    Set(Set),
    Map(Map),
}

struct Slot {
    generation: u16,
    replica: Option<Replica>,
}

enum InsertError {
    HandleSpaceExhausted,
    OutOfMemory,
}

#[derive(Default)]
struct Engine {
    slots: Vec<Slot>,
    free: Vec<u32>,
    in_buf: Vec<u8>,
    out_buf: Vec<u8>,
    // Inline fallback used only if establishing `MIN_OUT_CAP` on a cold engine fails.
    out_fallback: [u8; 2],
    out_fallback_len: u8,
    #[cfg(test)]
    fail_post_edit_encode: bool,
    #[cfg(test)]
    fail_pre_commit_reserve: bool,
    #[cfg(test)]
    fail_read_reserve: bool,
    #[cfg(test)]
    fail_trim_reserve: bool,
    #[cfg(test)]
    fail_out_floor: bool,
    #[cfg(test)]
    fail_insert_reserve: bool,
    #[cfg(test)]
    fail_insert_exhausted: bool,
    #[cfg(test)]
    fail_operand_alloc: bool,
    #[cfg(test)]
    fail_delta_reserve: bool,
}

impl Engine {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            in_buf: Vec::new(),
            out_buf: Vec::new(),
            out_fallback: [0; 2],
            out_fallback_len: 0,
            #[cfg(test)]
            fail_post_edit_encode: false,
            #[cfg(test)]
            fail_pre_commit_reserve: false,
            #[cfg(test)]
            fail_read_reserve: false,
            #[cfg(test)]
            fail_trim_reserve: false,
            #[cfg(test)]
            fail_out_floor: false,
            #[cfg(test)]
            fail_insert_reserve: false,
            #[cfg(test)]
            fail_insert_exhausted: false,
            #[cfg(test)]
            fail_operand_alloc: false,
            #[cfg(test)]
            fail_delta_reserve: false,
        }
    }

    fn out_slice(&self) -> &[u8] {
        if self.out_fallback_len > 0 {
            &self.out_fallback[..usize::from(self.out_fallback_len)]
        } else {
            &self.out_buf
        }
    }

    fn insert(&mut self, replica: Replica) -> Result<u32, InsertError> {
        #[cfg(test)]
        if self.fail_insert_exhausted {
            return Err(InsertError::HandleSpaceExhausted);
        }
        #[cfg(test)]
        if self.fail_insert_reserve {
            return Err(InsertError::OutOfMemory);
        }
        if let Some(index) = self.free.pop() {
            let slot = self
                .slots
                .get_mut(index as usize)
                .ok_or(InsertError::HandleSpaceExhausted)?;
            slot.replica = Some(replica);
            return Ok((u32::from(slot.generation) << GEN_SHIFT) | index);
        }
        let index = self.slots.len();
        if index > INDEX_MASK as usize {
            return Err(InsertError::HandleSpaceExhausted);
        }
        // Keep `free.capacity() >= slots.len()` across all live handles so closing every
        // open handle in sequence can never reallocate.
        let needed_free_cap = index + 1;
        if self.free.capacity() < needed_free_cap {
            let additional = needed_free_cap.saturating_sub(self.free.len());
            if self.free.try_reserve(additional).is_err() {
                return Err(InsertError::OutOfMemory);
            }
        }
        if self.slots.try_reserve(1).is_err() {
            return Err(InsertError::OutOfMemory);
        }
        self.slots.push(Slot {
            generation: 1,
            replica: Some(replica),
        });
        Ok((1u32 << GEN_SHIFT) | (index as u32))
    }

    fn get(&self, handle: u32) -> Option<&Replica> {
        let index = (handle & INDEX_MASK) as usize;
        let generation = (handle >> GEN_SHIFT) as u16;
        let slot = self.slots.get(index)?;
        if slot.generation != generation {
            return None;
        }
        slot.replica.as_ref()
    }

    fn get_mut(&mut self, handle: u32) -> Option<&mut Replica> {
        let index = (handle & INDEX_MASK) as usize;
        let generation = (handle >> GEN_SHIFT) as u16;
        let slot = self.slots.get_mut(index)?;
        if slot.generation != generation {
            return None;
        }
        slot.replica.as_mut()
    }

    fn close(&mut self, handle: u32) {
        let index = (handle & INDEX_MASK) as usize;
        let generation = (handle >> GEN_SHIFT) as u16;
        if let Some(slot) = self.slots.get_mut(index)
            && slot.generation == generation
            && slot.replica.is_some()
        {
            slot.replica = None;
            if slot.generation < MAX_GENERATION {
                slot.generation += 1;
                self.free.push(index as u32);
            } else {
                // Permanently retire this slot so no issued handle ID can ever be reused.
                slot.generation = 0;
            }
        }
    }

    fn trim_scratch(&mut self) {
        // Consume the request buffer consistently after every dispatch, dropping oversized storage.
        self.in_buf.clear();
        if self.in_buf.capacity() > SCRATCH_RETAIN_BYTES {
            self.in_buf = Vec::new();
        }
        // Best-effort fallible trim for output buffer while preserving the `MIN_OUT_CAP` floor.
        if self.out_buf.capacity() > SCRATCH_RETAIN_BYTES
            && self.out_buf.len() <= SCRATCH_RETAIN_BYTES
        {
            #[cfg(test)]
            let force_fail = self.fail_trim_reserve;
            #[cfg(not(test))]
            let force_fail = false;
            let target_cap = self.out_buf.len().max(MIN_OUT_CAP);
            let mut smaller = Vec::new();
            if !force_fail && smaller.try_reserve_exact(target_cap).is_ok() {
                smaller.extend_from_slice(&self.out_buf);
                self.out_buf = smaller;
            }
        }
    }
}

#[cfg(target_arch = "wasm32")]
mod state {
    use core::cell::RefCell;

    use super::Engine;

    pub(super) struct WasmCell<T>(RefCell<T>);

    // SAFETY: compile_error! above forbids `target_feature = "atomics"`, so wasm32
    // execution is strictly single-threaded.
    #[expect(unsafe_code, reason = "single-threaded wasm32 static cell")]
    unsafe impl<T> Sync for WasmCell<T> {}

    static ENGINE: WasmCell<Engine> = WasmCell(RefCell::new(Engine::new()));

    pub(super) fn with_mut<R>(default: R, f: impl FnOnce(&mut Engine) -> R) -> R {
        match ENGINE.0.try_borrow_mut() {
            Ok(mut engine) => f(&mut engine),
            Err(_) => default,
        }
    }

    pub(super) fn with_ref<R>(default: R, f: impl FnOnce(&Engine) -> R) -> R {
        match ENGINE.0.try_borrow() {
            Ok(engine) => f(&engine),
            Err(_) => default,
        }
    }
}

#[cfg(all(not(target_arch = "wasm32"), test))]
mod state {
    extern crate std;

    use core::cell::RefCell;

    use super::Engine;

    // Test-only per-thread engine so parallel unit tests never share scratch pointers.
    std::thread_local! {
        static ENGINE: RefCell<Engine> = const { RefCell::new(Engine::new()) };
    }

    pub(super) fn with_mut<R>(default: R, f: impl FnOnce(&mut Engine) -> R) -> R {
        ENGINE.with(|cell| match cell.try_borrow_mut() {
            Ok(mut engine) => f(&mut engine),
            Err(_) => default,
        })
    }

    pub(super) fn with_ref<R>(default: R, f: impl FnOnce(&Engine) -> R) -> R {
        ENGINE.with(|cell| match cell.try_borrow() {
            Ok(engine) => f(&engine),
            Err(_) => default,
        })
    }
}

fn family_id(family: Family) -> u8 {
    match family {
        Family::Register => 0,
        Family::Set => 1,
        Family::Map => 2,
        Family::Text => 3,
        Family::Records => 4,
        _ => 255,
    }
}

fn kind_id(kind: Kind) -> u8 {
    match kind {
        Kind::Change => 0,
        Kind::Claim => 1,
        Kind::Snapshot => 2,
        Kind::AbridgedClaim => 3,
        Kind::Checkpoint => 4,
        _ => 255,
    }
}

fn text_limits(max_retained: u32) -> Option<TextLimits> {
    let max = max_retained as usize;
    (max <= TextLimits::MAX.max_retained()).then(|| TextLimits::MAX.with_max_retained(max))
}

fn check_collection_limits(limits: CollectionLimits) -> bool {
    let bounds = FrameLimits::default();
    limits.max_live <= bounds.max_live
        && limits.max_stations <= bounds.max_stations
        && limits.max_runs <= bounds.max_runs
        && limits.max_keys <= bounds.max_live
        && limits.max_versions <= bounds.max_live
}

fn insert_replica(
    engine: &mut Engine,
    replica: Replica,
    w: &mut OutWriter<'_>,
) -> Result<u32, u32> {
    match engine.insert(replica) {
        Ok(h) => Ok(h),
        Err(InsertError::HandleSpaceExhausted) => Err(error::range_error(w, 2)),
        Err(InsertError::OutOfMemory) => Err(error::frame(w, FrameError::BufferUnavailable)),
    }
}

fn try_box_bytes(bytes: &[u8], force_fail: bool) -> Option<Bytes> {
    if force_fail {
        return None;
    }
    let mut vec = Vec::new();
    if vec.try_reserve_exact(bytes.len()).is_err() {
        return None;
    }
    vec.extend_from_slice(bytes);
    Some(vec.into_boxed_slice())
}

fn get_text<'a>(
    engine: &'a Engine,
    handle: u32,
    w: &mut OutWriter<'_>,
) -> Result<(&'a rhapsode::Text, TextLimits), u32> {
    match engine.get(handle) {
        Some(Replica::Text { owner, limits }) => Ok((owner, *limits)),
        Some(_) => Err(error::type_error(w, 2)),
        None => Err(error::closed(w)),
    }
}

fn get_text_mut<'a>(
    engine: &'a mut Engine,
    handle: u32,
    w: &mut OutWriter<'_>,
) -> Result<(&'a mut rhapsode::Text, TextLimits), u32> {
    match engine.get_mut(handle) {
        Some(Replica::Text { owner, limits }) => Ok((owner, *limits)),
        Some(_) => Err(error::type_error(w, 2)),
        None => Err(error::closed(w)),
    }
}

fn read_encoded_len(read: collections::Read<'_, Bytes>) -> Option<usize> {
    match read {
        collections::Read::Empty => Some(1),
        collections::Read::One { value, .. } => value.len().checked_add(17),
        collections::Read::Concurrent { .. } => Some(5),
    }
}

#[inline(never)]
fn write_bytes_result(w: &mut OutWriter<'_>, res: Result<Vec<u8>, FrameError>) -> u32 {
    match res {
        Ok(bytes) => {
            let Some(needed) = bytes.len().checked_add(4) else {
                return error::frame(w, FrameError::BufferUnavailable);
            };
            if !w.try_reserve(needed) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            w.bytes(&bytes);
            error::STATUS_OK
        }
        Err(e) => error::frame(w, e),
    }
}

/// Reserves and encodes the full `Applied` response (`frame` + all event dots) before commit.
#[inline(never)]
fn encode_applied_pre_commit(
    w: &mut OutWriter<'_>,
    frame: &[u8],
    events: &[Option<Run>],
    force_fail: bool,
) -> bool {
    let total: usize = events.iter().flatten().map(|run| run.dots().count()).sum();
    let Some(dots_bytes) = total.checked_mul(12) else {
        return false;
    };
    let Some(needed) = frame
        .len()
        .checked_add(8)
        .and_then(|n| n.checked_add(dots_bytes))
    else {
        return false;
    };
    if force_fail || !w.try_reserve(needed) {
        return false;
    }
    w.bytes(frame);
    w.u32(total as u32);
    for dot in events.iter().flatten().flat_map(|run| run.dots()) {
        w.dot(dot);
    }
    true
}

fn dispatch(engine: &mut Engine, op: u32, handle: u32) -> u32 {
    engine.out_fallback_len = 0;
    engine.out_buf.clear();
    #[cfg(test)]
    let force_floor_fail = engine.fail_out_floor;
    #[cfg(not(test))]
    let force_floor_fail = false;
    // Guarantee room for any fixed-size response or refusal record before mutating any replica.
    if engine.out_buf.capacity() < MIN_OUT_CAP
        && (force_floor_fail || engine.out_buf.try_reserve_exact(MIN_OUT_CAP).is_err())
    {
        engine.in_buf.clear();
        if engine.in_buf.capacity() > SCRATCH_RETAIN_BYTES {
            engine.in_buf = Vec::new();
        }
        engine.out_fallback = [error::CODE_BUFFER_UNAVAILABLE, 0];
        engine.out_fallback_len = 2;
        return error::STATUS_REFUSAL;
    }

    let in_buf = core::mem::take(&mut engine.in_buf);
    let mut out_buf = core::mem::take(&mut engine.out_buf);
    let mut r = Reader::new(&in_buf);
    let mut w = OutWriter::new(&mut out_buf);
    let status = match op {
        0 => dispatch_peek(&mut r, &mut w),
        1..=16 => dispatch_text(engine, op, handle, &mut r, &mut w),
        20..=37 => dispatch_collection(engine, op, handle, &mut r, &mut w),
        _ => error::type_error(&mut w, 1),
    };
    engine.in_buf = in_buf;
    engine.out_buf = out_buf;
    engine.trim_scratch();
    status
}

#[inline(never)]
fn dispatch_peek(r: &mut Reader<'_>, w: &mut OutWriter<'_>) -> u32 {
    let Some(frame) = r.bytes() else {
        return error::type_error(w, 1);
    };
    if r.remaining() != 0 {
        return error::type_error(w, 1);
    }
    match rhapsode::peek(frame) {
        Ok(header) => {
            w.u8(family_id(header.family));
            w.u8(kind_id(header.kind));
            w.scope(header.scope);
            error::STATUS_OK
        }
        Err(e) => error::frame(w, e),
    }
}

#[inline(never)]
fn dispatch_text(
    engine: &mut Engine,
    op: u32,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    match op {
        1 => {
            let (Some(doc), Some(station), Some(max)) = (r.u128(), r.u32(), r.u32()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let Some(limits) = text_limits(max) else {
                return error::range_error(w, 1);
            };
            let owner =
                rhapsode::Text::new(DocumentId(doc), Writer::assume_exclusive(station), limits);
            let h = match insert_replica(engine, Replica::Text { owner, limits }, w) {
                Ok(h) => h,
                Err(st) => return st,
            };
            w.u32(h);
            error::STATUS_OK
        }
        2 => {
            let (Some(station), Some(max), Some(frame)) = (r.u32(), r.u32(), r.bytes()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let Some(limits) = text_limits(max) else {
                return error::range_error(w, 1);
            };
            if frame.len() > TextLimits::MAX.max_bytes() {
                return error::range_error(w, 8);
            }
            let snapshot = match TextSnapshot::from_bytes(frame, limits) {
                Ok(s) => s,
                Err(e) => return error::frame(w, e),
            };
            let owner = match rhapsode::Text::restore(
                snapshot,
                Writer::assume_exclusive(station),
                limits,
            ) {
                Ok(o) => o,
                Err(e) => return error::text(w, e),
            };
            let doc = owner.document().0;
            let h = match insert_replica(engine, Replica::Text { owner, limits }, w) {
                Ok(h) => h,
                Err(st) => return st,
            };
            w.u32(h);
            w.u128(doc);
            error::STATUS_OK
        }
        3 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            w.u32(owner.len() as u32);
            error::STATUS_OK
        }
        4 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            let text = owner.text();
            let Some(needed) = text.len().checked_add(4) else {
                return error::frame(w, FrameError::BufferUnavailable);
            };
            if !w.try_reserve(needed) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            w.bytes(text.as_bytes());
            error::STATUS_OK
        }
        5 => {
            let (Some(start), Some(end)) = (r.u32(), r.u32()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            match owner.slice(start as usize..end as usize) {
                Ok(s) => {
                    let Some(needed) = s.len().checked_add(4) else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    if !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.bytes(s.as_bytes());
                    error::STATUS_OK
                }
                Err(e) => error::text(w, e),
            }
        }
        6 => {
            let (Some(start), Some(end), Some(text)) = (r.u32(), r.u32(), r.str()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            if text.chars().nth(TextLimits::MAX.max_retained()).is_some() {
                return error::range_error(w, 7);
            }
            #[cfg(test)]
            let force_fail = engine.fail_post_edit_encode;
            #[cfg(not(test))]
            let force_fail = false;
            let (owner, _) = match get_text_mut(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            let change = match owner.replace(start as usize..end as usize, text) {
                Ok(c) => c,
                Err(e) => return error::text(w, e),
            };
            // The edit already stands; any post-edit encoding or buffer failure must report
            // `ChangeUnavailable` so callers do not retry and duplicate the insertion.
            if force_fail {
                return error::change_unavailable(w);
            }
            let Ok(bytes) = change.to_bytes() else {
                return error::change_unavailable(w);
            };
            let Some(needed) = bytes.len().checked_add(4) else {
                return error::change_unavailable(w);
            };
            if !w.try_reserve(needed) {
                return error::change_unavailable(w);
            }
            w.bytes(&bytes);
            error::STATUS_OK
        }
        7 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            write_bytes_result(w, owner.snapshot().to_bytes())
        }
        8 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            write_bytes_result(w, owner.claim().to_bytes())
        }
        9 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, limits) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            if frame.len() > TextLimits::MAX.max_claim_bytes() {
                return error::range_error(w, 8);
            }
            let claim = match TextClaim::from_bytes(frame, limits) {
                Ok(c) => c,
                Err(e) => return error::frame(w, e),
            };
            match owner.changes_since(&claim) {
                Ok(c) => write_bytes_result(w, c.to_bytes()),
                Err(e) => error::text(w, e),
            }
        }
        10 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, limits) = match get_text_mut(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            if frame.len() > TextLimits::MAX.max_bytes() {
                return error::range_error(w, 8);
            }
            let change = match TextChange::from_bytes(frame, limits) {
                Ok(c) => c,
                Err(e) => return error::frame(w, e),
            };
            match owner.receive(&change) {
                Ok(changed) => {
                    w.bool(changed);
                    error::STATUS_OK
                }
                Err(e) => error::text(w, e),
            }
        }
        11 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            #[cfg(test)]
            let force_delta_fail = engine.fail_delta_reserve;
            #[cfg(not(test))]
            let force_delta_fail = false;
            let (owner, limits) = match get_text_mut(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            if frame.len() > TextLimits::MAX.max_bytes() {
                return error::range_error(w, 8);
            }
            let change = match TextChange::from_bytes(frame, limits) {
                Ok(c) => c,
                Err(e) => return error::frame(w, e),
            };
            let deltas = match owner.receive_delta(&change) {
                Ok(d) => d,
                Err(e) => return error::text(w, e),
            };
            let needed = deltas.iter().try_fold(4usize, |acc, d| match d {
                TextDelta::Delete { .. } => acc.checked_add(9),
                TextDelta::Insert { text, .. } => {
                    acc.checked_add(9).and_then(|n| n.checked_add(text.len()))
                }
            });
            let Some(needed) = needed else {
                return error::delta_unavailable(w);
            };
            if force_delta_fail || !w.try_reserve(needed) {
                return error::delta_unavailable(w);
            }
            w.u32(deltas.len() as u32);
            for delta in deltas {
                match delta {
                    TextDelta::Delete { range } => {
                        w.u8(0);
                        w.u32(range.start as u32);
                        w.u32(range.end as u32);
                    }
                    TextDelta::Insert { offset, text } => {
                        w.u8(1);
                        w.u32(offset as u32);
                        w.bytes(text.as_bytes());
                    }
                }
            }
            error::STATUS_OK
        }
        12 => {
            let (Some(offset), Some(bias_raw)) = (r.u32(), r.u8()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let bias = match bias_raw {
                0 => Bias::Left,
                1 => Bias::Right,
                _ => return error::range_error(w, 3),
            };
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            match owner.anchor_at(offset as usize, bias) {
                Ok(anchor) => {
                    w.bytes(&anchor.to_bytes());
                    error::STATUS_OK
                }
                Err(e) => error::text(w, e),
            }
        }
        13 => {
            let Some(raw) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let anchor = match Anchor::from_bytes(raw) {
                Ok(a) => a,
                Err(e) => return error::frame(w, e),
            };
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            match owner.resolve_anchor(anchor) {
                Ok(Some(offset)) => {
                    w.u8(1);
                    w.u32(offset as u32);
                    error::STATUS_OK
                }
                Ok(None) => {
                    w.u8(0);
                    error::STATUS_OK
                }
                Err(e) => error::text(w, e),
            }
        }
        14 => {
            let (Some(next_doc), Some(seed_station), Some(has_max), Some(max)) =
                (r.u128(), r.u32(), r.u8(), r.u32())
            else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 || has_max > 1 {
                return error::type_error(w, 1);
            }
            let (owner, limits) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            let target_limits = if has_max != 0 {
                match text_limits(max) {
                    Some(l) => l,
                    None => return error::range_error(w, 1),
                }
            } else {
                limits
            };
            match owner.compact_snapshot(DocumentId(next_doc), seed_station, target_limits) {
                Ok(s) => write_bytes_result(w, s.to_bytes()),
                Err(e) => error::text(w, e),
            }
        }
        15 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let (owner, _) = match get_text(engine, handle, w) {
                Ok(v) => v,
                Err(st) => return st,
            };
            // Compute UTF-16 length, UTF-8 length, and LF line count in one linear pass
            // over the visible characters map (order-independent sums, zero allocations).
            let (mut utf16, mut utf8, mut newlines) = (0usize, 0usize, 0usize);
            for &ch in owner.as_ref().characters().values() {
                utf16 += ch.len_utf16();
                utf8 += ch.len_utf8();
                if ch == '\n' {
                    newlines += 1;
                }
            }
            w.u32(utf16 as u32);
            w.u32(utf8 as u32);
            w.u32((1 + newlines) as u32);
            error::STATUS_OK
        }
        16 => dispatch_text_coords(engine, handle, r, w),
        _ => error::type_error(w, 1),
    }
}

#[inline(never)]
fn dispatch_text_coords(
    engine: &Engine,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    let (Some(kind), Some(a), Some(b)) = (r.u8(), r.u32(), r.u32()) else {
        return error::type_error(w, 1);
    };
    if r.remaining() != 0 {
        return error::type_error(w, 1);
    }
    let (owner, _) = match get_text(engine, handle, w) {
        Ok(v) => v,
        Err(st) => return st,
    };
    let res = match kind {
        0 => coords::scalar_to_utf16(owner, a as usize),
        1 => coords::utf16_to_scalar(owner, a as usize),
        2 => coords::scalar_to_utf8(owner, a as usize),
        3 => coords::utf8_to_scalar(owner, a as usize),
        4 => {
            return match coords::offset_to_line_col(owner, a as usize) {
                Ok(lc) => {
                    w.u32(lc.line as u32);
                    w.u32(lc.column as u32);
                    error::STATUS_OK
                }
                Err(e) => error::coord(w, e),
            };
        }
        5 => coords::line_col_to_offset(
            owner,
            LineCol {
                line: a as usize,
                column: b as usize,
            },
        ),
        _ => return error::type_error(w, 1),
    };
    match res {
        Ok(v) => {
            w.u32(v as u32);
            error::STATUS_OK
        }
        Err(e) => error::coord(w, e),
    }
}

#[inline(never)]
fn dispatch_collection(
    engine: &mut Engine,
    op: u32,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    match op {
        20 => dispatch_coll_new(engine, r, w),
        21 => dispatch_coll_restore(engine, r, w),
        22..=27 => dispatch_coll_sync(engine, op, handle, r, w),
        28 => dispatch_coll_batch(engine, handle, r, w),
        29..=37 => dispatch_coll_read_delta(engine, op, handle, r, w),
        _ => error::type_error(w, 1),
    }
}

#[inline(never)]
fn dispatch_coll_new(engine: &mut Engine, r: &mut Reader<'_>, w: &mut OutWriter<'_>) -> u32 {
    let (Some(fam), Some(scope), Some(station), Some(limits)) =
        (r.u8(), r.scope(), r.u32(), r.limits())
    else {
        return error::type_error(w, 1);
    };
    if r.remaining() != 0 {
        return error::type_error(w, 1);
    }
    if !check_collection_limits(limits) {
        return error::range_error(w, 4);
    }
    let writer = Writer::assume_exclusive(station);
    let replica = match fam {
        0 => Replica::Register(Register::new(scope, writer, limits)),
        1 => Replica::Set(Set::new(scope, writer, limits)),
        2 => Replica::Map(Map::new(scope, writer, limits)),
        _ => return error::type_error(w, 1),
    };
    let h = match insert_replica(engine, replica, w) {
        Ok(h) => h,
        Err(st) => return st,
    };
    w.u32(h);
    error::STATUS_OK
}

#[inline(never)]
fn dispatch_coll_restore(engine: &mut Engine, r: &mut Reader<'_>, w: &mut OutWriter<'_>) -> u32 {
    let (Some(fam), Some(station), Some(limits), Some(frame)) =
        (r.u8(), r.u32(), r.limits(), r.bytes())
    else {
        return error::type_error(w, 1);
    };
    if r.remaining() != 0 {
        return error::type_error(w, 1);
    }
    if !check_collection_limits(limits) {
        return error::range_error(w, 4);
    }
    let bounds = FrameLimits::default();
    if fam > 2 {
        return error::type_error(w, 1);
    }
    if frame.len() > bounds.max_bytes() {
        return error::range_error(w, 8);
    }
    let writer = Writer::assume_exclusive(station);
    let (scope, replica) = match fam {
        0 => {
            let snap = match CollSnapshot::from_bytes(frame, bounds) {
                Ok(s) => s,
                Err(e) => return error::frame(w, e),
            };
            let scope = snap.scope();
            match Register::restore(snap, writer, limits) {
                Ok(o) => (scope, Replica::Register(o)),
                Err(e) => return error::collection(w, scope, e),
            }
        }
        1 => {
            let snap = match CollSnapshot::from_bytes(frame, bounds) {
                Ok(s) => s,
                Err(e) => return error::frame(w, e),
            };
            let scope = snap.scope();
            match Set::restore(snap, writer, limits) {
                Ok(o) => (scope, Replica::Set(o)),
                Err(e) => return error::collection(w, scope, e),
            }
        }
        2 => {
            let snap = match CollSnapshot::from_bytes(frame, bounds) {
                Ok(s) => s,
                Err(e) => return error::frame(w, e),
            };
            let scope = snap.scope();
            match Map::restore(snap, writer, limits) {
                Ok(o) => (scope, Replica::Map(o)),
                Err(e) => return error::collection(w, scope, e),
            }
        }
        _ => return error::type_error(w, 1),
    };
    let h = match insert_replica(engine, replica, w) {
        Ok(h) => h,
        Err(st) => return st,
    };
    w.u32(h);
    w.scope(scope);
    error::STATUS_OK
}

#[inline(never)]
fn dispatch_coll_sync(
    engine: &mut Engine,
    op: u32,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    let Some(fam) = r.u8() else {
        return error::type_error(w, 1);
    };
    let bounds = FrameLimits::default();
    match op {
        22 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let limits = match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => o.limits(),
                (1, Some(Replica::Set(o))) => o.limits(),
                (2, Some(Replica::Map(o))) => o.limits(),
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            w.limits(limits);
            error::STATUS_OK
        }
        23 => {
            let (Some(mask), Some(given)) = (r.u8(), r.limits()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 || (mask & !0x1f) != 0 {
                return error::type_error(w, 1);
            }
            if !check_collection_limits(given) {
                return error::range_error(w, 4);
            }
            let merge = |mut cur: CollectionLimits| {
                if mask & 1 != 0 {
                    cur.max_live = given.max_live;
                }
                if mask & 2 != 0 {
                    cur.max_stations = given.max_stations;
                }
                if mask & 4 != 0 {
                    cur.max_runs = given.max_runs;
                }
                if mask & 8 != 0 {
                    cur.max_keys = given.max_keys;
                }
                if mask & 16 != 0 {
                    cur.max_versions = given.max_versions;
                }
                cur
            };
            let res = match (fam, engine.get_mut(handle)) {
                (0, Some(Replica::Register(o))) => {
                    let next = merge(o.limits());
                    o.set_limits(next).map_err(|e| (o.scope(), e))
                }
                (1, Some(Replica::Set(o))) => {
                    let next = merge(o.limits());
                    o.set_limits(next).map_err(|e| (o.scope(), e))
                }
                (2, Some(Replica::Map(o))) => {
                    let next = merge(o.limits());
                    o.set_limits(next).map_err(|e| (o.scope(), e))
                }
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            match res {
                Ok(()) => error::STATUS_OK,
                Err((scope, e)) => error::collection(w, scope, e),
            }
        }
        24 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let res = match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => o.snapshot().to_bytes(bounds),
                (1, Some(Replica::Set(o))) => o.snapshot().to_bytes(bounds),
                (2, Some(Replica::Map(o))) => o.snapshot().to_bytes(bounds),
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            write_bytes_result(w, res)
        }
        25 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let res = match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => o.claim().to_bytes(bounds),
                (1, Some(Replica::Set(o))) => o.claim().to_bytes(bounds),
                (2, Some(Replica::Map(o))) => o.claim().to_bytes(bounds),
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            write_bytes_result(w, res)
        }
        26 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            if frame.len() > bounds.max_bytes() {
                return error::range_error(w, 8);
            }
            match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => {
                    let claim = match CollClaim::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    match o.changes_since(&claim) {
                        Ok(c) => write_bytes_result(w, c.to_bytes(bounds)),
                        Err(e) => error::collection(w, o.scope(), e),
                    }
                }
                (1, Some(Replica::Set(o))) => {
                    let claim = match CollClaim::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    match o.changes_since(&claim) {
                        Ok(c) => write_bytes_result(w, c.to_bytes(bounds)),
                        Err(e) => error::collection(w, o.scope(), e),
                    }
                }
                (2, Some(Replica::Map(o))) => {
                    let claim = match CollClaim::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    match o.changes_since(&claim) {
                        Ok(c) => write_bytes_result(w, c.to_bytes(bounds)),
                        Err(e) => error::collection(w, o.scope(), e),
                    }
                }
                (_, None) => error::closed(w),
                _ => error::type_error(w, 2),
            }
        }
        27 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            if frame.len() > bounds.max_bytes() {
                return error::range_error(w, 8);
            }
            match (fam, engine.get_mut(handle)) {
                (0, Some(Replica::Register(o))) => {
                    let change = match CollChange::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    let scope = o.scope();
                    match o.receive(&change) {
                        Ok(changed) => {
                            w.bool(changed);
                            error::STATUS_OK
                        }
                        Err(e) => error::collection(w, scope, e),
                    }
                }
                (1, Some(Replica::Set(o))) => {
                    let change = match CollChange::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    let scope = o.scope();
                    match o.receive(&change) {
                        Ok(changed) => {
                            w.bool(changed);
                            error::STATUS_OK
                        }
                        Err(e) => error::collection(w, scope, e),
                    }
                }
                (2, Some(Replica::Map(o))) => {
                    let change = match CollChange::from_bytes(frame, bounds) {
                        Ok(c) => c,
                        Err(e) => return error::frame(w, e),
                    };
                    let scope = o.scope();
                    match o.receive(&change) {
                        Ok(changed) => {
                            w.bool(changed);
                            error::STATUS_OK
                        }
                        Err(e) => error::collection(w, scope, e),
                    }
                }
                (_, None) => error::closed(w),
                _ => error::type_error(w, 2),
            }
        }
        _ => error::type_error(w, 1),
    }
}

#[inline(never)]
fn dispatch_coll_batch(
    engine: &mut Engine,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    let (Some(fam), Some(count)) = (r.u8(), r.u32()) else {
        return error::type_error(w, 1);
    };
    let bounds = FrameLimits::default();
    let count = count as usize;
    if count > MAX_BATCH_EDITS {
        return error::range_error(w, 6);
    }
    #[cfg(test)]
    let (force_fail, fail_operand) = (engine.fail_pre_commit_reserve, engine.fail_operand_alloc);
    #[cfg(not(test))]
    let (force_fail, fail_operand) = (false, false);
    match (fam, engine.get_mut(handle)) {
        (0, Some(Replica::Register(o))) => {
            // Validate every edit and trailing-byte boundary zero-alloc before copying operands.
            let mut scan = r.clone();
            for _ in 0..count {
                let Some(tag) = scan.u8() else {
                    return error::type_error(w, 1);
                };
                match tag {
                    0 => {
                        let Some(val) = scan.bytes() else {
                            return error::type_error(w, 1);
                        };
                        if val.len() > bounds.max_item_bytes {
                            return error::range_error(w, 5);
                        }
                    }
                    1 => {}
                    _ => return error::type_error(w, 1),
                }
            }
            if scan.remaining() != 0 {
                return error::type_error(w, 1);
            }

            let mut edits = Vec::new();
            if edits.try_reserve_exact(count).is_err() {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            for _ in 0..count {
                match r.u8().expect("pre-validated register edit tag") {
                    0 => {
                        let val = r.bytes().expect("pre-validated register value");
                        let Some(owned) = try_box_bytes(val, fail_operand) else {
                            return error::frame(w, FrameError::BufferUnavailable);
                        };
                        edits.push(RegisterEdit::Assign(owned));
                    }
                    _ => edits.push(RegisterEdit::Clear),
                }
            }
            let scope = o.scope();
            let prepared = match o.prepare(edits) {
                Ok(p) => p,
                Err(e) => return error::collection(w, scope, e),
            };
            let frame = match prepared.change().to_bytes(bounds) {
                Ok(b) => b,
                Err(e) => return error::frame(w, e),
            };
            if !encode_applied_pre_commit(w, &frame, prepared.events(), force_fail) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            let _ = prepared.commit();
            error::STATUS_OK
        }
        (1, Some(Replica::Set(o))) => {
            let mut scan = r.clone();
            for _ in 0..count {
                let (Some(tag), Some(key)) = (scan.u8(), scan.bytes()) else {
                    return error::type_error(w, 1);
                };
                if key.len() > bounds.max_item_bytes {
                    return error::range_error(w, 5);
                }
                if tag > 1 {
                    return error::type_error(w, 1);
                }
            }
            if scan.remaining() != 0 {
                return error::type_error(w, 1);
            }

            let mut edits = Vec::new();
            if edits.try_reserve_exact(count).is_err() {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            for _ in 0..count {
                let tag = r.u8().expect("pre-validated set edit tag");
                let key = r.bytes().expect("pre-validated set key");
                let Some(owned) = try_box_bytes(key, fail_operand) else {
                    return error::frame(w, FrameError::BufferUnavailable);
                };
                if tag == 0 {
                    edits.push(SetEdit::Insert(owned));
                } else {
                    edits.push(SetEdit::Remove(owned));
                }
            }
            let scope = o.scope();
            let prepared = match o.prepare(edits) {
                Ok(p) => p,
                Err(e) => return error::collection(w, scope, e),
            };
            let frame = match prepared.change().to_bytes(bounds) {
                Ok(b) => b,
                Err(e) => return error::frame(w, e),
            };
            if !encode_applied_pre_commit(w, &frame, prepared.events(), force_fail) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            let _ = prepared.commit();
            error::STATUS_OK
        }
        (2, Some(Replica::Map(o))) => {
            let mut scan = r.clone();
            for _ in 0..count {
                let (Some(tag), Some(key)) = (scan.u8(), scan.bytes()) else {
                    return error::type_error(w, 1);
                };
                match tag {
                    0 => {
                        let Some(val) = scan.bytes() else {
                            return error::type_error(w, 1);
                        };
                        if key.len().saturating_add(val.len()).saturating_add(4)
                            > bounds.max_item_bytes
                        {
                            return error::range_error(w, 5);
                        }
                    }
                    1 => {
                        if key.len() > bounds.max_item_bytes {
                            return error::range_error(w, 5);
                        }
                    }
                    _ => return error::type_error(w, 1),
                }
            }
            if scan.remaining() != 0 {
                return error::type_error(w, 1);
            }

            let mut edits = Vec::new();
            if edits.try_reserve_exact(count).is_err() {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            for _ in 0..count {
                let tag = r.u8().expect("pre-validated map edit tag");
                let key = r.bytes().expect("pre-validated map key");
                let Some(owned_key) = try_box_bytes(key, fail_operand) else {
                    return error::frame(w, FrameError::BufferUnavailable);
                };
                if tag == 0 {
                    let val = r.bytes().expect("pre-validated map value");
                    let Some(owned_val) = try_box_bytes(val, fail_operand) else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    edits.push(MapEdit::Put(owned_key, owned_val));
                } else {
                    edits.push(MapEdit::Remove(owned_key));
                }
            }
            let scope = o.scope();
            let prepared = match o.prepare(edits) {
                Ok(p) => p,
                Err(e) => return error::collection(w, scope, e),
            };
            let frame = match prepared.change().to_bytes(bounds) {
                Ok(b) => b,
                Err(e) => return error::frame(w, e),
            };
            if !encode_applied_pre_commit(w, &frame, prepared.events(), force_fail) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            let _ = prepared.commit();
            error::STATUS_OK
        }
        (_, None) => error::closed(w),
        _ => error::type_error(w, 2),
    }
}

#[inline(never)]
fn dispatch_coll_read_delta(
    engine: &mut Engine,
    op: u32,
    handle: u32,
    r: &mut Reader<'_>,
    w: &mut OutWriter<'_>,
) -> u32 {
    #[cfg(test)]
    let fail_read = engine.fail_read_reserve;
    #[cfg(not(test))]
    let fail_read = false;

    match op {
        29 => {
            let Some(fam) = r.u8() else {
                return error::type_error(w, 1);
            };
            match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => {
                    if r.remaining() != 0 {
                        return error::type_error(w, 1);
                    }
                    let read = o.read();
                    let Some(needed) = read_encoded_len(read) else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.read(read);
                    error::STATUS_OK
                }
                (2, Some(Replica::Map(o))) => {
                    let Some(key) = r.bytes() else {
                        return error::type_error(w, 1);
                    };
                    if r.remaining() != 0 {
                        return error::type_error(w, 1);
                    }
                    if key.len() > FrameLimits::default().max_item_bytes {
                        return error::range_error(w, 5);
                    }
                    let read = o.get(key);
                    let Some(needed) = read_encoded_len(read) else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.read(read);
                    error::STATUS_OK
                }
                (_, None) => error::closed(w),
                _ => error::type_error(w, 2),
            }
        }
        30 => {
            let Some(fam) = r.u8() else {
                return error::type_error(w, 1);
            };
            match (fam, engine.get(handle)) {
                (0, Some(Replica::Register(o))) => {
                    if r.remaining() != 0 {
                        return error::type_error(w, 1);
                    }
                    let mut count = 0usize;
                    let mut needed = 4usize;
                    for (_, value) in o.versions() {
                        count += 1;
                        let Some(next) = needed
                            .checked_add(16)
                            .and_then(|n| n.checked_add(value.len()))
                        else {
                            return error::frame(w, FrameError::BufferUnavailable);
                        };
                        needed = next;
                    }
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.u32(count as u32);
                    for (dot, value) in o.versions() {
                        w.dot(dot);
                        w.bytes(value);
                    }
                    error::STATUS_OK
                }
                (2, Some(Replica::Map(o))) => {
                    let Some(key) = r.bytes() else {
                        return error::type_error(w, 1);
                    };
                    if r.remaining() != 0 {
                        return error::type_error(w, 1);
                    }
                    if key.len() > FrameLimits::default().max_item_bytes {
                        return error::range_error(w, 5);
                    }
                    let mut count = 0usize;
                    let mut needed = 4usize;
                    for (_, value) in o.versions(key) {
                        count += 1;
                        let Some(next) = needed
                            .checked_add(16)
                            .and_then(|n| n.checked_add(value.len()))
                        else {
                            return error::frame(w, FrameError::BufferUnavailable);
                        };
                        needed = next;
                    }
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.u32(count as u32);
                    for (dot, value) in o.versions(key) {
                        w.dot(dot);
                        w.bytes(value);
                    }
                    error::STATUS_OK
                }
                (_, None) => error::closed(w),
                _ => error::type_error(w, 2),
            }
        }
        31 => {
            let Some(fam) = r.u8() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let size = match (fam, engine.get(handle)) {
                (1, Some(Replica::Set(o))) => o.len(),
                (2, Some(Replica::Map(o))) => o.len(),
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            w.u32(size as u32);
            error::STATUS_OK
        }
        32 => {
            let (Some(fam), Some(key)) = (r.u8(), r.bytes()) else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            if key.len() > FrameLimits::default().max_item_bytes {
                return error::range_error(w, 5);
            }
            let has = match (fam, engine.get(handle)) {
                (1, Some(Replica::Set(o))) => o.contains(key),
                (2, Some(Replica::Map(o))) => o.contains(key),
                (_, None) => return error::closed(w),
                _ => return error::type_error(w, 2),
            };
            w.bool(has);
            error::STATUS_OK
        }
        33 => {
            let Some(fam) = r.u8() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            match (fam, engine.get(handle)) {
                (1, Some(Replica::Set(o))) => {
                    let needed = o.iter().try_fold(4usize, |acc, key| {
                        acc.checked_add(4).and_then(|n| n.checked_add(key.len()))
                    });
                    let Some(needed) = needed else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.u32(o.len() as u32);
                    for key in o.iter() {
                        w.bytes(key);
                    }
                    error::STATUS_OK
                }
                (2, Some(Replica::Map(o))) => {
                    let needed = o.keys().try_fold(4usize, |acc, key| {
                        acc.checked_add(4).and_then(|n| n.checked_add(key.len()))
                    });
                    let Some(needed) = needed else {
                        return error::frame(w, FrameError::BufferUnavailable);
                    };
                    if fail_read || !w.try_reserve(needed) {
                        return error::frame(w, FrameError::BufferUnavailable);
                    }
                    w.u32(o.len() as u32);
                    for key in o.keys() {
                        w.bytes(key);
                    }
                    error::STATUS_OK
                }
                (_, None) => error::closed(w),
                _ => error::type_error(w, 2),
            }
        }
        34 => {
            let Some(key) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            if key.len() > FrameLimits::default().max_item_bytes {
                return error::range_error(w, 5);
            }
            let Some(Replica::Set(o)) = engine.get(handle) else {
                return if engine.get(handle).is_none() {
                    error::closed(w)
                } else {
                    error::type_error(w, 2)
                };
            };
            let count = o.additions(key).count();
            let Some(needed) = count.checked_mul(12).and_then(|n| n.checked_add(4)) else {
                return error::frame(w, FrameError::BufferUnavailable);
            };
            if fail_read || !w.try_reserve(needed) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            w.u32(count as u32);
            for dot in o.additions(key) {
                w.dot(dot);
            }
            error::STATUS_OK
        }
        35 => {
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            let Some(Replica::Map(o)) = engine.get(handle) else {
                return if engine.get(handle).is_none() {
                    error::closed(w)
                } else {
                    error::type_error(w, 2)
                };
            };
            let needed = o.iter().try_fold(4usize, |acc, (key, read)| {
                let rlen = read_encoded_len(read)?;
                acc.checked_add(4)
                    .and_then(|n| n.checked_add(key.len()))
                    .and_then(|n| n.checked_add(rlen))
            });
            let Some(needed) = needed else {
                return error::frame(w, FrameError::BufferUnavailable);
            };
            if fail_read || !w.try_reserve(needed) {
                return error::frame(w, FrameError::BufferUnavailable);
            }
            w.u32(o.len() as u32);
            for (key, read) in o.iter() {
                w.bytes(key);
                w.read(read);
            }
            error::STATUS_OK
        }
        36 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            #[cfg(test)]
            let force_delta_fail = engine.fail_delta_reserve;
            #[cfg(not(test))]
            let force_delta_fail = false;
            let Some(Replica::Set(o)) = engine.get_mut(handle) else {
                return if engine.get(handle).is_none() {
                    error::closed(w)
                } else {
                    error::type_error(w, 2)
                };
            };
            let bounds = FrameLimits::default();
            if frame.len() > bounds.max_bytes() {
                return error::range_error(w, 8);
            }
            let change = match CollChange::from_bytes(frame, bounds) {
                Ok(c) => c,
                Err(e) => return error::frame(w, e),
            };
            let scope = o.scope();
            let delta = match o.receive_delta(&change) {
                Ok(d) => d,
                Err(e) => return error::collection(w, scope, e),
            };
            let needed = delta
                .added
                .iter()
                .chain(delta.removed.iter())
                .try_fold(8usize, |acc, k| {
                    acc.checked_add(4).and_then(|n| n.checked_add(k.len()))
                });
            let Some(needed) = needed else {
                return error::delta_unavailable(w);
            };
            if force_delta_fail || !w.try_reserve(needed) {
                return error::delta_unavailable(w);
            }
            w.u32(delta.added.len() as u32);
            for key in &delta.added {
                w.bytes(key);
            }
            w.u32(delta.removed.len() as u32);
            for key in &delta.removed {
                w.bytes(key);
            }
            error::STATUS_OK
        }
        37 => {
            let Some(frame) = r.bytes() else {
                return error::type_error(w, 1);
            };
            if r.remaining() != 0 {
                return error::type_error(w, 1);
            }
            #[cfg(test)]
            let force_delta_fail = engine.fail_delta_reserve;
            #[cfg(not(test))]
            let force_delta_fail = false;
            let Some(Replica::Map(o)) = engine.get_mut(handle) else {
                return if engine.get(handle).is_none() {
                    error::closed(w)
                } else {
                    error::type_error(w, 2)
                };
            };
            let bounds = FrameLimits::default();
            if frame.len() > bounds.max_bytes() {
                return error::range_error(w, 8);
            }
            let change = match CollChange::from_bytes(frame, bounds) {
                Ok(c) => c,
                Err(e) => return error::frame(w, e),
            };
            let scope = o.scope();
            let delta = match o.receive_delta(&change) {
                Ok(d) => d,
                Err(e) => return error::collection(w, scope, e),
            };
            let needed = delta.changes.iter().try_fold(4usize, |acc, entry| {
                let base = acc
                    .checked_add(5)
                    .and_then(|n| n.checked_add(entry.key.len()))?;
                match &entry.change {
                    rhapsode::collections::MapKeyChange::Removed => Some(base),
                    rhapsode::collections::MapKeyChange::One { value, .. } => base
                        .checked_add(16)
                        .and_then(|n| n.checked_add(value.len())),
                    rhapsode::collections::MapKeyChange::Concurrent { .. } => base.checked_add(4),
                }
            });
            let Some(needed) = needed else {
                return error::delta_unavailable(w);
            };
            if force_delta_fail || !w.try_reserve(needed) {
                return error::delta_unavailable(w);
            }
            w.u32(delta.changes.len() as u32);
            for entry in &delta.changes {
                w.bytes(&entry.key);
                w.map_change(&entry.change);
            }
            error::STATUS_OK
        }
        _ => error::type_error(w, 1),
    }
}

/// Prepare the incoming request buffer for `len` bytes, returning a pointer into linear memory
/// or null if `len` exceeds `MAX_IN_BYTES` or allocation fails.
///
/// The returned pointer remains valid only until the next `rhapsode_in_prepare` or `rhapsode_call`.
#[cfg(any(target_arch = "wasm32", test))]
#[expect(unsafe_code, reason = "WebAssembly C ABI export requires no_mangle")]
#[unsafe(no_mangle)]
pub extern "C" fn rhapsode_in_prepare(len: usize) -> *mut u8 {
    state::with_mut(core::ptr::null_mut(), |engine| {
        // Always invalidate any previous request before rejecting an oversized or failed prepare.
        engine.in_buf.clear();
        if len > MAX_IN_BYTES {
            return core::ptr::null_mut();
        }
        if engine.in_buf.try_reserve_exact(len).is_err() {
            return core::ptr::null_mut();
        }
        engine.in_buf.resize(len, 0);
        engine.in_buf.as_mut_ptr()
    })
}

/// Invoke operation `op` on `handle` using the request written to `rhapsode_in_prepare`.
///
/// Consumes the prepared input buffer on every call regardless of payload size; callers
/// must call `rhapsode_in_prepare` before each subsequent non-empty request.
///
/// Returns `0` (OK), `1` (domain refusal), `2` (type error), or `3` (range error).
/// The host must assign exclusive station IDs per writer, restore reused stations only
/// from their latest snapshot, and authenticate incoming peer frames before delivery.
#[cfg(any(target_arch = "wasm32", test))]
#[expect(unsafe_code, reason = "WebAssembly C ABI export requires no_mangle")]
#[unsafe(no_mangle)]
pub extern "C" fn rhapsode_call(op: u32, handle: u32) -> u32 {
    state::with_mut(error::STATUS_TYPE_ERROR, |engine| {
        dispatch(engine, op, handle)
    })
}

/// Pointer to the response bytes produced by the most recent `rhapsode_call`.
/// Valid only until the next `rhapsode_call` or `rhapsode_in_prepare`.
#[cfg(any(target_arch = "wasm32", test))]
#[expect(unsafe_code, reason = "WebAssembly C ABI export requires no_mangle")]
#[unsafe(no_mangle)]
pub extern "C" fn rhapsode_out_ptr() -> *const u8 {
    state::with_ref(core::ptr::null(), |engine| engine.out_slice().as_ptr())
}

/// Byte length of the response produced by the most recent `rhapsode_call`.
#[cfg(any(target_arch = "wasm32", test))]
#[expect(unsafe_code, reason = "WebAssembly C ABI export requires no_mangle")]
#[unsafe(no_mangle)]
pub extern "C" fn rhapsode_out_len() -> usize {
    state::with_ref(0, |engine| engine.out_slice().len())
}

/// Release a replica handle. Safe to call multiple times or on stale handles;
/// issued handle identities are never reused even after slot generation exhaustion.
#[cfg(any(target_arch = "wasm32", test))]
#[expect(unsafe_code, reason = "WebAssembly C ABI export requires no_mangle")]
#[unsafe(no_mangle)]
pub extern "C" fn rhapsode_close(handle: u32) {
    state::with_mut((), |engine| engine.close(handle));
}

#[cfg(test)]
mod abi_tests {
    extern crate std;

    use super::*;

    fn call(engine: &mut Engine, op: u32, handle: u32, req: &[u8]) -> (u32, Vec<u8>) {
        engine.in_buf.clear();
        engine.in_buf.extend_from_slice(req);
        let status = dispatch(engine, op, handle);
        (status, engine.out_slice().to_vec())
    }

    fn text_new_req(doc: u128, station: u32, max_retained: u32) -> Vec<u8> {
        let mut req = Vec::new();
        let mut w = OutWriter::new(&mut req);
        w.u128(doc);
        w.u32(station);
        w.u32(max_retained);
        req
    }

    fn coll_new_req(fam: u8, object: u128, station: u32) -> Vec<u8> {
        let mut req = Vec::new();
        let mut w = OutWriter::new(&mut req);
        w.u8(fam);
        w.scope(rhapsode::Scope {
            object,
            domain: 0,
            generation: 0,
        });
        w.u32(station);
        w.limits(CollectionLimits::default());
        req
    }

    #[test]
    fn slot_retires_permanently_after_generation_exhaustion() {
        let mut engine = Engine::new();
        let req = text_new_req(1, 1, 100);
        let mut issued = Vec::new();
        for _ in 0..=(usize::from(MAX_GENERATION) + 2) {
            let (st, out) = call(&mut engine, 1, 0, &req);
            assert_eq!(st, error::STATUS_OK);
            let h = Reader::new(&out).u32().unwrap();
            issued.push(h);
            engine.close(h);
        }
        // Open one more replica after retirement; it must use a fresh slot index (1).
        let (st, out) = call(&mut engine, 1, 0, &req);
        assert_eq!(st, error::STATUS_OK);
        let active = Reader::new(&out).u32().unwrap();
        assert_eq!(active & INDEX_MASK, 1);

        // Every previously closed handle must remain permanently rejected and never alias `active`.
        for old in issued {
            assert_ne!(old, active);
            let (st, out) = call(&mut engine, 3, old, &[]);
            assert_eq!(st, error::STATUS_REFUSAL);
            assert_eq!(out[0], error::CODE_CLOSED);
            engine.close(old);
        }
        // `active` must still be open and unaffected by stale close attempts.
        let (st, _) = call(&mut engine, 3, active, &[]);
        assert_eq!(st, error::STATUS_OK);
    }

    #[test]
    fn trailing_bytes_are_rejected_before_mutation() {
        let mut engine = Engine::new();
        // Text create + trailing byte rejected cleanly.
        let mut bad_new = text_new_req(10, 1, 100);
        bad_new.push(0xaa);
        assert_eq!(
            call(&mut engine, 1, 0, &bad_new).0,
            error::STATUS_TYPE_ERROR
        );
        assert!(engine.slots.is_empty());

        // Valid text create, then replace with trailing byte must leave text empty.
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(10, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let h = Reader::new(&out).u32().unwrap();

        let mut bad_replace = Vec::new();
        {
            let mut w = OutWriter::new(&mut bad_replace);
            w.u32(0);
            w.u32(0);
            w.bytes(b"oops");
            w.u8(0xff); // trailing garbage
        }
        assert_eq!(
            call(&mut engine, 6, h, &bad_replace).0,
            error::STATUS_TYPE_ERROR
        );
        let (st, out) = call(&mut engine, 3, h, &[]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(0));

        // Collection set_limits and receive with trailing bytes must not mutate.
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 20, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();
        let mut bad_limits = Vec::new();
        {
            let mut w = OutWriter::new(&mut bad_limits);
            w.u8(1);
            w.u8(1);
            let mut l = CollectionLimits::default();
            l.max_live = 5;
            w.limits(l);
            w.u8(0x99);
        }
        assert_eq!(
            call(&mut engine, 23, set_h, &bad_limits).0,
            error::STATUS_TYPE_ERROR
        );
        let (st, out) = call(&mut engine, 22, set_h, &[1]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(
            Reader::new(&out).limits().unwrap().max_live,
            CollectionLimits::default().max_live
        );
    }

    #[test]
    fn excessive_compact_batch_count_returns_typed_range_error() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(0, 30, 1));
        assert_eq!(st, error::STATUS_OK);
        let reg_h = Reader::new(&out).u32().unwrap();

        let mut req = Vec::new();
        {
            let mut w = OutWriter::new(&mut req);
            w.u8(0); // register
            w.u32((MAX_BATCH_EDITS + 1) as u32);
        }
        let (st, _) = call(&mut engine, 28, reg_h, &req);
        assert_eq!(st, error::STATUS_RANGE_ERROR);
    }

    #[test]
    fn post_edit_encode_failure_reports_change_unavailable_while_edit_stands() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(40, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let h = Reader::new(&out).u32().unwrap();

        let mut rep = Vec::new();
        {
            let mut w = OutWriter::new(&mut rep);
            w.u32(0);
            w.u32(0);
            w.bytes(b"kept");
        }
        engine.fail_post_edit_encode = true;
        let (st, out) = call(&mut engine, 6, h, &rep);
        engine.fail_post_edit_encode = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_CHANGE_UNAVAILABLE);

        // Edit stands in replica state.
        let (st, out) = call(&mut engine, 4, h, &[]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).str(), Some("kept"));
    }

    #[test]
    fn pre_commit_batch_reserve_failure_returns_buffer_unavailable_without_committing() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 50, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();

        let mut batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut batch);
            w.u8(1); // set
            w.u32(1); // 1 edit
            w.u8(0); // insert
            w.bytes(b"alpha");
        }
        engine.fail_pre_commit_reserve = true;
        let (st, out) = call(&mut engine, 28, set_h, &batch);
        engine.fail_pre_commit_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_BUFFER_UNAVAILABLE);

        // Collection must be completely unchanged (size == 0).
        let (st, out) = call(&mut engine, 31, set_h, &[1]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(0));
    }

    #[test]
    fn wrong_family_handles_return_type_error_not_closed() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(60, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let text_h = Reader::new(&out).u32().unwrap();

        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 61, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();

        // Text op on live Set handle -> STATUS_TYPE_ERROR (2), not CODE_CLOSED.
        assert_eq!(call(&mut engine, 3, set_h, &[]).0, error::STATUS_TYPE_ERROR);
        assert_eq!(
            call(&mut engine, 15, set_h, &[]).0,
            error::STATUS_TYPE_ERROR
        );
        // Set op on live Text handle -> STATUS_TYPE_ERROR (2), not CODE_CLOSED.
        assert_eq!(
            call(&mut engine, 31, text_h, &[1]).0,
            error::STATUS_TYPE_ERROR
        );
        // Both handles remain live and usable.
        assert_eq!(call(&mut engine, 3, text_h, &[]).0, error::STATUS_OK);
        assert_eq!(call(&mut engine, 31, set_h, &[1]).0, error::STATUS_OK);
    }

    #[test]
    fn read_reserve_failure_returns_buffer_unavailable_and_leaves_engine_usable() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 70, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();

        let mut batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut batch);
            w.u8(1);
            w.u32(1);
            w.u8(0);
            w.bytes(b"item");
        }
        assert_eq!(call(&mut engine, 28, set_h, &batch).0, error::STATUS_OK);

        engine.fail_read_reserve = true;
        let (st, out) = call(&mut engine, 33, set_h, &[1]);
        engine.fail_read_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_BUFFER_UNAVAILABLE);

        // Subsequent call on the same engine succeeds cleanly.
        let (st, out) = call(&mut engine, 33, set_h, &[1]);
        assert_eq!(st, error::STATUS_OK);
        let mut r = Reader::new(&out);
        assert_eq!(r.u32(), Some(1));
        assert_eq!(r.bytes(), Some(b"item".as_slice()));
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "exercises exported C ABI scratch buffer round trips"
    )]
    fn exported_c_abi_round_trips_register_set_and_map_sync_and_deltas() {
        fn abi_call(op: u32, handle: u32, req: &[u8]) -> (u32, Vec<u8>) {
            let ptr = rhapsode_in_prepare(req.len());
            if !req.is_empty() {
                assert!(!ptr.is_null());
                unsafe { core::ptr::copy_nonoverlapping(req.as_ptr(), ptr, req.len()) };
            }
            let st = rhapsode_call(op, handle);
            let len = rhapsode_out_len();
            let out = if len == 0 {
                Vec::new()
            } else {
                let out_ptr = rhapsode_out_ptr();
                unsafe { core::slice::from_raw_parts(out_ptr, len).to_vec() }
            };
            (st, out)
        }

        // Register: batch assign -> Applied receipt -> snapshot -> restore -> read + versions.
        let (st, out) = abi_call(20, 0, &coll_new_req(0, 80, 1));
        assert_eq!(st, error::STATUS_OK);
        let reg1 = Reader::new(&out).u32().unwrap();
        let mut reg_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut reg_batch);
            w.u8(0);
            w.u32(1);
            w.u8(0);
            w.bytes(b"v1");
        }
        let (st, out) = abi_call(28, reg1, &reg_batch);
        assert_eq!(st, error::STATUS_OK);
        let mut rr = Reader::new(&out);
        let change = rr.bytes().unwrap().to_vec();
        assert_eq!(rr.u32(), Some(1)); // 1 event dot
        assert_eq!(rr.u32(), Some(1)); // station 1
        assert_eq!(rr.u64(), Some(1)); // counter 1

        // Peek on the emitted register change frame.
        let mut peek_req = Vec::new();
        OutWriter::new(&mut peek_req).bytes(&change);
        let (st, out) = abi_call(0, 0, &peek_req);
        assert_eq!(st, error::STATUS_OK);
        let mut pr = Reader::new(&out);
        assert_eq!(pr.u8(), Some(0)); // Family::Register
        assert_eq!(pr.u8(), Some(0)); // Kind::Change

        // Snapshot + restore into reg2.
        let (st, out) = abi_call(24, reg1, &[0]);
        assert_eq!(st, error::STATUS_OK);
        let snap = Reader::new(&out).bytes().unwrap().to_vec();
        let mut restore_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut restore_req);
            w.u8(0);
            w.u32(2);
            w.limits(CollectionLimits::default());
            w.bytes(&snap);
        }
        let (st, out) = abi_call(21, 0, &restore_req);
        assert_eq!(st, error::STATUS_OK);
        let reg2 = Reader::new(&out).u32().unwrap();
        let (st, out) = abi_call(29, reg2, &[0]);
        assert_eq!(st, error::STATUS_OK);
        let mut gr = Reader::new(&out);
        assert_eq!(gr.u8(), Some(1)); // Read::One
        let _ = (gr.u32(), gr.u64());
        assert_eq!(gr.bytes(), Some(b"v1".as_slice()));

        // Set: batch insert -> changes_since(claim) -> set_receive_delta.
        let (st, out) = abi_call(20, 0, &coll_new_req(1, 81, 1));
        assert_eq!(st, error::STATUS_OK);
        let set1 = Reader::new(&out).u32().unwrap();
        let (st, out) = abi_call(20, 0, &coll_new_req(1, 81, 2));
        assert_eq!(st, error::STATUS_OK);
        let set2 = Reader::new(&out).u32().unwrap();
        let mut set_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut set_batch);
            w.u8(1);
            w.u32(1);
            w.u8(0);
            w.bytes(b"k1");
        }
        assert_eq!(abi_call(28, set1, &set_batch).0, error::STATUS_OK);
        let (st, out) = abi_call(25, set2, &[1]); // claim
        assert_eq!(st, error::STATUS_OK);
        let claim = Reader::new(&out).bytes().unwrap().to_vec();
        let mut cs_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut cs_req);
            w.u8(1);
            w.bytes(&claim);
        }
        let (st, out) = abi_call(26, set1, &cs_req);
        assert_eq!(st, error::STATUS_OK);
        let diff = Reader::new(&out).bytes().unwrap().to_vec();
        let mut sd_req = Vec::new();
        OutWriter::new(&mut sd_req).bytes(&diff);
        let (st, out) = abi_call(36, set2, &sd_req);
        assert_eq!(st, error::STATUS_OK);
        let mut sdr = Reader::new(&out);
        assert_eq!(sdr.u32(), Some(1));
        assert_eq!(sdr.bytes(), Some(b"k1".as_slice()));
        assert_eq!(sdr.u32(), Some(0));

        // Map: batch put -> map_receive_delta -> entries.
        let (st, out) = abi_call(20, 0, &coll_new_req(2, 82, 1));
        assert_eq!(st, error::STATUS_OK);
        let map1 = Reader::new(&out).u32().unwrap();
        let (st, out) = abi_call(20, 0, &coll_new_req(2, 82, 2));
        assert_eq!(st, error::STATUS_OK);
        let map2 = Reader::new(&out).u32().unwrap();
        let mut map_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut map_batch);
            w.u8(2);
            w.u32(1);
            w.u8(0);
            w.bytes(b"mk");
            w.bytes(b"mv");
        }
        let (st, out) = abi_call(28, map1, &map_batch);
        assert_eq!(st, error::STATUS_OK);
        let map_frame = Reader::new(&out).bytes().unwrap().to_vec();
        let mut md_req = Vec::new();
        OutWriter::new(&mut md_req).bytes(&map_frame);
        let (st, out) = abi_call(37, map2, &md_req);
        assert_eq!(st, error::STATUS_OK);
        let mut mdr = Reader::new(&out);
        assert_eq!(mdr.u32(), Some(1));
        assert_eq!(mdr.bytes(), Some(b"mk".as_slice()));
        assert_eq!(mdr.u8(), Some(1)); // One
        let _ = (mdr.u32(), mdr.u64());
        assert_eq!(mdr.bytes(), Some(b"mv".as_slice()));

        for h in [reg1, reg2, set1, set2, map1, map2] {
            rhapsode_close(h);
        }
    }

    #[test]
    fn invalid_control_fields_are_rejected_without_mutating_state() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(90, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let text_h = Reader::new(&out).u32().unwrap();

        // op 14 (`compact_snapshot`): has_max == 2 must be refused with STATUS_TYPE_ERROR.
        let mut bad_compact = Vec::new();
        {
            let mut w = OutWriter::new(&mut bad_compact);
            w.u128(91);
            w.u32(0);
            w.u8(2); // invalid boolean discriminant
            w.u32(100);
        }
        assert_eq!(
            call(&mut engine, 14, text_h, &bad_compact).0,
            error::STATUS_TYPE_ERROR
        );

        // op 23 (`set_limits`): mixed invalid mask 0x81 must refuse and leave max_live unchanged.
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 92, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();
        let mut bad_mask = Vec::new();
        {
            let mut w = OutWriter::new(&mut bad_mask);
            w.u8(1);
            w.u8(0x81); // unknown upper bit mixed with valid bit 0
            let mut l = CollectionLimits::default();
            l.max_live = 7;
            w.limits(l);
        }
        assert_eq!(
            call(&mut engine, 23, set_h, &bad_mask).0,
            error::STATUS_TYPE_ERROR
        );
        let (st, out) = call(&mut engine, 22, set_h, &[1]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(
            Reader::new(&out).limits().unwrap().max_live,
            CollectionLimits::default().max_live
        );
    }

    #[test]
    fn post_commit_trim_failure_preserves_receipt_and_drops_oversized_input() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(95, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let text_h = Reader::new(&out).u32().unwrap();

        // Inflate both scratch buffers past SCRATCH_RETAIN_BYTES and inject trim OOM.
        engine.in_buf.reserve(SCRATCH_RETAIN_BYTES * 2);
        engine.out_buf.reserve(SCRATCH_RETAIN_BYTES * 2);
        engine.fail_trim_reserve = true;

        let mut rep = Vec::new();
        {
            let mut w = OutWriter::new(&mut rep);
            w.u32(0);
            w.u32(0);
            w.bytes(b"ok");
        }
        let (st, out) = call(&mut engine, 6, text_h, &rep);
        engine.fail_trim_reserve = false;
        assert_eq!(st, error::STATUS_OK);
        assert!(!out.is_empty());
        // Consumed oversized input buffer was dropped without allocating.
        assert_eq!(engine.in_buf.capacity(), 0);
        // Existing response survived failed output shrink cleanly.
        assert!(engine.out_buf.capacity() > SCRATCH_RETAIN_BYTES);
    }

    #[test]
    fn opening_many_handles_reserves_free_list_so_closing_all_never_allocates() {
        let mut engine = Engine::new();
        let mut handles = Vec::new();
        for i in 0..32u128 {
            let (st, out) = call(&mut engine, 1, 0, &text_new_req(1000 + i, 1, 64));
            assert_eq!(st, error::STATUS_OK);
            handles.push(Reader::new(&out).u32().unwrap());
        }
        let free_cap_before = engine.free.capacity();
        assert!(free_cap_before >= handles.len());
        for h in handles {
            engine.close(h);
        }
        // Closing every simultaneously-open handle must never grow `free`.
        assert_eq!(engine.free.capacity(), free_cap_before);
        assert_eq!(engine.free.len(), 32);
    }

    #[test]
    fn zero_len_trim_preserves_out_floor_and_reports_change_unavailable_without_alloc() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(2000, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let text_h = Reader::new(&out).u32().unwrap();

        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 2001, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();

        // Inflate `out_buf` above SCRATCH_RETAIN_BYTES, then run op 23 (`set_limits`),
        // which produces a 0-byte response and triggers trimming.
        engine.out_buf.reserve(SCRATCH_RETAIN_BYTES * 2);
        let mut set_lim = Vec::new();
        {
            let mut w = OutWriter::new(&mut set_lim);
            w.u8(1);
            w.u8(1);
            let mut l = CollectionLimits::default();
            l.max_live = 100;
            w.limits(l);
        }
        let (st, out) = call(&mut engine, 23, set_h, &set_lim);
        assert_eq!(st, error::STATUS_OK);
        assert!(out.is_empty());
        assert_eq!(engine.out_buf.capacity(), MIN_OUT_CAP);

        // Post-edit encode failure must fit in the preserved floor with zero reallocation.
        let cap_before = engine.out_buf.capacity();
        let mut rep = Vec::new();
        {
            let mut w = OutWriter::new(&mut rep);
            w.u32(0);
            w.u32(0);
            w.bytes(b"committed");
        }
        engine.fail_post_edit_encode = true;
        let (st, out) = call(&mut engine, 6, text_h, &rep);
        engine.fail_post_edit_encode = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out, [error::CODE_CHANGE_UNAVAILABLE, 0]);
        assert_eq!(engine.out_buf.capacity(), cap_before);

        // Small request buffer is also consumed immediately so a bare replay sees empty input.
        assert!(engine.in_buf.is_empty());
        assert_eq!(dispatch(&mut engine, 6, text_h), error::STATUS_TYPE_ERROR);
    }

    #[test]
    fn cold_start_out_floor_failure_reports_buffer_unavailable_without_mutating() {
        let mut engine = Engine::new();
        engine.fail_out_floor = true;
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(3000, 1, 100));
        engine.fail_out_floor = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out, [error::CODE_BUFFER_UNAVAILABLE, 0]);
        assert!(engine.slots.is_empty());
        assert_eq!(engine.out_buf.capacity(), 0);
    }

    #[test]
    fn malformed_and_oom_batches_reject_before_allocating_or_mutating() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(0, 4000, 1));
        assert_eq!(st, error::STATUS_OK);
        let reg_h = Reader::new(&out).u32().unwrap();

        // Trailing garbage after valid operand must be caught in the zero-alloc scan pass
        // even when operand allocation is configured to fail.
        let mut bad_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut bad_batch);
            w.u8(0);
            w.u32(1);
            w.u8(0);
            w.bytes(b"payload");
            w.u8(0xff); // trailing garbage
        }
        engine.fail_operand_alloc = true;
        let (st, _) = call(&mut engine, 28, reg_h, &bad_batch);
        assert_eq!(st, error::STATUS_TYPE_ERROR);

        // Well-formed batch hitting operand allocation OOM returns BufferUnavailable.
        let mut good_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut good_batch);
            w.u8(0);
            w.u32(1);
            w.u8(0);
            w.bytes(b"payload");
        }
        let (st, out) = call(&mut engine, 28, reg_h, &good_batch);
        engine.fail_operand_alloc = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_BUFFER_UNAVAILABLE);

        // Replica remains empty and subsequent valid batch commits cleanly.
        let (st, out) = call(&mut engine, 29, reg_h, &[0]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(out[0], 0); // Read::Empty
        let (st, _) = call(&mut engine, 28, reg_h, &good_batch);
        assert_eq!(st, error::STATUS_OK);
    }

    #[test]
    fn insert_distinguishes_handle_exhaustion_from_reservation_oom() {
        let mut engine = Engine::new();
        engine.fail_insert_reserve = true;
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(5000, 1, 100));
        engine.fail_insert_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_BUFFER_UNAVAILABLE);

        engine.fail_insert_exhausted = true;
        let (st, _) = call(&mut engine, 1, 0, &text_new_req(5001, 1, 100));
        engine.fail_insert_exhausted = false;
        assert_eq!(st, error::STATUS_RANGE_ERROR);
    }

    #[test]
    fn text_restore_anchors_coords_and_receive_delta_round_trip_via_abi() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(6000, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let a = Reader::new(&out).u32().unwrap();

        // Insert "a🚀\nb" and snapshot -> restore into b via op 2.
        let mut rep = Vec::new();
        {
            let mut w = OutWriter::new(&mut rep);
            w.u32(0);
            w.u32(0);
            w.bytes("a🚀\nb".as_bytes());
        }
        assert_eq!(call(&mut engine, 6, a, &rep).0, error::STATUS_OK);
        let (st, out) = call(&mut engine, 7, a, &[]);
        assert_eq!(st, error::STATUS_OK);
        let snap = Reader::new(&out).bytes().unwrap().to_vec();

        let mut restore_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut restore_req);
            w.u32(2);
            w.u32(100);
            w.bytes(&snap);
        }
        let (st, out) = call(&mut engine, 2, 0, &restore_req);
        assert_eq!(st, error::STATUS_OK);
        let mut rr = Reader::new(&out);
        let b = rr.u32().unwrap();
        assert_eq!(rr.u128(), Some(6000));

        // Capture right-biased anchor at offset 1 on b, then insert at 1 on a -> receive_delta on b.
        let mut anc_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut anc_req);
            w.u32(1);
            w.u8(1); // Bias::Right
        }
        let (st, out) = call(&mut engine, 12, b, &anc_req);
        assert_eq!(st, error::STATUS_OK);
        let anchor = Reader::new(&out).bytes().unwrap().to_vec();
        assert_eq!(anchor.len(), 38);

        let mut ins_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut ins_req);
            w.u32(1);
            w.u32(1);
            w.bytes(b"Z");
        }
        let (st, out) = call(&mut engine, 6, a, &ins_req);
        assert_eq!(st, error::STATUS_OK);
        let change = Reader::new(&out).bytes().unwrap().to_vec();

        let mut rd_req = Vec::new();
        OutWriter::new(&mut rd_req).bytes(&change);
        let (st, out) = call(&mut engine, 11, b, &rd_req);
        assert_eq!(st, error::STATUS_OK);
        let mut dr = Reader::new(&out);
        assert_eq!(dr.u32(), Some(1));
        assert_eq!(dr.u8(), Some(1)); // Insert
        assert_eq!(dr.u32(), Some(1));
        assert_eq!(dr.str(), Some("Z"));

        // Resolve anchor on b -> shifted right to offset 2.
        let mut res_req = Vec::new();
        OutWriter::new(&mut res_req).bytes(&anchor);
        let (st, out) = call(&mut engine, 13, b, &res_req);
        assert_eq!(st, error::STATUS_OK);
        let mut ar = Reader::new(&out);
        assert_eq!(ar.u8(), Some(1));
        assert_eq!(ar.u32(), Some(2));

        // Coords summary (op 15) and scalar_to_utf16 (op 16, mode 0) on "aZ🚀\nb".
        let (st, out) = call(&mut engine, 15, b, &[]);
        assert_eq!(st, error::STATUS_OK);
        let mut cr = Reader::new(&out);
        assert_eq!(cr.u32(), Some(6)); // utf16_len
        assert_eq!(cr.u32(), Some(8)); // utf8_len
        assert_eq!(cr.u32(), Some(2)); // line_count

        let mut c16_req = Vec::new();
        {
            let mut w = OutWriter::new(&mut c16_req);
            w.u8(0); // scalar_to_utf16
            w.u32(3);
            w.u32(0);
        }
        let (st, out) = call(&mut engine, 16, b, &c16_req);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(4));
    }

    #[test]
    fn post_merge_delta_reserve_failure_reports_delta_unavailable_for_text_set_and_map() {
        let mut engine = Engine::new();

        // 1. Text receive_delta (op 11).
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(7000, 1, 100));
        assert_eq!(st, error::STATUS_OK);
        let t1 = Reader::new(&out).u32().unwrap();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(7000, 2, 100));
        assert_eq!(st, error::STATUS_OK);
        let t2 = Reader::new(&out).u32().unwrap();
        let mut rep = Vec::new();
        {
            let mut w = OutWriter::new(&mut rep);
            w.u32(0);
            w.u32(0);
            w.bytes(b"merged");
        }
        let (st, out) = call(&mut engine, 6, t1, &rep);
        assert_eq!(st, error::STATUS_OK);
        let t_change = Reader::new(&out).bytes().unwrap().to_vec();
        let mut td_req = Vec::new();
        OutWriter::new(&mut td_req).bytes(&t_change);

        engine.fail_delta_reserve = true;
        let (st, out) = call(&mut engine, 11, t2, &td_req);
        engine.fail_delta_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out, [error::CODE_DELTA_UNAVAILABLE, 0]);
        // Merge committed; replay produces empty delta.
        let (st, out) = call(&mut engine, 4, t2, &[]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).str(), Some("merged"));
        let (st, out) = call(&mut engine, 11, t2, &td_req);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(0));

        // 2. ObservedSet receive_delta (op 36).
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 7001, 1));
        assert_eq!(st, error::STATUS_OK);
        let s1 = Reader::new(&out).u32().unwrap();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 7001, 2));
        assert_eq!(st, error::STATUS_OK);
        let s2 = Reader::new(&out).u32().unwrap();
        let mut s_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut s_batch);
            w.u8(1);
            w.u32(1);
            w.u8(0);
            w.bytes(b"sk");
        }
        let (st, out) = call(&mut engine, 28, s1, &s_batch);
        assert_eq!(st, error::STATUS_OK);
        let s_change = Reader::new(&out).bytes().unwrap().to_vec();
        let mut sd_req = Vec::new();
        OutWriter::new(&mut sd_req).bytes(&s_change);

        engine.fail_delta_reserve = true;
        let (st, out) = call(&mut engine, 36, s2, &sd_req);
        engine.fail_delta_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out, [error::CODE_DELTA_UNAVAILABLE, 0]);
        let (st, out) = call(&mut engine, 31, s2, &[1]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(1));
        let (st, out) = call(&mut engine, 36, s2, &sd_req);
        assert_eq!(st, error::STATUS_OK);
        let mut sr = Reader::new(&out);
        assert_eq!(sr.u32(), Some(0));
        assert_eq!(sr.u32(), Some(0));

        // 3. ObservedMap receive_delta (op 37).
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(2, 7002, 1));
        assert_eq!(st, error::STATUS_OK);
        let m1 = Reader::new(&out).u32().unwrap();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(2, 7002, 2));
        assert_eq!(st, error::STATUS_OK);
        let m2 = Reader::new(&out).u32().unwrap();
        let mut m_batch = Vec::new();
        {
            let mut w = OutWriter::new(&mut m_batch);
            w.u8(2);
            w.u32(1);
            w.u8(0);
            w.bytes(b"mk");
            w.bytes(b"mv");
        }
        let (st, out) = call(&mut engine, 28, m1, &m_batch);
        assert_eq!(st, error::STATUS_OK);
        let m_change = Reader::new(&out).bytes().unwrap().to_vec();
        let mut md_req = Vec::new();
        OutWriter::new(&mut md_req).bytes(&m_change);

        engine.fail_delta_reserve = true;
        let (st, out) = call(&mut engine, 37, m2, &md_req);
        engine.fail_delta_reserve = false;
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out, [error::CODE_DELTA_UNAVAILABLE, 0]);
        let (st, out) = call(&mut engine, 31, m2, &[2]);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(1));
        let (st, out) = call(&mut engine, 37, m2, &md_req);
        assert_eq!(st, error::STATUS_OK);
        assert_eq!(Reader::new(&out).u32(), Some(0));
    }

    #[test]
    fn hard_binding_ceilings_distinguish_range_errors_from_domain_refusals() {
        let mut engine = Engine::new();
        let (st, out) = call(&mut engine, 1, 0, &text_new_req(8000, 1, 10));
        assert_eq!(st, error::STATUS_OK);
        let text_h = Reader::new(&out).u32().unwrap();

        // Replacement: 1,000,000 scalars exceeds replica's 10-char budget -> LimitExceeded;
        // 1,000,001 scalars exceeds hard binding ceiling -> STATUS_RANGE_ERROR.
        let max_rep = TextLimits::MAX.max_retained();
        let mut req_at = Vec::with_capacity(12 + max_rep);
        {
            let mut w = OutWriter::new(&mut req_at);
            w.u32(0);
            w.u32(0);
            w.u32(max_rep as u32);
        }
        req_at.resize(12 + max_rep, b'a');
        let (st, out) = call(&mut engine, 6, text_h, &req_at);
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_LIMIT_EXCEEDED);

        req_at.push(b'a');
        req_at[8..12].copy_from_slice(&((max_rep + 1) as u32).to_le_bytes());
        assert_eq!(
            call(&mut engine, 6, text_h, &req_at).0,
            error::STATUS_RANGE_ERROR
        );
        drop(req_at);

        // Text claim ceiling (28,000,035 vs +1).
        let max_claim = TextLimits::MAX.max_claim_bytes();
        let mut claim_req = Vec::with_capacity(4 + max_claim + 1);
        claim_req.extend_from_slice(&(max_claim as u32).to_le_bytes());
        claim_req.resize(4 + max_claim, 0);
        let (st, out) = call(&mut engine, 9, text_h, &claim_req);
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_INVALID_FORMAT);

        claim_req.push(0);
        claim_req[0..4].copy_from_slice(&((max_claim + 1) as u32).to_le_bytes());
        assert_eq!(
            call(&mut engine, 9, text_h, &claim_req).0,
            error::STATUS_RANGE_ERROR
        );
        drop(claim_req);

        // Text snapshot/change ceiling (42,000,035 vs +1).
        let max_text = TextLimits::MAX.max_bytes();
        let mut text_frame = Vec::with_capacity(4 + max_text + 1);
        text_frame.extend_from_slice(&(max_text as u32).to_le_bytes());
        text_frame.resize(4 + max_text, 0);
        for op in [10, 11] {
            let (st, out) = call(&mut engine, op, text_h, &text_frame);
            assert_eq!(st, error::STATUS_REFUSAL);
            assert_eq!(out[0], error::CODE_INVALID_FORMAT);
        }
        text_frame.push(0);
        text_frame[0..4].copy_from_slice(&((max_text + 1) as u32).to_le_bytes());
        for op in [10, 11] {
            assert_eq!(
                call(&mut engine, op, text_h, &text_frame).0,
                error::STATUS_RANGE_ERROR
            );
        }
        drop(text_frame);

        // op 2 (Text::restore): [station: u32, max: u32, frame].
        let mut restore_req = Vec::with_capacity(12 + max_text + 1);
        restore_req.extend_from_slice(&1u32.to_le_bytes());
        restore_req.extend_from_slice(&100u32.to_le_bytes());
        restore_req.extend_from_slice(&(max_text as u32).to_le_bytes());
        restore_req.resize(12 + max_text, 0);
        let (st, out) = call(&mut engine, 2, 0, &restore_req);
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_INVALID_FORMAT);
        restore_req.push(0);
        restore_req[8..12].copy_from_slice(&((max_text + 1) as u32).to_le_bytes());
        assert_eq!(
            call(&mut engine, 2, 0, &restore_req).0,
            error::STATUS_RANGE_ERROR
        );
        drop(restore_req);

        // Collection frame ceiling (FrameLimits::default().max_bytes() vs +1).
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(1, 8001, 1));
        assert_eq!(st, error::STATUS_OK);
        let set_h = Reader::new(&out).u32().unwrap();
        let (st, out) = call(&mut engine, 20, 0, &coll_new_req(2, 8002, 1));
        assert_eq!(st, error::STATUS_OK);
        let map_h = Reader::new(&out).u32().unwrap();

        let max_coll = FrameLimits::default().max_bytes();
        let mut coll_req = Vec::with_capacity(5 + max_coll + 1);
        coll_req.push(1); // Set family
        coll_req.extend_from_slice(&(max_coll as u32).to_le_bytes());
        coll_req.resize(5 + max_coll, 0);
        for op in [26, 27] {
            let (st, out) = call(&mut engine, op, set_h, &coll_req);
            assert_eq!(st, error::STATUS_REFUSAL);
            assert_eq!(out[0], error::CODE_INVALID_FORMAT);
        }
        coll_req.push(0);
        coll_req[1..5].copy_from_slice(&((max_coll + 1) as u32).to_le_bytes());
        for op in [26, 27] {
            assert_eq!(
                call(&mut engine, op, set_h, &coll_req).0,
                error::STATUS_RANGE_ERROR
            );
        }
        drop(coll_req);

        // op 36 (Set::receive_delta) and op 37 (Map::receive_delta) take bare frame.
        let mut delta_buf = Vec::with_capacity(4 + max_coll + 1);
        delta_buf.extend_from_slice(&(max_coll as u32).to_le_bytes());
        delta_buf.resize(4 + max_coll, 0);
        for (op, h) in [(36, set_h), (37, map_h)] {
            let (st, out) = call(&mut engine, op, h, &delta_buf);
            assert_eq!(st, error::STATUS_REFUSAL);
            assert_eq!(out[0], error::CODE_INVALID_FORMAT);
        }
        delta_buf.push(0);
        delta_buf[0..4].copy_from_slice(&((max_coll + 1) as u32).to_le_bytes());
        for (op, h) in [(36, set_h), (37, map_h)] {
            assert_eq!(
                call(&mut engine, op, h, &delta_buf).0,
                error::STATUS_RANGE_ERROR
            );
        }
        drop(delta_buf);

        // op 21 (Collection::restore): [fam: u8, station: u32, limits: 20B, frame].
        let mut coll_restore = Vec::with_capacity(29 + max_coll + 1);
        {
            let mut w = OutWriter::new(&mut coll_restore);
            w.u8(1);
            w.u32(1);
            w.limits(CollectionLimits::default());
            w.u32(max_coll as u32);
        }
        coll_restore.resize(29 + max_coll, 0);
        let (st, out) = call(&mut engine, 21, 0, &coll_restore);
        assert_eq!(st, error::STATUS_REFUSAL);
        assert_eq!(out[0], error::CODE_INVALID_FORMAT);
        coll_restore.push(0);
        coll_restore[25..29].copy_from_slice(&((max_coll + 1) as u32).to_le_bytes());
        assert_eq!(
            call(&mut engine, 21, 0, &coll_restore).0,
            error::STATUS_RANGE_ERROR
        );
    }
}
