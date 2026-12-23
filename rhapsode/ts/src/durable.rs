//! Synchronous Unix checkpoint writers. The handle owns the manifest, journal
//! and open store until close or finalization.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::path::Path;

use neon::{prelude::*, types::JsBigInt};
use rhapsode::durable::{
    CodecError, DurableError, DurableWriter, FileStore, HistoryError, Manifest, ManifestError,
    OperationId, Receipt, ViewVersion,
};
use rhapsode::{DocumentId, FrameError, Limits, Update, Writer};

use crate::convert::{bigint, claim, count, encoded, replacement, snapshot, string, update};
use crate::error::{coded, frame, text};

type CheckpointWriter = DurableWriter<'static, FileStore>;
type Failure = DurableError<io::Error>;
type Owner = JsBox<DurableText>;

// Covers two maximum snapshots, the manifest and a full decision journal.
const MAX_CHECKPOINT_BYTES: usize = 256 << 20;

struct DurableText {
    writer: RefCell<Option<CheckpointWriter>>,
    limits: Limits,
}

impl Finalize for DurableText {}

impl DurableText {
    // Nothing inside the borrow needs a JavaScript context, including errors.
    fn with<T>(&self, cx: &mut Cx, f: impl FnOnce(&mut CheckpointWriter) -> T) -> NeonResult<T> {
        let result = self.writer.borrow_mut().as_mut().map(f);
        match result {
            Some(value) => Ok(value),
            None => coded(cx, "ERR_RHAPSODE_CLOSED", "durable writer is closed"),
        }
    }
}

fn codec_code(error: &CodecError) -> &'static str {
    match error {
        CodecError::IdentityMismatch => "ERR_RHAPSODE_IDENTITY_MISMATCH",
        CodecError::InvalidFormat => "ERR_RHAPSODE_INVALID_FORMAT",
        CodecError::ChecksumMismatch => "ERR_RHAPSODE_CHECKSUM_MISMATCH",
        CodecError::BufferUnavailable => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_CODEC",
    }
}

fn manifest_error<T>(cx: &mut Cx, error: ManifestError) -> NeonResult<T> {
    let code = match &error {
        ManifestError::RosterSize => "ERR_RHAPSODE_ROSTER_SIZE",
        ManifestError::OperationLimit => "ERR_RHAPSODE_OPERATION_LIMIT",
        ManifestError::BaseStation(_) => "ERR_RHAPSODE_BASE_STATION",
        &ManifestError::Capacity { limit, required } => {
            return text(cx, rhapsode::Error::Capacity { limit, required });
        }
        ManifestError::Encoding(error) => codec_code(error),
        _ => "ERR_RHAPSODE_MANIFEST",
    };
    coded(cx, code, &error.to_string())
}

fn failure<T>(cx: &mut Cx, error: Failure) -> NeonResult<T> {
    let code = match error {
        Failure::UnknownWriter(_) => "ERR_RHAPSODE_UNKNOWN_WRITER",
        Failure::AlreadyInitialized => "ERR_RHAPSODE_ALREADY_INITIALIZED",
        Failure::MissingCheckpoint => "ERR_RHAPSODE_MISSING_CHECKPOINT",
        Failure::History(ref history) => match history {
            &HistoryError::Document { expected, received } => {
                return text(cx, rhapsode::Error::DocumentMismatch { expected, received });
            }
            HistoryError::Station(_) => "ERR_RHAPSODE_STATION",
            HistoryError::Quota { .. } => "ERR_RHAPSODE_QUOTA",
            HistoryError::Base(_) => "ERR_RHAPSODE_BASE",
            _ => "ERR_RHAPSODE_HISTORY",
        },
        Failure::Edit(error) => return text(cx, error),
        Failure::NoRights { .. } => "ERR_RHAPSODE_NO_RIGHTS",
        Failure::JournalFull => "ERR_RHAPSODE_JOURNAL_FULL",
        Failure::IntentConflict(_) => "ERR_RHAPSODE_INTENT_CONFLICT",
        Failure::ViewAuthority => "ERR_RHAPSODE_VIEW_AUTHORITY",
        Failure::ViewChanged { .. } => "ERR_RHAPSODE_VIEW_CHANGED",
        Failure::RevisionExhausted => "ERR_RHAPSODE_REVISION_EXHAUSTED",
        Failure::OutOfOrder { .. } => "ERR_RHAPSODE_OUT_OF_ORDER",
        Failure::InconsistentHistory => "ERR_RHAPSODE_INCONSISTENT_HISTORY",
        Failure::Codec(ref error) => codec_code(error),
        Failure::Load(_) => "ERR_RHAPSODE_LOAD",
        Failure::RecoveryBehind => "ERR_RHAPSODE_RECOVERY_BEHIND",
        Failure::Stale => "ERR_RHAPSODE_STALE",
        Failure::OutcomeUnknown(_) => "ERR_RHAPSODE_OUTCOME_UNKNOWN",
        Failure::Inactive => "ERR_RHAPSODE_INACTIVE",
        _ => "ERR_RHAPSODE_DURABLE",
    };
    // Display includes only the outer store refusal. An I/O source may
    // contain a path and must never be attached to the JavaScript error.
    coded(cx, code, &error.to_string())
}

fn quota_number(cx: &mut Cx, pair: Handle<JsArray>, index: u32) -> NeonResult<u32> {
    let number: Handle<JsNumber> = pair.get(cx, index)?;
    let value = number.value(cx);
    if value.fract() != 0.0 || !(0.0..=f64::from(u32::MAX)).contains(&value) {
        return cx.throw_range_error("quota stations and counts must be unsigned 32-bit integers");
    }
    Ok(value as u32)
}

fn quotas(cx: &mut FunctionContext) -> NeonResult<BTreeMap<u32, u32>> {
    let entries = cx.argument::<JsArray>(7)?;
    let len = entries.len(cx);
    if len == 0 || len as usize > Manifest::MAX_STATIONS {
        return manifest_error(cx, ManifestError::RosterSize);
    }
    let mut quotas = BTreeMap::new();
    for i in 0..len {
        let (station, quota) = cx.execute_scoped(|mut cx| {
            let pair: Handle<JsArray> = entries.get(&mut cx, i)?;
            if pair.len(&mut cx) != 2 {
                return cx.throw_type_error("each quota must be a [station, count] pair");
            }
            Ok((
                quota_number(&mut cx, pair, 0)?,
                quota_number(&mut cx, pair, 1)?,
            ))
        })?;
        if quotas.insert(station, quota).is_some() {
            return coded(
                cx,
                "ERR_RHAPSODE_DUPLICATE_STATION",
                "duplicate quota station",
            );
        }
    }
    Ok(quotas)
}

fn start(mut cx: FunctionContext) -> JsResult<Owner> {
    let create = cx.argument::<JsBoolean>(0)?.value(&mut cx);
    let directory = string(&mut cx, 1, 4096)?;
    if directory.is_empty() || directory.contains('\0') {
        return cx.throw_range_error("expected a nonempty directory without NUL");
    }
    let max_bytes = count(&mut cx, 2, "maxCheckpointBytes", MAX_CHECKPOINT_BYTES)?;
    if max_bytes == 0 {
        return cx.throw_range_error("maxCheckpointBytes must be positive");
    }
    let document = DocumentId(bigint(&mut cx, 3, "document")?);
    let station = count(&mut cx, 4, "exclusiveStation", u32::MAX as usize)? as u32;
    let limits = Limits::at_most(count(&mut cx, 5, "maxRetained", Limits::MAX_RETAINED)?);
    let operations = count(&mut cx, 6, "operationLimit", u32::MAX as usize)? as u32;
    let quotas = quotas(&mut cx)?;
    let manifest = if cx
        .argument_opt(8)
        .is_some_and(|v| !v.is_a::<JsUndefined, _>(&mut cx))
    {
        let base = snapshot(&mut cx, 8, limits)?;
        if base.document() != document {
            let mismatch = rhapsode::Error::DocumentMismatch {
                expected: document,
                received: base.document(),
            };
            return text(&mut cx, mismatch);
        }
        Manifest::new(base, quotas, limits, operations)
    } else {
        Manifest::empty(document, quotas, limits, operations)
    }
    .or_else(|error| manifest_error(&mut cx, error))?;

    // Opening a store can install and sync the lock. Validate enrollment and
    // every manifest field first, including on the recovery path.
    if manifest.quota(station).is_none() {
        return failure(&mut cx, Failure::UnknownWriter(station));
    }
    let store = FileStore::open(Path::new(&directory), max_bytes).or_else(|_| {
        coded(
            &mut cx,
            "ERR_RHAPSODE_STORE_OPEN",
            "cannot open checkpoint store",
        )
    })?;
    let assignment = Writer::assume_exclusive(station);
    let writer = if create {
        DurableWriter::create_owned(manifest, assignment, store)
    } else {
        DurableWriter::open_owned(manifest, assignment, store)
    }
    .or_else(|error| failure(&mut cx, error.into_parts().0))?;
    Ok(cx.boxed(DurableText {
        writer: RefCell::new(Some(writer)),
        limits,
    }))
}

fn view(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let version = owner.with(&mut cx, |writer| writer.view_version())?;
    let out = cx.empty_object();
    let document = JsBigInt::from_u128(&mut cx, version.document.0);
    let revision = JsBigInt::from_u64(&mut cx, version.revision);
    out.set(&mut cx, "document", document)?;
    out.prop(&mut cx, "station")
        .set(f64::from(version.station))?;
    out.set(&mut cx, "revision", revision)?;
    Ok(out)
}

fn render(mut cx: FunctionContext) -> JsResult<JsString> {
    let owner = cx.argument::<Owner>(0)?;
    let value = owner.with(&mut cx, |writer| writer.text())?;
    Ok(cx.string(value))
}

fn export_snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = owner.with(&mut cx, |writer| writer.snapshot().to_bytes())?;
    encoded(&mut cx, frame)
}

fn export_claim(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = owner.with(&mut cx, |writer| writer.claim().to_bytes())?;
    encoded(&mut cx, frame)
}

fn changes_since(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let peer = claim(&mut cx, 1, owner.limits)?;
    let change = owner
        .with(&mut cx, |writer| writer.changes_since(&peer))?
        .or_else(|error| failure(&mut cx, error))?;
    encoded(&mut cx, change.to_bytes())
}

fn receive(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    match update(&mut cx, 1, owner.limits)? {
        Update::Snapshot(snapshot) => owner.with(&mut cx, |writer| writer.receive(&snapshot)),
        Update::Change(change) => owner.with(&mut cx, |writer| writer.receive_change(&change)),
        _ => return frame(&mut cx, FrameError::InvalidFormat),
    }?
    .or_else(|error| failure(&mut cx, error))?;
    Ok(cx.undefined())
}

fn reload(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    owner
        .with(&mut cx, DurableWriter::reload)?
        .or_else(|error| failure(&mut cx, error))?;
    Ok(cx.undefined())
}

fn close(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    owner.writer.borrow_mut().take();
    Ok(cx.undefined())
}

fn receipt<'a>(
    cx: &mut Cx<'a>,
    out: Handle<'a, JsObject>,
    receipt: Receipt,
) -> JsResult<'a, JsObject> {
    out.prop(cx, "operation")
        .set(f64::from(receipt.operation().get()))?;
    out.prop(cx, "station").set(f64::from(receipt.station()))?;
    out.prop(cx, "debit").set(f64::from(receipt.debit()))?;
    let first: Handle<JsValue> = match receipt.first_dot() {
        Some(dot) => JsBigInt::from_u64(cx, dot.counter()).upcast(),
        None => cx.null().upcast(),
    };
    out.set(cx, "firstCounter", first)?;
    Ok(out)
}

fn edit(mut cx: FunctionContext) -> JsResult<JsValue> {
    let owner = cx.argument::<Owner>(0)?;
    let lookup = cx.argument::<JsBoolean>(1)?.value(&mut cx);
    let number = count(&mut cx, 2, "operation", u32::MAX as usize)? as u32;
    let Some(number) = NonZeroU32::new(number) else {
        return cx.throw_range_error("operation must be positive");
    };
    let operation = OperationId::new(number);
    let view = ViewVersion {
        document: DocumentId(bigint(&mut cx, 3, "document")?),
        station: count(&mut cx, 4, "station", u32::MAX as usize)? as u32,
        revision: cx
            .argument::<JsBigInt>(5)?
            .to_u64(&mut cx)
            .or_else(|_| cx.throw_range_error("revision must fit u64"))?,
    };
    let start = count(&mut cx, 6, "start", u32::MAX as usize)?;
    let end = count(&mut cx, 7, "end", u32::MAX as usize)?;
    let replacement = replacement(&mut cx, 8)?;
    let out = cx.argument::<JsObject>(9)?;
    let decision = owner
        .with(&mut cx, |writer| {
            if lookup {
                writer.receipt(operation, view, &(start..end), &replacement)
            } else {
                writer
                    .replace(operation, view, start..end, &replacement)
                    .map(Some)
            }
        })?
        .or_else(|error| failure(&mut cx, error))?;
    match decision {
        Some(value) => Ok(receipt(&mut cx, out, value)?.upcast()),
        None => Ok(cx.null().upcast()),
    }
}

pub fn export(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("durableStart", start)?;
    cx.export_function("durableView", view)?;
    cx.export_function("durableText", render)?;
    cx.export_function("durableSnapshot", export_snapshot)?;
    cx.export_function("durableClaim", export_claim)?;
    cx.export_function("durableChangesSince", changes_since)?;
    cx.export_function("durableReceive", receive)?;
    cx.export_function("durableReload", reload)?;
    cx.export_function("durableClose", close)?;
    cx.export_function("durableEdit", edit)
}
