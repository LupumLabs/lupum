//! Synchronous Unix checkpoint writers. The handle owns the manifest, journal
//! and open store until close or finalization.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::path::Path;

use neon::{prelude::*, types::JsBigInt};
use rhapsode::Writer;
use rhapsode::durable::{
    DurableError, FileStore, Manifest, ManifestError, OperationId, Receipt, ViewVersion,
};
use rhapsode::text::coords::{self, LineCol};
use rhapsode::text::{DocumentId, TextError, TextLimits};

use crate::convert::{bigint, change, claim, count, encoded, replacement, snapshot, string};
use crate::error::{coded, coord, frame, text};
use crate::record::record;
use crate::text::{encode_deltas, encode_line_col, parse_anchor, parse_bias};

type CheckpointWriter = rhapsode::DurableText<FileStore>;
type Failure = DurableError<io::Error>;
type Owner = JsBox<DurableText>;

// Covers two maximum snapshots, the manifest and a full decision journal.
const MAX_CHECKPOINT_BYTES: usize = 256 << 20;

struct DurableText {
    writer: RefCell<Option<CheckpointWriter>>,
    limits: TextLimits,
}

impl Finalize for DurableText {}

impl DurableText {
    // Nothing inside the borrow needs a JavaScript context, including errors.
    fn with<T>(&self, cx: &mut Cx, f: impl FnOnce(&mut CheckpointWriter) -> T) -> NeonResult<T> {
        let result = self.writer.borrow_mut().as_mut().map(f);
        match result {
            Some(value) => Ok(value),
            None => coded(cx, "Closed", "durable writer is closed"),
        }
    }
}

fn manifest_error<T>(cx: &mut Cx, error: ManifestError) -> NeonResult<T> {
    match error {
        ManifestError::LimitExceeded { limit, required } => {
            text(cx, TextError::LimitExceeded { limit, required })
        }
        ManifestError::Encoding(error) => frame(cx, error),
        error => coded(cx, error.code(), &error.to_string()),
    }
}

fn failure<T>(cx: &mut Cx, error: Failure) -> NeonResult<T> {
    match error {
        Failure::Edit(error) => text(cx, error),
        Failure::Codec(error) => frame(cx, error),
        // Display includes only the outer store refusal. An I/O source may
        // contain a path and must never be attached to the JavaScript error.
        error => coded(cx, error.code(), &error.to_string()),
    }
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
                return cx.throw_type_error("expected the entries of a Map");
            }
            Ok((
                quota_number(&mut cx, pair, 0)?,
                quota_number(&mut cx, pair, 1)?,
            ))
        })?;
        quotas.insert(station, quota);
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
    let limits = TextLimits::MAX.with_max_retained(count(
        &mut cx,
        5,
        "maxRetained",
        TextLimits::MAX.max_retained(),
    )?);
    let operations = count(&mut cx, 6, "operationLimit", u32::MAX as usize)? as u32;
    let quotas = quotas(&mut cx)?;
    let manifest = if cx
        .argument_opt(8)
        .is_some_and(|v| !v.is_a::<JsUndefined, _>(&mut cx))
    {
        let base = snapshot(&mut cx, 8, limits)?;
        if base.document() != document {
            let mismatch = TextError::DocumentMismatch {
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
        return failure(&mut cx, Failure::NotEnrolled(station));
    }
    let store = FileStore::open(Path::new(&directory), max_bytes)
        .or_else(|_| coded(&mut cx, "OpenFailed", "cannot open checkpoint store"))?;
    let assignment = Writer::assume_exclusive(station);
    let writer = if create {
        CheckpointWriter::create(manifest, assignment, store)
    } else {
        CheckpointWriter::open(manifest, assignment, store)
    }
    .or_else(|error| failure(&mut cx, error.into_parts().0))?;
    Ok(cx.boxed(DurableText {
        writer: RefCell::new(Some(writer)),
        limits,
    }))
}

fn length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let len = owner.with(&mut cx, |writer| writer.len())?;
    Ok(cx.number(len as f64))
}

fn next_operation(mut cx: FunctionContext) -> JsResult<JsValue> {
    let owner = cx.argument::<Owner>(0)?;
    let next = owner.with(&mut cx, |writer| writer.next_operation())?;
    Ok(match next {
        Some(next) => cx.number(next.get()).upcast(),
        None => cx.null().upcast(),
    })
}

fn view(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let version = owner.with(&mut cx, |writer| writer.view_version())?;
    let document = JsBigInt::from_u128(&mut cx, version.document.0).upcast();
    let station = cx.number(version.station).upcast();
    let revision = JsBigInt::from_u64(&mut cx, version.revision).upcast();
    record(
        &mut cx,
        &[
            ("document", document),
            ("station", station),
            ("revision", revision),
        ],
    )
}

fn render(mut cx: FunctionContext) -> JsResult<JsString> {
    let owner = cx.argument::<Owner>(0)?;
    let value = owner.with(&mut cx, |writer| writer.text())?;
    Ok(cx.string(value))
}

fn slice(mut cx: FunctionContext) -> JsResult<JsString> {
    let owner = cx.argument::<Owner>(0)?;
    let start = count(&mut cx, 1, "start", u32::MAX as usize)?;
    let end = count(&mut cx, 2, "end", u32::MAX as usize)?;
    let value = owner
        .with(&mut cx, |writer| writer.slice(start..end))?
        .or_else(|e| text(&mut cx, e))?;
    Ok(cx.string(value))
}

fn anchor_at(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let bias = parse_bias(&mut cx, 2)?;
    let anchor = owner
        .with(&mut cx, |writer| writer.anchor_at(offset, bias))?
        .or_else(|e| text(&mut cx, e))?;
    JsUint8Array::from_slice(&mut cx, &anchor.to_bytes())
}

fn resolve_anchor(mut cx: FunctionContext) -> JsResult<JsValue> {
    let owner = cx.argument::<Owner>(0)?;
    let anchor = parse_anchor(&mut cx, 1)?;
    let resolved = owner
        .with(&mut cx, |writer| writer.resolve_anchor(anchor))?
        .or_else(|e| text(&mut cx, e))?;
    Ok(match resolved {
        Some(offset) => cx.number(offset as f64).upcast(),
        None => cx.null().upcast(),
    })
}

fn compact_snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let next_document = DocumentId(bigint(&mut cx, 1, "nextDocument")?);
    let seed_station = count(&mut cx, 2, "seedStation", u32::MAX as usize)? as u32;
    let limits = if cx
        .argument_opt(3)
        .is_some_and(|value| !value.is_a::<JsUndefined, _>(&mut cx))
    {
        let max = count(&mut cx, 3, "maxRetained", TextLimits::MAX.max_retained())?;
        TextLimits::MAX.with_max_retained(max)
    } else {
        owner.limits
    };
    let compacted = owner
        .with(&mut cx, |writer| {
            writer.compact_snapshot(next_document, seed_station, limits)
        })?
        .or_else(|e| text(&mut cx, e))?;
    encoded(&mut cx, compacted.to_bytes())
}

fn utf16_length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let len = owner.with(&mut cx, |writer| coords::utf16_len(&*writer))?;
    Ok(cx.number(len as f64))
}

fn utf8_length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let len = owner.with(&mut cx, |writer| coords::utf8_len(&*writer))?;
    Ok(cx.number(len as f64))
}

fn line_count(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let len = owner.with(&mut cx, |writer| coords::line_count(&*writer))?;
    Ok(cx.number(len as f64))
}

fn scalar_to_utf16(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let out = owner
        .with(&mut cx, |writer| coords::scalar_to_utf16(&*writer, offset))?
        .or_else(|e| coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn utf16_to_scalar(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let out = owner
        .with(&mut cx, |writer| coords::utf16_to_scalar(&*writer, offset))?
        .or_else(|e| coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn scalar_to_utf8(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let out = owner
        .with(&mut cx, |writer| coords::scalar_to_utf8(&*writer, offset))?
        .or_else(|e| coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn utf8_to_scalar(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let out = owner
        .with(&mut cx, |writer| coords::utf8_to_scalar(&*writer, offset))?
        .or_else(|e| coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn offset_to_line_col(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let offset = count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let lc = owner
        .with(&mut cx, |writer| {
            coords::offset_to_line_col(&*writer, offset)
        })?
        .or_else(|e| coord(&mut cx, e))?;
    encode_line_col(&mut cx, lc)
}

fn line_col_to_offset(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let line = count(&mut cx, 1, "line", u32::MAX as usize)?;
    let column = count(&mut cx, 2, "column", u32::MAX as usize)?;
    let out = owner
        .with(&mut cx, |writer| {
            coords::line_col_to_offset(&*writer, LineCol { line, column })
        })?
        .or_else(|e| coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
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

fn receive(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let owner = cx.argument::<Owner>(0)?;
    let change = change(&mut cx, 1, owner.limits)?;
    let received = owner
        .with(&mut cx, |writer| writer.receive(&change))?
        .or_else(|error| failure(&mut cx, error))?;
    Ok(cx.boolean(received))
}

fn receive_delta(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let change = change(&mut cx, 1, owner.limits)?;
    let deltas = owner
        .with(&mut cx, |writer| writer.receive_delta(&change))?
        .or_else(|error| failure(&mut cx, error))?;
    encode_deltas(&mut cx, deltas)
}

fn reload(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    owner
        .with(&mut cx, CheckpointWriter::reload)?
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
    cx.export_function("durableLength", length)?;
    cx.export_function("durableNextOperation", next_operation)?;
    cx.export_function("durableView", view)?;
    cx.export_function("durableText", render)?;
    cx.export_function("durableSlice", slice)?;
    cx.export_function("durableAnchorAt", anchor_at)?;
    cx.export_function("durableResolveAnchor", resolve_anchor)?;
    cx.export_function("durableCompactSnapshot", compact_snapshot)?;
    cx.export_function("durableUtf16Length", utf16_length)?;
    cx.export_function("durableUtf8Length", utf8_length)?;
    cx.export_function("durableLineCount", line_count)?;
    cx.export_function("durableScalarToUtf16", scalar_to_utf16)?;
    cx.export_function("durableUtf16ToScalar", utf16_to_scalar)?;
    cx.export_function("durableScalarToUtf8", scalar_to_utf8)?;
    cx.export_function("durableUtf8ToScalar", utf8_to_scalar)?;
    cx.export_function("durableOffsetToLineCol", offset_to_line_col)?;
    cx.export_function("durableLineColToOffset", line_col_to_offset)?;
    cx.export_function("durableSnapshot", export_snapshot)?;
    cx.export_function("durableClaim", export_claim)?;
    cx.export_function("durableChangesSince", changes_since)?;
    cx.export_function("durableReceive", receive)?;
    cx.export_function("durableReceiveDelta", receive_delta)?;
    cx.export_function("durableReload", reload)?;
    cx.export_function("durableClose", close)?;
    cx.export_function("durableEdit", edit)
}
