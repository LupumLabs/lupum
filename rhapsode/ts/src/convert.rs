//! Argument validation and lossless receipt conversion.

use std::rc::Rc;

use neon::{
    prelude::*,
    types::{JsBigInt, JsFloat64Array, buffer::TypedArray},
};
use rhapsode::FrameError;
use rhapsode::collections::{CollectionLimits, FrameLimits};
use rhapsode::domain::{Dot, Scope};
use rhapsode::text::TextLimits;

use crate::record::record;

pub type Bytes = Rc<[u8]>;

pub fn count(cx: &mut FunctionContext, index: usize, field: &str, max: usize) -> NeonResult<usize> {
    let n = cx.argument::<JsNumber>(index)?.value(cx);
    if n.fract() != 0.0 || !(0.0..=max as f64).contains(&n) {
        return cx.throw_range_error(format!("{field} must be an integer between 0 and {max}"));
    }
    Ok(n as usize)
}

pub fn given_scope(cx: &mut FunctionContext, index: usize) -> NeonResult<Scope> {
    Ok(Scope {
        object: bigint(cx, index, "object")?,
        domain: bigint(cx, index + 1, "domain")?,
        generation: cx
            .argument::<JsBigInt>(index + 2)?
            .to_u64(cx)
            .or_else(|_| cx.throw_range_error("generation must fit u64"))?,
    })
}

/// The ceilings in the order of their arguments, each with the most that a caller may give. Keys
/// and versions are never more than live bindings.
fn ceilings(limits: &mut CollectionLimits) -> [(&'static str, &mut usize, usize); 5] {
    let most = FrameLimits::default();
    [
        ("maxLive", &mut limits.max_live, most.max_live),
        ("maxStations", &mut limits.max_stations, most.max_stations),
        ("maxRuns", &mut limits.max_runs, most.max_runs),
        ("maxKeys", &mut limits.max_keys, most.max_live),
        ("maxVersions", &mut limits.max_versions, most.max_live),
    ]
}

/// Replaces the ceilings that are given.
pub fn limits(
    cx: &mut FunctionContext,
    index: usize,
    mut held: CollectionLimits,
) -> NeonResult<CollectionLimits> {
    for (index, (name, ceiling, most)) in (index..).zip(ceilings(&mut held)) {
        if !cx.argument::<JsValue>(index)?.is_a::<JsUndefined, _>(cx) {
            *ceiling = count(cx, index, name, most)?;
        }
    }
    Ok(held)
}

/// The ceilings held, in the order in which `limits` takes them.
pub fn held_limits<'a>(
    cx: &mut Cx<'a>,
    mut held: CollectionLimits,
) -> JsResult<'a, JsFloat64Array> {
    let held = ceilings(&mut held).map(|(_, ceiling, _)| *ceiling as f64);
    JsFloat64Array::from_slice(cx, &held)
}

fn bytes<'a>(cx: &'a mut Cx, view: Handle<JsUint8Array>, max: usize) -> NeonResult<&'a [u8]> {
    let buffer: Handle<JsValue> = view.buffer(cx).upcast();
    if !buffer.is_a::<JsArrayBuffer, _>(cx) {
        return cx.throw_type_error("shared buffers are unsupported");
    }
    if view.len(cx) > max {
        return cx.throw_range_error(format!("expected at most {max} bytes"));
    }
    Ok(view.as_slice(cx))
}

/// What a frame says it is.
pub fn peek(mut cx: FunctionContext) -> JsResult<JsObject> {
    let view = cx.argument::<JsUint8Array>(0)?;
    let header = rhapsode::peek(bytes(&mut cx, view, usize::MAX)?);
    let header = header.or_else(|e| crate::error::frame(&mut cx, e))?;
    let family = cx.string(header.family.name()).upcast();
    let kind = cx.string(header.kind.name()).upcast();
    let scope = scope(&mut cx, header.scope)?.upcast();
    record(
        &mut cx,
        &[("family", family), ("kind", kind), ("scope", scope)],
    )
}

pub fn item(cx: &mut Cx, view: Handle<JsUint8Array>) -> NeonResult<Bytes> {
    bytes(cx, view, FrameLimits::default().max_item_bytes).map(Bytes::from)
}

/// Reads a frame of a collection.
pub fn decode<T>(
    cx: &mut FunctionContext,
    index: usize,
    parse: impl FnOnce(&[u8], FrameLimits) -> Result<T, FrameError>,
) -> NeonResult<T> {
    let bounds = FrameLimits::default();
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, bounds.max_bytes())?;
    parse(frame, bounds).or_else(|e| crate::error::frame(cx, e))
}

pub fn scope<'a>(cx: &mut Cx<'a>, id: Scope) -> JsResult<'a, JsObject> {
    let object = JsBigInt::from_u128(cx, id.object).upcast();
    let domain = JsBigInt::from_u128(cx, id.domain).upcast();
    let generation = JsBigInt::from_u64(cx, id.generation).upcast();
    record(
        cx,
        &[
            ("object", object),
            ("domain", domain),
            ("generation", generation),
        ],
    )
}

/// A dot within the scope of its replica.
pub fn element<'a>(cx: &mut Cx<'a>, id: Scope, dot: Dot) -> JsResult<'a, JsObject> {
    let scope = scope(cx, id)?.upcast();
    let station = cx.number(dot.station()).upcast();
    let counter = JsBigInt::from_u64(cx, dot.counter()).upcast();
    record(
        cx,
        &[("scope", scope), ("station", station), ("counter", counter)],
    )
}

pub fn bigint(cx: &mut FunctionContext, index: usize, field: &str) -> NeonResult<u128> {
    cx.argument::<JsBigInt>(index)?
        .to_u128(cx)
        .or_else(|_| cx.throw_range_error(format!("{field} must fit u128")))
}

// Neon’s UTF-8 conversion replaces lone surrogates. Reject them before
// assigning any identities or persisting an operation for exact replay.
pub fn string(cx: &mut FunctionContext, index: usize, max_units: usize) -> NeonResult<String> {
    let value = cx.argument::<JsString>(index)?;
    if value.size_utf16(cx) > max_units {
        return cx.throw_range_error(format!("expected at most {max_units} UTF-16 code units"));
    }
    String::from_utf16(&value.to_utf16(cx))
        .or_else(|_| cx.throw_type_error("unpaired UTF-16 surrogate"))
}

pub fn replacement(cx: &mut FunctionContext, index: usize) -> NeonResult<String> {
    let max = TextLimits::MAX.max_retained();
    let text = string(cx, index, 2 * max)?;
    if text.chars().nth(max).is_some() {
        return cx.throw_range_error("replacement exceeds 1,000,000 characters");
    }
    Ok(text)
}

pub fn snapshot(
    cx: &mut FunctionContext,
    index: usize,
    limits: TextLimits,
) -> NeonResult<rhapsode::text::Snapshot> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, TextLimits::MAX.max_bytes())?;
    rhapsode::text::Snapshot::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn change(
    cx: &mut FunctionContext,
    index: usize,
    limits: TextLimits,
) -> NeonResult<rhapsode::text::Change> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, TextLimits::MAX.max_bytes())?;
    rhapsode::text::Change::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn claim(
    cx: &mut FunctionContext,
    index: usize,
    limits: TextLimits,
) -> NeonResult<rhapsode::text::Claim> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, TextLimits::MAX.max_claim_bytes())?;
    rhapsode::text::Claim::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn encoded<'a>(
    cx: &mut Cx<'a>,
    frame: Result<Vec<u8>, FrameError>,
) -> JsResult<'a, JsUint8Array> {
    let bytes = frame.or_else(|e| crate::error::frame(cx, e))?;
    JsUint8Array::from_slice(cx, &bytes)
}
