//! Argument validation and lossless receipt conversion.

use std::rc::Rc;

use neon::{
    prelude::*,
    types::{JsBigInt, buffer::TypedArray},
};
use rhapsody::{ElementId, Identity, Limits, SyncLimits, wire::WireLimits};

pub type Bytes = Rc<[u8]>;

pub const MAX_BATCH: usize = 1_024;
const MAX_ITEM: usize = 4_096;
const MAX_LIMITS: Limits = Limits::new(16_384, 4_096, 65_536);
// A saturated store holds at most 64 MiB of payloads. Allow room for
// framing, station rows, sparse contexts and live dots.
const MAX_FRAME: usize = 72 << 20;

pub fn count(cx: &mut FunctionContext, index: usize, field: &str, max: usize) -> NeonResult<usize> {
    let n = cx.argument::<JsNumber>(index)?.value(cx);
    if n.fract() != 0.0 || !(0.0..=max as f64).contains(&n) {
        return cx.throw_range_error(format!("{field} must be an integer between 0 and {max}"));
    }
    Ok(n as usize)
}

pub fn identity(cx: &mut FunctionContext) -> NeonResult<Identity> {
    let object = bigint(cx, 0, "object")?;
    let domain = bigint(cx, 1, "domain")?;
    let generation = cx
        .argument::<JsBigInt>(2)?
        .to_u64(cx)
        .or_else(|_| cx.throw_range_error("generation must fit u64"))?;
    Ok(Identity::new(object, domain, generation))
}

pub fn limits(cx: &mut FunctionContext, i: usize) -> NeonResult<Limits> {
    Ok(Limits::new(
        count(cx, i, "liveBindings", MAX_LIMITS.live_bindings)?,
        count(cx, i + 1, "contextStations", MAX_LIMITS.context_stations)?,
        count(
            cx,
            i + 2,
            "contextExceptions",
            MAX_LIMITS.context_exceptions,
        )?,
    ))
}

pub fn sync_limits(cx: &mut FunctionContext) -> NeonResult<SyncLimits> {
    let visits = count(cx, 2, "deltaDotVisits", 1_048_576)?;
    Ok(SyncLimits::new(visits, limits(cx, 3)?))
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

pub fn item(cx: &mut Cx, view: Handle<JsUint8Array>) -> NeonResult<Bytes> {
    bytes(cx, view, MAX_ITEM).map(Bytes::from)
}

pub fn decode<T>(
    cx: &mut FunctionContext,
    index: usize,
    limits: Limits,
    parse: fn(&[u8], WireLimits) -> Result<T, rhapsody::wire::WireError>,
) -> NeonResult<T> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, MAX_FRAME)?;
    parse(frame, WireLimits::new(MAX_FRAME, MAX_ITEM, limits))
        .or_else(|e| crate::error::wire(cx, e))
}

pub fn scope<'a>(cx: &mut Cx<'a>, id: Identity) -> JsResult<'a, JsObject> {
    let out = cx.empty_object();
    let object = JsBigInt::from_u128(cx, id.object());
    let domain = JsBigInt::from_u128(cx, id.domain());
    let generation = JsBigInt::from_u64(cx, id.generation());
    out.set(cx, "object", object)?;
    out.set(cx, "domain", domain)?;
    out.set(cx, "generation", generation)?;
    Ok(out)
}

pub fn element<'a>(cx: &mut Cx<'a>, id: ElementId) -> JsResult<'a, JsObject> {
    let out = cx.empty_object();
    let identity = scope(cx, id.identity())?;
    let station = cx.number(id.station());
    let counter = JsBigInt::from_u64(cx, id.counter());
    out.set(cx, "identity", identity)?;
    out.set(cx, "station", station)?;
    out.set(cx, "counter", counter)?;
    Ok(out)
}

pub fn events<'a>(cx: &mut Cx<'a>, ids: &[ElementId]) -> JsResult<'a, JsArray> {
    let array = JsArray::new(cx, ids.len());
    for (i, &id) in ids.iter().enumerate() {
        let value = element(cx, id)?;
        array.set(cx, i as u32, value)?;
    }
    Ok(array)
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
    let max = rhapsode::Limits::MAX_RETAINED;
    let text = string(cx, index, 2 * max)?;
    if text.chars().nth(max).is_some() {
        return cx.throw_range_error("replacement exceeds 1,000,000 characters");
    }
    Ok(text)
}

pub fn snapshot(
    cx: &mut FunctionContext,
    index: usize,
    limits: rhapsode::Limits,
) -> NeonResult<rhapsode::Snapshot> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, rhapsode::Snapshot::MAX_BYTES)?;
    rhapsode::Snapshot::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn update(
    cx: &mut FunctionContext,
    index: usize,
    limits: rhapsode::Limits,
) -> NeonResult<rhapsode::Update> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, rhapsode::Update::MAX_BYTES)?;
    rhapsode::Update::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn claim(
    cx: &mut FunctionContext,
    index: usize,
    limits: rhapsode::Limits,
) -> NeonResult<rhapsode::Claim> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let frame = bytes(cx, view, rhapsode::Claim::MAX_BYTES)?;
    rhapsode::Claim::from_bytes(frame, limits).or_else(|e| crate::error::frame(cx, e))
}

pub fn encoded<'a>(
    cx: &mut Cx<'a>,
    frame: Result<Vec<u8>, rhapsode::FrameError>,
) -> JsResult<'a, JsUint8Array> {
    let bytes = frame.or_else(|e| crate::error::frame(cx, e))?;
    JsUint8Array::from_slice(cx, &bytes)
}

// A snapshot can be merged as a full change. Only restore installs it as
// recovery state. Ordinary receive still enforces the local writer frontier.
pub fn register_input(
    frame: &[u8],
    limits: WireLimits,
) -> Result<rhapsody::RegisterChange<Bytes>, rhapsody::wire::WireError> {
    use rhapsody::wire::*;
    match decode_register_change(frame, limits) {
        Err(WireError::WrongKind) => decode_register_snapshot(frame, limits).map(Into::into),
        result => result,
    }
}

pub fn set_input(
    frame: &[u8],
    limits: WireLimits,
) -> Result<rhapsody::SetChange<Bytes>, rhapsody::wire::WireError> {
    use rhapsody::wire::*;
    match decode_set_change(frame, limits) {
        Err(WireError::WrongKind) => decode_set_snapshot(frame, limits).map(Into::into),
        result => result,
    }
}
