use std::cell::RefCell;

use neon::{
    prelude::*,
    types::{JsBigInt, buffer::TypedArray},
};
use rhapsode::Writer;
use rhapsode::text::coords::{self, LineCol};
use rhapsode::text::{Anchor, Bias, DocumentId, TextDelta, TextLimits};

use crate::{
    convert, error,
    record::{array, record},
};

struct Text {
    owner: RefCell<rhapsode::Text>,
    limits: TextLimits,
}

impl Finalize for Text {}

fn open(mut cx: FunctionContext) -> JsResult<JsBox<Text>> {
    let station = convert::count(&mut cx, 1, "exclusiveStation", u32::MAX as usize)?;
    let max = convert::count(&mut cx, 2, "maxRetained", TextLimits::MAX.max_retained())?;
    let writer = Writer::assume_exclusive(station as u32);
    let limits = TextLimits::MAX.with_max_retained(max);
    let owner = if cx.argument::<JsBoolean>(3)?.value(&mut cx) {
        let snapshot = convert::snapshot(&mut cx, 0, limits)?;
        rhapsode::Text::restore(snapshot, writer, limits).or_else(|e| error::text(&mut cx, e))?
    } else {
        let id = DocumentId(convert::bigint(&mut cx, 0, "document")?);
        rhapsode::Text::new(id, writer, limits)
    };
    Ok(cx.boxed(Text {
        owner: RefCell::new(owner),
        limits,
    }))
}

fn document(mut cx: FunctionContext) -> JsResult<JsBigInt> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let id = handle.owner.borrow().document();
    Ok(JsBigInt::from_u128(&mut cx, id.0))
}

fn length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let len = handle.owner.borrow().len();
    Ok(cx.number(len as f64))
}

fn text(mut cx: FunctionContext) -> JsResult<JsString> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let value = handle.owner.borrow().text();
    Ok(cx.string(value))
}

fn replace(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let start = convert::count(&mut cx, 1, "start", u32::MAX as usize)?;
    let end = convert::count(&mut cx, 2, "end", u32::MAX as usize)?;
    let text = convert::replacement(&mut cx, 3)?;
    let result = handle.owner.borrow_mut().replace(start..end, &text);
    let change = result.or_else(|e| error::text(&mut cx, e))?;
    let frame = change.to_bytes();
    #[cfg(unreported_edits)]
    let frame = frame.and(Err::<Vec<u8>, _>(rhapsode::FrameError::BufferUnavailable));
    cx.try_catch(|cx| convert::encoded(cx, frame))
        .or_else(|_| error::unreported(&mut cx))
}

fn snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let frame = handle.owner.borrow().snapshot().to_bytes();
    convert::encoded(&mut cx, frame)
}

fn claim(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let frame = handle.owner.borrow().claim().to_bytes();
    convert::encoded(&mut cx, frame)
}

fn changes_since(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let claim = convert::claim(&mut cx, 1, handle.limits)?;
    let result = handle.owner.borrow().changes_since(&claim);
    let change = result.or_else(|e| error::text(&mut cx, e))?;
    convert::encoded(&mut cx, change.to_bytes())
}

pub(crate) fn parse_bias(cx: &mut FunctionContext, index: usize) -> NeonResult<Bias> {
    if cx
        .argument_opt(index)
        .is_none_or(|value| value.is_a::<JsUndefined, _>(cx))
    {
        return Ok(Bias::Left);
    }
    let raw = convert::string(cx, index, 5)?;
    match raw.as_str() {
        "left" => Ok(Bias::Left),
        "right" => Ok(Bias::Right),
        _ => cx.throw_range_error("bias must be 'left' or 'right'"),
    }
}

pub(crate) fn parse_anchor(cx: &mut FunctionContext, index: usize) -> NeonResult<Anchor> {
    let view = cx.argument::<JsUint8Array>(index)?;
    let buffer: Handle<JsValue> = view.buffer(cx).upcast();
    if !buffer.is_a::<JsArrayBuffer, _>(cx) {
        return cx.throw_type_error("shared buffers are unsupported");
    }
    Anchor::from_bytes(view.as_slice(cx)).or_else(|e| error::frame(cx, e))
}

pub(crate) fn encode_deltas<'a>(cx: &mut Cx<'a>, deltas: Vec<TextDelta>) -> JsResult<'a, JsArray> {
    cx.try_catch(|cx| {
        let built = array(cx, deltas, |cx, delta| match delta {
            TextDelta::Delete { range } => {
                let kind = cx.string("delete").upcast();
                let start = cx.number(range.start as f64).upcast();
                let end = cx.number(range.end as f64).upcast();
                record(cx, &[("kind", kind), ("start", start), ("end", end)])
            }
            TextDelta::Insert { offset, text } => {
                let kind = cx.string("insert").upcast();
                let offset = cx.number(offset as f64).upcast();
                let text = cx.string(text).upcast();
                record(cx, &[("kind", kind), ("offset", offset), ("text", text)])
            }
        })?;
        #[cfg(unreported_edits)]
        {
            let _ = built;
            return cx.throw_error("injected delta build failure");
        }
        #[cfg(not(unreported_edits))]
        Ok(built)
    })
    .or_else(|_| error::delta_unavailable(cx))
}

pub(crate) fn encode_line_col<'a>(cx: &mut Cx<'a>, lc: LineCol) -> JsResult<'a, JsObject> {
    let line = cx.number(lc.line as f64).upcast();
    let column = cx.number(lc.column as f64).upcast();
    record(cx, &[("line", line), ("column", column)])
}

fn slice(mut cx: FunctionContext) -> JsResult<JsString> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let start = convert::count(&mut cx, 1, "start", u32::MAX as usize)?;
    let end = convert::count(&mut cx, 2, "end", u32::MAX as usize)?;
    let result = handle.owner.borrow().slice(start..end);
    let value = result.or_else(|e| error::text(&mut cx, e))?;
    Ok(cx.string(value))
}

fn anchor_at(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let bias = parse_bias(&mut cx, 2)?;
    let result = handle.owner.borrow().anchor_at(offset, bias);
    let anchor = result.or_else(|e| error::text(&mut cx, e))?;
    JsUint8Array::from_slice(&mut cx, &anchor.to_bytes())
}

fn resolve_anchor(mut cx: FunctionContext) -> JsResult<JsValue> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let anchor = parse_anchor(&mut cx, 1)?;
    let result = handle.owner.borrow().resolve_anchor(anchor);
    let resolved = result.or_else(|e| error::text(&mut cx, e))?;
    Ok(match resolved {
        Some(offset) => cx.number(offset as f64).upcast(),
        None => cx.null().upcast(),
    })
}

fn compact_snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let next_document = DocumentId(convert::bigint(&mut cx, 1, "nextDocument")?);
    let seed_station = convert::count(&mut cx, 2, "seedStation", u32::MAX as usize)? as u32;
    let limits = if cx
        .argument_opt(3)
        .is_some_and(|value| !value.is_a::<JsUndefined, _>(&mut cx))
    {
        let max = convert::count(&mut cx, 3, "maxRetained", TextLimits::MAX.max_retained())?;
        TextLimits::MAX.with_max_retained(max)
    } else {
        handle.limits
    };
    let result = handle
        .owner
        .borrow()
        .compact_snapshot(next_document, seed_station, limits);
    let compacted = result.or_else(|e| error::text(&mut cx, e))?;
    convert::encoded(&mut cx, compacted.to_bytes())
}

fn utf16_length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let len = coords::utf16_len(&*handle.owner.borrow());
    Ok(cx.number(len as f64))
}

fn utf8_length(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let len = coords::utf8_len(&*handle.owner.borrow());
    Ok(cx.number(len as f64))
}

fn line_count(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let len = coords::line_count(&*handle.owner.borrow());
    Ok(cx.number(len as f64))
}

fn scalar_to_utf16(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let result = coords::scalar_to_utf16(&*handle.owner.borrow(), offset);
    let out = result.or_else(|e| error::coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn utf16_to_scalar(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let result = coords::utf16_to_scalar(&*handle.owner.borrow(), offset);
    let out = result.or_else(|e| error::coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn scalar_to_utf8(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let result = coords::scalar_to_utf8(&*handle.owner.borrow(), offset);
    let out = result.or_else(|e| error::coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn utf8_to_scalar(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let result = coords::utf8_to_scalar(&*handle.owner.borrow(), offset);
    let out = result.or_else(|e| error::coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn offset_to_line_col(mut cx: FunctionContext) -> JsResult<JsObject> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let offset = convert::count(&mut cx, 1, "offset", u32::MAX as usize)?;
    let result = coords::offset_to_line_col(&*handle.owner.borrow(), offset);
    let lc = result.or_else(|e| error::coord(&mut cx, e))?;
    encode_line_col(&mut cx, lc)
}

fn line_col_to_offset(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let line = convert::count(&mut cx, 1, "line", u32::MAX as usize)?;
    let column = convert::count(&mut cx, 2, "column", u32::MAX as usize)?;
    let result = coords::line_col_to_offset(&*handle.owner.borrow(), LineCol { line, column });
    let out = result.or_else(|e| error::coord(&mut cx, e))?;
    Ok(cx.number(out as f64))
}

fn receive(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let change = convert::change(&mut cx, 1, handle.limits)?;
    let result = handle.owner.borrow_mut().receive(&change);
    let received = result.or_else(|e| error::text(&mut cx, e))?;
    Ok(cx.boolean(received))
}

fn receive_delta(mut cx: FunctionContext) -> JsResult<JsArray> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let change = convert::change(&mut cx, 1, handle.limits)?;
    let result = handle.owner.borrow_mut().receive_delta(&change);
    let deltas = result.or_else(|e| error::text(&mut cx, e))?;
    encode_deltas(&mut cx, deltas)
}

pub fn export(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("openText", open)?;
    cx.export_function("document", document)?;
    cx.export_function("length", length)?;
    cx.export_function("text", text)?;
    cx.export_function("textSlice", slice)?;
    cx.export_function("textAnchorAt", anchor_at)?;
    cx.export_function("textResolveAnchor", resolve_anchor)?;
    cx.export_function("textCompactSnapshot", compact_snapshot)?;
    cx.export_function("textUtf16Length", utf16_length)?;
    cx.export_function("textUtf8Length", utf8_length)?;
    cx.export_function("textLineCount", line_count)?;
    cx.export_function("textScalarToUtf16", scalar_to_utf16)?;
    cx.export_function("textUtf16ToScalar", utf16_to_scalar)?;
    cx.export_function("textScalarToUtf8", scalar_to_utf8)?;
    cx.export_function("textUtf8ToScalar", utf8_to_scalar)?;
    cx.export_function("textOffsetToLineCol", offset_to_line_col)?;
    cx.export_function("textLineColToOffset", line_col_to_offset)?;
    cx.export_function("replace", replace)?;
    cx.export_function("textSnapshot", snapshot)?;
    cx.export_function("textClaim", claim)?;
    cx.export_function("textChangesSince", changes_since)?;
    cx.export_function("textReceive", receive)?;
    cx.export_function("textReceiveDelta", receive_delta)
}
