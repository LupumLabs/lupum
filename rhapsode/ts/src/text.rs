use std::cell::RefCell;

use neon::{prelude::*, types::JsBigInt};
use rhapsode::{DocumentId, FrameError, Limits, Rhapsode, Update, Writer};

use crate::{convert, error};

struct Text {
    owner: RefCell<Rhapsode>,
    limits: Limits,
}

impl Finalize for Text {}

fn open(mut cx: FunctionContext) -> JsResult<JsBox<Text>> {
    let station = convert::count(&mut cx, 1, "exclusiveStation", u32::MAX as usize)?;
    let max = convert::count(&mut cx, 2, "maxRetained", Limits::MAX_RETAINED)?;
    let writer = Writer::assume_exclusive(station as u32);
    let limits = Limits::at_most(max);
    let owner = if cx.argument::<JsBoolean>(3)?.value(&mut cx) {
        let snapshot = convert::snapshot(&mut cx, 0, limits)?;
        Rhapsode::restore(writer, snapshot, limits).or_else(|e| error::text(&mut cx, e))?
    } else {
        let id = DocumentId(convert::bigint(&mut cx, 0, "document")?);
        Rhapsode::new(id, writer, limits)
    };
    Ok(cx.boxed(Text {
        owner: RefCell::new(owner),
        limits,
    }))
}

fn document(mut cx: FunctionContext) -> JsResult<JsBigInt> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let id = handle.owner.borrow().snapshot().document();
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

fn receive(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let handle = cx.argument::<JsBox<Text>>(0)?;
    let update = convert::update(&mut cx, 1, handle.limits)?;
    let result = match update {
        Update::Snapshot(snapshot) => handle.owner.borrow_mut().receive(&snapshot),
        Update::Change(change) => handle.owner.borrow_mut().receive_change(&change),
        _ => return error::frame(&mut cx, FrameError::InvalidFormat),
    };
    result.or_else(|e| error::text(&mut cx, e))?;
    Ok(cx.undefined())
}

pub fn export(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("openText", open)?;
    cx.export_function("document", document)?;
    cx.export_function("length", length)?;
    cx.export_function("text", text)?;
    cx.export_function("replace", replace)?;
    cx.export_function("textSnapshot", snapshot)?;
    cx.export_function("textClaim", claim)?;
    cx.export_function("textChangesSince", changes_since)?;
    cx.export_function("textReceive", receive)
}
