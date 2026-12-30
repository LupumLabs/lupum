//! Edits of collections, made whole or not at all.

use std::cell::RefCell;

use neon::{prelude::*, types::buffer::TypedArray};
use rhapsode::collections::{
    Change, CollectionError, Frame, FrameLimits, MapEdit, Prepared, RegisterEdit, SetEdit,
};
use rhapsode::domain::Canonical;

use crate::error::Refusal;
use crate::{Owner, Replica, convert};
use convert::Bytes;

/// Makes all of the edits, or none. Returns the change, and writes the first counter and the number
/// of its events, which follow each other, into the receipt.
pub fn batch(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let receipt = cx.argument::<JsBigUint64Array>(2)?;
    let buffer: Handle<JsValue> = receipt.buffer(&mut cx).upcast();
    if !buffer.is_a::<JsArrayBuffer, _>(&mut cx) || receipt.len(&mut cx) != 2 {
        return cx.throw_type_error("invalid receipt buffer");
    }
    match &**owner {
        Replica::Register(r) => {
            let edits = edits(&mut cx, register)?;
            make(&mut cx, r, receipt, |r| r.prepare(edits))
        }
        Replica::Set(s) => {
            let edits = edits(&mut cx, set)?;
            make(&mut cx, s, receipt, |s| s.prepare(edits))
        }
        Replica::Map(m) => {
            let edits = edits(&mut cx, map)?;
            make(&mut cx, m, receipt, |m| m.prepare(edits))
        }
    }
    .or_else(|refusal| refusal.throw(&mut cx, owner.scope()))
}

// Everything that can fail comes before the commit, and nothing here runs JavaScript.
fn make<'a, T, K: Ord + Clone, R: Canonical, F>(
    cx: &mut Cx<'a>,
    replica: &RefCell<T>,
    mut receipt: Handle<JsBigUint64Array>,
    prepare: impl FnOnce(&mut T) -> Result<Prepared<'_, K, R, F>, CollectionError>,
) -> Result<Handle<'a, JsUint8Array>, Refusal>
where
    Change<R, F>: Frame,
{
    let mut replica = replica.borrow_mut();
    let edit = prepare(&mut replica)?;
    let frame = edit.change().to_bytes(FrameLimits::default());
    #[cfg(unreported_edits)]
    let frame = frame.and(Err::<Vec<u8>, _>(rhapsode::FrameError::BufferUnavailable));
    let change = JsUint8Array::from_slice(cx, &frame?)?;
    let runs = || edit.events().iter().flatten();
    let first = runs().next().map_or(0, |run| run.first().counter());
    let count = runs().map(|run| run.width()).sum();
    receipt.as_mut_slice(cx).copy_from_slice(&[first, count]);
    edit.commit();
    Ok(change)
}

/// Reads arrays of a kind and its operands, which index.ts makes.
fn edits<E>(
    cx: &mut FunctionContext,
    read: fn(&mut Cx, &str, Handle<JsArray>) -> NeonResult<E>,
) -> NeonResult<Vec<E>> {
    let edits = cx.argument::<JsArray>(1)?;
    let all = 0..edits.len(cx);
    all.map(|i| {
        cx.execute_scoped(|mut cx| {
            let edit: Handle<JsArray> = edits.get(&mut cx, i)?;
            let kind: Handle<JsString> = edit.get(&mut cx, 0)?;
            let kind = kind.value(&mut cx);
            read(&mut cx, &kind, edit)
        })
    })
    .collect()
}

fn operand(cx: &mut Cx, edit: Handle<JsArray>, index: u32) -> NeonResult<Bytes> {
    let view: Handle<JsUint8Array> = edit.get(cx, index)?;
    convert::item(cx, view)
}

fn register(cx: &mut Cx, kind: &str, edit: Handle<JsArray>) -> NeonResult<RegisterEdit<Bytes>> {
    match kind {
        "assign" => Ok(RegisterEdit::Assign(operand(cx, edit, 1)?)),
        "clear" => Ok(RegisterEdit::Clear),
        _ => cx.throw_type_error("expected a register assignment or clear"),
    }
}

fn set(cx: &mut Cx, kind: &str, edit: Handle<JsArray>) -> NeonResult<SetEdit<Bytes>> {
    match kind {
        "insert" => Ok(SetEdit::Insert(operand(cx, edit, 1)?)),
        "remove" => Ok(SetEdit::Remove(operand(cx, edit, 1)?)),
        _ => cx.throw_type_error("expected set insert or remove"),
    }
}

fn map(cx: &mut Cx, kind: &str, edit: Handle<JsArray>) -> NeonResult<MapEdit<Bytes, Bytes>> {
    match kind {
        "put" => {
            let (key, value) = (operand(cx, edit, 1)?, operand(cx, edit, 2)?);
            // An entry is one item, and begins with the length of its key.
            let max = FrameLimits::default().max_item_bytes - size_of::<u32>();
            if key.len() + value.len() > max {
                let message = format!("expected at most {max} bytes of key and value");
                return cx.throw_range_error(message);
            }
            Ok(MapEdit::Put(key, value))
        }
        "remove" => Ok(MapEdit::Remove(operand(cx, edit, 1)?)),
        _ => cx.throw_type_error("expected map put or remove"),
    }
}
