//! Synchronous Node-API owners. Parse inputs before borrowing a replica and
//! release every borrow before constructing JavaScript output.

use std::cell::RefCell;

use neon::prelude::*;
use rhapsody::{
    Applied, Identity, Limits, MultiValueRegister, ObservedSet, RegisterEdit, SetEdit, SyncMode,
    SyncResponse, Writer,
    wire::{self, WireError},
};

mod convert;
#[cfg(unix)]
mod durable;
mod error;
mod read;
mod text;

use convert::{Bytes, MAX_BATCH, count, decode, item, limits, scope, sync_limits};

type Register = MultiValueRegister<Bytes>;
type Set = ObservedSet<Bytes>;

enum Replica {
    Register(RefCell<Register>),
    Set(RefCell<Set>),
}

impl Finalize for Replica {}
type Owner = JsBox<Replica>;

impl Replica {
    fn limits(&self) -> Limits {
        match self {
            Self::Register(r) => r.borrow().limits(),
            Self::Set(s) => s.borrow().limits(),
        }
    }

    fn identity(&self) -> Identity {
        match self {
            Self::Register(r) => r.borrow().identity(),
            Self::Set(s) => s.borrow().identity(),
        }
    }
}

fn authority(cx: &mut FunctionContext, index: usize) -> NeonResult<(Writer, Limits)> {
    let station = count(cx, index, "exclusiveStation", u32::MAX as usize)?;
    Ok((
        Writer::assume_exclusive(station as u32),
        limits(cx, index + 1)?,
    ))
}

fn register(mut cx: FunctionContext) -> JsResult<Owner> {
    let id = convert::identity(&mut cx)?;
    let (writer, limits) = authority(&mut cx, 3)?;
    Ok(cx.boxed(Replica::Register(RefCell::new(Register::new(
        id, writer, limits,
    )))))
}

fn set(mut cx: FunctionContext) -> JsResult<Owner> {
    let id = convert::identity(&mut cx)?;
    let (writer, limits) = authority(&mut cx, 3)?;
    Ok(cx.boxed(Replica::Set(RefCell::new(Set::new(id, writer, limits)))))
}

fn resume_register(mut cx: FunctionContext) -> JsResult<Owner> {
    let (writer, limits) = authority(&mut cx, 1)?;
    let snapshot = decode(&mut cx, 0, limits, wire::decode_register_snapshot)?;
    let r = Register::resume(snapshot, writer, limits).or_else(|e| error::domain(&mut cx, e))?;
    Ok(cx.boxed(Replica::Register(RefCell::new(r))))
}

fn resume_set(mut cx: FunctionContext) -> JsResult<Owner> {
    let (writer, limits) = authority(&mut cx, 1)?;
    let snapshot = decode(&mut cx, 0, limits, wire::decode_set_snapshot)?;
    let s = Set::resume(snapshot, writer, limits).or_else(|e| error::domain(&mut cx, e))?;
    Ok(cx.boxed(Replica::Set(RefCell::new(s))))
}

fn identity(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let id = owner.identity();
    scope(&mut cx, id)
}

fn set_limits(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    let next = limits(&mut cx, 1)?;
    let result = match &**owner {
        Replica::Register(r) => r.borrow_mut().set_limits(next),
        Replica::Set(s) => s.borrow_mut().set_limits(next),
    };
    result.or_else(|e| error::domain(&mut cx, e))?;
    Ok(cx.undefined())
}

fn encoded<'a>(cx: &mut Cx<'a>, frame: Result<Vec<u8>, WireError>) -> JsResult<'a, JsUint8Array> {
    let bytes = frame.or_else(|e| error::wire(cx, e))?;
    JsUint8Array::from_slice(cx, &bytes)
}

// Stage on a private copy of this writer's current record. No other writer
// handle escapes. Only publish after the encoded change and counters fit.
fn finish<'a, C>(
    cx: &mut FunctionContext<'a>,
    result: Result<Applied<C>, rhapsody::Error>,
    encode: fn(&C) -> Result<Vec<u8>, WireError>,
) -> JsResult<'a, JsUint8Array> {
    use neon::types::buffer::TypedArray;

    let applied = result.or_else(|e| error::domain(cx, e))?;
    let change = encoded(cx, encode(applied.change()))?;
    let mut counters = cx.argument::<JsBigUint64Array>(3)?;
    let buffer: Handle<JsValue> = counters.buffer(cx).upcast();
    if !buffer.is_a::<JsArrayBuffer, _>(cx) || counters.len(cx) != applied.events().len() {
        return cx.throw_type_error("invalid receipt buffer");
    }
    for (counter, event) in counters.as_mut_slice(cx).iter_mut().zip(applied.events()) {
        *counter = event.counter();
    }
    Ok(change)
}

fn batch(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let edits = cx.argument::<JsArray>(1)?;
    let max = count(&mut cx, 2, "maxOperations", MAX_BATCH)?;
    let len = edits.len(&mut cx);
    if len as usize > max {
        return error::domain(
            &mut cx,
            rhapsody::Error::LimitExceeded {
                resource: rhapsody::Resource::BatchOperations,
                limit: max,
                required: len.into(),
            },
        );
    }
    match &**owner {
        Replica::Register(r) => {
            let mut parsed = Vec::with_capacity(len as usize);
            for i in 0..len {
                let value: Handle<JsValue> = edits.get(&mut cx, i)?;
                parsed.push(if value.is_a::<JsNull, _>(&mut cx) {
                    RegisterEdit::Clear
                } else {
                    let view = value.downcast_or_throw::<JsUint8Array, _>(&mut cx)?;
                    RegisterEdit::Assign(item(&mut cx, view)?)
                });
            }
            let draft = {
                let current = r.borrow();
                Register::resume(
                    current.snapshot(),
                    Writer::assume_exclusive(current.writer_station()),
                    current.limits(),
                )
            };
            let mut draft = draft.or_else(|e| error::domain(&mut cx, e))?;
            let result = draft.apply_batch(parsed, max);
            let change = finish(&mut cx, result, wire::encode_register_change)?;
            *r.borrow_mut() = draft;
            Ok(change)
        }
        Replica::Set(s) => {
            let mut parsed = Vec::with_capacity(len as usize);
            for i in 0..len {
                let pair: Handle<JsArray> = edits.get(&mut cx, i)?;
                let insert: Handle<JsBoolean> = pair.get(&mut cx, 0)?;
                let view: Handle<JsUint8Array> = pair.get(&mut cx, 1)?;
                let key = item(&mut cx, view)?;
                parsed.push(if insert.value(&mut cx) {
                    SetEdit::Insert(key)
                } else {
                    SetEdit::Remove(key)
                });
            }
            let draft = {
                let current = s.borrow();
                Set::resume(
                    current.snapshot(),
                    Writer::assume_exclusive(current.writer_station()),
                    current.limits(),
                )
            };
            let mut draft = draft.or_else(|e| error::domain(&mut cx, e))?;
            let result = draft.apply_batch(parsed, max);
            let change = finish(&mut cx, result, wire::encode_set_change)?;
            *s.borrow_mut() = draft;
            Ok(change)
        }
    }
}

fn snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = match &**owner {
        Replica::Register(r) => wire::encode_register_snapshot(&r.borrow().snapshot()),
        Replica::Set(s) => wire::encode_set_snapshot(&s.borrow().snapshot()),
    };
    encoded(&mut cx, frame)
}

fn claim(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = match &**owner {
        Replica::Register(r) => wire::encode_register_claim(&r.borrow().claim()),
        Replica::Set(s) => wire::encode_set_claim(&s.borrow().claim()),
    };
    encoded(&mut cx, frame)
}

fn response<'a, C>(
    cx: &mut Cx<'a>,
    result: Result<SyncResponse<C>, rhapsody::Error>,
    encode: fn(&C) -> Result<Vec<u8>, WireError>,
) -> JsResult<'a, JsObject> {
    let reply = result.or_else(|e| error::domain(cx, e))?;
    let change = encoded(cx, encode(reply.change()))?;
    let out = cx.empty_object();
    let mode = match reply.mode() {
        SyncMode::Delta => "delta",
        SyncMode::FullState => "fullState",
        _ => "unknown",
    };
    out.prop(cx, "mode").set(mode)?;
    out.set(cx, "change", change)?;
    Ok(out)
}

fn changes_since(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let sync = sync_limits(&mut cx)?;
    let limits = owner.limits();
    match &**owner {
        Replica::Register(r) => {
            let claim = decode(&mut cx, 1, limits, wire::decode_register_claim)?;
            let result = r.borrow().changes_since(&claim, sync);
            response(&mut cx, result, wire::encode_register_change)
        }
        Replica::Set(s) => {
            let claim = decode(&mut cx, 1, limits, wire::decode_set_claim)?;
            let result = s.borrow().changes_since(&claim, sync);
            response(&mut cx, result, wire::encode_set_change)
        }
    }
}

fn receive(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let owner = cx.argument::<Owner>(0)?;
    let limits = owner.limits();
    let result = match &**owner {
        Replica::Register(r) => {
            let change = decode(&mut cx, 1, limits, convert::register_input)?;
            r.borrow_mut().receive(&change)
        }
        Replica::Set(s) => {
            let change = decode(&mut cx, 1, limits, convert::set_input)?;
            s.borrow_mut().receive(&change)
        }
    };
    let receipt = result.or_else(|e| error::domain(&mut cx, e))?;
    Ok(cx.boolean(receipt.changed()))
}

#[neon::main]
fn main(mut cx: ModuleContext) -> NeonResult<()> {
    cx.export_function("register", register)?;
    cx.export_function("set", set)?;
    cx.export_function("resumeRegister", resume_register)?;
    cx.export_function("resumeSet", resume_set)?;
    cx.export_function("identity", identity)?;
    cx.export_function("setLimits", set_limits)?;
    cx.export_function("batch", batch)?;
    cx.export_function("snapshot", snapshot)?;
    cx.export_function("claim", claim)?;
    cx.export_function("changesSince", changes_since)?;
    cx.export_function("receive", receive)?;
    read::export(&mut cx)?;
    #[cfg(unix)]
    durable::export(&mut cx)?;
    text::export(&mut cx)
}
