//! Synchronous Node-API owners. Parse inputs before borrowing a replica and
//! release every borrow before anything that can run JavaScript.

use std::cell::RefCell;

use neon::prelude::*;
use rhapsode::collections::{
    Change, Claim, CollectionError, CollectionLimits, Frame, FrameLimits, MultiValueRegister,
    ObservedMap, ObservedSet, Snapshot,
};
use rhapsode::domain::{Scope, Writer};

mod convert;
#[cfg(unix)]
mod durable;
mod edit;
mod error;
mod read;
mod record;
mod text;

use convert::{Bytes, count, decode, encoded};

type Register = MultiValueRegister<Bytes>;
type Set = ObservedSet<Bytes>;
type Map = ObservedMap<Bytes, Bytes>;

enum Replica {
    Register(RefCell<Register>),
    Set(RefCell<Set>),
    Map(RefCell<Map>),
}

impl Finalize for Replica {}
type Owner = JsBox<Replica>;

/// Does the same with a replica of any type.
macro_rules! each {
    ($owner:expr, $replica:ident => $do:expr) => {
        match $owner {
            Replica::Register($replica) => $do,
            Replica::Set($replica) => $do,
            Replica::Map($replica) => $do,
        }
    };
}

impl Replica {
    fn scope(&self) -> Scope {
        each!(self, r => r.borrow().scope())
    }

    fn limits(&self) -> CollectionLimits {
        each!(self, r => r.borrow().limits())
    }
}

/// Goes on from a snapshot, or starts empty under a scope.
fn open<T, R, F>(
    cx: &mut FunctionContext,
    new: fn(Scope, Writer, CollectionLimits) -> T,
    restore: fn(Snapshot<R, F>, Writer, CollectionLimits) -> Result<T, CollectionError>,
) -> NeonResult<RefCell<T>>
where
    Snapshot<R, F>: Frame,
{
    let restores = cx.argument::<JsBoolean>(0)?.value(cx);
    let station = count(cx, 1, "exclusiveStation", u32::MAX as usize)?;
    let writer = Writer::assume_exclusive(station as u32);
    let limits = convert::limits(cx, 2, CollectionLimits::default())?;
    let replica = if restores {
        let snapshot = decode(cx, 7, Snapshot::from_bytes)?;
        let id = snapshot.scope();
        restore(snapshot, writer, limits).or_else(|e| error::collection(cx, id, e))?
    } else {
        new(convert::given_scope(cx, 7)?, writer, limits)
    };
    Ok(RefCell::new(replica))
}

fn register(mut cx: FunctionContext) -> JsResult<Owner> {
    let replica = open(&mut cx, Register::new, Register::restore)?;
    Ok(cx.boxed(Replica::Register(replica)))
}

fn set(mut cx: FunctionContext) -> JsResult<Owner> {
    let replica = open(&mut cx, Set::new, Set::restore)?;
    Ok(cx.boxed(Replica::Set(replica)))
}

fn map(mut cx: FunctionContext) -> JsResult<Owner> {
    let replica = open(&mut cx, Map::new, Map::restore)?;
    Ok(cx.boxed(Replica::Map(replica)))
}

fn scope(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    convert::scope(&mut cx, owner.scope())
}

fn limits(mut cx: FunctionContext) -> JsResult<JsFloat64Array> {
    let owner = cx.argument::<Owner>(0)?;
    convert::held_limits(&mut cx, owner.limits())
}

fn set_limits(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let owner = cx.argument::<Owner>(0)?;
    let next = convert::limits(&mut cx, 1, owner.limits())?;
    each!(&**owner, r => r.borrow_mut().set_limits(next))
        .or_else(|e| error::collection(&mut cx, owner.scope(), e))?;
    Ok(cx.undefined())
}

fn snapshot(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = each!(&**owner, r => r.borrow().snapshot().to_bytes(FrameLimits::default()));
    encoded(&mut cx, frame)
}

fn claim(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = each!(&**owner, r => r.borrow().claim().to_bytes(FrameLimits::default()));
    encoded(&mut cx, frame)
}

fn changes_since(mut cx: FunctionContext) -> JsResult<JsUint8Array> {
    let owner = cx.argument::<Owner>(0)?;
    let frame = each!(&**owner, r => {
        let claim = decode(&mut cx, 1, Claim::from_bytes)?;
        let change = r.borrow().changes_since(&claim);
        change
            .or_else(|e| error::collection(&mut cx, owner.scope(), e))?
            .to_bytes(FrameLimits::default())
    });
    encoded(&mut cx, frame)
}

fn receive(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let owner = cx.argument::<Owner>(0)?;
    let result = each!(&**owner, r => {
        let change = decode(&mut cx, 1, Change::from_bytes)?;
        r.borrow_mut().receive(&change)
    });
    let received = result.or_else(|e| error::collection(&mut cx, owner.scope(), e))?;
    Ok(cx.boolean(received))
}

fn set_receive_delta(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let scope = owner.scope();
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected ObservedSet");
    };
    let change = decode(&mut cx, 1, Change::from_bytes)?;
    let result = s.borrow_mut().receive_delta(&change);
    let delta = result.or_else(|e| error::collection(&mut cx, scope, e))?;
    cx.try_catch(|cx| {
        let added = record::array(cx, delta.added, |cx, key| {
            JsUint8Array::from_slice(cx, &key)
        })?
        .upcast();
        let removed = record::array(cx, delta.removed, |cx, key| {
            JsUint8Array::from_slice(cx, &key)
        })?
        .upcast();
        let out = record::record(cx, &[("added", added), ("removed", removed)])?;
        #[cfg(unreported_edits)]
        {
            let _ = out;
            return cx.throw_error("injected delta build failure");
        }
        #[cfg(not(unreported_edits))]
        Ok(out)
    })
    .or_else(|_| error::delta_unavailable(&mut cx))
}

fn map_receive_delta(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let scope = owner.scope();
    let Replica::Map(m) = &**owner else {
        return cx.throw_type_error("expected ObservedMap");
    };
    let change = decode(&mut cx, 1, Change::from_bytes)?;
    let result = m.borrow_mut().receive_delta(&change);
    let delta = result.or_else(|e| error::collection(&mut cx, scope, e))?;
    cx.try_catch(|cx| {
        let changes = record::array(cx, delta.changes, |cx, entry| {
            let key = JsUint8Array::from_slice(cx, &entry.key)?.upcast();
            let change = read::shown(cx, scope, entry.change.into())?.upcast();
            record::record(cx, &[("key", key), ("change", change)])
        })?
        .upcast();
        let out = record::record(cx, &[("changes", changes)])?;
        #[cfg(unreported_edits)]
        {
            let _ = out;
            return cx.throw_error("injected delta build failure");
        }
        #[cfg(not(unreported_edits))]
        Ok(out)
    })
    .or_else(|_| error::delta_unavailable(&mut cx))
}

#[neon::main]
fn main(mut cx: ModuleContext) -> NeonResult<()> {
    cx.export_function("setMakers", record::set_makers)?;
    cx.export_function("peek", convert::peek)?;
    cx.export_function("register", register)?;
    cx.export_function("set", set)?;
    cx.export_function("map", map)?;
    cx.export_function("scope", scope)?;
    cx.export_function("limits", limits)?;
    cx.export_function("setLimits", set_limits)?;
    cx.export_function("batch", edit::batch)?;
    cx.export_function("snapshot", snapshot)?;
    cx.export_function("claim", claim)?;
    cx.export_function("changesSince", changes_since)?;
    cx.export_function("receive", receive)?;
    cx.export_function("setReceiveDelta", set_receive_delta)?;
    cx.export_function("mapReceiveDelta", map_receive_delta)?;
    read::export(&mut cx)?;
    #[cfg(unix)]
    durable::export(&mut cx)?;
    text::export(&mut cx)
}
