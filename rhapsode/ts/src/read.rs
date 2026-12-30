use neon::prelude::*;
use rhapsode::collections::{MapKeyChange, Read};
use rhapsode::domain::{Dot, Scope};

use crate::{
    Owner, Replica,
    convert::{Bytes, element, item},
    record::{Field, array, record},
};

/// A [`Read`] that borrows nothing.
pub(crate) enum Reading {
    Empty,
    One(Dot, Bytes),
    Concurrent(usize),
}

impl From<Read<'_, Bytes>> for Reading {
    fn from(read: Read<'_, Bytes>) -> Self {
        match read {
            Read::Empty => Self::Empty,
            Read::One { dot, value } => Self::One(dot, value.clone()),
            Read::Concurrent { versions } => Self::Concurrent(versions),
        }
    }
}

impl From<MapKeyChange<Bytes>> for Reading {
    fn from(change: MapKeyChange<Bytes>) -> Self {
        match change {
            MapKeyChange::Removed => Self::Empty,
            MapKeyChange::One { dot, value } => Self::One(dot, value),
            MapKeyChange::Concurrent { versions } => Self::Concurrent(versions),
        }
    }
}

fn key(cx: &mut FunctionContext) -> NeonResult<Bytes> {
    let view = cx.argument::<JsUint8Array>(1)?;
    item(cx, view)
}

fn read(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let reading: Reading = match &**owner {
        Replica::Register(r) => r.borrow().read().into(),
        Replica::Map(m) => {
            let key = key(&mut cx)?;
            m.borrow().get(&key).into()
        }
        Replica::Set(_) => return cx.throw_type_error("expected register or map"),
    };
    let scope = owner.scope();
    shown(&mut cx, scope, reading)
}

pub(crate) fn shown<'a>(cx: &mut Cx<'a>, scope: Scope, reading: Reading) -> JsResult<'a, JsObject> {
    let (kind, versions, version) = match reading {
        Reading::Empty => ("empty", 0, None),
        Reading::One(dot, value) => ("one", 1, Some(version(cx, scope, dot, &value)?)),
        Reading::Concurrent(versions) => ("concurrent", versions, None),
    };
    let mut fields = vec![
        ("kind", cx.string(kind).upcast()),
        ("versions", cx.number(versions as f64).upcast()),
    ];
    fields.extend(version.into_iter().flatten());
    record(cx, &fields)
}

fn version<'a>(cx: &mut Cx<'a>, id: Scope, dot: Dot, value: &[u8]) -> NeonResult<[Field<'a>; 2]> {
    let element = element(cx, id, dot)?.upcast();
    let value = JsUint8Array::from_slice(cx, value)?.upcast();
    Ok([("element", element), ("value", value)])
}

fn versions(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let owned = |(dot, value): (Dot, &Bytes)| (dot, value.clone());
    let versions: Vec<_> = match &**owner {
        Replica::Register(r) => r.borrow().versions().map(owned).collect(),
        Replica::Map(m) => {
            let key = key(&mut cx)?;
            m.borrow().versions(&key).map(owned).collect()
        }
        Replica::Set(_) => return cx.throw_type_error("expected register or map"),
    };
    array(&mut cx, versions, |cx, (dot, value)| {
        let fields = version(cx, owner.scope(), dot, &value)?;
        record(cx, &fields)
    })
}

fn keys(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let keys: Vec<_> = match &**owner {
        Replica::Set(s) => s.borrow().iter().cloned().collect(),
        Replica::Map(m) => m.borrow().keys().cloned().collect(),
        Replica::Register(_) => return cx.throw_type_error("expected set or map"),
    };
    array(&mut cx, keys, |cx, key| JsUint8Array::from_slice(cx, &key))
}

/// Each key of a map with what `read` shows for it.
fn entries(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Map(m) = &**owner else {
        return cx.throw_type_error("expected map");
    };
    let entries: Vec<(Bytes, Reading)> = {
        let map = m.borrow();
        map.iter()
            .map(|(key, read)| (key.clone(), read.into()))
            .collect()
    };
    array(&mut cx, entries, |cx, (key, reading)| {
        let key = JsUint8Array::from_slice(cx, &key)?.upcast::<JsValue>();
        let read = shown(cx, owner.scope(), reading)?.upcast();
        array(cx, vec![key, read], |_, value| Ok(value))
    })
}

fn size(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let len = match &**owner {
        Replica::Set(s) => s.borrow().len(),
        Replica::Map(m) => m.borrow().len(),
        Replica::Register(_) => return cx.throw_type_error("expected set or map"),
    };
    Ok(cx.number(len as f64))
}

fn contains(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let owner = cx.argument::<Owner>(0)?;
    let key = key(&mut cx)?;
    let present = match &**owner {
        Replica::Set(s) => s.borrow().contains(&key),
        Replica::Map(m) => m.borrow().contains(&key),
        Replica::Register(_) => return cx.throw_type_error("expected set or map"),
    };
    Ok(cx.boolean(present))
}

fn additions(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected set");
    };
    let key = key(&mut cx)?;
    let dots: Vec<_> = s.borrow().additions(&key).collect();
    array(&mut cx, dots, |cx, dot| element(cx, owner.scope(), dot))
}

pub fn export(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("read", read)?;
    cx.export_function("versions", versions)?;
    cx.export_function("keys", keys)?;
    cx.export_function("entries", entries)?;
    cx.export_function("size", size)?;
    cx.export_function("contains", contains)?;
    cx.export_function("additions", additions)
}
