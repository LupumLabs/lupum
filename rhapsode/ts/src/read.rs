use neon::prelude::*;
use rhapsody::{ElementId, RegisterRead};

enum Reading {
    Empty,
    One(ElementId, Bytes),
    Concurrent(usize),
}

use crate::{
    Owner, Replica,
    convert::{Bytes, element, events, item},
};

fn read(mut cx: FunctionContext) -> JsResult<JsObject> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Register(r) = &**owner else {
        return cx.throw_type_error("expected register");
    };
    let out = cx.empty_object();
    let value = {
        let r = r.borrow();
        match r.read() {
            RegisterRead::Empty => Reading::Empty,
            RegisterRead::Concurrent { versions } => Reading::Concurrent(versions),
            RegisterRead::One { element, value } => Reading::One(element, value.clone()),
        }
    };
    match value {
        Reading::Empty => {
            out.prop(&mut cx, "kind").set("empty")?;
        }
        Reading::One(id, bytes) => {
            let id = element(&mut cx, id)?;
            let value = JsUint8Array::from_slice(&mut cx, &bytes)?;
            out.prop(&mut cx, "kind").set("one")?;
            out.set(&mut cx, "element", id)?;
            out.set(&mut cx, "value", value)?;
        }
        Reading::Concurrent(count) => {
            out.prop(&mut cx, "kind").set("concurrent")?;
            out.prop(&mut cx, "versions").set(count as f64)?;
        }
    }
    Ok(out)
}

fn versions(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Register(r) = &**owner else {
        return cx.throw_type_error("expected register");
    };
    let versions: Vec<_> = r
        .borrow()
        .versions()
        .map(|(id, v)| (id, v.clone()))
        .collect();
    let out = JsArray::new(&mut cx, versions.len());
    for (i, (id, bytes)) in versions.into_iter().enumerate() {
        let row = cx.empty_object();
        let id = element(&mut cx, id)?;
        let value = JsUint8Array::from_slice(&mut cx, &bytes)?;
        row.set(&mut cx, "element", id)?;
        row.set(&mut cx, "value", value)?;
        out.set(&mut cx, i as u32, row)?;
    }
    Ok(out)
}

fn keys(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected set");
    };
    let keys: Vec<_> = s.borrow().iter().cloned().collect();
    let out = JsArray::new(&mut cx, keys.len());
    for (i, key) in keys.into_iter().enumerate() {
        let value = JsUint8Array::from_slice(&mut cx, &key)?;
        out.set(&mut cx, i as u32, value)?;
    }
    Ok(out)
}

fn size(mut cx: FunctionContext) -> JsResult<JsNumber> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected set");
    };
    let len = s.borrow().len();
    Ok(cx.number(len as f64))
}

fn contains(mut cx: FunctionContext) -> JsResult<JsBoolean> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected set");
    };
    let view = cx.argument::<JsUint8Array>(1)?;
    let key = item(&mut cx, view)?;
    let present = s.borrow().contains(&key);
    Ok(cx.boolean(present))
}

fn additions(mut cx: FunctionContext) -> JsResult<JsArray> {
    let owner = cx.argument::<Owner>(0)?;
    let Replica::Set(s) = &**owner else {
        return cx.throw_type_error("expected set");
    };
    let view = cx.argument::<JsUint8Array>(1)?;
    let key = item(&mut cx, view)?;
    let ids: Vec<_> = s.borrow().additions(&key).collect();
    events(&mut cx, &ids)
}

pub fn export(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("read", read)?;
    cx.export_function("versions", versions)?;
    cx.export_function("keys", keys)?;
    cx.export_function("size", size)?;
    cx.export_function("contains", contains)?;
    cx.export_function("additions", additions)
}
