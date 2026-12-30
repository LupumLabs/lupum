//! Fields that no application can intercept.
//!
//! An assignment runs a setter of the same name on `Object.prototype`, if an application has put
//! one there, and the field is lost. A definition does not, so `index.ts` makes all that has fields.
//! A literal that JavaScript passes in has its fields already and may be assigned to.

use neon::{handle::Root, prelude::*, thread::LocalKey};

/// Functions of `index.ts`.
struct Makers {
    /// Makes an object from a name and a value for each field.
    record: Root<JsFunction>,
    /// Makes an array of its arguments.
    list: Root<JsFunction>,
    /// Makes an error from a message, then a name and a value for each field.
    refusal: Root<JsFunction>,
    /// Flattens chunk arrays into one array via `Object.defineProperty`.
    concat: Root<JsFunction>,
}

static MAKERS: LocalKey<Makers> = LocalKey::new();

pub type Field<'a> = (&'static str, Handle<'a, JsValue>);

/// Takes those functions, before any other call.
pub fn set_makers(mut cx: FunctionContext) -> JsResult<JsUndefined> {
    let record = cx.argument::<JsFunction>(0)?.root(&mut cx);
    let list = cx.argument::<JsFunction>(1)?.root(&mut cx);
    let refusal = cx.argument::<JsFunction>(2)?.root(&mut cx);
    let concat = cx.argument::<JsFunction>(3)?.root(&mut cx);
    MAKERS.get_or_init(&mut cx, || Makers {
        record,
        list,
        refusal,
        concat,
    });
    Ok(cx.undefined())
}

fn call<'a, T: Value>(
    cx: &mut Cx<'a>,
    maker: fn(&Makers) -> &Root<JsFunction>,
    args: Vec<Handle<'a, JsValue>>,
) -> JsResult<'a, T> {
    let Some(makers) = MAKERS.get(cx) else {
        return cx.throw_error("the addon is not set up");
    };
    let (maker, this) = (maker(makers).to_inner(cx), cx.undefined());
    maker.call(cx, this, args)?.downcast_or_throw(cx)
}

fn by_turns<'a>(cx: &mut Cx<'a>, fields: &[Field<'a>]) -> Vec<Handle<'a, JsValue>> {
    let pairs = fields.iter();
    pairs
        .flat_map(|&(name, value)| [cx.string(name).upcast(), value])
        .collect()
}

pub fn record<'a>(cx: &mut Cx<'a>, fields: &[Field<'a>]) -> JsResult<'a, JsObject> {
    let args = by_turns(cx, fields);
    call(cx, |makers| &makers.record, args)
}

/// A `RhapsodeError`, not thrown yet.
pub fn refusal<'a>(cx: &mut Cx<'a>, message: &str, fields: &[Field<'a>]) -> JsResult<'a, JsObject> {
    let mut args = by_turns(cx, fields);
    args.insert(0, cx.string(message).upcast());
    call(cx, |makers| &makers.refusal, args)
}

/// An array of what `make` makes of each item. Large lists are chunked so
/// V8's argument-count limit is never exceeded, while remaining immune to
/// `Array.prototype` setters.
pub fn array<'a, T, V: Value>(
    cx: &mut Cx<'a>,
    items: Vec<T>,
    mut make: impl FnMut(&mut Cx<'a>, T) -> JsResult<'a, V>,
) -> JsResult<'a, JsArray> {
    const CHUNK: usize = 8_192;
    if items.len() <= CHUNK {
        let made: Vec<Handle<JsValue>> = items
            .into_iter()
            .map(|item| Ok(make(cx, item)?.upcast()))
            .collect::<NeonResult<_>>()?;
        return call(cx, |makers| &makers.list, made);
    }
    let mut chunks: Vec<Handle<JsValue>> = Vec::with_capacity(items.len().div_ceil(CHUNK));
    let mut iter = items.into_iter();
    loop {
        let mut group: Vec<Handle<JsValue>> = Vec::with_capacity(CHUNK);
        for item in iter.by_ref().take(CHUNK) {
            group.push(make(cx, item)?.upcast());
        }
        if group.is_empty() {
            break;
        }
        let chunk: Handle<JsArray> = call(cx, |makers| &makers.list, group)?;
        chunks.push(chunk.upcast());
    }
    let chunk_list: Handle<JsArray> = call(cx, |makers| &makers.list, chunks)?;
    call(cx, |makers| &makers.concat, vec![chunk_list.upcast()])
}
