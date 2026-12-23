//! Builds the `Data` records that `lib/rhapsode.rb` declares.

use magnus::{ArgList, Error, RArray, RClass, RModule, RString, RStruct, Ruby, Value, prelude::*};
use rhapsody::{ElementId, Identity, Limits, ReceiveReceipt, SyncMode};

use super::Bytes;
use crate::convert;

fn class(ruby: &Ruby, name: &str) -> Result<RClass, Error> {
    let module: RModule = ruby.class_object().const_get("Rhapsode")?;
    module.const_get(name)
}

fn record(ruby: &Ruby, name: &str, fields: impl ArgList) -> Result<Value, Error> {
    class(ruby, name)?.funcall("new", fields)
}

pub(crate) fn identity(ruby: &Ruby, id: Identity) -> Result<Value, Error> {
    let object = convert::integer(ruby, id.object());
    let domain = convert::integer(ruby, id.domain());
    record(ruby, "Identity", (object, domain, id.generation()))
}

pub(crate) fn element(ruby: &Ruby, id: ElementId) -> Result<Value, Error> {
    scoped(ruby, identity(ruby, id.identity())?, id)
}

fn scoped(ruby: &Ruby, identity: Value, id: ElementId) -> Result<Value, Error> {
    record(ruby, "ElementId", (identity, id.station(), id.counter()))
}

/// Identities of one owner, whose own identity they share.
pub(super) fn elements(ruby: &Ruby, identity: Value, ids: &[ElementId]) -> Result<RArray, Error> {
    ruby.ary_try_from_iter(ids.iter().map(|&id| scoped(ruby, identity, id)))
}

pub(super) fn is_limits(ruby: &Ruby, value: RStruct) -> bool {
    class(ruby, "Limits").is_ok_and(|limits| value.is_kind_of(limits))
}

pub(super) fn limits(ruby: &Ruby, limits: Limits) -> Result<Value, Error> {
    let fields = (
        limits.live_bindings,
        limits.context_stations,
        limits.context_exceptions,
    );
    record(ruby, "Limits", fields)
}

pub(super) fn applied(
    ruby: &Ruby,
    identity: Value,
    change: RString,
    events: &[ElementId],
) -> Result<Value, Error> {
    let events = elements(ruby, identity, events)?;
    events.freeze();
    record(ruby, "Applied", (change, events))
}

pub(super) fn receive_receipt(
    ruby: &Ruby,
    identity: Value,
    receipt: ReceiveReceipt,
) -> Result<Value, Error> {
    record(ruby, "ReceiveReceipt", (identity, receipt.changed()))
}

pub(super) fn sync_response(ruby: &Ruby, mode: SyncMode, frame: &[u8]) -> Result<Value, Error> {
    let mode = match mode {
        SyncMode::Delta => "delta",
        SyncMode::FullState => "full_state",
        _ => "unknown",
    };
    let change = convert::frame(ruby, frame)?;
    record(ruby, "SyncResponse", (ruby.to_symbol(mode), change))
}

pub(super) fn version(
    ruby: &Ruby,
    identity: Value,
    id: ElementId,
    value: &Bytes,
) -> Result<Value, Error> {
    let element = scoped(ruby, identity, id)?;
    record(ruby, "Version", (element, convert::frame(ruby, value)?))
}

pub(super) fn register_read(
    ruby: &Ruby,
    versions: usize,
    only: Option<(ElementId, Bytes)>,
) -> Result<Value, Error> {
    let kind = match versions {
        0 => "empty",
        1 => "one",
        _ => "concurrent",
    };
    let (element, value) = match only {
        Some((id, value)) => (
            Some(element(ruby, id)?),
            Some(convert::frame(ruby, &value)?),
        ),
        None => (None, None),
    };
    let kind = ruby.to_symbol(kind);
    record(ruby, "RegisterRead", (kind, versions, element, value))
}
