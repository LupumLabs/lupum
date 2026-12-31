//! Builds the `Data` records that `lib/rhapsode.rb` declares.

#[cfg(not(unreported_edits))]
use magnus::rb_sys::{AsRawValue, protect};
use magnus::{
    ArgList, Error, RArray, RClass, RModule, RString, RStruct, Ruby, Value,
    prelude::*,
    value::{Lazy, StaticSymbol},
};
use rhapsode::Header;
use rhapsode::collections::{CollectionLimits, MapDelta, MapKeyChange, SetDelta};
use rhapsode::domain::{Dot, Run, Scope};
use rhapsode::text::TextDelta;
use rhapsode::text::coords::LineCol;

use super::{Bytes, Shown, input};
use crate::convert;

static KIND_EMPTY: Lazy<StaticSymbol> = Lazy::new(|ruby| ruby.sym_new("empty"));
static KIND_ONE: Lazy<StaticSymbol> = Lazy::new(|ruby| ruby.sym_new("one"));
static KIND_CONCURRENT: Lazy<StaticSymbol> = Lazy::new(|ruby| ruby.sym_new("concurrent"));

/// Pre-interns fixed `Read#kind` symbols at extension load so post-merge delta construction
/// never invokes `Ruby::to_symbol` (which panics on allocation failure in magnus 0.9.4).
pub(crate) fn init(ruby: &Ruby) {
    Lazy::force(&KIND_EMPTY, ruby);
    Lazy::force(&KIND_ONE, ruby);
    Lazy::force(&KIND_CONCURRENT, ruby);
}

fn read_kind(ruby: &Ruby, versions: usize) -> StaticSymbol {
    match versions {
        0 => ruby.get_inner(&KIND_EMPTY),
        1 => ruby.get_inner(&KIND_ONE),
        _ => ruby.get_inner(&KIND_CONCURRENT),
    }
}

fn class(ruby: &Ruby, name: &str) -> Result<RClass, Error> {
    let module: RModule = ruby.class_object().const_get("Rhapsode")?;
    module.const_get(name)
}

pub(crate) fn record(ruby: &Ruby, name: &str, fields: impl ArgList) -> Result<Value, Error> {
    class(ruby, name)?.funcall("new", fields)
}

/// What a frame says it is.
pub(crate) fn header(ruby: &Ruby, header: Header) -> Result<Value, Error> {
    let family = ruby.to_symbol(header.family.name());
    let kind = ruby.to_symbol(header.kind.name());
    record(ruby, "Header", (family, kind, scope(ruby, header.scope)?))
}

pub(crate) fn scope(ruby: &Ruby, scope: Scope) -> Result<Value, Error> {
    let object = convert::integer(ruby, scope.object)?;
    let domain = convert::integer(ruby, scope.domain)?;
    record(ruby, "Scope", (object, domain, scope.generation))
}

/// An event of the replica with this scope.
pub(crate) fn element(ruby: &Ruby, scope: Value, dot: Dot) -> Result<Value, Error> {
    record(ruby, "ElementId", (scope, dot.station(), dot.counter()))
}

pub(super) fn elements(
    ruby: &Ruby,
    scope: Value,
    dots: impl IntoIterator<Item = Dot>,
) -> Result<RArray, Error> {
    let dots = dots.into_iter();
    let dots = dots.map(|dot| Ok::<_, Error>((dot.station(), dot.counter())));
    let events = ruby.ary_try_from_iter(dots)?;
    for i in 0..events.len() as isize {
        let (station, counter): (u32, u64) = events.entry(i)?;
        events.store(i, record(ruby, "ElementId", (scope, station, counter))?)?;
    }
    Ok(events)
}

/// A given record of the named class.
pub(crate) fn given(value: Value, name: &str) -> Result<RStruct, Error> {
    let ruby = Ruby::get_with(value);
    let class = class(&ruby, name)?;
    RStruct::from_value(value)
        .filter(|record| record.is_kind_of(class))
        .ok_or_else(|| convert::expected(&ruby, &format!("Rhapsode::{name}")))
}

pub(super) fn limits(ruby: &Ruby, limits: CollectionLimits) -> Result<Value, Error> {
    let ceilings = input::values(limits).map(|ceiling| ruby.into_value(ceiling));
    record(ruby, "CollectionLimits", ceilings)
}

/// The change, and every event of the edits in order, whichever edit made it.
pub(super) fn applied(
    ruby: &Ruby,
    scope: Value,
    change: RString,
    events: Vec<Option<Run>>,
) -> Result<Value, Error> {
    let dots = events.into_iter().flatten().flat_map(|run| run.dots());
    let events = elements(ruby, scope, dots)?;
    events.freeze();
    record(ruby, "Applied", (change, events))
}

/// The station and counter of an event, and the value that it gave.
///
/// Building a record can run an application's code. That can suspend a fiber, which Ruby may then
/// drop with all that native code still owns there. So what a replica holds becomes Ruby's own first.
type Held = (u32, u64, RString);

fn held(ruby: &Ruby, (dot, value): (Dot, Bytes)) -> Result<Held, Error> {
    Ok((dot.station(), dot.counter(), convert::frame(ruby, &value)?))
}

pub(super) fn versions(
    ruby: &Ruby,
    scope: Value,
    versions: Vec<(Dot, Bytes)>,
) -> Result<RArray, Error> {
    let versions = versions.into_iter().map(|version| held(ruby, version));
    let versions = ruby.ary_try_from_iter(versions)?;
    for i in 0..versions.len() as isize {
        let (station, counter, value): Held = versions.entry(i)?;
        let element = record(ruby, "ElementId", (scope, station, counter))?;
        versions.store(i, record(ruby, "Version", (element, value))?)?;
    }
    Ok(versions)
}

/// How many versions there are, and the only one.
pub(super) type Reading = (usize, Option<Held>);

pub(super) fn reading(ruby: &Ruby, (versions, only): Shown) -> Result<Reading, Error> {
    let only = only.map(|version| held(ruby, version));
    Ok((versions, only.transpose()?))
}

pub(super) fn read(ruby: &Ruby, scope: Scope, (versions, only): Reading) -> Result<Value, Error> {
    let (element, value) = match only {
        Some((station, counter, value)) => {
            let fields = (self::scope(ruby, scope)?, station, counter);
            (Some(record(ruby, "ElementId", fields)?), Some(value))
        }
        None => (None, None),
    };
    let kind = read_kind(ruby, versions);
    record(ruby, "Read", (kind, versions, element, value))
}

pub(crate) fn line_col(ruby: &Ruby, lc: LineCol) -> Result<Value, Error> {
    record(ruby, "LineCol", (lc.line, lc.column))
}

/// Allocates a Ruby array of `len` elements with `rb_protect` around both initial creation
/// and backing resize so OOM unwinds live Rust buffers cleanly.
fn protected_array(ruby: &Ruby, len: usize) -> Result<RArray, Error> {
    #[cfg(unreported_edits)]
    {
        let _ = len;
        return Err(Error::new(
            ruby.exception_no_mem_error(),
            "injected allocation OOM",
        ));
    }
    #[cfg(not(unreported_edits))]
    {
        let mut out = None;
        protect(|| {
            let ary = ruby.ary_new();
            out = Some(ary);
            ary.as_raw()
        })?;
        let ary = out.expect("protected closure returned");
        ary.resize(len)?;
        Ok(ary)
    }
}

/// Builds an Array of frozen, Ractor-shareable `TextDelete`/`TextInsert` records.
///
/// Transfers owned Rust strings and protected Ruby Integers into flat Ruby arrays before
/// invoking any `Data` constructors so OOM during staging and suspended fibers leak nothing.
pub(crate) fn text_deltas(ruby: &Ruby, deltas: Vec<TextDelta>) -> Result<RArray, Error> {
    let len = deltas.len();
    let out = protected_array(ruby, len)?;
    let starts = protected_array(ruby, len)?;
    let ends_or_texts = protected_array(ruby, len)?;
    for (i, delta) in deltas.into_iter().enumerate() {
        let idx = i as isize;
        match delta {
            TextDelta::Delete { range } => {
                let start = convert::protected_u64(ruby, range.start as u64)?;
                let end = convert::protected_u64(ruby, range.end as u64)?;
                starts.store(idx, start)?;
                ends_or_texts.store(idx, end)?;
            }
            TextDelta::Insert { offset, text } => {
                let offset = convert::protected_u64(ruby, offset as u64)?;
                let text = convert::text(ruby, &text)?;
                text.freeze();
                starts.store(idx, offset)?;
                ends_or_texts.store(idx, text)?;
            }
        }
    }
    starts.freeze();
    ends_or_texts.freeze();
    for i in 0..len as isize {
        let a: Value = starts.entry(i)?;
        let b: Value = ends_or_texts.entry(i)?;
        let item = if RString::from_value(b).is_some() {
            record(ruby, "TextInsert", (a, b))?
        } else {
            record(ruby, "TextDelete", (a, b))?
        };
        out.store(i, item)?;
    }
    Ok(out)
}

fn frozen_frames(ruby: &Ruby, items: Vec<Bytes>) -> Result<RArray, Error> {
    let out = protected_array(ruby, items.len())?;
    for (i, item) in items.into_iter().enumerate() {
        out.store(i as isize, convert::frame(ruby, &item)?)?;
    }
    out.freeze();
    Ok(out)
}

pub(super) fn set_delta(ruby: &Ruby, delta: SetDelta<Bytes>) -> Result<Value, Error> {
    let added = frozen_frames(ruby, delta.added)?;
    let removed = frozen_frames(ruby, delta.removed)?;
    record(ruby, "SetDelta", (added, removed))
}

/// Builds a `MapDelta` using a pre-built `scope` `Rhapsode::Scope` Value so neither `Scope`
/// conversion nor Bignum `counter` conversion can bypass `rb_protect` after the merge.
pub(super) fn map_delta(
    ruby: &Ruby,
    scope: Value,
    delta: MapDelta<Bytes, Bytes>,
) -> Result<Value, Error> {
    let len = delta.changes.len();
    let out = protected_array(ruby, len)?;
    let keys = protected_array(ruby, len)?;
    let counts = protected_array(ruby, len)?;
    let stations = protected_array(ruby, len)?;
    let counters = protected_array(ruby, len)?;
    let values = protected_array(ruby, len)?;
    for (i, entry) in delta.changes.into_iter().enumerate() {
        let idx = i as isize;
        keys.store(idx, convert::frame(ruby, &entry.key)?)?;
        match entry.change {
            MapKeyChange::Removed => {
                counts.store(idx, convert::protected_u64(ruby, 0)?)?;
            }
            MapKeyChange::One { dot, value } => {
                counts.store(idx, convert::protected_u64(ruby, 1)?)?;
                stations.store(idx, convert::protected_u64(ruby, u64::from(dot.station()))?)?;
                counters.store(idx, convert::protected_u64(ruby, dot.counter())?)?;
                values.store(idx, convert::frame(ruby, &value)?)?;
            }
            MapKeyChange::Concurrent { versions } => {
                counts.store(idx, convert::protected_u64(ruby, versions as u64)?)?;
            }
        }
    }
    keys.freeze();
    counts.freeze();
    stations.freeze();
    counters.freeze();
    values.freeze();
    for i in 0..len as isize {
        let key: RString = keys.entry(i)?;
        let count_val: Value = counts.entry(i)?;
        let count: usize = counts.entry(i)?;
        let kind = read_kind(ruby, count);
        let change = if count == 1 {
            let station: Value = stations.entry(i)?;
            let counter: Value = counters.entry(i)?;
            let value: RString = values.entry(i)?;
            let element = record(ruby, "ElementId", (scope, station, counter))?;
            record(ruby, "Read", (kind, count_val, element, value))?
        } else {
            record(ruby, "Read", (kind, count_val, ruby.qnil(), ruby.qnil()))?
        };
        out.store(i, record(ruby, "MapKeyDelta", (key, change))?)?;
    }
    out.freeze();
    record(ruby, "MapDelta", (out,))
}
