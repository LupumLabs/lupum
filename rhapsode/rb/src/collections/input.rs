//! Reads arguments, before any replica is borrowed.

use magnus::{
    Error, RArray, RHash, RString, Ruby, Symbol, TryConvert, Value,
    prelude::*,
    scan_args::{get_kwargs, scan_args},
};
use rhapsode::Writer;
use rhapsode::collections::{CollectionLimits, FrameLimits, MapEdit, RegisterEdit, SetEdit};
use rhapsode::domain::Scope;

use super::{Bytes, records};
use crate::convert::{self, Int, Place, at_most};

/// The members of a `Rhapsode::CollectionLimits`.
const CEILINGS: [&str; 5] = [
    "max_live",
    "max_stations",
    "max_runs",
    "max_keys",
    "max_versions",
];

/// Ceilings in the order of [`CEILINGS`].
pub(super) const fn values(limits: CollectionLimits) -> [usize; 5] {
    [
        limits.max_live,
        limits.max_stations,
        limits.max_runs,
        limits.max_keys,
        limits.max_versions,
    ]
}

/// Checked ceilings in the order of [`CEILINGS`], for those that are given.
pub(super) struct Given([Option<usize>; 5]);

impl Given {
    /// Any state within them has a frame.
    fn check(ruby: &Ruby, given: [Option<usize>; 5]) -> Result<Self, Error> {
        let bounds = FrameLimits::default();
        // Each key and version has a live record of its own.
        let live = bounds.max_live;
        let highest = [live, bounds.max_stations, bounds.max_runs, live, live];
        for ((name, given), highest) in CEILINGS.into_iter().zip(given).zip(highest) {
            at_most(ruby, name, given.unwrap_or(0), highest)?;
        }
        Ok(Self(given))
    }

    /// Replaces those held by those given.
    pub(super) fn over(self, mut held: CollectionLimits) -> CollectionLimits {
        let [live, stations, runs, keys, versions] = self.0;
        held.max_live = live.unwrap_or(held.max_live);
        held.max_stations = stations.unwrap_or(held.max_stations);
        held.max_runs = runs.unwrap_or(held.max_runs);
        held.max_keys = keys.unwrap_or(held.max_keys);
        held.max_versions = versions.unwrap_or(held.max_versions);
        held
    }
}

// A checked `Rhapsode::CollectionLimits`.
impl TryConvert for Given {
    fn try_convert(value: Value) -> Result<Self, Error> {
        let record = records::given(value, "CollectionLimits")?;
        let mut given = [None; 5];
        for (given, name) in given.iter_mut().zip(CEILINGS) {
            let Int(ceiling) = record.getmember(name)?;
            *given = Some(ceiling);
        }
        Self::check(&Ruby::get_with(value), given)
    }
}

/// `CollectionLimits#check`, so that an instance is refused where it is written.
pub(super) fn check(this: Value) -> Result<(), Error> {
    Given::try_convert(this).map(drop)
}

/// `CollectionLimits#defaults`, the keywords that a caller may leave out.
pub(super) fn defaults(ruby: &Ruby, _this: Value) -> Result<RHash, Error> {
    let defaults = ruby.hash_new();
    for (name, ceiling) in CEILINGS
        .into_iter()
        .zip(values(CollectionLimits::default()))
    {
        defaults.aset(ruby.to_symbol(name), ceiling)?;
    }
    Ok(defaults)
}

// A keyword that may be left out or nil.
type Optional<T> = Option<Option<T>>;

fn limits(given: Optional<Given>) -> CollectionLimits {
    let default = CollectionLimits::default();
    given.flatten().map_or(default, |given| given.over(default))
}

fn first<T: TryConvert>(args: &[Value]) -> Result<(T, RHash), Error> {
    let args = scan_args::<(T,), (), (), (), RHash, ()>(args)?;
    let (first,) = args.required;
    Ok((first, args.keywords))
}

pub(super) fn new(args: &[Value]) -> Result<(Scope, Writer, CollectionLimits), Error> {
    let (Place(scope), keywords) = first(args)?;
    let (writer, limits) = options(keywords)?;
    Ok((scope, writer, limits))
}

pub(super) fn restore(args: &[Value]) -> Result<(Value, Writer, CollectionLimits), Error> {
    let (frame, keywords) = first(args)?;
    let (writer, limits) = options(keywords)?;
    Ok((frame, writer, limits))
}

fn options(keywords: RHash) -> Result<(Writer, CollectionLimits), Error> {
    let args = get_kwargs::<_, (Int<u32>,), (Optional<Given>,), ()>(
        keywords,
        &["exclusive_station"],
        &["limits"],
    )?;
    let (Int(station),) = args.required;
    let (given,) = args.optional;
    Ok((Writer::assume_exclusive(station), limits(given)))
}

/// Reads ceilings given as keywords.
pub(super) fn set_limits(ruby: &Ruby, args: &[Value]) -> Result<Given, Error> {
    type Ceiling = Optional<Int<usize>>;
    let args = scan_args::<(), (), (), (), RHash, ()>(args)?;
    let args = get_kwargs::<_, (), (Ceiling, Ceiling, Ceiling, Ceiling, Ceiling), ()>(
        args.keywords,
        &[],
        &CEILINGS,
    )?;
    let (live, stations, runs, keys, versions) = args.optional;
    let given = [live, stations, runs, keys, versions];
    Given::check(
        ruby,
        given.map(|given| given.flatten().map(|Int(ceiling)| ceiling)),
    )
}

/// A value or a key.
pub(super) fn item(ruby: &Ruby, value: Value) -> Result<Bytes, Error> {
    convert::bytes(ruby, value, FrameLimits::default().max_item_bytes).map(Bytes::from)
}

/// A value or key snapshotted into a frozen binary Ruby String before Ruby callbacks run.
pub(super) fn item_frozen(ruby: &Ruby, value: Value) -> Result<RString, Error> {
    convert::frozen_bytes(ruby, value, FrameLimits::default().max_item_bytes)
}

/// A key and its value snapshotted into frozen binary Ruby Strings.
pub(super) fn entry_frozen(
    ruby: &Ruby,
    key: Value,
    value: Value,
) -> Result<(RString, RString), Error> {
    let (key, value) = (item_frozen(ruby, key)?, item_frozen(ruby, value)?);
    let max = FrameLimits::default().max_item_bytes - size_of::<u32>();
    if key.len() + value.len() > max {
        return Err(convert::too_long(ruby, max, "bytes of key and value"));
    }
    Ok((key, value))
}

pub(super) fn frozen_to_bytes(string: RString) -> Bytes {
    Bytes::from(convert::raw_bytes(string))
}

fn unknown(ruby: &Ruby) -> Error {
    let message = "expected [:assign, value], [:clear], [:insert, key], [:put, key, value] \
                   or [:remove, key]";
    Error::new(ruby.exception_type_error(), message)
}

/// Validates and snapshots every row into Ruby-owned frozen tuples before `Scope.new` runs.
pub(super) fn batch_frozen(
    ruby: &Ruby,
    edits: Value,
    snapshot: fn(&Ruby, Symbol, &[Value]) -> Result<RArray, Error>,
) -> Result<RArray, Error> {
    let rows = RArray::from_value(edits).ok_or_else(|| convert::expected(ruby, "Array"))?;
    let edit = |i| -> Result<RArray, Error> {
        let row = RArray::from_value(rows.entry(i as isize)?).ok_or_else(|| unknown(ruby))?;
        // No edit takes more than a key and a value.
        let cells: [Value; 3] = [row.entry(0)?, row.entry(1)?, row.entry(2)?];
        let cells = cells.get(..row.len()).and_then(<[_]>::split_first);
        let (&kind, items) = cells.ok_or_else(|| unknown(ruby))?;
        let kind = Symbol::from_value(kind).ok_or_else(|| unknown(ruby))?;
        let frozen = snapshot(ruby, kind, items)?;
        frozen.freeze();
        Ok(frozen)
    };
    let frozen = ruby.ary_try_from_iter((0..rows.len()).map(edit))?;
    frozen.freeze();
    Ok(frozen)
}

/// Converts a previously validated frozen batch snapshot into native edits without running Ruby.
pub(super) fn thaw_batch<E>(
    ruby: &Ruby,
    snapshot: RArray,
    thaw: fn(&Ruby, Symbol, RArray) -> Result<E, Error>,
) -> Result<Vec<E>, Error> {
    (0..snapshot.len())
        .map(|i| {
            let row: RArray = snapshot.entry(i as isize)?;
            let kind: Symbol = row.entry(0)?;
            thaw(ruby, kind, row)
        })
        .collect()
}

// These compare symbols, not names: magnus cuts a name at its first NUL.
pub(super) fn register_snapshot(
    ruby: &Ruby,
    kind: Symbol,
    items: &[Value],
) -> Result<RArray, Error> {
    match *items {
        [value] if kind == ruby.sym_new("assign") => {
            Ok(ruby.ary_new_from_values(&[kind.as_value(), item_frozen(ruby, value)?.as_value()]))
        }
        [] if kind == ruby.sym_new("clear") => Ok(ruby.ary_new_from_values(&[kind.as_value()])),
        _ => Err(unknown(ruby)),
    }
}

pub(super) fn register_thaw(
    ruby: &Ruby,
    kind: Symbol,
    row: RArray,
) -> Result<RegisterEdit<Bytes>, Error> {
    if kind == ruby.sym_new("assign") {
        let value: RString = row.entry(1)?;
        Ok(RegisterEdit::Assign(frozen_to_bytes(value)))
    } else {
        Ok(RegisterEdit::Clear)
    }
}

pub(super) fn set_snapshot(ruby: &Ruby, kind: Symbol, items: &[Value]) -> Result<RArray, Error> {
    match *items {
        [key] if kind == ruby.sym_new("insert") || kind == ruby.sym_new("remove") => {
            Ok(ruby.ary_new_from_values(&[kind.as_value(), item_frozen(ruby, key)?.as_value()]))
        }
        _ => Err(unknown(ruby)),
    }
}

pub(super) fn set_thaw(ruby: &Ruby, kind: Symbol, row: RArray) -> Result<SetEdit<Bytes>, Error> {
    let key: RString = row.entry(1)?;
    let key = frozen_to_bytes(key);
    if kind == ruby.sym_new("insert") {
        Ok(SetEdit::Insert(key))
    } else {
        Ok(SetEdit::Remove(key))
    }
}

pub(super) fn map_snapshot(ruby: &Ruby, kind: Symbol, items: &[Value]) -> Result<RArray, Error> {
    match *items {
        [key, value] if kind == ruby.sym_new("put") => {
            let (key, value) = entry_frozen(ruby, key, value)?;
            Ok(ruby.ary_new_from_values(&[kind.as_value(), key.as_value(), value.as_value()]))
        }
        [key] if kind == ruby.sym_new("remove") => {
            Ok(ruby.ary_new_from_values(&[kind.as_value(), item_frozen(ruby, key)?.as_value()]))
        }
        _ => Err(unknown(ruby)),
    }
}

pub(super) fn map_thaw(
    ruby: &Ruby,
    kind: Symbol,
    row: RArray,
) -> Result<MapEdit<Bytes, Bytes>, Error> {
    let key: RString = row.entry(1)?;
    let key = frozen_to_bytes(key);
    if kind == ruby.sym_new("put") {
        let value: RString = row.entry(2)?;
        Ok(MapEdit::Put(key, frozen_to_bytes(value)))
    } else {
        Ok(MapEdit::Remove(key))
    }
}
