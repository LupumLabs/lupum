//! Parse bounded arguments before allocating events.

use magnus::{
    Error, RArray, RHash, RStruct, Ruby, Symbol, TryConvert, Value,
    scan_args::{get_kwargs, scan_args},
};
use rhapsody::{Identity, Limits, RegisterEdit, Resource, SetEdit, SyncLimits, Writer};

use super::{Bytes, MAX_ITEM, records};
use crate::{
    convert::{self, Int, at_most},
    error,
};

pub(super) const MAX_BATCH: usize = 1_024;
const MAX_VISITS: usize = 1_048_576;

const CEILINGS: [(&str, usize); 3] = [
    ("live_bindings", 16_384),
    ("context_stations", 4_096),
    ("context_exceptions", 65_536),
];

// A checked `Rhapsode::Limits`.
struct Ceilings(Limits);

impl TryConvert for Ceilings {
    fn try_convert(value: Value) -> Result<Self, Error> {
        let ruby = Ruby::get_with(value);
        let record = RStruct::from_value(value)
            .filter(|record| records::is_limits(&ruby, *record))
            .ok_or_else(|| convert::expected(&ruby, "Rhapsode::Limits"))?;
        let ceiling = |(name, max)| {
            let Int(ceiling) = record.getmember(name)?;
            at_most(&ruby, name, ceiling, max)
        };
        let [live, stations, exceptions] = CEILINGS.map(ceiling);
        Ok(Self(Limits::new(live?, stations?, exceptions?)))
    }
}

/// `Limits#check`, so that an instance is refused where it is written.
pub(super) fn check(this: Value) -> Result<(), Error> {
    Ceilings::try_convert(this).map(drop)
}

// A keyword that may be left out or nil.
type Given<T> = Option<Option<T>>;

fn ceilings(given: Given<Ceilings>, default: Limits) -> Limits {
    given.flatten().map_or(default, |Ceilings(limits)| limits)
}

fn first<T: TryConvert>(args: &[Value]) -> Result<(T, RHash), Error> {
    let args = scan_args::<(T,), (), (), (), RHash, ()>(args)?;
    let (first,) = args.required;
    Ok((first, args.keywords))
}

pub(super) fn new(args: &[Value]) -> Result<(Identity, Writer, Limits), Error> {
    let (Int(object), keywords) = first(args)?;
    let args =
        get_kwargs::<_, (Int<u32>,), (Option<Int<u128>>, Option<Int<u64>>, Given<Ceilings>), ()>(
            keywords,
            &["exclusive_station"],
            &["domain", "generation", "limits"],
        )?;
    let (Int(station),) = args.required;
    let (domain, generation, limits) = args.optional;
    let domain = domain.map_or(0, |Int(domain)| domain);
    let generation = generation.map_or(0, |Int(generation)| generation);
    Ok((
        Identity::new(object, domain, generation),
        Writer::assume_exclusive(station),
        ceilings(limits, Limits::default()),
    ))
}

pub(super) fn restore(args: &[Value]) -> Result<(Value, Writer, Limits), Error> {
    let (frame, keywords) = first(args)?;
    let args = get_kwargs::<_, (Int<u32>,), (Given<Ceilings>,), ()>(
        keywords,
        &["exclusive_station"],
        &["limits"],
    )?;
    let (Int(station),) = args.required;
    let (limits,) = args.optional;
    let writer = Writer::assume_exclusive(station);
    Ok((frame, writer, ceilings(limits, Limits::default())))
}

pub(super) fn changes_since(
    ruby: &Ruby,
    args: &[Value],
    held: Limits,
) -> Result<(Value, SyncLimits), Error> {
    let (claim, keywords) = first(args)?;
    let names = ["delta_dot_visits", "output"];
    let args =
        get_kwargs::<_, (), (Option<Int<usize>>, Given<Ceilings>), ()>(keywords, &[], &names)?;
    let (visits, output) = args.optional;
    let visits = visits.map_or(65_536, |Int(visits)| visits);
    let visits = at_most(ruby, "delta_dot_visits", visits, MAX_VISITS)?;
    Ok((claim, SyncLimits::new(visits, ceilings(output, held))))
}

/// The held ceilings with those given as keywords replaced.
pub(super) fn set_limits(ruby: &Ruby, args: &[Value], held: Limits) -> Result<Limits, Error> {
    type Ceiling = Given<Int<usize>>;
    let args = scan_args::<(), (), (), (), RHash, ()>(args)?;
    let names = CEILINGS.map(|(name, _)| name);
    let args = get_kwargs::<_, (), (Ceiling, Ceiling, Ceiling), ()>(args.keywords, &[], &names)?;
    let (live, stations, exceptions) = args.optional;
    let ceiling = |given: Ceiling, held, (name, max)| match given.flatten() {
        Some(Int(ceiling)) => at_most(ruby, name, ceiling, max),
        None => Ok(held),
    };
    Ok(Limits::new(
        ceiling(live, held.live_bindings, CEILINGS[0])?,
        ceiling(stations, held.context_stations, CEILINGS[1])?,
        ceiling(exceptions, held.context_exceptions, CEILINGS[2])?,
    ))
}

/// A register value or set key.
pub(super) fn item(ruby: &Ruby, value: Value) -> Result<Bytes, Error> {
    convert::bytes(ruby, value, MAX_ITEM).map(Bytes::from)
}

pub(super) fn apply_batch<E>(
    ruby: &Ruby,
    args: &[Value],
    parse: fn(&Ruby, Symbol, Option<Bytes>) -> Option<E>,
) -> Result<Vec<E>, Error> {
    let (edits, keywords) = first::<Value>(args)?;
    let args = get_kwargs::<_, (), (Option<Int<usize>>,), ()>(keywords, &[], &["max_operations"])?;
    let (max,) = args.optional;
    let max = max.map_or(MAX_BATCH, |Int(max)| max);
    let limit = at_most(ruby, "max_operations", max, MAX_BATCH)?;
    let rows = RArray::from_value(edits).ok_or_else(|| convert::expected(ruby, "Array"))?;
    if rows.len() > limit {
        let refusal = rhapsody::Error::LimitExceeded {
            resource: Resource::BatchOperations,
            limit,
            required: rows.len() as u128,
        };
        return Err(error::wire(ruby, refusal.into()));
    }
    let unknown = || {
        let message = "expected [:assign, value], [:clear], [:insert, key] or [:remove, key]";
        Error::new(ruby.exception_type_error(), message)
    };
    (0..rows.len())
        .map(|i| {
            let row = RArray::from_value(rows.entry(i as isize)?).ok_or_else(unknown)?;
            let kind = Symbol::from_value(row.entry(0)?).ok_or_else(unknown)?;
            let operand = match row.len() {
                1 => None,
                2 => Some(item(ruby, row.entry(1)?)?),
                _ => return Err(unknown()),
            };
            parse(ruby, kind, operand).ok_or_else(unknown)
        })
        .collect()
}

// These compare symbols, not names: magnus cuts a name at its first NUL.
pub(super) fn register(
    ruby: &Ruby,
    kind: Symbol,
    value: Option<Bytes>,
) -> Option<RegisterEdit<Bytes>> {
    match value {
        Some(value) if kind == ruby.sym_new("assign") => Some(RegisterEdit::Assign(value)),
        None if kind == ruby.sym_new("clear") => Some(RegisterEdit::Clear),
        _ => None,
    }
}

pub(super) fn set(ruby: &Ruby, kind: Symbol, key: Option<Bytes>) -> Option<SetEdit<Bytes>> {
    match key {
        Some(key) if kind == ruby.sym_new("insert") => Some(SetEdit::Insert(key)),
        Some(key) if kind == ruby.sym_new("remove") => Some(SetEdit::Remove(key)),
        _ => None,
    }
}
