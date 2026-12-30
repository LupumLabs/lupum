//! The steps of registers, sets and maps.

use rhapsode::collections::{
    Applied, CollectionError, CollectionLimits, Frame as _, FrameLimits, MapChange, MapClaim,
    MapEdit, MapSnapshot, Read, RegisterChange, RegisterClaim, RegisterEdit, RegisterSnapshot,
    SetChange, SetClaim, SetEdit, SetSnapshot,
};
use rhapsode::domain::{Dot, Scope, Writer};
use rhapsode::{MultiValueRegister, ObservedMap, ObservedSet};
use serde_json::{Value, json};

use crate::refusals::Refusal;
use crate::{Frames, Seen, framed, plain, small, wide};

/// Values and keys are written with one character, up to U+00FF, for each byte.
fn bytes(value: &Value) -> Vec<u8> {
    let characters = value.as_str().unwrap().chars();
    characters
        .map(|character| u8::try_from(character).unwrap())
        .collect()
}

fn latin(bytes: &[u8]) -> String {
    bytes.iter().copied().map(char::from).collect()
}

fn scope(value: &Value) -> Scope {
    let object = value.get(0).unwrap_or(value);
    Scope {
        object: small(object),
        domain: value.get(1).map_or(0, small),
        generation: value.get(2).map_or(0, small),
    }
}

pub fn shown(scope: Scope) -> Value {
    json!([
        wide(scope.object),
        wide(scope.domain),
        wide(scope.generation)
    ])
}

fn element(dot: Dot) -> Value {
    json!([dot.station(), wide(dot.counter())])
}

/// The ceilings in the order in which a replica shows them.
fn ceilings(limits: &mut CollectionLimits) -> [(&'static str, &mut usize); 5] {
    [
        ("max_live", &mut limits.max_live),
        ("max_stations", &mut limits.max_stations),
        ("max_runs", &mut limits.max_runs),
        ("max_keys", &mut limits.max_keys),
        ("max_versions", &mut limits.max_versions),
    ]
}

/// Replaces the ceilings that are given.
fn limits(given: &Value, mut held: CollectionLimits) -> CollectionLimits {
    for (name, ceiling) in ceilings(&mut held) {
        *ceiling = given.get(name).map_or(*ceiling, small);
    }
    held
}

/// The types differ in their edits and reads, and have the rest under different names.
macro_rules! collection {
    (
        $family:ident, $class:ty,
        [$change:ty, $claim:ident, $snapshot:ident],
        [$read:ident, $edit:ident, $parse:ident]
    ) => {
        pub mod $family {
            use super::*;

            pub fn new(id: &Value, station: u32, with: &Value) -> $class {
                let limits = limits(&with["limits"], CollectionLimits::default());
                <$class>::new(scope(id), Writer::assume_exclusive(station), limits)
            }

            pub fn restore(frame: &[u8], station: u32, with: &Value) -> Result<$class, Refusal> {
                let limits = limits(&with["limits"], CollectionLimits::default());
                let state = $snapshot::from_bytes(frame, FrameLimits::default())?;
                Ok(<$class>::restore(
                    state,
                    Writer::assume_exclusive(station),
                    limits,
                )?)
            }

            pub fn step(
                owner: &mut $class,
                method: &str,
                args: &[Value],
                with: &Value,
                frames: &Frames,
            ) -> Seen {
                let bounds = FrameLimits::default();
                let applied: Applied<$change> = match (method, args) {
                    ("scope", []) => return plain(shown(owner.scope())),
                    ("station", []) => return plain(owner.station()),
                    ("limits", []) => {
                        let mut held = owner.limits();
                        return plain(ceilings(&mut held).map(|(_, ceiling)| *ceiling).to_vec());
                    }
                    ("set_limits", []) => {
                        return plain(owner.set_limits(limits(with, owner.limits()))?);
                    }
                    ("snapshot", []) => return framed((), owner.snapshot().to_bytes(bounds)?),
                    ("claim", []) => return framed((), owner.claim().to_bytes(bounds)?),
                    ("receive", [Value::String(frame)]) => {
                        let change = <$change>::from_bytes(&frames[frame], bounds)?;
                        return plain(owner.receive(&change)?);
                    }
                    ("changes_since", [Value::String(claim)]) => {
                        let claim = $claim::from_bytes(&frames[claim], bounds)?;
                        return framed((), owner.changes_since(&claim)?.to_bytes(bounds)?);
                    }
                    ("apply_batch", [Value::Array(edits)]) => {
                        let edits = edits.iter().map(|edit| $parse(edit.as_array().unwrap()));
                        // As a host does it that sends whatever it commits.
                        let edit = owner.prepare(edits.collect())?;
                        edit.change().to_bytes(bounds)?;
                        edit.commit()
                    }
                    _ => match $read(owner, method, args) {
                        Some(value) => return plain(value),
                        None => $edit(owner, $parse(&[&[json!(method)], args].concat()))?,
                    },
                };
                // One after the other, whichever edit made them.
                let events: Vec<_> = applied
                    .events()
                    .iter()
                    .flatten()
                    .flat_map(|run| run.dots())
                    .map(element)
                    .collect();
                framed(events, applied.change().to_bytes(bounds)?)
            }
        }
    };
}

type Register = MultiValueRegister<Vec<u8>>;
type Set = ObservedSet<Vec<u8>>;
type Map = ObservedMap<Vec<u8>, Vec<u8>>;

collection!(
    register,
    Register,
    [RegisterChange<Vec<u8>>, RegisterClaim, RegisterSnapshot],
    [read_register, edit_register, register_edit]
);

collection!(
    set,
    Set,
    [SetChange<Vec<u8>>, SetClaim, SetSnapshot],
    [read_set, edit_set, set_edit]
);

collection!(
    map,
    Map,
    [MapChange<Vec<u8>, Vec<u8>>, MapClaim, MapSnapshot],
    [read_map, edit_map, map_edit]
);

fn read(read: Read<'_, Vec<u8>>) -> Value {
    match read {
        Read::Empty => json!(["empty"]),
        Read::One { dot, value } => json!(["one", element(dot), latin(value)]),
        Read::Concurrent { versions } => json!(["concurrent", versions]),
    }
}

fn versions<'a>(versions: impl Iterator<Item = (Dot, &'a Vec<u8>)>) -> Value {
    versions
        .map(|(dot, value)| json!([element(dot), latin(value)]))
        .collect()
}

fn read_register(owner: &Register, method: &str, args: &[Value]) -> Option<Value> {
    Some(match (method, args) {
        ("read", []) => read(owner.read()),
        ("versions", []) => versions(owner.versions()),
        _ => return None,
    })
}

fn read_set(owner: &Set, method: &str, args: &[Value]) -> Option<Value> {
    Some(match (method, args) {
        ("size", []) => json!(owner.len()),
        ("has", [key]) => json!(owner.contains(&bytes(key))),
        ("keys" | "each", []) => owner.iter().map(|key| latin(key)).collect(),
        ("additions", [key]) => owner.additions(&bytes(key)).map(element).collect(),
        _ => return None,
    })
}

fn read_map(owner: &Map, method: &str, args: &[Value]) -> Option<Value> {
    Some(match (method, args) {
        ("size", []) => json!(owner.len()),
        ("has", [key]) => json!(owner.contains(&bytes(key))),
        ("keys", []) => owner.keys().map(|key| latin(key)).collect(),
        ("each", []) => {
            let entries = owner.iter();
            entries
                .map(|(key, held)| json!([latin(key), read(held)]))
                .collect()
        }
        ("get", [key]) => read(owner.get(&bytes(key))),
        ("versions", [key]) => versions(owner.versions(&bytes(key))),
        _ => return None,
    })
}

type Edited<C> = Result<Applied<C>, CollectionError>;

fn edit_register(
    owner: &mut Register,
    edit: RegisterEdit<Vec<u8>>,
) -> Edited<RegisterChange<Vec<u8>>> {
    match edit {
        RegisterEdit::Assign(value) => owner.assign(value),
        RegisterEdit::Clear => owner.clear(),
    }
}

fn edit_set(owner: &mut Set, edit: SetEdit<Vec<u8>>) -> Edited<SetChange<Vec<u8>>> {
    match edit {
        SetEdit::Insert(key) => owner.insert(key),
        SetEdit::Remove(key) => owner.remove(&key),
    }
}

fn edit_map(
    owner: &mut Map,
    edit: MapEdit<Vec<u8>, Vec<u8>>,
) -> Edited<MapChange<Vec<u8>, Vec<u8>>> {
    match edit {
        MapEdit::Put(key, value) => owner.put(key, value),
        MapEdit::Remove(key) => owner.remove(&key),
    }
}

fn register_edit(edit: &[Value]) -> RegisterEdit<Vec<u8>> {
    match (edit[0].as_str(), &edit[1..]) {
        (Some("assign"), [value]) => RegisterEdit::Assign(bytes(value)),
        (Some("clear"), []) => RegisterEdit::Clear,
        _ => panic!("unknown edit: {edit:?}"),
    }
}

fn set_edit(edit: &[Value]) -> SetEdit<Vec<u8>> {
    match (edit[0].as_str(), &edit[1..]) {
        (Some("insert"), [key]) => SetEdit::Insert(bytes(key)),
        (Some("remove"), [key]) => SetEdit::Remove(bytes(key)),
        _ => panic!("unknown edit: {edit:?}"),
    }
}

fn map_edit(edit: &[Value]) -> MapEdit<Vec<u8>, Vec<u8>> {
    match (edit[0].as_str(), &edit[1..]) {
        (Some("put"), [key, value]) => MapEdit::Put(bytes(key), bytes(value)),
        (Some("remove"), [key]) => MapEdit::Remove(bytes(key)),
        _ => panic!("unknown edit: {edit:?}"),
    }
}

impl From<CollectionError> for Refusal {
    fn from(error: CollectionError) -> Self {
        let fields = match error {
            CollectionError::ScopeMismatch { expected, received } => {
                json!({"expected": shown(expected), "received": shown(received)})
            }
            CollectionError::WriterBehind {
                station,
                held,
                incoming,
            } => json!({"station": station, "held": wide(held), "incoming": wide(incoming)}),
            CollectionError::Conflict { dot } => json!({ "element": element(dot) }),
            CollectionError::CounterExhausted { station } => json!({ "station": station }),
            CollectionError::LimitExceeded {
                resource,
                limit,
                required,
            } => json!({
                "resource": resource.name(),
                "limit": limit,
                "required": required,
            }),
            other => panic!("unnamed refusal: {other:?}"),
        };
        Self::with(error.code(), fields)
    }
}
