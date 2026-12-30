//! Registers, sets and maps of bytes over `rhapsode::collections`.

mod input;
pub(crate) mod records;

use std::cell::RefCell;
use std::sync::Arc;

use magnus::{
    Error, RArray, RClass, RString, Ruby, TypedData, Value, function, method, prelude::*,
    typed_data::Obj,
};
use rhapsode::collections::{
    self, Change, Claim, Frame as _, FrameLimits, MapEdit, Read, RegisterEdit, SetEdit, Snapshot,
};
use rhapsode::domain::{Dot, Scope};

use crate::{convert, error, error::Refused};

// magnus wraps only types that are `Send`.
type Bytes = Arc<[u8]>;
type Register = collections::MultiValueRegister<Bytes>;
type Set = collections::ObservedSet<Bytes>;
type Map = collections::ObservedMap<Bytes, Bytes>;

// The families differ in their edits and reads, and share the rest under different types.
macro_rules! collection {
    ($class:ident, $owner:ty, $edit:ty, $snapshot:path, $thaw:path) => {
        impl $class {
            fn new(args: &[Value]) -> Result<Self, Error> {
                let (scope, writer, limits) = input::new(args)?;
                Ok(Self(RefCell::new(<$owner>::new(scope, writer, limits))))
            }

            fn restore(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
                let (frame, writer, limits) = input::restore(args)?;
                let bounds = FrameLimits::default();
                let state = convert::decode_bytes(ruby, frame, bounds.max_bytes(), |bytes| {
                    Snapshot::from_bytes(bytes, bounds)
                })?;
                let scope = state.scope();
                let owner = <$owner>::restore(state, writer, limits)
                    .map_err(|e| error::collection(ruby, scope, e))?;
                Ok(Self(RefCell::new(owner)))
            }

            fn scope(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
                let scope = this.0.borrow().scope();
                records::scope(ruby, scope)
            }

            fn station(&self) -> u32 {
                self.0.borrow().station()
            }

            fn limits(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
                let limits = this.0.borrow().limits();
                records::limits(ruby, limits)
            }

            // The only way to a mutable replica. Arguments come converted, because
            // Ruby code between the check and the borrow could freeze the writer.
            fn mutate<T>(
                ruby: &Ruby,
                this: Obj<Self>,
                f: impl FnOnce(&mut $owner) -> Result<T, Refused>,
            ) -> Result<T, Error> {
                this.check_frozen()?;
                let result = f(&mut this.0.borrow_mut());
                result.map_err(|refused| {
                    let scope = this.0.borrow().scope();
                    refused.report(ruby, scope)
                })
            }

            fn set_limits(ruby: &Ruby, this: Obj<Self>, args: &[Value]) -> Result<(), Error> {
                this.check_frozen()?;
                let next = input::set_limits(ruby, args)?;
                Self::mutate(ruby, this, |owner| {
                    Ok(owner.set_limits(next.over(owner.limits()))?)
                })
            }

            fn snapshot(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
                let frame = this.0.borrow().snapshot().to_bytes(FrameLimits::default());
                convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
            }

            fn claim(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
                let frame = this.0.borrow().claim().to_bytes(FrameLimits::default());
                convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
            }

            fn changes_since(ruby: &Ruby, this: &Self, claim: Value) -> Result<RString, Error> {
                let bounds = FrameLimits::default();
                let claim = convert::decode_bytes(ruby, claim, bounds.max_bytes(), |bytes| {
                    Claim::from_bytes(bytes, bounds)
                })?;
                let (scope, change) = {
                    let borrowed = this.0.borrow();
                    (borrowed.scope(), borrowed.changes_since(&claim))
                };
                drop(claim);
                let change = change.map_err(|e| error::collection(ruby, scope, e))?;
                let encoded = change.to_bytes(bounds);
                drop(change);
                let frame = encoded.map_err(|e| error::frame(ruby, e))?;
                convert::frame(ruby, &frame)
            }

            // Runs no Ruby code unless it refuses, and a bool cannot fail to be built.
            fn receive(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<bool, Error> {
                this.check_frozen()?;
                let bounds = FrameLimits::default();
                let change = convert::decode_bytes(ruby, frame, bounds.max_bytes(), |bytes| {
                    Change::from_bytes(bytes, bounds)
                })?;
                Self::mutate(ruby, this, move |owner| Ok(owner.receive(&change)?))
            }

            // Allocating the frame runs no Ruby code. Building a record does, and that code can
            // freeze the writer, call back into it, or suspend a fiber. So the caller builds
            // `scope` before allocating `edits`, `mutate` drops `edits` before any refusal, and
            // `applied` moves `events` into Ruby before building records.
            fn apply(
                ruby: &Ruby,
                this: Obj<Self>,
                scope: Value,
                edits: Vec<$edit>,
            ) -> Result<Value, Error> {
                let (change, events) = Self::mutate(ruby, this, move |owner| {
                    let edit = owner.prepare(edits)?;
                    let frame = edit.change().to_bytes(FrameLimits::default());
                    #[cfg(unreported_edits)]
                    let frame =
                        frame.and(Err::<Vec<u8>, _>(rhapsode::FrameError::BufferUnavailable));
                    let change = convert::frame(ruby, &frame?)?;
                    let (_, events) = edit.commit().into_parts();
                    Ok((change, events))
                })?;
                records::applied(ruby, scope, change, events)
                    .map_err(|e| error::unrecorded(ruby, e))
            }

            fn apply_batch(ruby: &Ruby, this: Obj<Self>, edits: Value) -> Result<Value, Error> {
                this.check_frozen()?;
                let snapshot = input::batch_frozen(ruby, edits, $snapshot)?;
                let scope = Self::scope(ruby, &this)?;
                let edits = input::thaw_batch(ruby, snapshot, $thaw)?;
                Self::apply(ruby, this, scope, edits)
            }

            fn define_shared(class: RClass) -> Result<(), Error> {
                $class::class(&Ruby::get_with(class));
                class.define_singleton_method("new", function!($class::new, -1))?;
                class.define_singleton_method("restore", function!($class::restore, -1))?;
                class.define_method("scope", method!($class::scope, 0))?;
                class.define_method("station", method!($class::station, 0))?;
                class.define_method("limits", method!($class::limits, 0))?;
                class.define_method("set_limits", method!($class::set_limits, -1))?;
                class.define_method("snapshot", method!($class::snapshot, 0))?;
                class.define_method("claim", method!($class::claim, 0))?;
                class.define_method("changes_since", method!($class::changes_since, 1))?;
                class.define_method("receive", method!($class::receive, 1))?;
                class.define_method("apply_batch", method!($class::apply_batch, 1))
            }
        }
    };
}

// What a set and a map have alike, since both hold keys.
macro_rules! keyed {
    ($class:ident, $keys:ident, $edit:ident) => {
        impl $class {
            fn size(&self) -> usize {
                self.0.borrow().len()
            }

            fn is_empty(&self) -> bool {
                self.0.borrow().is_empty()
            }

            fn includes(ruby: &Ruby, this: &Self, key: Value) -> Result<bool, Error> {
                let key = input::item(ruby, key)?;
                Ok(this.0.borrow().contains(&key))
            }

            /// Present keys in lexicographic byte order.
            fn keys(ruby: &Ruby, this: &Self) -> Result<RArray, Error> {
                let keys: Vec<Bytes> = this.0.borrow().$keys().cloned().collect();
                ruby.ary_try_from_iter(keys.iter().map(|key| convert::frame(ruby, key)))
            }

            /// Yields what is present now, and borrows nothing meanwhile.
            fn each(ruby: &Ruby, this: Obj<Self>) -> Result<Value, Error> {
                if !ruby.block_given() {
                    return Ok(this.enumeratorize("each", ()).as_value());
                }
                let scope = this.0.borrow().scope();
                // Ruby owns the copy, because it can drop a suspended enumerator, and this frame
                // with it, without ever returning here.
                let items = Self::items(ruby, &this)?;
                for i in 0..items.len() {
                    let item = Self::item(ruby, scope, items.entry(i as isize)?)?;
                    let _: Value = ruby.yield_value(item)?;
                }
                Ok(this.as_value())
            }

            fn remove(ruby: &Ruby, this: Obj<Self>, key: Value) -> Result<Value, Error> {
                this.check_frozen()?;
                let key = input::item_frozen(ruby, key)?;
                let scope = Self::scope(ruby, &this)?;
                Self::apply(
                    ruby,
                    this,
                    scope,
                    vec![$edit::Remove(input::frozen_to_bytes(key))],
                )
            }

            fn define_keyed(class: RClass) -> Result<(), Error> {
                let ruby = &Ruby::get_with(class);
                class.include_module(ruby.module_enumerable())?;
                class.define_method("each", method!($class::each, 0))?;
                class.define_method("size", method!($class::size, 0))?;
                class.define_alias("length", "size")?;
                class.define_method("empty?", method!($class::is_empty, 0))?;
                class.define_method("include?", method!($class::includes, 1))?;
                // That of Enumerable would build every item.
                class.define_alias("member?", "include?")?;
                class.define_method("keys", method!($class::keys, 0))?;
                class.define_method("remove", method!($class::remove, 1))
            }
        }
    };
}

/// How many versions there are, and the only one. A copy, because its record is built when
/// nothing is borrowed.
type Shown = (usize, Option<(Dot, Bytes)>);

fn shown(read: Read<'_, Bytes>) -> Shown {
    match read {
        Read::Empty => (0, None),
        Read::One { dot, value } => (1, Some((dot, value.clone()))),
        Read::Concurrent { versions } => (versions, None),
    }
}

fn copied<'a>(versions: impl Iterator<Item = (Dot, &'a Bytes)>) -> Vec<(Dot, Bytes)> {
    versions.map(|(dot, value)| (dot, value.clone())).collect()
}

/// Concurrent assignments survive until observed by an assignment or clear.
#[magnus::wrap(class = "Rhapsode::MultiValueRegister", free_immediately)]
struct MultiValueRegister(RefCell<Register>);

collection!(
    MultiValueRegister,
    Register,
    RegisterEdit<Bytes>,
    input::register_snapshot,
    input::register_thaw
);

impl MultiValueRegister {
    fn read(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
        let (scope, read) = (this.0.borrow().scope(), shown(this.0.borrow().read()));
        records::read(ruby, scope, records::reading(ruby, read)?)
    }

    fn versions(ruby: &Ruby, this: &Self) -> Result<RArray, Error> {
        let scope = Self::scope(ruby, this)?;
        let versions = copied(this.0.borrow().versions());
        records::versions(ruby, scope, versions)
    }

    fn assign(ruby: &Ruby, this: Obj<Self>, value: Value) -> Result<Value, Error> {
        this.check_frozen()?;
        let value = input::item_frozen(ruby, value)?;
        let scope = Self::scope(ruby, &this)?;
        Self::apply(
            ruby,
            this,
            scope,
            vec![RegisterEdit::Assign(input::frozen_to_bytes(value))],
        )
    }

    fn clear(ruby: &Ruby, this: Obj<Self>) -> Result<Value, Error> {
        this.check_frozen()?;
        let scope = Self::scope(ruby, &this)?;
        Self::apply(ruby, this, scope, vec![RegisterEdit::Clear])
    }
}

/// Removal observes only the additions already known for that key.
#[magnus::wrap(class = "Rhapsode::ObservedSet", free_immediately)]
struct ObservedSet(RefCell<Set>);

collection!(
    ObservedSet,
    Set,
    SetEdit<Bytes>,
    input::set_snapshot,
    input::set_thaw
);
keyed!(ObservedSet, iter, SetEdit);

impl ObservedSet {
    fn items(ruby: &Ruby, this: &Self) -> Result<RArray, Error> {
        Self::keys(ruby, this)
    }

    fn item(_: &Ruby, _: Scope, key: Value) -> Result<Value, Error> {
        Ok(key)
    }

    fn additions(ruby: &Ruby, this: &Self, key: Value) -> Result<RArray, Error> {
        let scope = Self::scope(ruby, this)?;
        let key = input::item(ruby, key)?;
        let dots: Vec<Dot> = this.0.borrow().additions(&key).collect();
        drop(key);
        records::elements(ruby, scope, dots)
    }

    fn insert(ruby: &Ruby, this: Obj<Self>, key: Value) -> Result<Value, Error> {
        this.check_frozen()?;
        let key = input::item_frozen(ruby, key)?;
        let scope = Self::scope(ruby, &this)?;
        Self::apply(
            ruby,
            this,
            scope,
            vec![SetEdit::Insert(input::frozen_to_bytes(key))],
        )
    }

    fn receive_delta(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<Value, Error> {
        this.check_frozen()?;
        let bounds = FrameLimits::default();
        let change = convert::decode_bytes(ruby, frame, bounds.max_bytes(), |bytes| {
            Change::from_bytes(bytes, bounds)
        })?;
        let delta = Self::mutate(ruby, this, move |owner| Ok(owner.receive_delta(&change)?))?;
        records::set_delta(ruby, delta).map_err(|e| error::undeltaed(ruby, e))
    }
}

/// A put or a removal ends only the versions already known for that key.
#[magnus::wrap(class = "Rhapsode::ObservedMap", free_immediately)]
struct ObservedMap(RefCell<Map>);

collection!(
    ObservedMap,
    Map,
    MapEdit<Bytes, Bytes>,
    input::map_snapshot,
    input::map_thaw
);
keyed!(ObservedMap, keys, MapEdit);

impl ObservedMap {
    fn items(ruby: &Ruby, this: &Self) -> Result<RArray, Error> {
        let items: Vec<(Bytes, Shown)> = {
            let map = this.0.borrow();
            map.iter()
                .map(|(key, read)| (key.clone(), shown(read)))
                .collect()
        };
        ruby.ary_try_from_iter(
            items.into_iter().map(|(key, read)| {
                Ok((convert::frame(ruby, &key)?, records::reading(ruby, read)?))
            }),
        )
    }

    /// A key with what `get` reads for it.
    fn item(
        ruby: &Ruby,
        scope: Scope,
        (key, read): (Value, records::Reading),
    ) -> Result<RArray, Error> {
        let read = records::read(ruby, scope, read)?;
        Ok(ruby.ary_new_from_values(&[key, read]))
    }

    fn get(ruby: &Ruby, this: &Self, key: Value) -> Result<Value, Error> {
        let key = input::item(ruby, key)?;
        let (scope, read) = (this.0.borrow().scope(), shown(this.0.borrow().get(&key)));
        drop(key);
        records::read(ruby, scope, records::reading(ruby, read)?)
    }

    fn versions(ruby: &Ruby, this: &Self, key: Value) -> Result<RArray, Error> {
        let scope = Self::scope(ruby, this)?;
        let key = input::item(ruby, key)?;
        let versions = copied(this.0.borrow().versions(&key));
        drop(key);
        records::versions(ruby, scope, versions)
    }

    fn put(ruby: &Ruby, this: Obj<Self>, key: Value, value: Value) -> Result<Value, Error> {
        this.check_frozen()?;
        let (key, value) = input::entry_frozen(ruby, key, value)?;
        let scope = Self::scope(ruby, &this)?;
        Self::apply(
            ruby,
            this,
            scope,
            vec![MapEdit::Put(
                input::frozen_to_bytes(key),
                input::frozen_to_bytes(value),
            )],
        )
    }

    fn receive_delta(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<Value, Error> {
        this.check_frozen()?;
        let bounds = FrameLimits::default();
        // Snapshot the input into a frozen Ruby String and build Scope BEFORE decoding the
        // Change so no Rust buffers live across Scope construction if a fiber suspends.
        let frame = convert::frozen_bytes(ruby, frame, bounds.max_bytes())?;
        let scope = Self::scope(ruby, &this)?;
        let change =
            convert::decode_rstring(ruby, frame, |bytes| Change::from_bytes(bytes, bounds))?;
        let delta = Self::mutate(ruby, this, move |owner| Ok(owner.receive_delta(&change)?))?;
        records::map_delta(ruby, scope, delta).map_err(|e| error::undeltaed(ruby, e))
    }
}

pub(crate) fn define(register: RClass, set: RClass, map: RClass) -> Result<(), Error> {
    MultiValueRegister::define_shared(register)?;
    register.define_method("read", method!(MultiValueRegister::read, 0))?;
    register.define_method("versions", method!(MultiValueRegister::versions, 0))?;
    register.define_method("assign", method!(MultiValueRegister::assign, 1))?;
    register.define_method("clear", method!(MultiValueRegister::clear, 0))?;

    ObservedSet::define_shared(set)?;
    ObservedSet::define_keyed(set)?;
    set.define_method("additions", method!(ObservedSet::additions, 1))?;
    set.define_method("insert", method!(ObservedSet::insert, 1))?;
    set.define_method("receive_delta", method!(ObservedSet::receive_delta, 1))?;

    ObservedMap::define_shared(map)?;
    ObservedMap::define_keyed(map)?;
    map.define_alias("key?", "include?")?;
    map.define_method("get", method!(ObservedMap::get, 1))?;
    map.define_method("versions", method!(ObservedMap::versions, 1))?;
    map.define_method("put", method!(ObservedMap::put, 2))?;
    map.define_method("receive_delta", method!(ObservedMap::receive_delta, 1))
}

/// Attaches the defaults and the check of `CollectionLimits.new`.
pub(crate) fn define_limits(class: RClass) -> Result<(), Error> {
    class.define_private_method("defaults", method!(input::defaults, 0))?;
    class.define_private_method("check", method!(input::check, 0))
}
