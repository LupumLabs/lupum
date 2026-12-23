//! Checked byte collections. Both families use Rhapsody's native v1 frames.

mod input;
pub(crate) mod records;

use std::cell::RefCell;
use std::sync::Arc;

use magnus::{
    Error, RArray, RClass, RString, Ruby, Value, function, method, prelude::*, typed_data::Obj,
};
use rhapsody::{
    Limits, RegisterEdit, SetEdit, Writer,
    wire::{WireError, WireLimits},
};

use crate::{convert, error};
use input::MAX_BATCH;

// magnus wraps only types that are `Send`.
type Bytes = Arc<[u8]>;

const MAX_ITEM: usize = 4_096;
// Up to 64 MiB of payloads, plus live dots, sparse contexts and framing.
const MAX_FRAME: usize = 72 << 20;

fn policy(limits: Limits) -> WireLimits {
    WireLimits::new(MAX_FRAME, MAX_ITEM, limits)
}

mod register_wire {
    pub(super) use rhapsody::wire::{
        decode_register_change as decode_change, decode_register_claim as decode_claim,
        decode_register_snapshot as decode_snapshot, encode_register_change as encode_change,
        encode_register_claim as encode_claim, encode_register_snapshot as encode_snapshot,
    };
}

mod set_wire {
    pub(super) use rhapsody::wire::{
        decode_set_change as decode_change, decode_set_claim as decode_claim,
        decode_set_snapshot as decode_snapshot, encode_set_change as encode_change,
        encode_set_claim as encode_claim, encode_set_snapshot as encode_snapshot,
    };
}

// Keep the families statically distinct while sharing ownership, admission and
// publication.
macro_rules! collection {
    ($class:ident, $codec:ident, $edit:ident, $parse:path) => {
        impl $class {
            fn new(args: &[Value]) -> Result<Self, Error> {
                let (identity, writer, limits) = input::new(args)?;
                let owner = rhapsody::$class::new(identity, writer, limits);
                Ok(Self(RefCell::new(owner)))
            }

            fn restore(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
                let (frame, writer, limits) = input::restore(args)?;
                let frame = convert::bytes(ruby, frame, MAX_FRAME)?;
                let owner = $codec::decode_snapshot(&frame, policy(limits))
                    .and_then(|state| Ok(rhapsody::$class::resume(state, writer, limits)?))
                    .map_err(|e| error::wire(ruby, e))?;
                Ok(Self(RefCell::new(owner)))
            }

            fn identity(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
                let identity = this.0.borrow().identity();
                records::identity(ruby, identity)
            }

            fn writer_station(&self) -> u32 {
                self.0.borrow().writer_station()
            }

            fn limits(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
                let limits = this.0.borrow().limits();
                records::limits(ruby, limits)
            }

            fn set_limits(ruby: &Ruby, this: Obj<Self>, args: &[Value]) -> Result<(), Error> {
                this.check_frozen()?;
                let held = this.0.borrow().limits();
                let next = input::set_limits(ruby, args, held)?;
                let result = this.0.borrow_mut().set_limits(next);
                result.map_err(|e| error::wire(ruby, e.into()))
            }

            fn snapshot(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
                let frame = $codec::encode_snapshot(&this.0.borrow().snapshot());
                convert::frame(ruby, &frame.map_err(|e| error::wire(ruby, e))?)
            }

            fn claim(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
                let frame = $codec::encode_claim(&this.0.borrow().claim());
                convert::frame(ruby, &frame.map_err(|e| error::wire(ruby, e))?)
            }

            fn changes_since(ruby: &Ruby, this: &Self, args: &[Value]) -> Result<Value, Error> {
                let limits = this.0.borrow().limits();
                let (claim, sync) = input::changes_since(ruby, args, limits)?;
                let claim = convert::bytes(ruby, claim, MAX_FRAME)?;
                let claim = $codec::decode_claim(&claim, policy(limits))
                    .map_err(|e| error::wire(ruby, e))?;
                let reply = this.0.borrow().changes_since(&claim, sync);
                let reply = reply.map_err(|e| error::wire(ruby, e.into()))?;
                let frame = $codec::encode_change(reply.change());
                let frame = frame.map_err(|e| error::wire(ruby, e))?;
                records::sync_response(ruby, reply.mode(), &frame)
            }

            fn receive(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<Value, Error> {
                let identity = Self::identity(ruby, &this)?;
                this.check_frozen()?;
                let frame = convert::bytes(ruby, frame, MAX_FRAME)?;
                let limits = policy(this.0.borrow().limits());
                let change = match $codec::decode_change(&frame, limits) {
                    Err(WireError::WrongKind) => {
                        $codec::decode_snapshot(&frame, limits).map(Into::into)
                    }
                    result => result,
                };
                let change = change.map_err(|e| error::wire(ruby, e))?;
                let result = this.0.borrow_mut().receive(&change);
                let receipt = result.map_err(|e| error::wire(ruby, e.into()))?;
                records::receive_receipt(ruby, identity, receipt)
            }

            // Edits a private copy, so that a change without a frame is not kept.
            // Allocating the frame runs no Ruby code. The records around it can.
            fn apply(
                ruby: &Ruby,
                this: Obj<Self>,
                edits: impl IntoIterator<Item = $edit<Bytes>>,
            ) -> Result<Value, Error> {
                let identity = Self::identity(ruby, &this)?;
                this.check_frozen()?;
                let stage = |held: &rhapsody::$class<Bytes>| {
                    let writer = Writer::assume_exclusive(held.writer_station());
                    let mut draft =
                        rhapsody::$class::resume(held.snapshot(), writer, held.limits())?;
                    let (change, events) = draft.apply_batch(edits, MAX_BATCH)?.into_parts();
                    Ok((draft, $codec::encode_change(&change)?, events))
                };
                let staged = stage(&this.0.borrow());
                let (draft, frame, events) = staged.map_err(|e| error::wire(ruby, e))?;
                let change = convert::frame(ruby, &frame)?;
                this.0.replace(draft);
                records::applied(ruby, identity, change, &events)
            }

            fn apply_batch(ruby: &Ruby, this: Obj<Self>, args: &[Value]) -> Result<Value, Error> {
                let edits = input::apply_batch(ruby, args, $parse)?;
                Self::apply(ruby, this, edits)
            }

            fn define_shared(class: RClass) -> Result<(), Error> {
                class.define_singleton_method("new", function!($class::new, -1))?;
                class.define_singleton_method("restore", function!($class::restore, -1))?;
                class.define_method("identity", method!($class::identity, 0))?;
                class.define_method("writer_station", method!($class::writer_station, 0))?;
                class.define_method("limits", method!($class::limits, 0))?;
                class.define_method("set_limits", method!($class::set_limits, -1))?;
                class.define_method("snapshot", method!($class::snapshot, 0))?;
                class.define_method("claim", method!($class::claim, 0))?;
                class.define_method("changes_since", method!($class::changes_since, -1))?;
                class.define_method("receive", method!($class::receive, 1))?;
                class.define_method("apply_batch", method!($class::apply_batch, -1))
            }
        }
    };
}

/// Concurrent assignments survive until observed by an assignment or clear.
#[magnus::wrap(class = "Rhapsode::MultiValueRegister", free_immediately)]
struct MultiValueRegister(RefCell<rhapsody::MultiValueRegister<Bytes>>);

collection!(
    MultiValueRegister,
    register_wire,
    RegisterEdit,
    input::register
);

impl MultiValueRegister {
    fn read(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
        use rhapsody::RegisterRead::*;
        let (versions, only) = match this.0.borrow().read() {
            Empty => (0, None),
            One { element, value } => (1, Some((element, value.clone()))),
            Concurrent { versions } => (versions, None),
        };
        records::register_read(ruby, versions, only)
    }

    fn versions(ruby: &Ruby, this: &Self) -> Result<RArray, Error> {
        let versions: Vec<_> = this
            .0
            .borrow()
            .versions()
            .map(|(element, value)| (element, value.clone()))
            .collect();
        let identity = Self::identity(ruby, this)?;
        ruby.ary_try_from_iter(
            versions
                .into_iter()
                .map(|(element, value)| records::version(ruby, identity, element, &value)),
        )
    }

    fn assign(ruby: &Ruby, this: Obj<Self>, value: Value) -> Result<Value, Error> {
        let value = input::item(ruby, value)?;
        Self::apply(ruby, this, [RegisterEdit::Assign(value)])
    }

    fn clear(ruby: &Ruby, this: Obj<Self>) -> Result<Value, Error> {
        Self::apply(ruby, this, [RegisterEdit::Clear])
    }
}

/// Removal observes only the additions already known for that key.
#[magnus::wrap(class = "Rhapsode::ObservedSet", free_immediately)]
struct ObservedSet(RefCell<rhapsody::ObservedSet<Bytes>>);

collection!(ObservedSet, set_wire, SetEdit, input::set);

impl ObservedSet {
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
        let keys: Vec<Bytes> = this.0.borrow().iter().cloned().collect();
        ruby.ary_try_from_iter(keys.iter().map(|key| convert::frame(ruby, key)))
    }

    fn additions(ruby: &Ruby, this: &Self, key: Value) -> Result<RArray, Error> {
        let key = input::item(ruby, key)?;
        let events: Vec<_> = this.0.borrow().additions(&key).collect();
        let identity = Self::identity(ruby, this)?;
        records::elements(ruby, identity, &events)
    }

    fn insert(ruby: &Ruby, this: Obj<Self>, key: Value) -> Result<Value, Error> {
        let key = input::item(ruby, key)?;
        Self::apply(ruby, this, [SetEdit::Insert(key)])
    }

    fn remove(ruby: &Ruby, this: Obj<Self>, key: Value) -> Result<Value, Error> {
        let key = input::item(ruby, key)?;
        Self::apply(ruby, this, [SetEdit::Remove(key)])
    }
}

pub(crate) fn define(register: RClass, set: RClass) -> Result<(), Error> {
    MultiValueRegister::define_shared(register)?;
    register.define_method("read", method!(MultiValueRegister::read, 0))?;
    register.define_method("versions", method!(MultiValueRegister::versions, 0))?;
    register.define_method("assign", method!(MultiValueRegister::assign, 1))?;
    register.define_method("clear", method!(MultiValueRegister::clear, 0))?;

    ObservedSet::define_shared(set)?;
    set.define_method("size", method!(ObservedSet::size, 0))?;
    set.define_alias("length", "size")?;
    set.define_method("empty?", method!(ObservedSet::is_empty, 0))?;
    set.define_method("include?", method!(ObservedSet::includes, 1))?;
    set.define_method("keys", method!(ObservedSet::keys, 0))?;
    set.define_method("additions", method!(ObservedSet::additions, 1))?;
    set.define_method("insert", method!(ObservedSet::insert, 1))?;
    set.define_method("remove", method!(ObservedSet::remove, 1))
}

/// Attaches the check that `Limits.new` runs.
pub(crate) fn define_limits(class: RClass) -> Result<(), Error> {
    class.define_private_method("check", method!(input::check, 0))
}
