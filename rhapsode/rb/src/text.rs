//! An exclusive writer over a bounded, mergeable scalar sequence.

use std::cell::RefCell;
use std::ops::Range;

use magnus::{
    Error, Integer, RClass, RHash, RString, Ruby, TryConvert, Value, function, method,
    prelude::*,
    scan_args::{get_kwargs, scan_args},
    typed_data::Obj,
};
use rhapsode::{Claim, DocumentId, FrameError, Limits, Rhapsode, Snapshot, Update, Writer};

use crate::{
    convert::{self, Int},
    error,
};

#[magnus::wrap(class = "Rhapsode::Text", free_immediately)]
struct Text {
    owner: RefCell<Rhapsode>,
    limits: Limits,
}

fn arguments<T: TryConvert>(ruby: &Ruby, args: &[Value]) -> Result<(T, Writer, Limits), Error> {
    let args = scan_args::<(T,), (), (), (), RHash, ()>(args)?;
    let keywords = get_kwargs::<_, (Int<u32>,), (Option<Int<usize>>,), ()>(
        args.keywords,
        &["exclusive_station"],
        &["max_retained"],
    )?;
    let (Int(station),) = keywords.required;
    let (max,) = keywords.optional;
    let ceiling = Limits::MAX_RETAINED;
    let max = max.map_or(ceiling, |Int(max)| max);
    let max = convert::at_most(ruby, "max_retained", max, ceiling)?;
    let (first,) = args.required;
    Ok((
        first,
        Writer::assume_exclusive(station),
        Limits::at_most(max),
    ))
}

impl Text {
    fn new(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
        let (Int(document), writer, limits) = arguments(ruby, args)?;
        let owner = Rhapsode::new(DocumentId(document), writer, limits);
        Ok(Self {
            owner: RefCell::new(owner),
            limits,
        })
    }

    fn restore(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
        let (frame, writer, limits) = arguments::<Value>(ruby, args)?;
        let frame = convert::bytes(ruby, frame, Snapshot::MAX_BYTES)?;
        let snapshot = Snapshot::from_bytes(&frame, limits).map_err(|e| error::frame(ruby, e))?;
        let owner =
            Rhapsode::restore(writer, snapshot, limits).map_err(|e| error::text(ruby, e))?;
        Ok(Self {
            owner: RefCell::new(owner),
            limits,
        })
    }

    fn document(ruby: &Ruby, this: &Self) -> Integer {
        let DocumentId(document) = this.owner.borrow().snapshot().document();
        convert::integer(ruby, document)
    }

    fn length(&self) -> usize {
        self.owner.borrow().len()
    }

    fn is_empty(&self) -> bool {
        self.owner.borrow().is_empty()
    }

    fn text(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let text = this.owner.borrow().text();
        convert::text(ruby, &text)
    }

    fn insert(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(offset): Int<u32>,
        text: Value,
    ) -> Result<RString, Error> {
        let text = convert::replacement(ruby, text)?;
        Self::edit(ruby, this, offset..offset, &text)
    }

    fn delete(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
    ) -> Result<RString, Error> {
        Self::edit(ruby, this, start..stop, "")
    }

    fn replace(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
        text: Value,
    ) -> Result<RString, Error> {
        let text = convert::replacement(ruby, text)?;
        Self::edit(ruby, this, start..stop, &text)
    }

    fn edit(ruby: &Ruby, this: Obj<Self>, range: Range<u32>, text: &str) -> Result<RString, Error> {
        this.check_frozen()?;
        let range = range.start as usize..range.end as usize;
        let result = this.owner.borrow_mut().replace(range, text);
        let change = result.map_err(|e| error::text(ruby, e))?;
        change
            .to_bytes()
            .ok()
            .and_then(|frame| convert::frame(ruby, &frame).ok())
            .ok_or_else(|| error::unreported(ruby))
    }

    fn snapshot(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.owner.borrow().snapshot().to_bytes();
        convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
    }

    fn claim(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.owner.borrow().claim().to_bytes();
        convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
    }

    fn changes_since(ruby: &Ruby, this: &Self, claim: Value) -> Result<RString, Error> {
        let claim = convert::bytes(ruby, claim, Claim::MAX_BYTES)?;
        let claim = Claim::from_bytes(&claim, this.limits).map_err(|e| error::frame(ruby, e))?;
        let change = this.owner.borrow().changes_since(&claim);
        let frame = change.map_err(|e| error::text(ruby, e))?.to_bytes();
        convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
    }

    fn receive(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<(), Error> {
        this.check_frozen()?;
        let frame = convert::bytes(ruby, frame, Update::MAX_BYTES)?;
        let update = Update::from_bytes(&frame, this.limits).map_err(|e| error::frame(ruby, e))?;
        let result = match update {
            Update::Snapshot(snapshot) => this.owner.borrow_mut().receive(&snapshot),
            Update::Change(change) => this.owner.borrow_mut().receive_change(&change),
            _ => return Err(error::frame(ruby, FrameError::InvalidFormat)),
        };
        result.map(drop).map_err(|e| error::text(ruby, e))
    }
}

pub(crate) fn define(class: RClass) -> Result<(), Error> {
    class.define_singleton_method("new", function!(Text::new, -1))?;
    class.define_singleton_method("restore", function!(Text::restore, -1))?;
    class.define_method("document", method!(Text::document, 0))?;
    class.define_method("length", method!(Text::length, 0))?;
    class.define_alias("size", "length")?;
    class.define_method("empty?", method!(Text::is_empty, 0))?;
    class.define_method("text", method!(Text::text, 0))?;
    class.define_alias("to_s", "text")?;
    class.define_method("insert", method!(Text::insert, 2))?;
    class.define_method("delete", method!(Text::delete, 2))?;
    class.define_method("replace", method!(Text::replace, 3))?;
    class.define_method("snapshot", method!(Text::snapshot, 0))?;
    class.define_method("claim", method!(Text::claim, 0))?;
    class.define_method("changes_since", method!(Text::changes_since, 1))?;
    class.define_method("receive", method!(Text::receive, 1))
}
