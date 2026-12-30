//! An exclusive writer over a bounded, mergeable scalar sequence.

use std::cell::RefCell;
use std::ops::Range;

use magnus::{
    Error, Integer, RArray, RClass, RHash, RString, Ruby, TryConvert, TypedData, Value, function,
    method,
    prelude::*,
    scan_args::{get_kwargs, scan_args},
    typed_data::Obj,
};
use rhapsode::Writer;
use rhapsode::text::coords::{self, LineCol};
use rhapsode::text::{Bias, Change, Claim, DocumentId, Snapshot, TextLimits};

use crate::{
    collections::records,
    convert::{self, Int},
    error,
};

#[magnus::wrap(class = "Rhapsode::Text", free_immediately)]
struct Text {
    owner: RefCell<rhapsode::Text>,
    limits: TextLimits,
}

fn arguments<T: TryConvert>(ruby: &Ruby, args: &[Value]) -> Result<(T, Writer, TextLimits), Error> {
    let args = scan_args::<(T,), (), (), (), RHash, ()>(args)?;
    let keywords = get_kwargs::<_, (Int<u32>,), (Option<Int<usize>>,), ()>(
        args.keywords,
        &["exclusive_station"],
        &["max_retained"],
    )?;
    let (Int(station),) = keywords.required;
    let (max,) = keywords.optional;
    let limits = match max {
        Some(Int(max)) => convert::text_limits(ruby, max)?,
        None => TextLimits::default(),
    };
    let (first,) = args.required;
    Ok((first, Writer::assume_exclusive(station), limits))
}

impl Text {
    fn new(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
        let (Int(document), writer, limits) = arguments(ruby, args)?;
        let owner = rhapsode::Text::new(DocumentId(document), writer, limits);
        Ok(Self {
            owner: RefCell::new(owner),
            limits,
        })
    }

    fn restore(ruby: &Ruby, args: &[Value]) -> Result<Self, Error> {
        let (frame, writer, limits) = arguments::<Value>(ruby, args)?;
        let snapshot = convert::decode_bytes(ruby, frame, TextLimits::MAX.max_bytes(), |bytes| {
            Snapshot::from_bytes(bytes, limits)
        })?;
        let owner =
            rhapsode::Text::restore(snapshot, writer, limits).map_err(|e| error::text(ruby, e))?;
        Ok(Self {
            owner: RefCell::new(owner),
            limits,
        })
    }

    fn document(ruby: &Ruby, this: &Self) -> Result<Integer, Error> {
        let DocumentId(document) = this.owner.borrow().document();
        convert::integer(ruby, document)
    }

    fn station(&self) -> u32 {
        self.owner.borrow().station()
    }

    fn max_retained(&self) -> usize {
        self.limits.max_retained()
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

    fn slice(
        ruby: &Ruby,
        this: &Self,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
    ) -> Result<RString, Error> {
        let result = this.owner.borrow().slice(start as usize..stop as usize);
        let text = result.map_err(|e| error::text(ruby, e))?;
        convert::text(ruby, &text)
    }

    fn anchor_at(ruby: &Ruby, this: &Self, args: &[Value]) -> Result<RString, Error> {
        let args = scan_args::<(Int<u32>,), (Option<Value>,), (), (), (), ()>(args)?;
        let (Int(offset),) = args.required;
        let bias = args
            .optional
            .0
            .map(|value| convert::bias(ruby, value))
            .transpose()?
            .unwrap_or(Bias::Left);
        let result = this.owner.borrow().anchor_at(offset as usize, bias);
        let anchor = result.map_err(|e| error::text(ruby, e))?;
        convert::frame(ruby, &anchor.to_bytes())
    }

    fn resolve_anchor(ruby: &Ruby, this: &Self, anchor: Value) -> Result<Option<usize>, Error> {
        let anchor = convert::anchor(ruby, anchor)?;
        let result = this.owner.borrow().resolve_anchor(anchor);
        result.map_err(|e| error::text(ruby, e))
    }

    /// Build a zero-tombstone snapshot for a fresh generation ID.
    ///
    /// Cutover preconditions: freeze writes on the old generation, drain every participating
    /// writer's acknowledged frontier via `claim` / `changes_since`, fence or reconcile
    /// unreachable writers, share one compacted base under a reserved non-writing `seed_station`,
    /// and invalidate or replace old anchors.
    fn compact_snapshot(ruby: &Ruby, this: &Self, args: &[Value]) -> Result<RString, Error> {
        let args = scan_args::<(Int<u128>,), (), (), (), RHash, ()>(args)?;
        let keywords = get_kwargs::<_, (Int<u32>,), (Option<Option<Int<usize>>>,), ()>(
            args.keywords,
            &["seed_station"],
            &["max_retained"],
        )?;
        let (Int(next_document),) = args.required;
        let (Int(seed_station),) = keywords.required;
        let limits = match keywords.optional.0.flatten() {
            Some(Int(max)) => convert::text_limits(ruby, max)?,
            None => this.limits,
        };
        let result =
            this.owner
                .borrow()
                .compact_snapshot(DocumentId(next_document), seed_station, limits);
        let snapshot = result.map_err(|e| error::text(ruby, e))?;
        let encoded = snapshot.to_bytes();
        drop(snapshot);
        let frame = encoded.map_err(|e| error::frame(ruby, e))?;
        convert::frame(ruby, &frame)
    }

    fn utf16_length(&self) -> usize {
        coords::utf16_len(&*self.owner.borrow())
    }

    fn utf8_length(&self) -> usize {
        coords::utf8_len(&*self.owner.borrow())
    }

    fn line_count(&self) -> usize {
        coords::line_count(&*self.owner.borrow())
    }

    fn scalar_to_utf16(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = coords::scalar_to_utf16(&*this.owner.borrow(), offset as usize);
        result.map_err(|e| error::coord(ruby, e))
    }

    fn utf16_to_scalar(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = coords::utf16_to_scalar(&*this.owner.borrow(), offset as usize);
        result.map_err(|e| error::coord(ruby, e))
    }

    fn scalar_to_utf8(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = coords::scalar_to_utf8(&*this.owner.borrow(), offset as usize);
        result.map_err(|e| error::coord(ruby, e))
    }

    fn utf8_to_scalar(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = coords::utf8_to_scalar(&*this.owner.borrow(), offset as usize);
        result.map_err(|e| error::coord(ruby, e))
    }

    fn offset_to_line_col(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<Value, Error> {
        let result = coords::offset_to_line_col(&*this.owner.borrow(), offset as usize);
        let lc = result.map_err(|e| error::coord(ruby, e))?;
        records::line_col(ruby, lc)
    }

    fn line_col_to_offset(
        ruby: &Ruby,
        this: &Self,
        Int(line): Int<u32>,
        Int(column): Int<u32>,
    ) -> Result<usize, Error> {
        let result = coords::line_col_to_offset(
            &*this.owner.borrow(),
            LineCol {
                line: line as usize,
                column: column as usize,
            },
        );
        result.map_err(|e| error::coord(ruby, e))
    }

    fn insert(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(offset): Int<u32>,
        text: Value,
    ) -> Result<RString, Error> {
        let text = convert::replacement(ruby, text)?;
        Self::edit(ruby, this, offset..offset, text)
    }

    fn delete(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
    ) -> Result<RString, Error> {
        Self::edit(ruby, this, start..stop, String::new())
    }

    fn replace(
        ruby: &Ruby,
        this: Obj<Self>,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
        text: Value,
    ) -> Result<RString, Error> {
        let text = convert::replacement(ruby, text)?;
        Self::edit(ruby, this, start..stop, text)
    }

    // The only way to a mutable replica. Arguments come converted, because Ruby
    // code between the check and the borrow could freeze the writer.
    fn mutate<T>(this: Obj<Self>, f: impl FnOnce(&mut rhapsode::Text) -> T) -> Result<T, Error> {
        this.check_frozen()?;
        Ok(f(&mut this.owner.borrow_mut()))
    }

    fn edit(
        ruby: &Ruby,
        this: Obj<Self>,
        range: Range<u32>,
        text: String,
    ) -> Result<RString, Error> {
        this.check_frozen()?;
        let range = range.start as usize..range.end as usize;
        let result = Self::mutate(this, move |owner| owner.replace(range, &text))?;
        let change = result.map_err(|e| error::text(ruby, e))?;
        let frame = change.to_bytes();
        drop(change);
        #[cfg(unreported_edits)]
        let frame = frame.and(Err::<Vec<u8>, _>(rhapsode::FrameError::BufferUnavailable));
        let encoded = frame
            .ok()
            .and_then(|frame| convert::frame(ruby, &frame).ok());
        encoded.ok_or_else(|| error::unreported(ruby))
    }

    fn snapshot(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.owner.borrow().snapshot().to_bytes();
        let frame = frame.map_err(|e| error::frame(ruby, e))?;
        convert::frame(ruby, &frame)
    }

    fn claim(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.owner.borrow().claim().to_bytes();
        let frame = frame.map_err(|e| error::frame(ruby, e))?;
        convert::frame(ruby, &frame)
    }

    fn changes_since(ruby: &Ruby, this: &Self, claim: Value) -> Result<RString, Error> {
        let claim =
            convert::decode_bytes(ruby, claim, TextLimits::MAX.max_claim_bytes(), |bytes| {
                Claim::from_bytes(bytes, this.limits)
            })?;
        let change = this.owner.borrow().changes_since(&claim);
        drop(claim);
        let change = change.map_err(|e| error::text(ruby, e))?;
        let encoded = change.to_bytes();
        drop(change);
        let frame = encoded.map_err(|e| error::frame(ruby, e))?;
        convert::frame(ruby, &frame)
    }

    fn receive(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<bool, Error> {
        this.check_frozen()?;
        let change = convert::decode_bytes(ruby, frame, TextLimits::MAX.max_bytes(), |bytes| {
            Change::from_bytes(bytes, this.limits)
        })?;
        let result = Self::mutate(this, move |owner| owner.receive(&change))?;
        result.map_err(|e| error::text(ruby, e))
    }

    fn receive_delta(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<RArray, Error> {
        this.check_frozen()?;
        let change = convert::decode_bytes(ruby, frame, TextLimits::MAX.max_bytes(), |bytes| {
            Change::from_bytes(bytes, this.limits)
        })?;
        let result = Self::mutate(this, move |owner| owner.receive_delta(&change))?;
        let deltas = result.map_err(|e| error::text(ruby, e))?;
        records::text_deltas(ruby, deltas).map_err(|e| error::undeltaed(ruby, e))
    }
}

pub(crate) fn define(class: RClass) -> Result<(), Error> {
    Text::class(&Ruby::get_with(class));
    class.const_set("MAX_RETAINED", TextLimits::MAX.max_retained())?;
    class.const_set("DEFAULT_MAX_RETAINED", TextLimits::default().max_retained())?;
    class.define_singleton_method("new", function!(Text::new, -1))?;
    class.define_singleton_method("restore", function!(Text::restore, -1))?;
    class.define_method("document", method!(Text::document, 0))?;
    class.define_method("station", method!(Text::station, 0))?;
    class.define_method("max_retained", method!(Text::max_retained, 0))?;
    class.define_method("length", method!(Text::length, 0))?;
    class.define_alias("size", "length")?;
    class.define_method("empty?", method!(Text::is_empty, 0))?;
    class.define_method("text", method!(Text::text, 0))?;
    class.define_alias("to_s", "text")?;
    class.define_method("slice", method!(Text::slice, 2))?;
    class.define_method("anchor_at", method!(Text::anchor_at, -1))?;
    class.define_method("resolve_anchor", method!(Text::resolve_anchor, 1))?;
    class.define_method("compact_snapshot", method!(Text::compact_snapshot, -1))?;
    class.define_method("utf16_length", method!(Text::utf16_length, 0))?;
    class.define_method("utf8_length", method!(Text::utf8_length, 0))?;
    class.define_method("line_count", method!(Text::line_count, 0))?;
    class.define_method("scalar_to_utf16", method!(Text::scalar_to_utf16, 1))?;
    class.define_method("utf16_to_scalar", method!(Text::utf16_to_scalar, 1))?;
    class.define_method("scalar_to_utf8", method!(Text::scalar_to_utf8, 1))?;
    class.define_method("utf8_to_scalar", method!(Text::utf8_to_scalar, 1))?;
    class.define_method("offset_to_line_col", method!(Text::offset_to_line_col, 1))?;
    class.define_method("line_col_to_offset", method!(Text::line_col_to_offset, 2))?;
    class.define_method("insert", method!(Text::insert, 2))?;
    class.define_method("delete", method!(Text::delete, 2))?;
    class.define_method("replace", method!(Text::replace, 3))?;
    class.define_method("snapshot", method!(Text::snapshot, 0))?;
    class.define_method("claim", method!(Text::claim, 0))?;
    class.define_method("changes_since", method!(Text::changes_since, 1))?;
    class.define_method("receive", method!(Text::receive, 1))?;
    class.define_method("receive_delta", method!(Text::receive_delta, 1))
}
