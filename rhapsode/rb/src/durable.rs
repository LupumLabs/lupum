//! Checkpoint writers over a Unix directory, and their replayable decisions.

use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::{cell::RefCell, io, num::NonZeroU32, ops::Range, path::PathBuf};

use magnus::{
    Error, Integer, RArray, RClass, RHash, RString, Ruby, TryConvert, TypedData, Value, function,
    method,
    prelude::*,
    scan_args::{get_kwargs, scan_args},
    typed_data::Obj,
};
use rhapsode::Writer;
use rhapsode::durable::{DurableError, FileStore, Manifest, OperationId, Receipt, StartError};
use rhapsode::text::coords::{self, LineCol};
use rhapsode::text::{Bias, Change, Claim, DocumentId, TextLimits};

use crate::{
    collections::records,
    convert::{self, Int},
    error::{self, coded},
    manifest,
};

type CheckpointWriter = rhapsode::DurableText<FileStore>;
type Failure = DurableError<io::Error>;
type Start = fn(Manifest, Writer, FileStore) -> Result<CheckpointWriter, StartError<FileStore>>;

// Two full snapshots, the manifest and the station's decision journal.
const MAX_CHECKPOINT_BYTES: usize = 256 << 20;
const MAX_DIRECTORY_BYTES: usize = 4_096;

fn failure(ruby: &Ruby, error: Failure) -> Error {
    match error {
        Failure::Edit(error) => error::text(ruby, error),
        Failure::Codec(error) => error::frame(ruby, error),
        // Display omits the underlying I/O source, which may contain a private path.
        // Drop `error` (and any owned `io::Error`) before `Error.new` runs Ruby code.
        error => {
            let code = error.code();
            let message = {
                let text = error.to_string();
                drop(error);
                convert::text(ruby, &text)
            };
            match message {
                Ok(message) => error::coded_message(ruby, code, message),
                Err(err) => err,
            }
        }
    }
}

/// A path as `File.open` takes it, but without `to_str`. Converts to OS path bytes once and
/// retains them in a frozen binary Ruby String so neither caller mutation nor encoding-default
/// changes during `Manifest` lookup can redirect `FileStore::open`.
fn directory_bytes(ruby: &Ruby, value: Value) -> Result<RString, Error> {
    // A String is its own path, even if its class defines `to_path`.
    let path = match RString::from_value(value) {
        Some(path) => Some(path),
        None => {
            let path: Option<Result<Value, Error>> = value.check_funcall("to_path", ());
            path.transpose()?.and_then(RString::from_value)
        }
    };
    let path = path.ok_or_else(|| convert::expected(ruby, "a path"))?;
    if !(1..=MAX_DIRECTORY_BYTES).contains(&path.len()) {
        let message = format!("expected a path of 1 to {MAX_DIRECTORY_BYTES} bytes");
        return Err(Error::new(ruby.exception_arg_error(), message));
    }
    // Refuses NUL and transcodes once, then drops PathBuf immediately.
    let path = PathBuf::try_convert(path.as_value())?;
    convert::frame(ruby, path.as_os_str().as_bytes())
}

struct Operation(OperationId);

impl TryConvert for Operation {
    fn try_convert(value: Value) -> Result<Self, Error> {
        let Int(number) = Int::try_convert(value)?;
        let id = NonZeroU32::new(number).map(OperationId::new);
        id.map(Self).ok_or_else(|| {
            let class = Ruby::get_with(value).exception_range_error();
            Error::new(class, "operation must be positive")
        })
    }
}

fn closed(ruby: &Ruby) -> Error {
    coded(ruby, "Closed", &"durable writer is closed")
}

fn record(ruby: &Ruby, receipt: Receipt) -> Result<Value, Error> {
    let fields = (
        receipt.operation().get(),
        receipt.station(),
        receipt.debit(),
        receipt.first_dot().map(|dot| dot.counter()),
    );
    records::record(ruby, "Receipt", fields)
}

/// An exclusive station backed by one authoritative checkpoint directory.
#[magnus::wrap(class = "Rhapsode::DurableText", free_immediately)]
struct DurableText {
    writer: RefCell<Option<CheckpointWriter>>,
    document: DocumentId,
    station: u32,
    limits: TextLimits,
}

impl DurableText {
    fn start(ruby: &Ruby, args: &[Value], start: Start) -> Result<Self, Error> {
        let args = scan_args::<(Value, Value), (), (), (), RHash, ()>(args)?;
        let keywords = get_kwargs::<_, (Int<u32>, Int<usize>), (), ()>(
            args.keywords,
            &["exclusive_station", "max_checkpoint_bytes"],
            &[],
        )?;
        let (Int(station), Int(bytes)) = keywords.required;
        let (path, manifest) = args.required;
        let path = directory_bytes(ruby, path)?;
        let bytes = convert::at_most(ruby, "max_checkpoint_bytes", bytes, MAX_CHECKPOINT_BYTES)?;
        if bytes == 0 {
            let message = "max_checkpoint_bytes must be positive";
            return Err(Error::new(ruby.exception_range_error(), message));
        }
        let manifest = manifest::given(manifest)?;
        let (document, limits) = (manifest.document(), manifest.limits());

        // Opening a store can install and sync its lock, even during recovery.
        if manifest.quota(station).is_none() {
            drop(manifest);
            return Err(failure(ruby, Failure::NotEnrolled(station)));
        }
        // Reconstruct PathBuf from the already-transcoded OS bytes and discard any heap
        // `io::Error` immediately so it never lives across `Error.new`.
        let opened = {
            let path = PathBuf::from(OsString::from_vec(convert::raw_bytes(path)));
            FileStore::open(&path, bytes).ok()
        };
        let Some(store) = opened else {
            drop(manifest);
            let message = "cannot open checkpoint store";
            return Err(coded(ruby, "OpenFailed", &message));
        };
        // Destructure `StartError` before calling `failure` so `manifest` and `store`
        // (with its open descriptor) drop even if `Error.new` suspends and drops a fiber.
        let cause = match start(manifest, Writer::assume_exclusive(station), store) {
            Ok(writer) => {
                return Ok(Self {
                    writer: RefCell::new(Some(writer)),
                    document,
                    station,
                    limits,
                });
            }
            Err(error) => {
                let (cause, ..) = error.into_parts();
                cause
            }
        };
        Err(failure(ruby, cause))
    }

    /// Lends the writer to a block, if there is one, and closes it afterwards.
    fn lend(self, ruby: &Ruby) -> Result<Value, Error> {
        let owner = ruby.obj_wrap(self);
        if !ruby.block_given() {
            return Ok(owner.as_value());
        }
        let result = ruby.yield_value(owner);
        owner.close();
        result
    }

    fn create(ruby: &Ruby, args: &[Value]) -> Result<Value, Error> {
        Self::start(ruby, args, CheckpointWriter::create)?.lend(ruby)
    }

    fn open(ruby: &Ruby, args: &[Value]) -> Result<Value, Error> {
        Self::start(ruby, args, CheckpointWriter::open)?.lend(ruby)
    }

    fn close(&self) {
        self.writer.take();
    }

    fn is_closed(&self) -> bool {
        self.writer.borrow().is_none()
    }

    fn read<T>(&self, ruby: &Ruby, f: impl FnOnce(&CheckpointWriter) -> T) -> Result<T, Error> {
        let result = self.writer.borrow().as_ref().map(f);
        result.ok_or_else(|| closed(ruby))
    }

    // The only way to a mutable writer. Arguments come converted, because Ruby
    // code between the check and the borrow could freeze the writer.
    //
    // Commits keep the GVL, because magnus has no safe call that releases it.
    // So no thread meets a borrowed writer, and no `fork` during a commit can
    // copy the descriptor that holds the store's lock.
    fn mutate<T>(
        ruby: &Ruby,
        this: Obj<Self>,
        f: impl FnOnce(&mut CheckpointWriter) -> T,
    ) -> Result<T, Error> {
        this.check_frozen()?;
        let result = this.writer.borrow_mut().as_mut().map(f);
        result.ok_or_else(|| closed(ruby))
    }

    fn document(ruby: &Ruby, this: &Self) -> Result<Integer, Error> {
        convert::integer(ruby, this.document.0)
    }

    fn station(&self) -> u32 {
        self.station
    }

    fn length(ruby: &Ruby, this: &Self) -> Result<usize, Error> {
        this.read(ruby, |writer| writer.len())
    }

    fn is_empty(ruby: &Ruby, this: &Self) -> Result<bool, Error> {
        this.read(ruby, |writer| writer.is_empty())
    }

    fn next_operation(ruby: &Ruby, this: &Self) -> Result<Option<u32>, Error> {
        let next = this.read(ruby, |writer| writer.next_operation())?;
        Ok(next.map(OperationId::get))
    }

    fn view_version(ruby: &Ruby, this: &Self) -> Result<Value, Error> {
        let view = this.read(ruby, |writer| writer.view_version())?;
        let document = convert::integer(ruby, view.document.0)?;
        records::record(ruby, "ViewVersion", (document, view.station, view.revision))
    }

    fn text(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let text = this.read(ruby, |writer| writer.text())?;
        convert::text(ruby, &text)
    }

    fn slice(
        ruby: &Ruby,
        this: &Self,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
    ) -> Result<RString, Error> {
        let result = this.read(ruby, |writer| writer.slice(start as usize..stop as usize))?;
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
        let result = this.read(ruby, |writer| writer.anchor_at(offset as usize, bias))?;
        let anchor = result.map_err(|e| error::text(ruby, e))?;
        convert::frame(ruby, &anchor.to_bytes())
    }

    fn resolve_anchor(ruby: &Ruby, this: &Self, anchor: Value) -> Result<Option<usize>, Error> {
        let anchor = convert::anchor(ruby, anchor)?;
        let result = this.read(ruby, |writer| writer.resolve_anchor(anchor))?;
        result.map_err(|e| error::text(ruby, e))
    }

    /// Build a zero-tombstone snapshot of the last confirmed state for a fresh generation ID.
    ///
    /// Cutover preconditions: resolve any pending recovery via `reload`, freeze writes on the old
    /// generation, drain every participating writer's acknowledged frontier via `claim` /
    /// `changes_since`, fence or reconcile unreachable writers, share one compacted base under a
    /// reserved non-writing `seed_station`, and invalidate or replace old anchors.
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
        let result = this.read(ruby, |writer| {
            writer.compact_snapshot(DocumentId(next_document), seed_station, limits)
        })?;
        let snapshot = result.map_err(|e| error::text(ruby, e))?;
        let encoded = snapshot.to_bytes();
        drop(snapshot);
        let frame = encoded.map_err(|e| error::frame(ruby, e))?;
        convert::frame(ruby, &frame)
    }

    fn utf16_length(ruby: &Ruby, this: &Self) -> Result<usize, Error> {
        this.read(ruby, |writer| coords::utf16_len(writer))
    }

    fn utf8_length(ruby: &Ruby, this: &Self) -> Result<usize, Error> {
        this.read(ruby, |writer| coords::utf8_len(writer))
    }

    fn line_count(ruby: &Ruby, this: &Self) -> Result<usize, Error> {
        this.read(ruby, |writer| coords::line_count(writer))
    }

    fn scalar_to_utf16(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = this.read(ruby, |writer| {
            coords::scalar_to_utf16(writer, offset as usize)
        })?;
        result.map_err(|e| error::coord(ruby, e))
    }

    fn utf16_to_scalar(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = this.read(ruby, |writer| {
            coords::utf16_to_scalar(writer, offset as usize)
        })?;
        result.map_err(|e| error::coord(ruby, e))
    }

    fn scalar_to_utf8(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = this.read(ruby, |writer| {
            coords::scalar_to_utf8(writer, offset as usize)
        })?;
        result.map_err(|e| error::coord(ruby, e))
    }

    fn utf8_to_scalar(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<usize, Error> {
        let result = this.read(ruby, |writer| {
            coords::utf8_to_scalar(writer, offset as usize)
        })?;
        result.map_err(|e| error::coord(ruby, e))
    }

    fn offset_to_line_col(ruby: &Ruby, this: &Self, Int(offset): Int<u32>) -> Result<Value, Error> {
        let result = this.read(ruby, |writer| {
            coords::offset_to_line_col(writer, offset as usize)
        })?;
        let lc = result.map_err(|e| error::coord(ruby, e))?;
        records::line_col(ruby, lc)
    }

    fn line_col_to_offset(
        ruby: &Ruby,
        this: &Self,
        Int(line): Int<u32>,
        Int(column): Int<u32>,
    ) -> Result<usize, Error> {
        let result = this.read(ruby, |writer| {
            coords::line_col_to_offset(
                writer,
                LineCol {
                    line: line as usize,
                    column: column as usize,
                },
            )
        })?;
        result.map_err(|e| error::coord(ruby, e))
    }

    fn snapshot(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.read(ruby, |writer| writer.snapshot().to_bytes())?;
        convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
    }

    fn claim(ruby: &Ruby, this: &Self) -> Result<RString, Error> {
        let frame = this.read(ruby, |writer| writer.claim().to_bytes())?;
        convert::frame(ruby, &frame.map_err(|e| error::frame(ruby, e))?)
    }

    // A claim can show that this writer is behind, which disables it.
    fn changes_since(ruby: &Ruby, this: Obj<Self>, claim: Value) -> Result<RString, Error> {
        this.check_frozen()?;
        let claim =
            convert::decode_bytes(ruby, claim, TextLimits::MAX.max_claim_bytes(), |bytes| {
                Claim::from_bytes(bytes, this.limits)
            })?;
        let change = Self::mutate(ruby, this, move |writer| writer.changes_since(&claim))?;
        let change = change.map_err(|e| failure(ruby, e))?;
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
        let result = Self::mutate(ruby, this, move |writer| writer.receive(&change))?;
        result.map_err(|e| failure(ruby, e))
    }

    fn receive_delta(ruby: &Ruby, this: Obj<Self>, frame: Value) -> Result<RArray, Error> {
        this.check_frozen()?;
        let change = convert::decode_bytes(ruby, frame, TextLimits::MAX.max_bytes(), |bytes| {
            Change::from_bytes(bytes, this.limits)
        })?;
        let result = Self::mutate(ruby, this, move |writer| writer.receive_delta(&change))?;
        let deltas = result.map_err(|e| failure(ruby, e))?;
        records::text_deltas(ruby, deltas).map_err(|e| error::undeltaed(ruby, e))
    }

    fn reload(ruby: &Ruby, this: Obj<Self>) -> Result<(), Error> {
        let result = Self::mutate(ruby, this, CheckpointWriter::reload)?;
        result.map_err(|e| failure(ruby, e))
    }

    fn insert(
        ruby: &Ruby,
        this: Obj<Self>,
        id: Operation,
        view: Value,
        Int(offset): Int<u32>,
        text: Value,
    ) -> Result<Value, Error> {
        Self::edit(ruby, this, id, view, offset..offset, Some(text))
    }

    fn delete(
        ruby: &Ruby,
        this: Obj<Self>,
        id: Operation,
        view: Value,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
    ) -> Result<Value, Error> {
        Self::edit(ruby, this, id, view, start..stop, None)
    }

    fn replace(
        ruby: &Ruby,
        this: Obj<Self>,
        id: Operation,
        view: Value,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
        text: Value,
    ) -> Result<Value, Error> {
        Self::edit(ruby, this, id, view, start..stop, Some(text))
    }

    fn edit(
        ruby: &Ruby,
        this: Obj<Self>,
        Operation(id): Operation,
        view: Value,
        range: Range<u32>,
        text: Option<Value>,
    ) -> Result<Value, Error> {
        this.check_frozen()?;
        // Snapshot the bounded UTF-8 replacement into a frozen Ruby String before `ViewVersion`
        // lookup runs Ruby code, so callbacks can neither mutate the input nor leak a Rust String.
        let text = text
            .map(|text| convert::frozen_replacement(ruby, text))
            .transpose()?;
        let view = convert::view(view)?;
        let text = text.map(|frozen| {
            String::from_utf8(convert::raw_bytes(frozen))
                .expect("frozen replacement is valid UTF-8")
        });
        let range = range.start as usize..range.end as usize;
        let decision = Self::mutate(ruby, this, move |writer| {
            writer.replace(id, view, range, text.as_deref().unwrap_or(""))
        })?;
        record(ruby, decision.map_err(|e| failure(ruby, e))?)
    }

    fn receipt(
        ruby: &Ruby,
        this: &Self,
        Operation(id): Operation,
        view: Value,
        Int(start): Int<u32>,
        Int(stop): Int<u32>,
        text: Value,
    ) -> Result<Option<Value>, Error> {
        let text = convert::frozen_replacement(ruby, text)?;
        let view = convert::view(view)?;
        let text =
            String::from_utf8(convert::raw_bytes(text)).expect("frozen replacement is valid UTF-8");
        let range = start as usize..stop as usize;
        let decision = this.read(ruby, move |writer| writer.receipt(id, view, &range, &text))?;
        let decision = decision.map_err(|e| failure(ruby, e))?;
        decision.map(|receipt| record(ruby, receipt)).transpose()
    }
}

pub(crate) fn define(class: RClass) -> Result<(), Error> {
    DurableText::class(&Ruby::get_with(class));
    class.define_singleton_method("create", function!(DurableText::create, -1))?;
    class.define_singleton_method("open", function!(DurableText::open, -1))?;
    class.define_method("close", method!(DurableText::close, 0))?;
    class.define_method("closed?", method!(DurableText::is_closed, 0))?;
    class.define_method("document", method!(DurableText::document, 0))?;
    class.define_method("station", method!(DurableText::station, 0))?;
    class.define_method("length", method!(DurableText::length, 0))?;
    class.define_alias("size", "length")?;
    class.define_method("empty?", method!(DurableText::is_empty, 0))?;
    class.define_method("next_operation", method!(DurableText::next_operation, 0))?;
    class.define_method("view_version", method!(DurableText::view_version, 0))?;
    class.define_method("text", method!(DurableText::text, 0))?;
    class.define_alias("to_s", "text")?;
    class.define_method("slice", method!(DurableText::slice, 2))?;
    class.define_method("anchor_at", method!(DurableText::anchor_at, -1))?;
    class.define_method("resolve_anchor", method!(DurableText::resolve_anchor, 1))?;
    class.define_method(
        "compact_snapshot",
        method!(DurableText::compact_snapshot, -1),
    )?;
    class.define_method("utf16_length", method!(DurableText::utf16_length, 0))?;
    class.define_method("utf8_length", method!(DurableText::utf8_length, 0))?;
    class.define_method("line_count", method!(DurableText::line_count, 0))?;
    class.define_method("scalar_to_utf16", method!(DurableText::scalar_to_utf16, 1))?;
    class.define_method("utf16_to_scalar", method!(DurableText::utf16_to_scalar, 1))?;
    class.define_method("scalar_to_utf8", method!(DurableText::scalar_to_utf8, 1))?;
    class.define_method("utf8_to_scalar", method!(DurableText::utf8_to_scalar, 1))?;
    class.define_method(
        "offset_to_line_col",
        method!(DurableText::offset_to_line_col, 1),
    )?;
    class.define_method(
        "line_col_to_offset",
        method!(DurableText::line_col_to_offset, 2),
    )?;
    class.define_method("insert", method!(DurableText::insert, 4))?;
    class.define_method("delete", method!(DurableText::delete, 4))?;
    class.define_method("replace", method!(DurableText::replace, 5))?;
    class.define_method("receipt", method!(DurableText::receipt, 5))?;
    class.define_method("snapshot", method!(DurableText::snapshot, 0))?;
    class.define_method("claim", method!(DurableText::claim, 0))?;
    class.define_method("changes_since", method!(DurableText::changes_since, 1))?;
    class.define_method("receive", method!(DurableText::receive, 1))?;
    class.define_method("receive_delta", method!(DurableText::receive_delta, 1))?;
    class.define_method("reload", method!(DurableText::reload, 0))
}
