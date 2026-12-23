//! `Rhapsode::Error` with the codes and fields that every binding shares.

use std::fmt::Display;

use magnus::{Error, Exception, RClass, RModule, RObject, Ruby, TryConvert, prelude::*};
use rhapsode::FrameError;
use rhapsody::{Resource, wire::WireError};

use crate::{collections::records, convert};

struct Refusal(RObject);

impl Refusal {
    fn new(ruby: &Ruby, message: &dyn Display) -> Result<Self, Error> {
        let module: RModule = ruby.class_object().const_get("Rhapsode")?;
        let class: RClass = module.const_get("Error")?;
        let instance = class.new_instance((message.to_string(),))?;
        RObject::try_convert(instance).map(Self)
    }

    fn code(self, ruby: &Ruby, code: &str) -> Result<Error, Error> {
        self.0
            .ivar_set("@code", ruby.str_new(code).to_interned_str())?;
        Exception::try_convert(self.0.as_value()).map(Error::from)
    }
}

// If the refusal itself cannot be built, that failure is the one to report.
fn either(built: Result<Error, Error>) -> Error {
    built.unwrap_or_else(|failure| failure)
}

fn coded(ruby: &Ruby, code: &str, message: &dyn Display) -> Error {
    either(Refusal::new(ruby, message).and_then(|refusal| refusal.code(ruby, code)))
}

/// The edit stands, so repeating it would apply it twice.
pub(crate) fn unreported(ruby: &Ruby) -> Error {
    let message = "edit applied, but its change could not be encoded; use changes_since";
    coded(ruby, "ERR_RHAPSODE_CHANGE_UNAVAILABLE", &message)
}

pub(crate) fn frame(ruby: &Ruby, error: FrameError) -> Error {
    let code = match error {
        FrameError::Invalid(inner) => return text(ruby, inner),
        FrameError::ChecksumMismatch => "ERR_RHAPSODE_CHECKSUM_MISMATCH",
        FrameError::BufferUnavailable => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_WIRE",
    };
    coded(ruby, code, &error)
}

pub(crate) fn text(ruby: &Ruby, error: rhapsode::Error) -> Error {
    either(build_text(ruby, error))
}

fn build_text(ruby: &Ruby, error: rhapsode::Error) -> Result<Error, Error> {
    use rhapsode::Error::*;
    let refusal = Refusal::new(ruby, &error)?;
    let fields = refusal.0;
    let code = match error {
        InvalidRange { start, end, len } => {
            fields.ivar_set("@start", start)?;
            fields.ivar_set("@end", end)?;
            fields.ivar_set("@length", len)?;
            "ERR_RHAPSODE_INVALID_RANGE"
        }
        Capacity { limit, required } => {
            fields.ivar_set("@limit", limit)?;
            fields.ivar_set("@required", required)?;
            "ERR_RHAPSODE_CAPACITY"
        }
        DocumentMismatch { .. } => "ERR_RHAPSODE_DOCUMENT_MISMATCH",
        SequenceDecode(_) => "ERR_RHAPSODE_WIRE",
        HistoryGap { station } => {
            fields.ivar_set("@station", station)?;
            "ERR_RHAPSODE_HISTORY_GAP"
        }
        Premature { dot } => {
            fields.ivar_set("@station", dot.station())?;
            fields.ivar_set("@counter", dot.counter())?;
            "ERR_RHAPSODE_PREMATURE"
        }
        WriterAhead {
            station,
            held,
            incoming,
        } => {
            fields.ivar_set("@station", station)?;
            fields.ivar_set("@held", held)?;
            fields.ivar_set("@incoming", incoming)?;
            "ERR_RHAPSODE_WRITER_AHEAD"
        }
        InvalidRank { .. } => "ERR_RHAPSODE_INVALID_RANK",
        Unplaced { .. } => "ERR_RHAPSODE_UNPLACED",
        MissingCharacter { .. } => "ERR_RHAPSODE_MISSING_CHARACTER",
        UnexpectedCharacter { .. } => "ERR_RHAPSODE_UNEXPECTED_CHARACTER",
        BindingConflict { .. } => "ERR_RHAPSODE_BINDING_CONFLICT",
        _ => "ERR_RHAPSODE_TEXT",
    };
    refusal.code(ruby, code)
}

/// Keeps admission failures inside wire errors distinct.
pub(crate) fn wire(ruby: &Ruby, error: WireError) -> Error {
    match error {
        WireError::Admission(inner) => either(build_domain(ruby, inner)),
        WireError::AllocationFailed => coded(ruby, "ERR_RHAPSODE_BUFFER_UNAVAILABLE", &error),
        _ => coded(ruby, "ERR_RHAPSODE_WIRE", &error),
    }
}

fn build_domain(ruby: &Ruby, error: rhapsody::Error) -> Result<Error, Error> {
    use rhapsody::Error::*;
    let refusal = Refusal::new(ruby, &error)?;
    let fields = refusal.0;
    let code = match error {
        IdentityMismatch { expected, received } => {
            fields.ivar_set("@expected", records::identity(ruby, expected)?)?;
            fields.ivar_set("@received", records::identity(ruby, received)?)?;
            "ERR_RHAPSODE_IDENTITY_MISMATCH"
        }
        CounterExhausted { station } => {
            fields.ivar_set("@station", station)?;
            "ERR_RHAPSODE_COUNTER_EXHAUSTED"
        }
        WriterAhead {
            station,
            held,
            incoming,
        } => {
            fields.ivar_set("@station", station)?;
            fields.ivar_set("@held", held)?;
            fields.ivar_set("@incoming", incoming)?;
            "ERR_RHAPSODE_WRITER_AHEAD"
        }
        BindingConflict { element } => {
            fields.ivar_set("@element", records::element(ruby, element)?)?;
            "ERR_RHAPSODE_BINDING_CONFLICT"
        }
        UncoveredBinding { element } => {
            fields.ivar_set("@element", records::element(ruby, element)?)?;
            "ERR_RHAPSODE_UNCOVERED_BINDING"
        }
        LimitExceeded {
            resource,
            limit,
            required,
        } => {
            let resource = match resource {
                Resource::BatchOperations => "batch_operations",
                Resource::LiveBindings => "live_bindings",
                Resource::ContextExceptions => "context_exceptions",
                Resource::ContextStations => "context_stations",
                _ => "unknown",
            };
            fields.ivar_set("@resource", ruby.to_symbol(resource))?;
            fields.ivar_set("@limit", limit)?;
            fields.ivar_set("@required", convert::integer(ruby, required))?;
            "ERR_RHAPSODE_LIMIT_EXCEEDED"
        }
        _ => "ERR_RHAPSODE_WIRE",
    };
    refusal.code(ruby, code)
}
