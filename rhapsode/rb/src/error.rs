//! `Rhapsode::Error` with the codes and fields that every binding shares.

use std::fmt::Display;

use magnus::{Error, Exception, RClass, RModule, RObject, RString, Ruby, TryConvert, prelude::*};
use rhapsode::FrameError;
use rhapsode::collections::CollectionError;
use rhapsode::domain::Scope;
use rhapsode::text::TextError;
use rhapsode::text::coords::CoordError;

use crate::{collections::records, convert};

struct Refusal(RObject);

impl Refusal {
    // Message is already a Ruby String so no Rust String lives on the stack if
    // `const_get` or `Error.new` suspends a fiber that Ruby later drops.
    fn new(ruby: &Ruby, message: RString) -> Result<Self, Error> {
        let module: RModule = ruby.class_object().const_get("Rhapsode")?;
        let class: RClass = module.const_get("Error")?;
        let instance = class.new_instance((message,))?;
        RObject::try_convert(instance).map(Self)
    }

    fn from_display(ruby: &Ruby, message: &dyn Display) -> Result<Self, Error> {
        let message = {
            let text = message.to_string();
            convert::text(ruby, &text)?
        };
        Self::new(ruby, message)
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

pub(crate) fn coded(ruby: &Ruby, code: &str, message: &dyn Display) -> Error {
    either(Refusal::from_display(ruby, message).and_then(|refusal| refusal.code(ruby, code)))
}

#[cfg(unix)]
pub(crate) fn coded_message(ruby: &Ruby, code: &str, message: RString) -> Error {
    either(Refusal::new(ruby, message).and_then(|refusal| refusal.code(ruby, code)))
}

/// The edit stands, so repeating it would apply it twice.
pub(crate) fn unreported(ruby: &Ruby) -> Error {
    let message = "edit applied, but its change is unavailable; use changes_since";
    coded(ruby, "ChangeUnavailable", &message)
}

/// Why the records of an edit that stands were not built. A failed allocation is told as for a
/// text. Whatever else Ruby code raised there, such as an `Interrupt`, goes on.
pub(crate) fn unrecorded(ruby: &Ruby, error: Error) -> Error {
    if error.is_kind_of(ruby.exception_no_mem_error()) {
        return unreported(ruby);
    }
    error
}

/// The merge stands, so callers maintaining an external mirror must rebuild it from the replica.
pub(crate) fn delta_unavailable(ruby: &Ruby) -> Error {
    let message = "change applied, but its delta is unavailable; rebuild mirror from replica";
    coded(ruby, "DeltaUnavailable", &message)
}

/// Maps post-merge allocation failure during delta record building to `DeltaUnavailable`,
/// letting other Ruby exceptions (such as `Interrupt`) propagate unchanged.
pub(crate) fn undeltaed(ruby: &Ruby, error: Error) -> Error {
    if error.is_kind_of(ruby.exception_no_mem_error()) {
        return delta_unavailable(ruby);
    }
    error
}

pub(crate) fn coord(ruby: &Ruby, error: CoordError) -> Error {
    coded(ruby, error.code(), &error)
}

pub(crate) fn frame(ruby: &Ruby, error: FrameError) -> Error {
    match error {
        FrameError::Invalid(error) => text(ruby, error),
        error => coded(ruby, error.code(), &error),
    }
}

pub(crate) fn text(ruby: &Ruby, error: TextError) -> Error {
    either(build_text(ruby, error))
}

fn build_text(ruby: &Ruby, error: TextError) -> Result<Error, Error> {
    use TextError::*;
    let refusal = Refusal::from_display(ruby, &error)?;
    let fields = refusal.0;
    match error {
        InvalidRange { start, end, len } => {
            fields.ivar_set("@start", start)?;
            fields.ivar_set("@end", end)?;
            fields.ivar_set("@length", len)?;
        }
        LimitExceeded { limit, required } => {
            fields.ivar_set("@limit", limit)?;
            fields.ivar_set("@required", required)?;
        }
        HistoryGap { station } => {
            fields.ivar_set("@station", station)?;
        }
        Premature { dot } => {
            fields.ivar_set("@station", dot.station())?;
            fields.ivar_set("@counter", dot.counter())?;
        }
        WriterBehind {
            station,
            held,
            incoming,
        } => {
            fields.ivar_set("@station", station)?;
            fields.ivar_set("@held", held)?;
            fields.ivar_set("@incoming", incoming)?;
        }
        _ => {}
    }
    refusal.code(ruby, error.code())
}

/// Why a borrowed replica refused. Reported once it is no longer borrowed, because building an
/// exception runs Ruby code.
pub(crate) enum Refused {
    Collection(CollectionError),
    Frame(FrameError),
    Ruby(Error),
}

impl From<CollectionError> for Refused {
    fn from(error: CollectionError) -> Self {
        Self::Collection(error)
    }
}

impl From<FrameError> for Refused {
    fn from(error: FrameError) -> Self {
        Self::Frame(error)
    }
}

impl From<Error> for Refused {
    fn from(error: Error) -> Self {
        Self::Ruby(error)
    }
}

impl Refused {
    /// `scope` is that of the replica.
    pub(crate) fn report(self, ruby: &Ruby, scope: Scope) -> Error {
        match self {
            Self::Collection(error) => collection(ruby, scope, error),
            Self::Frame(error) => frame(ruby, error),
            Self::Ruby(error) => error,
        }
    }
}

/// A refusal of the replica with this scope, to which its elements belong.
pub(crate) fn collection(ruby: &Ruby, scope: Scope, error: CollectionError) -> Error {
    either(build_collection(ruby, scope, error))
}

fn build_collection(ruby: &Ruby, scope: Scope, error: CollectionError) -> Result<Error, Error> {
    use CollectionError::*;
    let refusal = Refusal::from_display(ruby, &error)?;
    let fields = refusal.0;
    match error {
        ScopeMismatch { expected, received } => {
            fields.ivar_set("@expected", records::scope(ruby, expected)?)?;
            fields.ivar_set("@received", records::scope(ruby, received)?)?;
        }
        WriterBehind {
            station,
            held,
            incoming,
        } => {
            fields.ivar_set("@station", station)?;
            fields.ivar_set("@held", held)?;
            fields.ivar_set("@incoming", incoming)?;
        }
        Conflict { dot } => {
            let scope = records::scope(ruby, scope)?;
            fields.ivar_set("@element", records::element(ruby, scope, dot)?)?;
        }
        CounterExhausted { station } => {
            fields.ivar_set("@station", station)?;
        }
        LimitExceeded {
            resource,
            limit,
            required,
        } => {
            fields.ivar_set("@resource", ruby.to_symbol(resource.name()))?;
            fields.ivar_set("@limit", limit)?;
            fields.ivar_set("@required", required)?;
        }
        _ => {}
    }
    refusal.code(ruby, error.code())
}
