//! Map refusals at the Node boundary without exposing payloads.

use neon::{prelude::*, types::JsBigInt};
use rhapsody::{Error, Resource, wire::WireError};

use crate::convert::{element, scope};

pub fn wire<T>(cx: &mut Cx, err: WireError) -> NeonResult<T> {
    let code = match err {
        WireError::Admission(inner) => return domain(cx, inner),
        WireError::AllocationFailed => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_WIRE",
    };
    coded(cx, code, &err.to_string())
}

pub fn domain<T>(cx: &mut Cx, err: Error) -> NeonResult<T> {
    let error = cx.error(err.to_string())?;
    let code = match err {
        Error::IdentityMismatch { expected, received } => {
            let expected = scope(cx, expected)?;
            let received = scope(cx, received)?;
            error.set(cx, "expected", expected)?;
            error.set(cx, "received", received)?;
            "ERR_RHAPSODE_IDENTITY_MISMATCH"
        }
        Error::CounterExhausted { station } => {
            error.prop(cx, "station").set(station as f64)?;
            "ERR_RHAPSODE_COUNTER_EXHAUSTED"
        }
        Error::WriterAhead {
            station,
            held,
            incoming,
        } => {
            let held = JsBigInt::from_u64(cx, held);
            let incoming = JsBigInt::from_u64(cx, incoming);
            error.prop(cx, "station").set(station as f64)?;
            error.set(cx, "held", held)?;
            error.set(cx, "incoming", incoming)?;
            "ERR_RHAPSODE_WRITER_AHEAD"
        }
        Error::BindingConflict { element: id } => {
            let id = element(cx, id)?;
            error.set(cx, "element", id)?;
            "ERR_RHAPSODE_BINDING_CONFLICT"
        }
        Error::UncoveredBinding { element: id } => {
            let id = element(cx, id)?;
            error.set(cx, "element", id)?;
            "ERR_RHAPSODE_UNCOVERED_BINDING"
        }
        Error::LimitExceeded {
            resource,
            limit,
            required,
        } => {
            let name = match resource {
                Resource::BatchOperations => "batchOperations",
                Resource::LiveBindings => "liveBindings",
                Resource::ContextExceptions => "contextExceptions",
                Resource::ContextStations => "contextStations",
                _ => "unknown",
            };
            let required = JsBigInt::from_u128(cx, required);
            error.prop(cx, "resource").set(name)?;
            error.prop(cx, "limit").set(limit as f64)?;
            error.set(cx, "required", required)?;
            "ERR_RHAPSODE_LIMIT_EXCEEDED"
        }
        _ => "ERR_RHAPSODE_WIRE",
    };
    error.prop(cx, "code").set(code)?;
    cx.throw(error)
}

pub fn coded<T>(cx: &mut Cx, code: &str, message: &str) -> NeonResult<T> {
    let error = cx.error(message)?;
    error.prop(cx, "code").set(code)?;
    cx.throw(error)
}

pub fn frame<T>(cx: &mut Cx, err: rhapsode::FrameError) -> NeonResult<T> {
    use rhapsode::FrameError;
    let code = match err {
        FrameError::Invalid(inner) => return text(cx, inner),
        FrameError::ChecksumMismatch => "ERR_RHAPSODE_CHECKSUM_MISMATCH",
        FrameError::BufferUnavailable => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_WIRE",
    };
    coded(cx, code, &err.to_string())
}

/// The edit stands, so repeating it would apply it twice.
pub fn unreported<T>(cx: &mut Cx) -> NeonResult<T> {
    coded(
        cx,
        "ERR_RHAPSODE_CHANGE_UNAVAILABLE",
        "edit applied, but its change could not be encoded; use changesSince",
    )
}

pub fn text<T>(cx: &mut Cx, err: rhapsode::Error) -> NeonResult<T> {
    use rhapsode::Error::*;
    let error = cx.error(err.to_string())?;
    let code = match err {
        InvalidRange { start, end, len } => {
            error.prop(cx, "start").set(start as f64)?;
            error.prop(cx, "end").set(end as f64)?;
            error.prop(cx, "length").set(len as f64)?;
            "ERR_RHAPSODE_INVALID_RANGE"
        }
        Capacity { limit, required } => {
            let required = JsBigInt::from_u64(cx, required as u64);
            error.prop(cx, "limit").set(limit as f64)?;
            error.set(cx, "required", required)?;
            "ERR_RHAPSODE_CAPACITY"
        }
        DocumentMismatch { .. } => "ERR_RHAPSODE_DOCUMENT_MISMATCH",
        SequenceDecode(_) => "ERR_RHAPSODE_WIRE",
        HistoryGap { station } => {
            error.prop(cx, "station").set(station as f64)?;
            "ERR_RHAPSODE_HISTORY_GAP"
        }
        Premature { dot } => {
            let counter = JsBigInt::from_u64(cx, dot.counter());
            error.prop(cx, "station").set(dot.station() as f64)?;
            error.set(cx, "counter", counter)?;
            "ERR_RHAPSODE_PREMATURE"
        }
        WriterAhead {
            station,
            held,
            incoming,
        } => {
            let held = JsBigInt::from_u64(cx, held);
            let incoming = JsBigInt::from_u64(cx, incoming);
            error.prop(cx, "station").set(station as f64)?;
            error.set(cx, "held", held)?;
            error.set(cx, "incoming", incoming)?;
            "ERR_RHAPSODE_WRITER_AHEAD"
        }
        InvalidRank { .. } => "ERR_RHAPSODE_INVALID_RANK",
        Unplaced { .. } => "ERR_RHAPSODE_UNPLACED",
        MissingCharacter { .. } => "ERR_RHAPSODE_MISSING_CHARACTER",
        UnexpectedCharacter { .. } => "ERR_RHAPSODE_UNEXPECTED_CHARACTER",
        BindingConflict { .. } => "ERR_RHAPSODE_BINDING_CONFLICT",
        _ => "ERR_RHAPSODE_TEXT",
    };
    error.prop(cx, "code").set(code)?;
    cx.throw(error)
}
