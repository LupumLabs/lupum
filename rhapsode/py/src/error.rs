//! Keep recovery decisions machine-readable without exposing payloads or paths.

use pyo3::{create_exception, exceptions::PyException, prelude::*};
use rhapsode::{Error, FrameError};

create_exception!(
    rhapsode,
    RhapsodeError,
    PyException,
    "A replication or storage refusal."
);

pub(crate) fn coded(code: &'static str, message: impl ToString) -> PyErr {
    let err = RhapsodeError::new_err(message.to_string());
    Python::attach(|py| match err.value(py).setattr("code", code) {
        Ok(()) => err,
        Err(error) => error,
    })
}

pub(crate) fn frame(error: FrameError) -> PyErr {
    let code = match error {
        FrameError::Invalid(inner) => return text(inner),
        FrameError::ChecksumMismatch => "ERR_RHAPSODE_CHECKSUM_MISMATCH",
        FrameError::BufferUnavailable => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_WIRE",
    };
    coded(code, error)
}

/// The edit stands, so repeating it would apply it twice.
pub(crate) fn unreported() -> PyErr {
    coded(
        "ERR_RHAPSODE_CHANGE_UNAVAILABLE",
        "edit applied, but its change could not be encoded; use changes_since",
    )
}

pub(crate) fn text(error: Error) -> PyErr {
    let code = match error {
        Error::InvalidRange { .. } => "ERR_RHAPSODE_INVALID_RANGE",
        Error::Capacity { .. } => "ERR_RHAPSODE_CAPACITY",
        Error::DocumentMismatch { .. } => "ERR_RHAPSODE_DOCUMENT_MISMATCH",
        Error::SequenceDecode(_) => "ERR_RHAPSODE_WIRE",
        Error::HistoryGap { .. } => "ERR_RHAPSODE_HISTORY_GAP",
        Error::Premature { .. } => "ERR_RHAPSODE_PREMATURE",
        Error::WriterAhead { .. } => "ERR_RHAPSODE_WRITER_AHEAD",
        Error::InvalidRank { .. } => "ERR_RHAPSODE_INVALID_RANK",
        Error::Unplaced { .. } => "ERR_RHAPSODE_UNPLACED",
        Error::MissingCharacter { .. } => "ERR_RHAPSODE_MISSING_CHARACTER",
        Error::UnexpectedCharacter { .. } => "ERR_RHAPSODE_UNEXPECTED_CHARACTER",
        Error::BindingConflict { .. } => "ERR_RHAPSODE_BINDING_CONFLICT",
        _ => "ERR_RHAPSODE_TEXT",
    };
    let err = coded(code, &error);
    Python::attach(|py| {
        let value = err.value(py);
        match error {
            Error::InvalidRange { start, end, len } => {
                value.setattr("start", start)?;
                value.setattr("end", end)?;
                value.setattr("length", len)
            }
            Error::Capacity { limit, required } => {
                value.setattr("limit", limit)?;
                value.setattr("required", required)
            }
            Error::HistoryGap { station } => value.setattr("station", station),
            Error::Premature { dot } => {
                value.setattr("station", dot.station())?;
                value.setattr("counter", dot.counter())
            }
            Error::WriterAhead {
                station,
                held,
                incoming,
            } => {
                value.setattr("station", station)?;
                value.setattr("held", held)?;
                value.setattr("incoming", incoming)
            }
            _ => Ok(()),
        }
    })
    .err()
    .unwrap_or(err)
}
