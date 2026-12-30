//! Keep recovery decisions machine-readable without exposing payloads or paths.

use pyo3::{create_exception, exceptions::PyException, prelude::*};
use rhapsode::FrameError;
use rhapsode::text::TextError;
use rhapsode::text::coords::CoordError;

create_exception!(
    rhapsode,
    RhapsodeError,
    PyException,
    "A replication or storage refusal."
);

/// Every field that only some refusals have. The others leave it at None. All of them have a `code`.
pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    let refusal = m.py().get_type::<RhapsodeError>();
    for field in [
        "resource", "limit", "required", "station", "held", "incoming", "counter", "start", "end",
        "length", "expected", "received", "element",
    ] {
        refusal.setattr(field, m.py().None())?;
    }
    m.add("RhapsodeError", refusal)
}

pub(crate) fn coded(code: &'static str, message: impl ToString) -> PyErr {
    let err = RhapsodeError::new_err(message.to_string());
    Python::attach(|py| match err.value(py).setattr("code", code) {
        Ok(()) => err,
        Err(error) => error,
    })
}

pub(crate) fn frame(error: FrameError) -> PyErr {
    match error {
        FrameError::Invalid(error) => text(error),
        error => coded(error.code(), error),
    }
}

/// The edit stands, so repeating it would apply it twice.
pub(crate) fn unreported() -> PyErr {
    coded(
        "ChangeUnavailable",
        "edit applied, but its change could not be encoded; use changes_since",
    )
}

/// The merge stands, so callers maintaining an external mirror must rebuild it from the replica.
pub(crate) fn delta_unavailable() -> PyErr {
    coded(
        "DeltaUnavailable",
        "change applied, but its delta could not be built; rebuild mirror from replica",
    )
}

pub(crate) fn coord(error: CoordError) -> PyErr {
    coded(error.code(), error)
}

pub(crate) fn text(error: TextError) -> PyErr {
    let err = coded(error.code(), &error);
    Python::attach(|py| {
        let value = err.value(py);
        match error {
            TextError::InvalidRange { start, end, len } => {
                value.setattr("start", start)?;
                value.setattr("end", end)?;
                value.setattr("length", len)
            }
            TextError::LimitExceeded { limit, required } => {
                value.setattr("limit", limit)?;
                value.setattr("required", required)
            }
            TextError::HistoryGap { station } => value.setattr("station", station),
            TextError::Premature { dot } => {
                value.setattr("station", dot.station())?;
                value.setattr("counter", dot.counter())
            }
            TextError::WriterBehind {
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
