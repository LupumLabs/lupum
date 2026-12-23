//! Preserve admission failures inside wire errors.

use pyo3::prelude::*;
use rhapsody::{Error, Resource, wire::WireError};

use super::records::{ElementId, Identity};
use crate::error::coded;

pub(super) fn wire(error: WireError) -> PyErr {
    match error {
        WireError::Admission(inner) => domain(inner),
        WireError::AllocationFailed => coded("ERR_RHAPSODE_BUFFER_UNAVAILABLE", error),
        _ => coded("ERR_RHAPSODE_WIRE", error),
    }
}

pub(super) fn domain(error: Error) -> PyErr {
    Python::attach(|py| with_details(py, error).unwrap_or_else(|err| err))
}

fn with_details(py: Python<'_>, error: Error) -> PyResult<PyErr> {
    let code = match error {
        Error::IdentityMismatch { .. } => "ERR_RHAPSODE_IDENTITY_MISMATCH",
        Error::CounterExhausted { .. } => "ERR_RHAPSODE_COUNTER_EXHAUSTED",
        Error::WriterAhead { .. } => "ERR_RHAPSODE_WRITER_AHEAD",
        Error::BindingConflict { .. } => "ERR_RHAPSODE_BINDING_CONFLICT",
        Error::UncoveredBinding { .. } => "ERR_RHAPSODE_UNCOVERED_BINDING",
        Error::LimitExceeded { .. } => "ERR_RHAPSODE_LIMIT_EXCEEDED",
        _ => "ERR_RHAPSODE_WIRE",
    };
    let err = coded(code, &error);
    let value = err.value(py);
    match error {
        Error::IdentityMismatch { expected, received } => {
            value.setattr("expected", Identity::from(expected))?;
            value.setattr("received", Identity::from(received))?;
        }
        Error::CounterExhausted { station } => value.setattr("station", station)?,
        Error::WriterAhead {
            station,
            held,
            incoming,
        } => {
            value.setattr("station", station)?;
            value.setattr("held", held)?;
            value.setattr("incoming", incoming)?;
        }
        Error::BindingConflict { element } | Error::UncoveredBinding { element } => {
            value.setattr("element", ElementId::from(element))?;
        }
        Error::LimitExceeded {
            resource,
            limit,
            required,
        } => {
            let name = match resource {
                Resource::BatchOperations => "batch_operations",
                Resource::LiveBindings => "live_bindings",
                Resource::ContextExceptions => "context_exceptions",
                Resource::ContextStations => "context_stations",
                _ => "unknown",
            };
            value.setattr("resource", name)?;
            value.setattr("limit", limit)?;
            value.setattr("required", required)?;
        }
        _ => {}
    }
    Ok(err)
}
