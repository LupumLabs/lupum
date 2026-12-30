//! Name what a replica refuses.

use pyo3::prelude::*;
use rhapsode::collections::CollectionError;
use rhapsode::domain::Scope;

use super::records::{self, ElementId};
use crate::error::coded;

/// The element of a conflict is one of the replica, whose scope is given.
pub(super) fn refusal(scope: Scope, error: CollectionError) -> PyErr {
    Python::attach(|py| with_details(py, scope, error).unwrap_or_else(|err| err))
}

fn with_details(py: Python<'_>, scope: Scope, error: CollectionError) -> PyResult<PyErr> {
    let err = coded(error.code(), error);
    let value = err.value(py);
    match error {
        CollectionError::ScopeMismatch { expected, received } => {
            value.setattr("expected", records::Scope::from(expected))?;
            value.setattr("received", records::Scope::from(received))?;
        }
        CollectionError::WriterBehind {
            station,
            held,
            incoming,
        } => {
            value.setattr("station", station)?;
            value.setattr("held", held)?;
            value.setattr("incoming", incoming)?;
        }
        CollectionError::Conflict { dot } => {
            value.setattr("element", ElementId::new(scope, dot))?
        }
        CollectionError::CounterExhausted { station } => value.setattr("station", station)?,
        CollectionError::LimitExceeded {
            resource,
            limit,
            required,
        } => {
            value.setattr("resource", resource.name())?;
            value.setattr("limit", limit)?;
            value.setattr("required", required)?;
        }
        _ => {}
    }
    Ok(err)
}
