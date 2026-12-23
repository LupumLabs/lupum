//! Immutable records exposed by both collection families.

use pyo3::{
    exceptions::PyValueError,
    prelude::*,
    types::{PyBytes, PyTuple},
};

use super::Bytes;
use crate::convert::Int;

#[pyclass(module = "rhapsode", frozen, get_all, eq, hash)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Identity {
    object_id: u128,
    domain: u128,
    generation: u64,
}

impl From<rhapsody::Identity> for Identity {
    fn from(id: rhapsody::Identity) -> Self {
        Self {
            object_id: id.object(),
            domain: id.domain(),
            generation: id.generation(),
        }
    }
}

#[pyclass(module = "rhapsode", frozen, get_all, eq, hash)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ElementId {
    identity: Identity,
    station: u32,
    counter: u64,
}

impl From<rhapsody::ElementId> for ElementId {
    fn from(id: rhapsody::ElementId) -> Self {
        Self {
            identity: id.identity().into(),
            station: id.station(),
            counter: id.counter(),
        }
    }
}

/// Entry ceilings on retained state, accepted records or sync output.
#[pyclass(module = "rhapsode", frozen, get_all, eq, from_py_object)]
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Limits {
    live_bindings: usize,
    context_stations: usize,
    context_exceptions: usize,
}

impl From<rhapsody::Limits> for Limits {
    fn from(limits: rhapsody::Limits) -> Self {
        Self {
            live_bindings: limits.live_bindings,
            context_stations: limits.context_stations,
            context_exceptions: limits.context_exceptions,
        }
    }
}

impl From<Limits> for rhapsody::Limits {
    fn from(limits: Limits) -> Self {
        Self::new(
            limits.live_bindings,
            limits.context_stations,
            limits.context_exceptions,
        )
    }
}

pub(super) fn bounded(name: &str, value: Int<usize>, max: usize) -> PyResult<usize> {
    if value.0 > max {
        return Err(PyValueError::new_err(format!(
            "{name} must be at most {max}"
        )));
    }
    Ok(value.0)
}

#[pymethods]
impl Limits {
    #[new]
    #[pyo3(signature = (*, live_bindings=Int(16_384), context_stations=Int(1_024), context_exceptions=Int(65_536)),
           text_signature = "(*, live_bindings=16384, context_stations=1024, context_exceptions=65536)")]
    pub(super) fn new(
        live_bindings: Int<usize>,
        context_stations: Int<usize>,
        context_exceptions: Int<usize>,
    ) -> PyResult<Self> {
        Ok(Self {
            live_bindings: bounded("live_bindings", live_bindings, 16_384)?,
            context_stations: bounded("context_stations", context_stations, 4_096)?,
            context_exceptions: bounded("context_exceptions", context_exceptions, 65_536)?,
        })
    }
}

/// A local change and its event identities in edit order.
#[pyclass(module = "rhapsode", frozen, get_all)]
pub(super) struct Applied {
    pub(super) change: Py<PyBytes>,
    pub(super) events: Py<PyTuple>,
}

#[pyclass(module = "rhapsode", frozen, get_all, eq)]
#[derive(PartialEq)]
pub(super) struct ReceiveReceipt {
    pub(super) identity: Identity,
    pub(super) changed: bool,
}

#[pyclass(module = "rhapsode", frozen, get_all)]
pub(super) struct SyncResponse {
    pub(super) mode: &'static str,
    pub(super) change: Py<PyBytes>,
}

#[pyclass(module = "rhapsode", frozen, eq)]
#[derive(PartialEq)]
pub(super) struct Version {
    #[pyo3(get)]
    pub(super) element: ElementId,
    pub(super) value: Bytes,
}

#[pymethods]
impl Version {
    #[getter]
    fn value(&self) -> &[u8] {
        &self.value
    }
}

/// The surviving version count. Only a single version supplies a value and element.
#[pyclass(module = "rhapsode", frozen, eq)]
#[derive(PartialEq)]
pub(super) struct RegisterRead {
    #[pyo3(get)]
    kind: &'static str,
    #[pyo3(get)]
    versions: usize,
    #[pyo3(get)]
    element: Option<ElementId>,
    value: Option<Bytes>,
}

#[pymethods]
impl RegisterRead {
    #[getter]
    fn value(&self) -> Option<&[u8]> {
        self.value.as_deref()
    }
}

impl From<rhapsody::RegisterRead<'_, Bytes>> for RegisterRead {
    fn from(read: rhapsody::RegisterRead<'_, Bytes>) -> Self {
        use rhapsody::RegisterRead::*;
        let (kind, versions, element, value) = match read {
            Empty => ("empty", 0, None, None),
            One { element, value } => ("one", 1, Some(element.into()), Some(value.clone())),
            Concurrent { versions } => ("concurrent", versions, None, None),
        };
        Self {
            kind,
            versions,
            element,
            value,
        }
    }
}
