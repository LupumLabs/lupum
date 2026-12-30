//! Immutable records exposed by every collection.

use pyo3::{
    exceptions::PyValueError,
    prelude::*,
    types::{PyBytes, PyTuple},
};
use rhapsode::collections::{self, FrameLimits};
use rhapsode::domain::{self, Dot};

use super::Bytes;
use crate::convert::Int;

/// Which object a register, set or map is a replica of.
#[pyclass(module = "rhapsode", frozen, get_all, eq, hash)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Scope {
    object: u128,
    domain: u128,
    generation: u64,
}

#[pymethods]
impl Scope {
    #[new]
    fn new(object: Int<u128>, domain: Int<u128>, generation: Int<u64>) -> Self {
        Self {
            object: object.0,
            domain: domain.0,
            generation: generation.0,
        }
    }

    pub(crate) fn __repr__(&self) -> String {
        let Self {
            object,
            domain,
            generation,
        } = self;
        format!("Scope(object={object}, domain={domain}, generation={generation})")
    }
}

impl From<domain::Scope> for Scope {
    fn from(scope: domain::Scope) -> Self {
        Self {
            object: scope.object,
            domain: scope.domain,
            generation: scope.generation,
        }
    }
}

impl From<Scope> for domain::Scope {
    fn from(scope: Scope) -> Self {
        Self {
            object: scope.object,
            domain: scope.domain,
            generation: scope.generation,
        }
    }
}

/// The event that gave a version or an addition, or ended some.
#[pyclass(module = "rhapsode", frozen, get_all, eq, hash)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ElementId {
    scope: Scope,
    station: u32,
    counter: u64,
}

impl ElementId {
    /// Dots name no object, so the replica that shows one gives its own.
    pub(super) fn new(scope: domain::Scope, dot: Dot) -> Self {
        Self {
            scope: scope.into(),
            station: dot.station(),
            counter: dot.counter(),
        }
    }
}

#[pymethods]
impl ElementId {
    fn __repr__(&self) -> String {
        let (scope, station, counter) = (self.scope.__repr__(), self.station, self.counter);
        format!("ElementId(scope={scope}, station={station}, counter={counter})")
    }
}

/// Ceilings on what a replica retains.
#[pyclass(module = "rhapsode", frozen, eq, hash, from_py_object)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct CollectionLimits(pub(super) collections::CollectionLimits);

impl CollectionLimits {
    /// Replaces the ceilings that are given, in the order in which `new` takes them.
    pub(super) fn with(mut self, given: [Option<Int<usize>>; 5]) -> PyResult<Self> {
        // A replica at its ceilings must fit in a frame.
        let bounds = FrameLimits::default();
        let ceilings = [
            ("max_live", &mut self.0.max_live, bounds.max_live),
            (
                "max_stations",
                &mut self.0.max_stations,
                bounds.max_stations,
            ),
            ("max_runs", &mut self.0.max_runs, bounds.max_runs),
            // Every key and every version has a live binding.
            ("max_keys", &mut self.0.max_keys, bounds.max_live),
            ("max_versions", &mut self.0.max_versions, bounds.max_live),
        ];
        for ((name, ceiling, max), given) in ceilings.into_iter().zip(given) {
            let Some(Int(given)) = given else { continue };
            if given > max {
                return Err(PyValueError::new_err(format!(
                    "{name} must be at most {max}"
                )));
            }
            *ceiling = given;
        }
        Ok(self)
    }
}

fn defaults() -> collections::CollectionLimits {
    collections::CollectionLimits::default()
}

#[pymethods]
impl CollectionLimits {
    #[new]
    #[pyo3(signature = (*, max_live=Int(defaults().max_live), max_stations=Int(defaults().max_stations), max_runs=Int(defaults().max_runs), max_keys=Int(defaults().max_keys), max_versions=Int(defaults().max_versions)),
           text_signature = "(*, max_live=16384, max_stations=1024, max_runs=65536, max_keys=16384, max_versions=1024)")]
    fn new(
        max_live: Int<usize>,
        max_stations: Int<usize>,
        max_runs: Int<usize>,
        max_keys: Int<usize>,
        max_versions: Int<usize>,
    ) -> PyResult<Self> {
        let given = [max_live, max_stations, max_runs, max_keys, max_versions];
        Self(defaults()).with(given.map(Some))
    }

    #[getter]
    fn max_live(&self) -> usize {
        self.0.max_live
    }

    #[getter]
    fn max_stations(&self) -> usize {
        self.0.max_stations
    }

    #[getter]
    fn max_runs(&self) -> usize {
        self.0.max_runs
    }

    #[getter]
    fn max_keys(&self) -> usize {
        self.0.max_keys
    }

    #[getter]
    fn max_versions(&self) -> usize {
        self.0.max_versions
    }

    fn __repr__(&self) -> String {
        let collections::CollectionLimits {
            max_live,
            max_stations,
            max_runs,
            max_keys,
            max_versions,
            ..
        } = self.0;
        format!(
            "CollectionLimits(max_live={max_live}, max_stations={max_stations}, \
             max_runs={max_runs}, max_keys={max_keys}, max_versions={max_versions})"
        )
    }
}

/// A committed change and its events, in the order in which the edits made them.
#[pyclass(module = "rhapsode", frozen, get_all)]
pub(super) struct Applied {
    pub(super) change: Py<PyBytes>,
    pub(super) events: Py<PyTuple>,
}

// What an application stored may be private, so a record shows only how much of it there is.
#[pymethods]
impl Applied {
    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        let (change, events) = (self.change.bind(py).len()?, self.events.bind(py).len());
        Ok(format!(
            "Applied(change=<{change} bytes>, events=<{events} events>)"
        ))
    }
}

/// A value that survives, and the event that gave it.
#[pyclass(module = "rhapsode", frozen, eq, hash)]
#[derive(PartialEq, Eq, Hash)]
pub(super) struct Version {
    #[pyo3(get)]
    element: ElementId,
    value: Bytes,
}

impl Version {
    pub(super) fn all<'py, 'a>(
        py: Python<'py>,
        scope: domain::Scope,
        versions: impl Iterator<Item = (Dot, &'a Bytes)>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let versions: Vec<_> = versions
            .map(|(dot, value)| Self {
                element: ElementId::new(scope, dot),
                value: value.clone(),
            })
            .collect();
        PyTuple::new(py, versions)
    }
}

#[pymethods]
impl Version {
    #[getter]
    fn value(&self) -> &[u8] {
        &self.value
    }

    fn __repr__(&self) -> String {
        let (element, value) = (self.element.__repr__(), self.value.len());
        format!("Version(element={element}, value=<{value} bytes>)")
    }
}

/// What a register, or a key of a map, reads as.
#[derive(IntoPyObject)]
pub(super) enum Read {
    Empty(Empty),
    One(One),
    Concurrent(Concurrent),
}

impl Read {
    pub(super) fn new(scope: domain::Scope, read: collections::Read<'_, Bytes>) -> Self {
        match read {
            collections::Read::Empty => Self::Empty(Empty),
            collections::Read::One { dot, value } => Self::One(One {
                element: ElementId::new(scope, dot),
                value: value.clone(),
            }),
            collections::Read::Concurrent { versions } => Self::Concurrent(Concurrent { versions }),
        }
    }
}

/// No version survives.
#[pyclass(module = "rhapsode", frozen, eq, hash)]
#[derive(PartialEq, Eq, Hash)]
pub(super) struct Empty;

#[pymethods]
impl Empty {
    #[getter]
    fn kind(&self) -> &'static str {
        "empty"
    }

    #[getter]
    fn versions(&self) -> usize {
        0
    }

    fn __repr__(&self) -> &'static str {
        "Empty()"
    }
}

/// A single version survives.
#[pyclass(module = "rhapsode", frozen, eq, hash)]
#[derive(PartialEq, Eq, Hash)]
pub(super) struct One {
    #[pyo3(get)]
    element: ElementId,
    value: Bytes,
}

#[pymethods]
impl One {
    #[classattr]
    #[pyo3(name = "__match_args__")]
    const MATCH_ARGS: (&'static str, &'static str) = ("element", "value");

    #[getter]
    fn kind(&self) -> &'static str {
        "one"
    }

    #[getter]
    fn versions(&self) -> usize {
        1
    }

    #[getter]
    fn value(&self) -> &[u8] {
        &self.value
    }

    fn __repr__(&self) -> String {
        let (element, value) = (self.element.__repr__(), self.value.len());
        format!("One(element={element}, value=<{value} bytes>)")
    }
}

/// Several versions survive. ``versions`` of the replica lists them.
#[pyclass(module = "rhapsode", frozen, eq, hash)]
#[derive(PartialEq, Eq, Hash)]
pub(super) struct Concurrent {
    #[pyo3(get)]
    versions: usize,
}

#[pymethods]
impl Concurrent {
    #[classattr]
    #[pyo3(name = "__match_args__")]
    const MATCH_ARGS: (&'static str,) = ("versions",);

    #[getter]
    fn kind(&self) -> &'static str {
        "concurrent"
    }

    fn __repr__(&self) -> String {
        format!("Concurrent(versions={})", self.versions)
    }
}

/// Membership delta returned by ``ObservedSet.receive_delta``.
#[pyclass(module = "rhapsode", frozen, get_all)]
pub(super) struct SetDelta {
    pub(super) added: Py<PyTuple>,
    pub(super) removed: Py<PyTuple>,
}

#[pymethods]
impl SetDelta {
    fn __bool__(&self, py: Python<'_>) -> bool {
        !self.added.bind(py).is_empty() || !self.removed.bind(py).is_empty()
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        format!(
            "SetDelta(added=<{} keys>, removed=<{} keys>)",
            self.added.bind(py).len(),
            self.removed.bind(py).len()
        )
    }
}

/// One changed key entry in ``MapDelta``.
#[pyclass(module = "rhapsode", frozen)]
pub(super) struct MapKeyDelta {
    pub(super) key: Bytes,
    pub(super) change: Py<PyAny>,
}

#[pymethods]
impl MapKeyDelta {
    #[getter]
    fn key(&self) -> &[u8] {
        &self.key
    }

    #[getter]
    fn change<'py>(&self, py: Python<'py>) -> Bound<'py, PyAny> {
        self.change.bind(py).clone()
    }

    fn __repr__(&self) -> String {
        format!("MapKeyDelta(key=<{} bytes>)", self.key.len())
    }
}

/// Per-key delta returned by ``ObservedMap.receive_delta``.
#[pyclass(module = "rhapsode", frozen, get_all)]
pub(super) struct MapDelta {
    pub(super) changes: Py<PyTuple>,
}

#[pymethods]
impl MapDelta {
    fn __bool__(&self, py: Python<'_>) -> bool {
        !self.changes.bind(py).is_empty()
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        format!("MapDelta(changes=<{} keys>)", self.changes.bind(py).len())
    }
}

impl Read {
    pub(super) fn from_map_key_change(
        scope: domain::Scope,
        change: collections::MapKeyChange<Bytes>,
    ) -> Self {
        match change {
            collections::MapKeyChange::Removed => Self::Empty(Empty),
            collections::MapKeyChange::One { dot, value } => Self::One(One {
                element: ElementId::new(scope, dot),
                value,
            }),
            collections::MapKeyChange::Concurrent { versions } => {
                Self::Concurrent(Concurrent { versions })
            }
        }
    }
}
