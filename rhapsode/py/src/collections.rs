//! Byte collections: a register, a set and a map as views over one causal domain.

mod error;
mod input;
mod records;

use std::sync::Arc;

use pyo3::{
    prelude::*,
    types::{PyBytes, PyIterator, PyTuple},
};
use rhapsode::collections::{
    self, Frame, FrameLimits, MapClaim, MapEdit, MapSnapshot, RegisterClaim, RegisterEdit,
    RegisterSnapshot, SetClaim, SetEdit, SetSnapshot,
};
use rhapsode::domain::Writer;

pub(crate) use self::records::Scope;
use self::{
    error::refusal,
    records::{
        Applied, CollectionLimits, Concurrent, ElementId, Empty, MapDelta, MapKeyDelta, One, Read,
        SetDelta, Version,
    },
};
use crate::{
    convert::{Int, encoded, fallible_tuple},
    error::{delta_unavailable, frame as unread},
};

// Edits run with the interpreter detached, so their bytes must cross threads.
type Bytes = Arc<[u8]>;

// Keep the families statically distinct while sharing ownership, admission and
// publication. PyO3 needs a single #[pymethods] block per class.
macro_rules! collection {
    ($class:ident, [$claim:ident, $snapshot:ident, $edit:ty], $parse:ident, $($method:item)*) => {
        impl $class {
            // All that can fail comes before the commit, which cannot. Allocating the receipt can
            // run a finalizer, and `&mut self` keeps every call to this owner out until the end.
            fn apply(&mut self, py: Python<'_>, edits: Vec<$edit>) -> PyResult<Py<Applied>> {
                let scope = self.0.scope();
                let (edit, frame) = py.detach(|| {
                    let edit = self.0.prepare(edits).map_err(|error| refusal(scope, error))?;
                    let frame = edit.change().to_bytes(FrameLimits::default()).map_err(unread)?;
                    Ok::<_, PyErr>((edit, frame))
                })?;
                let change = encoded(py, &frame)?;
                let dots = edit.events().iter().flatten().flat_map(|run| run.dots());
                let events: Vec<_> = dots.map(|dot| ElementId::new(scope, dot)).collect();
                let events = PyTuple::new(py, events)?.unbind();
                let receipt = Py::new(py, Applied { change, events });
                #[cfg(unreported_edits)]
                let receipt = receipt.and(Err::<Py<Applied>, _>(unread(rhapsode::FrameError::BufferUnavailable)));
                let receipt = receipt?;
                py.detach(|| edit.commit());
                Ok(receipt)
            }
        }

        #[pymethods]
        impl $class {
            #[new]
            #[pyo3(signature = (scope, *, exclusive_station, limits=None))]
            fn new(
                scope: &Bound<'_, PyAny>,
                exclusive_station: Int<u32>,
                limits: Option<CollectionLimits>,
            ) -> PyResult<Self> {
                let scope = input::scope(scope)?;
                let writer = Writer::assume_exclusive(exclusive_station.0);
                let limits = limits.map(|limits| limits.0).unwrap_or_default();
                Ok(Self(collections::$class::new(scope, writer, limits)))
            }

            /// Resume with a fresh station or its latest durable state.
            #[staticmethod]
            #[pyo3(signature = (snapshot, *, exclusive_station, limits=None))]
            fn restore(
                snapshot: &Bound<'_, PyAny>,
                exclusive_station: Int<u32>,
                limits: Option<CollectionLimits>,
            ) -> PyResult<Self> {
                let writer = Writer::assume_exclusive(exclusive_station.0);
                let limits = limits.map(|limits| limits.0).unwrap_or_default();
                let py = snapshot.py();
                let snapshot = input::frame(snapshot)?;
                py.detach(|| {
                    let state = $snapshot::from_bytes(snapshot, FrameLimits::default()).map_err(unread)?;
                    let scope = state.scope();
                    let owner = collections::$class::restore(state, writer, limits);
                    owner.map(Self).map_err(|error| refusal(scope, error))
                })
            }

            #[getter]
            fn scope(&self) -> Scope {
                self.0.scope().into()
            }

            #[getter]
            fn station(&self) -> u32 {
                self.0.station()
            }

            #[getter]
            fn limits(&self) -> CollectionLimits {
                CollectionLimits(self.0.limits())
            }

            /// Change selected ceilings if the current state fits.
            #[pyo3(signature = (*, max_live=None, max_stations=None, max_runs=None, max_keys=None, max_versions=None))]
            fn set_limits(
                &mut self,
                max_live: Option<Int<usize>>,
                max_stations: Option<Int<usize>>,
                max_runs: Option<Int<usize>>,
                max_keys: Option<Int<usize>>,
                max_versions: Option<Int<usize>>,
            ) -> PyResult<()> {
                let given = [max_live, max_stations, max_runs, max_keys, max_versions];
                let next = self.limits().with(given)?;
                let scope = self.0.scope();
                self.0.set_limits(next.0).map_err(|error| refusal(scope, error))
            }

            /// The whole state, for any replica.
            fn snapshot(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
                let frame = py.detach(|| self.0.snapshot().to_bytes(FrameLimits::default()));
                encoded(py, &frame.map_err(unread)?)
            }

            /// Describe what is held. Resend after losing contact or changes.
            fn claim(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
                let frame = py.detach(|| self.0.claim().to_bytes(FrameLimits::default()));
                encoded(py, &frame.map_err(unread)?)
            }

            /// Answer a peer's claim with all that it lacks. The answer suits that peer alone.
            fn changes_since(&self, claim: &Bound<'_, PyAny>) -> PyResult<Py<PyBytes>> {
                let py = claim.py();
                let claim = input::frame(claim)?;
                let frame = py.detach(|| {
                    let claim = $claim::from_bytes(claim, FrameLimits::default()).map_err(unread)?;
                    let change = self.0.changes_since(&claim);
                    let change = change.map_err(|error| refusal(self.0.scope(), error))?;
                    change.to_bytes(FrameLimits::default()).map_err(unread)
                })?;
                encoded(py, &frame)
            }

            /// Merge a peer's change or snapshot. Tells whether that changed the replica.
            fn receive(&mut self, frame: &Bound<'_, PyAny>) -> PyResult<bool> {
                let py = frame.py();
                let frame = input::frame(frame)?;
                py.detach(|| {
                    let change = Frame::from_bytes(frame, FrameLimits::default()).map_err(unread)?;
                    let scope = self.0.scope();
                    let received = self.0.receive(&change);
                    received.map_err(|error| refusal(scope, error))
                })
            }

            /// Make all edits of a list or tuple in order, or none.
            fn apply_batch(&mut self, edits: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
                self.apply(edits.py(), input::edits(edits, input::$parse)?)
            }

            $($method)*
        }
    };
}

/// Concurrent assignments survive until observed by an assignment or clear.
#[pyclass(module = "rhapsode")]
struct MultiValueRegister(collections::MultiValueRegister<Bytes>);

collection! {
    MultiValueRegister, [RegisterClaim, RegisterSnapshot, RegisterEdit<Bytes>], register,

    /// The one value, unless there is none or several. Never chooses between concurrent ones.
    fn read(&self) -> Read {
        Read::new(self.0.scope(), self.0.read())
    }

    /// Every version that survives.
    fn versions<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        Version::all(py, self.0.scope(), self.0.versions())
    }

    /// Replace every version present.
    fn assign(&mut self, value: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(value.py(), vec![RegisterEdit::Assign(input::item(value)?)])
    }

    /// Remove every version present.
    fn clear(&mut self, py: Python<'_>) -> PyResult<Py<Applied>> {
        self.apply(py, vec![RegisterEdit::Clear])
    }
}

/// Insertion and removal observe only the additions already known for that key.
#[pyclass(module = "rhapsode")]
struct ObservedSet(collections::ObservedSet<Bytes>);

collection! {
    ObservedSet, [SetClaim, SetSnapshot, SetEdit<Bytes>], set,

    fn __len__(&self) -> usize {
        self.0.len()
    }

    fn __contains__(&self, key: &Bound<'_, PyAny>) -> PyResult<bool> {
        Ok(self.0.contains(&input::item(key)?))
    }

    /// The keys that are present now, in lexicographic byte order.
    fn __iter__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyIterator>> {
        self.keys(py)?.try_iter()
    }

    /// Present keys in lexicographic byte order.
    fn keys<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let keys: Vec<_> = self.0.iter().map(AsRef::as_ref).collect();
        PyTuple::new(py, keys)
    }

    /// Every addition of a key that survives.
    fn additions<'py>(&self, key: &Bound<'py, PyAny>) -> PyResult<Bound<'py, PyTuple>> {
        let (py, key, scope) = (key.py(), input::item(key)?, self.0.scope());
        let dots = self.0.additions(&key);
        let ids: Vec<_> = dots.map(|dot| ElementId::new(scope, dot)).collect();
        PyTuple::new(py, ids)
    }

    /// Add a key, in place of its additions that are present.
    fn insert(&mut self, key: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), vec![SetEdit::Insert(input::item(key)?)])
    }

    /// Remove the additions of a key that are present.
    fn remove(&mut self, key: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), vec![SetEdit::Remove(input::item(key)?)])
    }

    /// Merge a peer's change or snapshot and return membership deltas.
    ///
    /// If ``RhapsodeError`` with ``code == "DeltaUnavailable"`` is raised, the merge
    /// already succeeded and any external mirror must be rebuilt from ``keys()``.
    fn receive_delta(&mut self, frame: &Bound<'_, PyAny>) -> PyResult<Py<SetDelta>> {
        let py = frame.py();
        let frame = input::frame(frame)?;
        let delta = py.detach(|| {
            let change = Frame::from_bytes(frame, FrameLimits::default()).map_err(unread)?;
            let scope = self.0.scope();
            self.0
                .receive_delta(&change)
                .map_err(|error| refusal(scope, error))
        })?;
        let built: PyResult<Py<SetDelta>> = (|| {
            let added = fallible_tuple(py, delta.added.iter().map(|key| encoded(py, key)))?;
            let removed = fallible_tuple(py, delta.removed.iter().map(|key| encoded(py, key)))?;
            let result = Ok(Py::new(py, SetDelta { added, removed })?);
            #[cfg(unreported_edits)]
            let result = result.and(Err::<Py<SetDelta>, _>(delta_unavailable()));
            result
        })();
        built.map_err(|_| delta_unavailable())
    }
}

/// Puts and removals observe only the versions already known for that key.
#[pyclass(module = "rhapsode")]
struct ObservedMap(collections::ObservedMap<Bytes, Bytes>);

collection! {
    ObservedMap, [MapClaim, MapSnapshot, MapEdit<Bytes, Bytes>], map,

    fn __len__(&self) -> usize {
        self.0.len()
    }

    fn __contains__(&self, key: &Bound<'_, PyAny>) -> PyResult<bool> {
        Ok(self.0.contains(&input::item(key)?))
    }

    /// The keys that are present now, in lexicographic byte order.
    fn __iter__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyIterator>> {
        self.keys(py)?.try_iter()
    }

    /// Present keys in lexicographic byte order.
    fn keys<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let keys: Vec<_> = self.0.keys().map(AsRef::as_ref).collect();
        PyTuple::new(py, keys)
    }

    /// Each present key with what `get` reads for it.
    fn items<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let scope = self.0.scope();
        let items: Vec<_> = self.0.iter().map(|(key, read)| (&**key, Read::new(scope, read))).collect();
        PyTuple::new(py, items)
    }

    /// Read a key without choosing between concurrent versions.
    fn get(&self, key: &Bound<'_, PyAny>) -> PyResult<Read> {
        Ok(Read::new(self.0.scope(), self.0.get(&input::item(key)?)))
    }

    /// Every version of a key that survives.
    fn versions<'py>(&self, key: &Bound<'py, PyAny>) -> PyResult<Bound<'py, PyTuple>> {
        let (py, key) = (key.py(), input::item(key)?);
        Version::all(py, self.0.scope(), self.0.versions(&key))
    }

    /// Give a key this value, in place of its versions that are present.
    fn put(&mut self, key: &Bound<'_, PyAny>, value: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), vec![input::put(key, value)?])
    }

    /// Remove the versions of a key that are present.
    fn remove(&mut self, key: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), vec![MapEdit::Remove(input::item(key)?)])
    }

    /// Merge a peer's change or snapshot and return per-key observable deltas.
    ///
    /// If ``RhapsodeError`` with ``code == "DeltaUnavailable"`` is raised, the merge
    /// already succeeded and any external mirror must be rebuilt from ``items()``.
    fn receive_delta(&mut self, frame: &Bound<'_, PyAny>) -> PyResult<Py<MapDelta>> {
        let py = frame.py();
        let frame = input::frame(frame)?;
        let scope = self.0.scope();
        let delta = py.detach(|| {
            let change = Frame::from_bytes(frame, FrameLimits::default()).map_err(unread)?;
            self.0
                .receive_delta(&change)
                .map_err(|error| refusal(scope, error))
        })?;
        let built: PyResult<Py<MapDelta>> = (|| {
            let changes = fallible_tuple(
                py,
                delta.changes.into_iter().map(|entry| {
                    let change = match Read::from_map_key_change(scope, entry.change) {
                        Read::Empty(v) => Py::new(py, v)?.into_any(),
                        Read::One(v) => Py::new(py, v)?.into_any(),
                        Read::Concurrent(v) => Py::new(py, v)?.into_any(),
                    };
                    Py::new(
                        py,
                        MapKeyDelta {
                            key: entry.key,
                            change,
                        },
                    )
                }),
            )?;
            let result = Ok(Py::new(py, MapDelta { changes })?);
            #[cfg(unreported_edits)]
            let result = result.and(Err::<Py<MapDelta>, _>(delta_unavailable()));
            result
        })();
        built.map_err(|_| delta_unavailable())
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Scope>()?;
    m.add_class::<ElementId>()?;
    m.add_class::<CollectionLimits>()?;
    m.add_class::<Applied>()?;
    let py = m.py();
    let reads = py.get_type::<Empty>().bitor(py.get_type::<One>())?;
    m.add("Read", reads.bitor(py.get_type::<Concurrent>())?)?;
    m.add_class::<Empty>()?;
    m.add_class::<One>()?;
    m.add_class::<Concurrent>()?;
    m.add_class::<Version>()?;
    m.add_class::<SetDelta>()?;
    m.add_class::<MapKeyDelta>()?;
    m.add_class::<MapDelta>()?;
    m.add_class::<MultiValueRegister>()?;
    m.add_class::<ObservedSet>()?;
    m.add_class::<ObservedMap>()
}
