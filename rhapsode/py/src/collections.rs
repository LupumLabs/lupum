//! Checked byte collections. Both families use Rhapsody's native v1 frames.

mod error;
mod input;
mod records;

use std::sync::Arc;

use pyo3::{
    prelude::*,
    types::{PyBytes, PyTuple},
};
use rhapsody::{
    RegisterEdit, SetEdit, SyncLimits, SyncMode, Writer,
    wire::{WireError, WireLimits},
};

use self::records::{
    Applied, ElementId, Identity, Limits, ReceiveReceipt, RegisterRead, SyncResponse, Version,
    bounded,
};
use crate::convert::{Int, encoded};

// Edits run with the interpreter detached, so their bytes must cross threads.
type Bytes = Arc<[u8]>;

const MAX_ITEM: usize = 4_096;
const MAX_BATCH: usize = 1_024;
// Up to 64 MiB of payloads, plus live dots, sparse contexts and framing.
const MAX_FRAME: usize = 72 << 20;

fn policy(limits: rhapsody::Limits) -> WireLimits {
    WireLimits::new(MAX_FRAME, MAX_ITEM, limits)
}

mod register_wire {
    pub(super) use rhapsody::wire::{
        decode_register_change as decode_change, decode_register_claim as decode_claim,
        decode_register_snapshot as decode_snapshot, encode_register_change as encode_change,
        encode_register_claim as encode_claim, encode_register_snapshot as encode_snapshot,
    };
}

mod set_wire {
    pub(super) use rhapsody::wire::{
        decode_set_change as decode_change, decode_set_claim as decode_claim,
        decode_set_snapshot as decode_snapshot, encode_set_change as encode_change,
        encode_set_claim as encode_claim, encode_set_snapshot as encode_snapshot,
    };
}

// Keep the families statically distinct while sharing ownership, admission and
// publication. PyO3 needs a single #[pymethods] block per class.
macro_rules! collection {
    ($class:ident, $codec:ident, $edit:ident, $parse:ident, $($method:item)*) => {
        impl $class {
            // Neither a private writer nor an allocated event escapes a failed call.
            fn draft(&self) -> Result<rhapsody::$class<Bytes>, rhapsody::Error> {
                rhapsody::$class::resume(
                    self.0.snapshot(),
                    Writer::assume_exclusive(self.0.writer_station()),
                    self.0.limits(),
                )
            }

            fn apply(
                &mut self,
                py: Python<'_>,
                edits: impl IntoIterator<Item = $edit<Bytes>> + Send,
            ) -> PyResult<Py<Applied>> {
                let (draft, frame, ids) = py.detach(|| {
                    let mut draft = self.draft()?;
                    let (change, ids) = draft.apply_batch(edits, MAX_BATCH)?.into_parts();
                    Ok((draft, $codec::encode_change(&change)?, ids))
                }).map_err(error::wire)?;
                let change = encoded(py, &frame)?;
                let events = PyTuple::new(py, ids.into_iter().map(ElementId::from))?;
                let receipt = Py::new(py, Applied { change, events: events.unbind() })?;
                self.0 = draft;
                Ok(receipt)
            }
        }

        #[pymethods]
        impl $class {
            #[new]
            #[pyo3(signature = (object_id, *, exclusive_station, domain=Int(0), generation=Int(0), limits=None),
                   text_signature = "(object_id, *, exclusive_station, domain=0, generation=0, limits=None)")]
            fn new(
                object_id: Int<u128>,
                exclusive_station: Int<u32>,
                domain: Int<u128>,
                generation: Int<u64>,
                limits: Option<Limits>,
            ) -> Self {
                Self(rhapsody::$class::new(
                    rhapsody::Identity::new(object_id.0, domain.0, generation.0),
                    Writer::assume_exclusive(exclusive_station.0),
                    limits.map(Into::into).unwrap_or_default(),
                ))
            }

            /// Resume with a fresh station or its latest durable state.
            #[staticmethod]
            #[pyo3(signature = (snapshot, *, exclusive_station, limits=None))]
            fn restore(
                snapshot: &Bound<'_, PyAny>,
                exclusive_station: Int<u32>,
                limits: Option<Limits>,
            ) -> PyResult<Self> {
                let limits = limits.map(Into::into).unwrap_or_default();
                let py = snapshot.py();
                let snapshot = input::frame(snapshot)?;
                py.detach(|| {
                    let state = $codec::decode_snapshot(snapshot, policy(limits))?;
                    let writer = Writer::assume_exclusive(exclusive_station.0);
                    Ok(Self(rhapsody::$class::resume(state, writer, limits)?))
                }).map_err(error::wire)
            }

            #[getter]
            fn identity(&self) -> Identity {
                self.0.identity().into()
            }

            #[getter]
            fn writer_station(&self) -> u32 {
                self.0.writer_station()
            }

            #[getter]
            fn limits(&self) -> Limits {
                self.0.limits().into()
            }

            /// Change selected ceilings if the current state fits.
            #[pyo3(signature = (*, live_bindings=None, context_stations=None, context_exceptions=None))]
            fn set_limits(
                &mut self,
                live_bindings: Option<Int<usize>>,
                context_stations: Option<Int<usize>>,
                context_exceptions: Option<Int<usize>>,
            ) -> PyResult<()> {
                let old = self.0.limits();
                let next = Limits::new(
                    live_bindings.unwrap_or(Int(old.live_bindings)),
                    context_stations.unwrap_or(Int(old.context_stations)),
                    context_exceptions.unwrap_or(Int(old.context_exceptions)),
                )?;
                self.0.set_limits(next.into()).map_err(error::domain)
            }

            fn snapshot(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
                let frame = py.detach(|| $codec::encode_snapshot(&self.0.snapshot()))
                    .map_err(error::wire)?;
                encoded(py, &frame)
            }

            fn claim(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
                let frame = py.detach(|| $codec::encode_claim(&self.0.claim()))
                    .map_err(error::wire)?;
                encoded(py, &frame)
            }

            /// Answer a peer claim with a bounded delta or full state.
            #[pyo3(signature = (claim, *, delta_dot_visits=Int(65_536), output=None),
                   text_signature = "($self, claim, *, delta_dot_visits=65536, output=None)")]
            fn changes_since(
                &self,
                claim: &Bound<'_, PyAny>,
                delta_dot_visits: Int<usize>,
                output: Option<Limits>,
            ) -> PyResult<SyncResponse> {
                let visits = bounded("delta_dot_visits", delta_dot_visits, 1_048_576)?;
                let limits = self.0.limits();
                let sync = SyncLimits::new(visits, output.map(Into::into).unwrap_or(limits));
                let py = claim.py();
                let claim = input::frame(claim)?;
                let (mode, frame) = py.detach(|| {
                    let peer = $codec::decode_claim(claim, policy(limits))?;
                    let reply = self.0.changes_since(&peer, sync)?;
                    Ok((reply.mode(), $codec::encode_change(reply.change())?))
                }).map_err(error::wire)?;
                Ok(SyncResponse {
                    mode: match mode {
                        SyncMode::Delta => "delta",
                        SyncMode::FullState => "full_state",
                        _ => "unknown",
                    },
                    change: encoded(py, &frame)?,
                })
            }

            /// Merge a change or snapshot without adopting the peer's writer frontier.
            fn receive(&mut self, frame: &Bound<'_, PyAny>) -> PyResult<Py<ReceiveReceipt>> {
                let limits = policy(self.0.limits());
                let py = frame.py();
                let frame = input::frame(frame)?;
                let (draft, result) = py.detach(|| {
                    let change = match $codec::decode_change(frame, limits) {
                        Err(WireError::WrongKind) => $codec::decode_snapshot(frame, limits)?.into(),
                        result => result?,
                    };
                    let mut draft = self.draft()?;
                    let receipt = draft.receive(&change)?;
                    Ok((draft, receipt))
                }).map_err(error::wire)?;
                let receipt = Py::new(py, ReceiveReceipt {
                    identity: result.identity().into(),
                    changed: result.changed(),
                })?;
                self.0 = draft;
                Ok(receipt)
            }

            /// Commit an ordered list or tuple of edits atomically.
            #[pyo3(signature = (edits, max_operations=Int(MAX_BATCH)),
                   text_signature = "($self, edits, max_operations=1024)")]
            fn apply_batch(
                &mut self,
                edits: &Bound<'_, PyAny>,
                max_operations: Int<usize>,
            ) -> PyResult<Py<Applied>> {
                let parsed = input::edits(edits, max_operations, input::$parse)?;
                self.apply(edits.py(), parsed)
            }

            $($method)*
        }
    };
}

/// Concurrent assignments survive until observed by an assignment or clear.
#[pyclass(module = "rhapsode")]
struct MultiValueRegister(rhapsody::MultiValueRegister<Bytes>);

collection! {
    MultiValueRegister, register_wire, RegisterEdit, register,

    fn read(&self) -> RegisterRead {
        self.0.read().into()
    }

    fn versions<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let versions: Vec<_> = self.0.versions()
            .map(|(id, value)| Version { element: id.into(), value: value.clone() })
            .collect();
        PyTuple::new(py, versions)
    }

    fn assign(&mut self, value: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(value.py(), [RegisterEdit::Assign(input::item(value)?)])
    }

    fn clear(&mut self, py: Python<'_>) -> PyResult<Py<Applied>> {
        self.apply(py, [RegisterEdit::Clear])
    }
}

/// Removal observes only the additions already known for that key.
#[pyclass(module = "rhapsode")]
struct ObservedSet(rhapsody::ObservedSet<Bytes>);

collection! {
    ObservedSet, set_wire, SetEdit, set,

    #[getter]
    fn size(&self) -> usize {
        self.0.len()
    }

    fn __len__(&self) -> usize {
        self.size()
    }

    fn __contains__(&self, key: &Bound<'_, PyAny>) -> PyResult<bool> {
        self.has(key)
    }

    fn has(&self, key: &Bound<'_, PyAny>) -> PyResult<bool> {
        Ok(self.0.contains(&input::item(key)?))
    }

    /// Present keys in lexicographic byte order.
    fn keys<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let keys: Vec<_> = self.0.iter().map(AsRef::as_ref).collect();
        PyTuple::new(py, keys)
    }

    fn additions<'py>(&self, key: &Bound<'py, PyAny>) -> PyResult<Bound<'py, PyTuple>> {
        let bytes = input::item(key)?;
        let ids: Vec<_> = self.0.additions(&bytes).map(ElementId::from).collect();
        PyTuple::new(key.py(), ids)
    }

    fn insert(&mut self, key: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), [SetEdit::Insert(input::item(key)?)])
    }

    fn remove(&mut self, key: &Bound<'_, PyAny>) -> PyResult<Py<Applied>> {
        self.apply(key.py(), [SetEdit::Remove(input::item(key)?)])
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Identity>()?;
    m.add_class::<ElementId>()?;
    m.add_class::<Limits>()?;
    m.add_class::<Applied>()?;
    m.add_class::<ReceiveReceipt>()?;
    m.add_class::<SyncResponse>()?;
    m.add_class::<RegisterRead>()?;
    m.add_class::<Version>()?;
    m.add_class::<MultiValueRegister>()?;
    m.add_class::<ObservedSet>()
}
