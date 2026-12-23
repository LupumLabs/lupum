//! An exclusive writer over a bounded, mergeable scalar sequence.

use std::ops::Range;

use pyo3::{
    prelude::*,
    types::{PyBytes, PyString},
};
use rhapsode::{DocumentId, FrameError, Limits, Rhapsode, Update, Writer};

use crate::{
    convert::{self, Int},
    error,
};

/// Replicated Unicode text. Offsets count scalars and ranges are half-open.
#[pyclass(module = "rhapsode")]
pub(crate) struct Text {
    owner: Rhapsode,
    limits: Limits,
}

impl Text {
    fn edit(&mut self, py: Python<'_>, range: Range<usize>, text: &str) -> PyResult<Py<PyBytes>> {
        let change = py
            .detach(|| self.owner.replace(range, text))
            .map_err(error::text)?;
        py.detach(|| change.to_bytes())
            .ok()
            .and_then(|frame| convert::encoded(py, &frame).ok())
            .ok_or_else(error::unreported)
    }
}

#[pymethods]
impl Text {
    #[new]
    #[pyo3(signature = (document, *, exclusive_station, max_retained=Int(Limits::MAX_RETAINED)),
           text_signature = "(document, *, exclusive_station, max_retained=1000000)")]
    fn new(
        document: Int<u128>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
    ) -> PyResult<Self> {
        let limits = convert::limits(max_retained.0)?;
        let writer = Writer::assume_exclusive(exclusive_station.0);
        Ok(Self {
            owner: Rhapsode::new(DocumentId(document.0), writer, limits),
            limits,
        })
    }

    /// Resume the latest durable state for this station or assign a fresh station.
    #[staticmethod]
    #[pyo3(signature = (snapshot, *, exclusive_station, max_retained=Int(Limits::MAX_RETAINED)),
           text_signature = "(snapshot, *, exclusive_station, max_retained=1000000)")]
    fn restore(
        snapshot: &Bound<'_, PyBytes>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
    ) -> PyResult<Self> {
        let limits = convert::limits(max_retained.0)?;
        let snapshot = convert::snapshot(snapshot, limits)?;
        let writer = Writer::assume_exclusive(exclusive_station.0);
        let owner = Rhapsode::restore(writer, snapshot, limits).map_err(error::text)?;
        Ok(Self { owner, limits })
    }

    #[getter]
    fn document(&self) -> u128 {
        self.owner.snapshot().document().0
    }

    fn __len__(&self) -> usize {
        self.owner.len()
    }

    fn text(&self, py: Python<'_>) -> String {
        py.detach(|| self.owner.text())
    }

    fn insert(&mut self, offset: Int<u32>, text: &Bound<'_, PyString>) -> PyResult<Py<PyBytes>> {
        self.replace(offset, offset, text)
    }

    fn delete(&mut self, py: Python<'_>, start: Int<u32>, end: Int<u32>) -> PyResult<Py<PyBytes>> {
        self.edit(py, start.0 as usize..end.0 as usize, "")
    }

    /// Edit a range and return the change for peers.
    fn replace(
        &mut self,
        start: Int<u32>,
        end: Int<u32>,
        text: &Bound<'_, PyString>,
    ) -> PyResult<Py<PyBytes>> {
        let replacement = convert::replacement(text)?;
        self.edit(text.py(), start.0 as usize..end.0 as usize, replacement)
    }

    /// Include retained tombstones so replay cannot resurrect deleted characters.
    fn snapshot(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
        let frame = py
            .detach(|| self.owner.snapshot().to_bytes())
            .map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Describe the held history. Resend after losing contact or changes.
    fn claim(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
        let frame = py
            .detach(|| self.owner.claim().to_bytes())
            .map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Answer a peer's claim with the history it lacks.
    fn changes_since(&self, claim: &Bound<'_, PyBytes>) -> PyResult<Py<PyBytes>> {
        let py = claim.py();
        let claim = convert::claim(claim, self.limits)?;
        let change = py
            .detach(|| self.owner.changes_since(&claim))
            .map_err(error::text)?;
        let frame = py.detach(|| change.to_bytes()).map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Merge a peer's change or snapshot.
    fn receive(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<()> {
        let py = frame.py();
        match convert::update(frame, self.limits)? {
            Update::Snapshot(snapshot) => py.detach(move || self.owner.receive(&snapshot)),
            Update::Change(change) => py.detach(move || self.owner.receive_change(&change)),
            _ => return Err(error::frame(FrameError::InvalidFormat)),
        }
        .map_err(error::text)?;
        Ok(())
    }
}
