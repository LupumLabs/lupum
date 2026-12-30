//! An exclusive writer over a bounded, mergeable scalar sequence.

use std::ops::Range;

use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyBytes, PyString, PyTuple},
};
use rhapsode::Writer;
use rhapsode::text::coords::{self, LineCol as CoreLineCol};
use rhapsode::text::{Anchor, Bias, DocumentId, TextDelta, TextLimits};

use crate::{
    convert::{self, Int},
    error,
};

/// A deletion op returned by ``receive_delta``.
#[pyclass(module = "rhapsode", frozen, eq, hash, get_all)]
#[derive(PartialEq, Eq, Hash)]
pub(crate) struct TextDelete {
    start: usize,
    end: usize,
}

#[pymethods]
impl TextDelete {
    #[classattr]
    #[pyo3(name = "__match_args__")]
    const MATCH_ARGS: (&'static str, &'static str) = ("start", "end");

    #[getter]
    fn kind(&self) -> &'static str {
        "delete"
    }

    fn __repr__(&self) -> String {
        format!("TextDelete(start={}, end={})", self.start, self.end)
    }
}

/// An insertion op returned by ``receive_delta``.
#[pyclass(module = "rhapsode", frozen, eq, hash, get_all)]
#[derive(PartialEq, Eq, Hash)]
pub(crate) struct TextInsert {
    offset: usize,
    text: String,
}

#[pymethods]
impl TextInsert {
    #[classattr]
    #[pyo3(name = "__match_args__")]
    const MATCH_ARGS: (&'static str, &'static str) = ("offset", "text");

    #[getter]
    fn kind(&self) -> &'static str {
        "insert"
    }

    fn __repr__(&self) -> String {
        format!(
            "TextInsert(offset={}, text=<{} chars>)",
            self.offset,
            self.text.chars().count()
        )
    }
}

/// A 0-based LF line and scalar column coordinate.
#[pyclass(module = "rhapsode", frozen, eq, hash, get_all)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct LineCol {
    pub(crate) line: usize,
    pub(crate) column: usize,
}

#[pymethods]
impl LineCol {
    #[new]
    fn new(line: Int<usize>, column: Int<usize>) -> Self {
        Self {
            line: line.0,
            column: column.0,
        }
    }

    fn __repr__(&self) -> String {
        format!("LineCol(line={}, column={})", self.line, self.column)
    }
}

impl From<CoreLineCol> for LineCol {
    fn from(value: CoreLineCol) -> Self {
        Self {
            line: value.line,
            column: value.column,
        }
    }
}

pub(crate) fn encode_deltas(py: Python<'_>, deltas: Vec<TextDelta>) -> PyResult<Py<PyTuple>> {
    let built: PyResult<Py<PyTuple>> = (|| {
        let tuple = convert::fallible_tuple(
            py,
            deltas.into_iter().map(|delta| match delta {
                TextDelta::Delete { range } => Py::new(
                    py,
                    TextDelete {
                        start: range.start,
                        end: range.end,
                    },
                )
                .map(Py::into_any),
                TextDelta::Insert { offset, text } => {
                    Py::new(py, TextInsert { offset, text }).map(Py::into_any)
                }
            }),
        )?;
        let result = Ok(tuple);
        #[cfg(unreported_edits)]
        let result = result.and(Err::<Py<PyTuple>, _>(error::delta_unavailable()));
        result
    })();
    built.map_err(|_| error::delta_unavailable())
}

pub(crate) fn parse_bias(bias: Option<&Bound<'_, PyString>>) -> PyResult<Bias> {
    let Some(bias) = bias else {
        return Ok(Bias::Left);
    };
    if !bias.is_exact_instance_of::<PyString>() {
        return Err(PyTypeError::new_err("expected an exact str"));
    }
    if !(4..=5).contains(&bias.len()?) {
        return Err(PyValueError::new_err("bias must be 'left' or 'right'"));
    }
    match bias.to_str()? {
        "left" => Ok(Bias::Left),
        "right" => Ok(Bias::Right),
        _ => Err(PyValueError::new_err("bias must be 'left' or 'right'")),
    }
}

pub(crate) fn parse_anchor(bytes: &Bound<'_, PyBytes>) -> PyResult<Anchor> {
    let raw = bytes.cast_exact::<PyBytes>()?.as_bytes();
    Anchor::from_bytes(raw).map_err(error::frame)
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Text>()?;
    m.add_class::<TextDelete>()?;
    m.add_class::<TextInsert>()?;
    let py = m.py();
    let deltas = py
        .get_type::<TextDelete>()
        .bitor(py.get_type::<TextInsert>())?;
    m.add("TextDelta", deltas)?;
    m.add_class::<LineCol>()
}

/// Replicated Unicode text. Offsets count scalars and ranges are half-open.
#[pyclass(module = "rhapsode")]
pub(crate) struct Text {
    owner: rhapsode::Text,
    limits: TextLimits,
}

impl Text {
    fn edit(&mut self, py: Python<'_>, range: Range<usize>, text: &str) -> PyResult<Py<PyBytes>> {
        let change = py
            .detach(|| self.owner.replace(range, text))
            .map_err(error::text)?;
        let frame = py.detach(|| change.to_bytes());
        #[cfg(unreported_edits)]
        let frame = frame.and(Err::<Vec<u8>, _>(rhapsode::FrameError::BufferUnavailable));
        frame
            .ok()
            .and_then(|frame| convert::encoded(py, &frame).ok())
            .ok_or_else(error::unreported)
    }
}

#[pymethods]
impl Text {
    /// The highest ``max_retained`` of any text.
    #[classattr]
    const MAX_RETAINED: usize = TextLimits::MAX.max_retained();

    #[new]
    #[pyo3(signature = (document, *, exclusive_station, max_retained=Int(TextLimits::default().max_retained())),
           text_signature = "(document, *, exclusive_station, max_retained=100000)")]
    fn new(
        document: Int<u128>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
    ) -> PyResult<Self> {
        let limits = convert::limits(max_retained.0)?;
        let writer = Writer::assume_exclusive(exclusive_station.0);
        Ok(Self {
            owner: rhapsode::Text::new(DocumentId(document.0), writer, limits),
            limits,
        })
    }

    /// Resume the latest durable state for this station or assign a fresh station.
    #[staticmethod]
    #[pyo3(signature = (snapshot, *, exclusive_station, max_retained=Int(TextLimits::default().max_retained())),
           text_signature = "(snapshot, *, exclusive_station, max_retained=100000)")]
    fn restore(
        snapshot: &Bound<'_, PyBytes>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
    ) -> PyResult<Self> {
        let limits = convert::limits(max_retained.0)?;
        let snapshot = convert::snapshot(snapshot, limits)?;
        let writer = Writer::assume_exclusive(exclusive_station.0);
        let owner = rhapsode::Text::restore(snapshot, writer, limits).map_err(error::text)?;
        Ok(Self { owner, limits })
    }

    #[getter]
    fn document(&self) -> u128 {
        self.owner.document().0
    }

    #[getter]
    fn station(&self) -> u32 {
        self.owner.station()
    }

    #[getter]
    fn max_retained(&self) -> usize {
        self.limits.max_retained()
    }

    fn __len__(&self) -> usize {
        self.owner.len()
    }

    fn text(&self, py: Python<'_>) -> String {
        py.detach(|| self.owner.text())
    }

    /// Read a half-open Unicode scalar slice of the visible text.
    fn slice(&self, py: Python<'_>, start: Int<u32>, end: Int<u32>) -> PyResult<String> {
        py.detach(|| self.owner.slice(start.0 as usize..end.0 as usize))
            .map_err(error::text)
    }

    /// Capture a sticky, document-scoped anchor at a scalar offset.
    #[pyo3(signature = (offset, bias=None))]
    fn anchor_at(
        &self,
        py: Python<'_>,
        offset: Int<u32>,
        bias: Option<&Bound<'_, PyString>>,
    ) -> PyResult<Py<PyBytes>> {
        let bias = parse_bias(bias)?;
        let anchor = self
            .owner
            .anchor_at(offset.0 as usize, bias)
            .map_err(error::text)?;
        convert::encoded(py, &anchor.to_bytes())
    }

    /// Resolve sticky anchor bytes to their current scalar offset, or None if unseen.
    fn resolve_anchor(&self, anchor: &Bound<'_, PyBytes>) -> PyResult<Option<usize>> {
        let anchor = parse_anchor(anchor)?;
        self.owner.resolve_anchor(anchor).map_err(error::text)
    }

    /// Build a zero-tombstone snapshot for a fresh generation ID and shared seed station.
    ///
    /// Cutover preconditions: freeze writes on the old generation and drain all
    /// participating writers' acknowledged frontiers via ``claim`` / ``changes_since``
    /// before compacting (fencing or reconciling unreachable writers); every peer
    /// joining the new generation must restore from the same compacted base under a
    /// reserved non-writing ``seed_station`` and invalidate or re-anchor old anchors.
    #[pyo3(signature = (next_document, *, seed_station, max_retained=None))]
    fn compact_snapshot(
        &self,
        py: Python<'_>,
        next_document: Int<u128>,
        seed_station: Int<u32>,
        max_retained: Option<Int<usize>>,
    ) -> PyResult<Py<PyBytes>> {
        let limits = match max_retained {
            Some(Int(max)) => convert::limits(max)?,
            None => self.limits,
        };
        let frame = py.detach(|| {
            let compacted = self
                .owner
                .compact_snapshot(DocumentId(next_document.0), seed_station.0, limits)
                .map_err(error::text)?;
            compacted.to_bytes().map_err(error::frame)
        })?;
        convert::encoded(py, &frame)
    }

    fn utf16_len(&self, py: Python<'_>) -> usize {
        py.detach(|| coords::utf16_len(&self.owner))
    }

    fn utf8_len(&self, py: Python<'_>) -> usize {
        py.detach(|| coords::utf8_len(&self.owner))
    }

    fn scalar_to_utf16(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        py.detach(|| coords::scalar_to_utf16(&self.owner, offset.0 as usize))
            .map_err(error::coord)
    }

    fn utf16_to_scalar(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        py.detach(|| coords::utf16_to_scalar(&self.owner, offset.0 as usize))
            .map_err(error::coord)
    }

    fn scalar_to_utf8(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        py.detach(|| coords::scalar_to_utf8(&self.owner, offset.0 as usize))
            .map_err(error::coord)
    }

    fn utf8_to_scalar(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        py.detach(|| coords::utf8_to_scalar(&self.owner, offset.0 as usize))
            .map_err(error::coord)
    }

    fn line_count(&self, py: Python<'_>) -> usize {
        py.detach(|| coords::line_count(&self.owner))
    }

    fn offset_to_line_col(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<LineCol> {
        py.detach(|| coords::offset_to_line_col(&self.owner, offset.0 as usize))
            .map(Into::into)
            .map_err(error::coord)
    }

    fn line_col_to_offset(
        &self,
        py: Python<'_>,
        line: Int<u32>,
        column: Int<u32>,
    ) -> PyResult<usize> {
        py.detach(|| {
            coords::line_col_to_offset(
                &self.owner,
                CoreLineCol {
                    line: line.0 as usize,
                    column: column.0 as usize,
                },
            )
        })
        .map_err(error::coord)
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

    /// Merge a peer's change or snapshot, and tell whether it had anything new.
    fn receive(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<bool> {
        let py = frame.py();
        let change = convert::change(frame, self.limits)?;
        py.detach(move || self.owner.receive(&change))
            .map_err(error::text)
    }

    /// Merge a peer's change or snapshot and return sequential visible text deltas.
    ///
    /// If ``RhapsodeError`` with ``code == "DeltaUnavailable"`` is raised, the merge
    /// already succeeded and any external mirror must be rebuilt from ``text()``.
    fn receive_delta(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<Py<PyTuple>> {
        let py = frame.py();
        let change = convert::change(frame, self.limits)?;
        let deltas = py
            .detach(move || self.owner.receive_delta(&change))
            .map_err(error::text)?;
        encode_deltas(py, deltas)
    }
}
