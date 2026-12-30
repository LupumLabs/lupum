//! Unix checkpoint writers and their replayable decisions.

use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::path::PathBuf;

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyDict, PyString, PyTuple};
use rhapsode::Writer;
use rhapsode::durable::{self, DurableError, FileStore, ManifestError, OperationId, StartError};
use rhapsode::text::coords::{self, LineCol as CoreLineCol};
use rhapsode::text::{DocumentId, TextError, TextLimits};

use crate::convert::{self, Int, limits, replacement, snapshot};
use crate::error::{self, coded};
use crate::text::{LineCol, encode_deltas, parse_anchor, parse_bias};

type CheckpointWriter = rhapsode::DurableText<FileStore>;
type Failure = DurableError<io::Error>;
type Start =
    fn(durable::Manifest, Writer, FileStore) -> Result<CheckpointWriter, StartError<FileStore>>;

// Two full snapshots, the manifest and the station's decision journal.
const MAX_CHECKPOINT_BYTES: usize = 256 << 20;
const MAX_DIRECTORY_BYTES: usize = 4096;

fn manifest_error(error: ManifestError) -> PyErr {
    match error {
        ManifestError::LimitExceeded { limit, required } => {
            error::text(TextError::LimitExceeded { limit, required })
        }
        ManifestError::Encoding(error) => error::frame(error),
        error => coded(error.code(), error),
    }
}

fn failure(error: Failure) -> PyErr {
    match error {
        Failure::Edit(error) => error::text(error),
        Failure::Codec(error) => error::frame(error),
        // Display omits the underlying I/O source, which may contain a private path.
        error => coded(error.code(), error),
    }
}

fn directory_path(directory: &Bound<'_, PyAny>) -> PyResult<PathBuf> {
    let path = directory
        .py()
        .import("os")?
        .call_method1("fspath", (directory,))?;
    let path = path.cast_exact::<PyString>()?;
    let invalid = || PyValueError::new_err("expected a directory of 1 to 4096 bytes without NUL");
    // Bound the input before asking CPython for the filesystem encoding.
    if !(1..=MAX_DIRECTORY_BYTES).contains(&path.len()?) {
        return Err(invalid());
    }
    let path = path.extract::<PathBuf>().map_err(|_| invalid())?;
    let bytes = path.as_os_str().as_encoded_bytes();
    if bytes.len() > MAX_DIRECTORY_BYTES || bytes.contains(&0) {
        return Err(invalid());
    }
    Ok(path)
}

fn roster(quotas: &Bound<'_, PyDict>) -> PyResult<BTreeMap<u32, u32>> {
    // Bound the copy before making it.
    if !(1..=durable::Manifest::MAX_STATIONS).contains(&quotas.len()) {
        return Err(manifest_error(ManifestError::RosterSize));
    }
    let entries = quotas.items().into_iter().map(|entry| {
        let (Int(station), Int(quota)) = entry.extract()?;
        Ok((station, quota))
    });
    entries.collect()
}

/// What every station of a durable text agrees on before its first edit.
///
/// Create and open each checkpoint of the text with equal manifests.
#[pyclass(frozen, eq, module = "rhapsode")]
#[derive(PartialEq, Eq)]
struct Manifest(durable::Manifest);

#[pymethods]
impl Manifest {
    #[new]
    #[pyo3(signature = (document, *, quotas, operation_limit, max_retained=Int(TextLimits::default().max_retained()), base=None),
           text_signature = "(document, *, quotas, operation_limit, max_retained=100000, base=None)")]
    fn new(
        document: Int<u128>,
        quotas: &Bound<'_, PyDict>,
        operation_limit: Int<u32>,
        max_retained: Int<usize>,
        base: Option<&Bound<'_, PyBytes>>,
    ) -> PyResult<Self> {
        let py = quotas.py();
        let document = DocumentId(document.0);
        let limits = limits(max_retained.0)?;
        let quotas = roster(quotas)?;
        if let Some(frame) = base {
            let base = snapshot(frame, limits)?;
            if base.document() != document {
                return Err(error::text(TextError::DocumentMismatch {
                    expected: document,
                    received: base.document(),
                }));
            }
            py.detach(|| durable::Manifest::new(base, quotas, limits, operation_limit.0))
        } else {
            py.detach(|| durable::Manifest::empty(document, quotas, limits, operation_limit.0))
        }
        .map(Self)
        .map_err(manifest_error)
    }

    #[getter]
    fn document(&self) -> u128 {
        self.0.document().0
    }

    /// How many characters each station may insert.
    #[getter]
    fn quotas(&self) -> BTreeMap<u32, u32> {
        self.0.quotas().collect()
    }

    /// How many edits each station may make.
    #[getter]
    fn operation_limit(&self) -> u32 {
        self.0.operation_limit()
    }

    #[getter]
    fn max_retained(&self) -> usize {
        self.0.limits().max_retained()
    }

    fn __repr__(&self) -> String {
        format!(
            "Manifest(document={}, quotas=<{} stations>, operation_limit={}, max_retained={})",
            self.document(),
            self.0.quotas().count(),
            self.operation_limit(),
            self.max_retained(),
        )
    }
}

fn operation_id(operation: Int<u32>) -> PyResult<OperationId> {
    NonZeroU32::new(operation.0)
        .map(OperationId::new)
        .ok_or_else(|| PyValueError::new_err("operation must be positive"))
}

/// The writer and revision against which offsets were chosen.
#[pyclass(frozen, eq, hash, get_all, module = "rhapsode")]
#[derive(PartialEq, Eq, Hash)]
struct ViewVersion {
    document: u128,
    station: u32,
    revision: u64,
}

#[pymethods]
impl ViewVersion {
    #[new]
    fn new(document: Int<u128>, station: Int<u32>, revision: Int<u64>) -> Self {
        Self {
            document: document.0,
            station: station.0,
            revision: revision.0,
        }
    }

    fn __repr__(&self) -> String {
        let Self {
            document,
            station,
            revision,
        } = self;
        format!("ViewVersion(document={document}, station={station}, revision={revision})")
    }
}

impl From<&ViewVersion> for durable::ViewVersion {
    fn from(view: &ViewVersion) -> Self {
        Self {
            document: DocumentId(view.document),
            station: view.station,
            revision: view.revision,
        }
    }
}

/// One committed edit. Deletions and no-ops have no first counter.
#[pyclass(frozen, eq, hash, get_all, module = "rhapsode")]
#[derive(PartialEq, Eq, Hash)]
struct Receipt {
    operation: u32,
    station: u32,
    debit: u32,
    first_counter: Option<u64>,
}

#[pymethods]
impl Receipt {
    fn __repr__(&self) -> String {
        let Self {
            operation,
            station,
            debit,
            first_counter,
        } = self;
        let first = first_counter.map_or("None".into(), |counter| counter.to_string());
        format!(
            "Receipt(operation={operation}, station={station}, debit={debit}, first_counter={first})"
        )
    }
}

impl From<durable::Receipt> for Receipt {
    fn from(value: durable::Receipt) -> Self {
        Self {
            operation: value.operation().get(),
            station: value.station(),
            debit: value.debit(),
            first_counter: value.first_dot().map(|dot| dot.counter()),
        }
    }
}

/// Exclusive station backed by one authoritative Unix checkpoint directory.
#[pyclass(module = "rhapsode")]
struct DurableText {
    writer: Option<CheckpointWriter>,
    document: DocumentId,
    station: u32,
    limits: TextLimits,
}

fn closed() -> PyErr {
    coded("Closed", "durable writer is closed")
}

impl DurableText {
    fn start(
        start: Start,
        directory: &Bound<'_, PyAny>,
        manifest: &Manifest,
        exclusive_station: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
    ) -> PyResult<Self> {
        let py = directory.py();
        let path = directory_path(directory)?;
        let max_bytes = max_checkpoint_bytes.0;
        if !(1..=MAX_CHECKPOINT_BYTES).contains(&max_bytes) {
            return Err(PyValueError::new_err(
                "max_checkpoint_bytes must be in 1..=268435456",
            ));
        }
        let manifest = &manifest.0;
        let station = exclusive_station.0;
        // Opening a store can install and sync its lock, even during recovery.
        if manifest.quota(station).is_none() {
            return Err(failure(Failure::NotEnrolled(station)));
        }
        let store = py
            .detach(|| FileStore::open(&path, max_bytes))
            .map_err(|_| coded("OpenFailed", "cannot open checkpoint store"))?;
        let assignment = Writer::assume_exclusive(station);
        let writer = py
            .detach(|| {
                start(manifest.clone(), assignment, store).map_err(|error| error.into_parts().0)
            })
            .map_err(failure)?;
        Ok(Self {
            writer: Some(writer),
            document: manifest.document(),
            station,
            limits: manifest.limits(),
        })
    }

    fn writer(&self) -> PyResult<&CheckpointWriter> {
        self.writer.as_ref().ok_or_else(closed)
    }

    // PyO3 retains the exclusive borrow while the thread is detached.
    fn update<T: Send>(
        &mut self,
        py: Python<'_>,
        action: impl FnOnce(&mut CheckpointWriter) -> Result<T, Failure> + Send,
    ) -> PyResult<T> {
        let writer = self.writer.as_mut().ok_or_else(closed)?;
        py.detach(|| action(writer)).map_err(failure)
    }
}

#[pymethods]
impl DurableText {
    /// Initialize a fresh station in an existing private directory.
    #[staticmethod]
    #[pyo3(signature = (directory, manifest, *, exclusive_station, max_checkpoint_bytes))]
    fn create(
        directory: &Bound<'_, PyAny>,
        manifest: &Manifest,
        exclusive_station: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
    ) -> PyResult<Self> {
        Self::start(
            CheckpointWriter::create,
            directory,
            manifest,
            exclusive_station,
            max_checkpoint_bytes,
        )
    }

    /// Resume an existing station with an equal manifest.
    #[staticmethod]
    #[pyo3(signature = (directory, manifest, *, exclusive_station, max_checkpoint_bytes))]
    fn open(
        directory: &Bound<'_, PyAny>,
        manifest: &Manifest,
        exclusive_station: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
    ) -> PyResult<Self> {
        Self::start(
            CheckpointWriter::open,
            directory,
            manifest,
            exclusive_station,
            max_checkpoint_bytes,
        )
    }

    fn __enter__(slf: PyRef<'_, Self>) -> PyResult<PyRef<'_, Self>> {
        slf.writer()?;
        Ok(slf)
    }

    fn __exit__(
        &mut self,
        py: Python<'_>,
        _exc_type: &Bound<'_, PyAny>,
        _exc_value: &Bound<'_, PyAny>,
        _traceback: &Bound<'_, PyAny>,
    ) {
        self.close(py);
    }

    /// Release the writer and store. Repeated calls have no effect.
    fn close(&mut self, py: Python<'_>) {
        let writer = self.writer.take();
        py.detach(|| drop(writer));
    }

    #[getter]
    fn document(&self) -> u128 {
        self.document.0
    }

    #[getter]
    fn station(&self) -> u32 {
        self.station
    }

    fn __len__(&self) -> PyResult<usize> {
        Ok(self.writer()?.len())
    }

    /// The number that the next new edit takes, or None once all are used. After ``Stale`` or
    /// ``OutcomeUnknown``, reload first.
    fn next_operation(&self) -> PyResult<Option<u32>> {
        let next = self.writer()?.next_operation();
        Ok(next.map(OperationId::get))
    }

    fn view_version(&self) -> PyResult<ViewVersion> {
        let view = self.writer()?.view_version();
        Ok(ViewVersion {
            document: view.document.0,
            station: view.station,
            revision: view.revision,
        })
    }

    fn text(&self, py: Python<'_>) -> PyResult<String> {
        let writer = self.writer()?;
        Ok(py.detach(|| writer.text()))
    }

    /// Read a half-open Unicode scalar slice of the last confirmed snapshot.
    fn slice(&self, py: Python<'_>, start: Int<u32>, end: Int<u32>) -> PyResult<String> {
        let writer = self.writer()?;
        py.detach(|| writer.slice(start.0 as usize..end.0 as usize))
            .map_err(error::text)
    }

    /// Capture a sticky, document-scoped anchor against the last confirmed snapshot.
    #[pyo3(signature = (offset, bias=None))]
    fn anchor_at(
        &self,
        py: Python<'_>,
        offset: Int<u32>,
        bias: Option<&Bound<'_, PyString>>,
    ) -> PyResult<Py<PyBytes>> {
        let bias = parse_bias(bias)?;
        let anchor = self
            .writer()?
            .anchor_at(offset.0 as usize, bias)
            .map_err(error::text)?;
        convert::encoded(py, &anchor.to_bytes())
    }

    /// Resolve sticky anchor bytes against the last confirmed snapshot.
    fn resolve_anchor(&self, anchor: &Bound<'_, PyBytes>) -> PyResult<Option<usize>> {
        let anchor = parse_anchor(anchor)?;
        self.writer()?.resolve_anchor(anchor).map_err(error::text)
    }

    /// Build a zero-tombstone snapshot of the last confirmed state for a fresh
    /// generation ID and shared seed station.
    ///
    /// Cutover preconditions: resolve any pending recovery via ``reload()``, freeze
    /// writes on the old generation, and drain every participating writer's
    /// acknowledged frontier via ``claim`` / ``changes_since`` (fencing or
    /// reconciling unreachable writers) before using this snapshot as an
    /// authoritative cutover base; share one compacted base under a reserved
    /// non-writing ``seed_station`` and invalidate or re-anchor old anchors.
    #[pyo3(signature = (next_document, *, seed_station, max_retained=None))]
    fn compact_snapshot(
        &self,
        py: Python<'_>,
        next_document: Int<u128>,
        seed_station: Int<u32>,
        max_retained: Option<Int<usize>>,
    ) -> PyResult<Py<PyBytes>> {
        let writer = self.writer()?;
        let limits = match max_retained {
            Some(Int(max)) => limits(max)?,
            None => self.limits,
        };
        let frame = py.detach(|| {
            let compacted = writer
                .compact_snapshot(DocumentId(next_document.0), seed_station.0, limits)
                .map_err(error::text)?;
            compacted.to_bytes().map_err(error::frame)
        })?;
        convert::encoded(py, &frame)
    }

    fn utf16_len(&self, py: Python<'_>) -> PyResult<usize> {
        let writer = self.writer()?;
        Ok(py.detach(|| coords::utf16_len(writer)))
    }

    fn utf8_len(&self, py: Python<'_>) -> PyResult<usize> {
        let writer = self.writer()?;
        Ok(py.detach(|| coords::utf8_len(writer)))
    }

    fn scalar_to_utf16(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        let writer = self.writer()?;
        py.detach(|| coords::scalar_to_utf16(writer, offset.0 as usize))
            .map_err(error::coord)
    }

    fn utf16_to_scalar(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        let writer = self.writer()?;
        py.detach(|| coords::utf16_to_scalar(writer, offset.0 as usize))
            .map_err(error::coord)
    }

    fn scalar_to_utf8(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        let writer = self.writer()?;
        py.detach(|| coords::scalar_to_utf8(writer, offset.0 as usize))
            .map_err(error::coord)
    }

    fn utf8_to_scalar(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<usize> {
        let writer = self.writer()?;
        py.detach(|| coords::utf8_to_scalar(writer, offset.0 as usize))
            .map_err(error::coord)
    }

    fn line_count(&self, py: Python<'_>) -> PyResult<usize> {
        let writer = self.writer()?;
        Ok(py.detach(|| coords::line_count(writer)))
    }

    fn offset_to_line_col(&self, py: Python<'_>, offset: Int<u32>) -> PyResult<LineCol> {
        let writer = self.writer()?;
        py.detach(|| coords::offset_to_line_col(writer, offset.0 as usize))
            .map(Into::into)
            .map_err(error::coord)
    }

    fn line_col_to_offset(
        &self,
        py: Python<'_>,
        line: Int<u32>,
        column: Int<u32>,
    ) -> PyResult<usize> {
        let writer = self.writer()?;
        py.detach(|| {
            coords::line_col_to_offset(
                writer,
                CoreLineCol {
                    line: line.0 as usize,
                    column: column.0 as usize,
                },
            )
        })
        .map_err(error::coord)
    }

    /// Export portable history without station authority or the decision journal.
    fn snapshot(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
        let writer = self.writer()?;
        let frame = py
            .detach(|| writer.snapshot().to_bytes())
            .map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Describe the committed history. Resend after losing contact or changes.
    fn claim(&self, py: Python<'_>) -> PyResult<Py<PyBytes>> {
        let writer = self.writer()?;
        let frame = py
            .detach(|| writer.claim().to_bytes())
            .map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Answer a peer's claim with the committed history it lacks.
    fn changes_since(&mut self, claim: &Bound<'_, PyBytes>) -> PyResult<Py<PyBytes>> {
        let py = claim.py();
        let claim = convert::claim(claim, self.limits)?;
        let change = self.update(py, |writer| writer.changes_since(&claim))?;
        let frame = py.detach(|| change.to_bytes()).map_err(error::frame)?;
        convert::encoded(py, &frame)
    }

    /// Commit an authenticated peer's change or snapshot under the same manifest, and tell whether
    /// it had anything new.
    fn receive(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<bool> {
        let py = frame.py();
        let change = convert::change(frame, self.limits)?;
        self.update(py, move |writer| writer.receive(&change))
    }

    /// Commit an authenticated peer's change or snapshot and return sequential visible text deltas.
    ///
    /// If ``RhapsodeError`` with ``code == "DeltaUnavailable"`` is raised, the commit
    /// already succeeded and any external mirror must be rebuilt from ``text()``.
    fn receive_delta(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<Py<PyTuple>> {
        let py = frame.py();
        let change = convert::change(frame, self.limits)?;
        let deltas = self.update(py, move |writer| writer.receive_delta(&change))?;
        encode_deltas(py, deltas)
    }

    /// Recover the authoritative head after a stale or uncertain commit.
    fn reload(&mut self, py: Python<'_>) -> PyResult<()> {
        self.update(py, CheckpointWriter::reload)
    }

    fn insert(
        &mut self,
        operation: Int<u32>,
        view: &ViewVersion,
        offset: Int<u32>,
        text: &Bound<'_, PyString>,
    ) -> PyResult<Receipt> {
        self.replace(operation, view, offset, offset, text)
    }

    fn delete(
        &mut self,
        py: Python<'_>,
        operation: Int<u32>,
        view: &ViewVersion,
        start: Int<u32>,
        end: Int<u32>,
    ) -> PyResult<Receipt> {
        let id = operation_id(operation)?;
        let range = start.0 as usize..end.0 as usize;
        self.update(py, |writer| writer.delete(id, view.into(), range))
            .map(Into::into)
    }

    /// Commit an edit against a saved view, or return its exact prior decision.
    fn replace(
        &mut self,
        operation: Int<u32>,
        view: &ViewVersion,
        start: Int<u32>,
        end: Int<u32>,
        text: &Bound<'_, PyString>,
    ) -> PyResult<Receipt> {
        let id = operation_id(operation)?;
        let value = replacement(text)?;
        let range = start.0 as usize..end.0 as usize;
        self.update(text.py(), |writer| {
            writer.replace(id, view.into(), range, value)
        })
        .map(Into::into)
    }

    /// Look up an operation using its original view, scalar range and exact text.
    fn receipt(
        &self,
        operation: Int<u32>,
        view: &ViewVersion,
        start: Int<u32>,
        end: Int<u32>,
        text: &Bound<'_, PyString>,
    ) -> PyResult<Option<Receipt>> {
        let id = operation_id(operation)?;
        let value = replacement(text)?;
        let range = start.0 as usize..end.0 as usize;
        let decision = self
            .writer()?
            .receipt(id, view.into(), &range, value)
            .map_err(failure)?;
        Ok(decision.map(Into::into))
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<DurableText>()?;
    m.add_class::<Manifest>()?;
    m.add_class::<ViewVersion>()?;
    m.add_class::<Receipt>()
}
