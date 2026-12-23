//! Unix checkpoint writers and their replayable decisions.

use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::path::PathBuf;

use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyList, PyString, PyTuple};
use rhapsode::durable::{
    self, CodecError, DurableError, DurableWriter, FileStore, HistoryError, Manifest,
    ManifestError, OperationId,
};
use rhapsode::{DocumentId, FrameError, Limits, Update, Writer};

use crate::convert::{self, Int, limits, replacement, snapshot};
use crate::error::{self, coded};

type CheckpointWriter = DurableWriter<'static, FileStore>;
type Failure = DurableError<io::Error>;

// Two full snapshots, the manifest and the station's decision journal.
const MAX_CHECKPOINT_BYTES: usize = 256 << 20;
const MAX_DIRECTORY_BYTES: usize = 4096;

fn codec_code(error: &CodecError) -> &'static str {
    match error {
        CodecError::IdentityMismatch => "ERR_RHAPSODE_IDENTITY_MISMATCH",
        CodecError::InvalidFormat => "ERR_RHAPSODE_INVALID_FORMAT",
        CodecError::ChecksumMismatch => "ERR_RHAPSODE_CHECKSUM_MISMATCH",
        CodecError::BufferUnavailable => "ERR_RHAPSODE_BUFFER_UNAVAILABLE",
        _ => "ERR_RHAPSODE_CODEC",
    }
}

fn manifest_error(error: ManifestError) -> PyErr {
    let code = match &error {
        ManifestError::RosterSize => "ERR_RHAPSODE_ROSTER_SIZE",
        ManifestError::OperationLimit => "ERR_RHAPSODE_OPERATION_LIMIT",
        ManifestError::BaseStation(_) => "ERR_RHAPSODE_BASE_STATION",
        &ManifestError::Capacity { limit, required } => {
            return error::text(rhapsode::Error::Capacity { limit, required });
        }
        ManifestError::Encoding(error) => codec_code(error),
        _ => "ERR_RHAPSODE_MANIFEST",
    };
    coded(code, error)
}

fn failure(error: Failure) -> PyErr {
    let code = match error {
        Failure::UnknownWriter(_) => "ERR_RHAPSODE_UNKNOWN_WRITER",
        Failure::AlreadyInitialized => "ERR_RHAPSODE_ALREADY_INITIALIZED",
        Failure::MissingCheckpoint => "ERR_RHAPSODE_MISSING_CHECKPOINT",
        Failure::History(ref history) => match history {
            &HistoryError::Document { expected, received } => {
                return error::text(rhapsode::Error::DocumentMismatch { expected, received });
            }
            HistoryError::Station(_) => "ERR_RHAPSODE_STATION",
            HistoryError::Quota { .. } => "ERR_RHAPSODE_QUOTA",
            HistoryError::Base(_) => "ERR_RHAPSODE_BASE",
            _ => "ERR_RHAPSODE_HISTORY",
        },
        Failure::Edit(error) => return error::text(error),
        Failure::NoRights { .. } => "ERR_RHAPSODE_NO_RIGHTS",
        Failure::JournalFull => "ERR_RHAPSODE_JOURNAL_FULL",
        Failure::IntentConflict(_) => "ERR_RHAPSODE_INTENT_CONFLICT",
        Failure::ViewAuthority => "ERR_RHAPSODE_VIEW_AUTHORITY",
        Failure::ViewChanged { .. } => "ERR_RHAPSODE_VIEW_CHANGED",
        Failure::RevisionExhausted => "ERR_RHAPSODE_REVISION_EXHAUSTED",
        Failure::OutOfOrder { .. } => "ERR_RHAPSODE_OUT_OF_ORDER",
        Failure::InconsistentHistory => "ERR_RHAPSODE_INCONSISTENT_HISTORY",
        Failure::Codec(ref error) => codec_code(error),
        Failure::Load(_) => "ERR_RHAPSODE_LOAD",
        Failure::RecoveryBehind => "ERR_RHAPSODE_RECOVERY_BEHIND",
        Failure::Stale => "ERR_RHAPSODE_STALE",
        Failure::OutcomeUnknown(_) => "ERR_RHAPSODE_OUTCOME_UNKNOWN",
        Failure::Inactive => "ERR_RHAPSODE_INACTIVE",
        _ => "ERR_RHAPSODE_DURABLE",
    };
    // Display omits the underlying I/O source, which may contain a private path.
    coded(code, error)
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

fn sequence_len(values: &Bound<'_, PyAny>) -> PyResult<usize> {
    if !values.is_exact_instance_of::<PyTuple>() && !values.is_exact_instance_of::<PyList>() {
        return Err(PyTypeError::new_err("expected a list or tuple"));
    }
    values.len()
}

fn roster(entries: &Bound<'_, PyAny>) -> PyResult<BTreeMap<u32, u32>> {
    let count = sequence_len(entries)?;
    if !(1..=Manifest::MAX_STATIONS).contains(&count) {
        return Err(manifest_error(ManifestError::RosterSize));
    }
    let mut quotas = BTreeMap::new();
    for index in 0..count {
        let pair = entries.get_item(index)?;
        if sequence_len(&pair)? != 2 {
            return Err(PyTypeError::new_err("expected a (station, quota) pair"));
        }
        let station = pair.get_item(0)?.extract::<Int<u32>>()?.0;
        let quota = pair.get_item(1)?.extract::<Int<u32>>()?.0;
        if quotas.insert(station, quota).is_some() {
            return Err(coded(
                "ERR_RHAPSODE_DUPLICATE_STATION",
                "duplicate quota station",
            ));
        }
    }
    Ok(quotas)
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
    limits: Limits,
}

fn closed() -> PyErr {
    coded("ERR_RHAPSODE_CLOSED", "durable writer is closed")
}

impl DurableText {
    #[allow(clippy::too_many_arguments)]
    fn start(
        create: bool,
        directory: &Bound<'_, PyAny>,
        document: Int<u128>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
        quotas: &Bound<'_, PyAny>,
        operation_limit: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
        base: Option<&Bound<'_, PyBytes>>,
    ) -> PyResult<Self> {
        let py = directory.py();
        let path = directory_path(directory)?;
        let max_bytes = max_checkpoint_bytes.0;
        if !(1..=MAX_CHECKPOINT_BYTES).contains(&max_bytes) {
            return Err(PyValueError::new_err(
                "max_checkpoint_bytes must be in 1..=268435456",
            ));
        }
        let document = DocumentId(document.0);
        let station = exclusive_station.0;
        let limits = limits(max_retained.0)?;
        let quotas = roster(quotas)?;
        let manifest = if let Some(frame) = base {
            let base = snapshot(frame, limits)?;
            if base.document() != document {
                return Err(error::text(rhapsode::Error::DocumentMismatch {
                    expected: document,
                    received: base.document(),
                }));
            }
            py.detach(|| Manifest::new(base, quotas, limits, operation_limit.0))
        } else {
            py.detach(|| Manifest::empty(document, quotas, limits, operation_limit.0))
        }
        .map_err(manifest_error)?;

        // Opening a store can install and sync its lock, even during recovery.
        if manifest.quota(station).is_none() {
            return Err(failure(Failure::UnknownWriter(station)));
        }
        let store = py
            .detach(|| FileStore::open(&path, max_bytes))
            .map_err(|_| coded("ERR_RHAPSODE_STORE_OPEN", "cannot open checkpoint store"))?;
        let assignment = Writer::assume_exclusive(station);
        let writer = py
            .detach(|| {
                let start = if create {
                    DurableWriter::create_owned
                } else {
                    DurableWriter::open_owned
                };
                start(manifest, assignment, store).map_err(|error| error.into_parts().0)
            })
            .map_err(failure)?;
        Ok(Self {
            writer: Some(writer),
            limits,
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
    #[pyo3(signature = (directory, *, document, exclusive_station, max_retained, quotas, operation_limit, max_checkpoint_bytes, base=None))]
    #[allow(clippy::too_many_arguments)]
    fn create(
        directory: &Bound<'_, PyAny>,
        document: Int<u128>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
        quotas: &Bound<'_, PyAny>,
        operation_limit: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
        base: Option<&Bound<'_, PyBytes>>,
    ) -> PyResult<Self> {
        Self::start(
            true,
            directory,
            document,
            exclusive_station,
            max_retained,
            quotas,
            operation_limit,
            max_checkpoint_bytes,
            base,
        )
    }

    /// Resume an existing station with the same manifest.
    #[staticmethod]
    #[pyo3(signature = (directory, *, document, exclusive_station, max_retained, quotas, operation_limit, max_checkpoint_bytes, base=None))]
    #[allow(clippy::too_many_arguments)]
    fn open(
        directory: &Bound<'_, PyAny>,
        document: Int<u128>,
        exclusive_station: Int<u32>,
        max_retained: Int<usize>,
        quotas: &Bound<'_, PyAny>,
        operation_limit: Int<u32>,
        max_checkpoint_bytes: Int<usize>,
        base: Option<&Bound<'_, PyBytes>>,
    ) -> PyResult<Self> {
        Self::start(
            false,
            directory,
            document,
            exclusive_station,
            max_retained,
            quotas,
            operation_limit,
            max_checkpoint_bytes,
            base,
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

    /// Commit an authenticated peer's change or snapshot under the same manifest.
    fn receive(&mut self, frame: &Bound<'_, PyBytes>) -> PyResult<()> {
        let py = frame.py();
        match convert::update(frame, self.limits)? {
            Update::Snapshot(snapshot) => self.update(py, move |writer| writer.receive(&snapshot)),
            Update::Change(change) => self.update(py, move |writer| writer.receive_change(&change)),
            _ => return Err(error::frame(FrameError::InvalidFormat)),
        }?;
        Ok(())
    }

    /// Recover the authoritative head after a stale or uncertain commit.
    fn reload(&mut self, py: Python<'_>) -> PyResult<()> {
        self.update(py, DurableWriter::reload)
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
    m.add_class::<ViewVersion>()?;
    m.add_class::<Receipt>()
}
