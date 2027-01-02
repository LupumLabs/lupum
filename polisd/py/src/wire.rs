//! Python wrappers for `polisd::wire` types and canonical `polis.local.v2` codecs.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::num::NonZeroU64;

use polisd::wire::{
    self, Announcement, Audience as CoreAudience, Capabilities as CoreCapabilities,
    Capability as CoreCapability, Coordinate, Cursor as CoreCursor, Delivery, Effect,
    Envelope as CoreEnvelope, Extension as CoreExtension, Filter, Idempotency as CoreIdempotency,
    Inbox, MAX_ANSWER_BYTES, MAX_HANDLE_BYTES, MAX_KEY_BYTES, MAX_PRINCIPAL_BYTES, MAX_PRINCIPALS,
    MAX_REQUEST_BYTES, MAX_TOPIC_BYTES, Message, MessageBody, MessageKind, Nice as CoreNice,
    Origin, Payload, Principal as CorePrincipal, ProtocolError as CoreProtocolError,
    Query as CoreQuery, Receipt as CoreReceipt, Recipients, Refusal as CoreRefusal,
    Reply as CoreReply, Retry as CoreRetry, SCHEMA, Selection, Selector, Signal,
    ThreadRef as CoreThreadRef, Topic as CoreTopic, Verb, Write as CoreWrite,
};
use pyo3::{
    basic::CompareOp,
    exceptions::{PyOverflowError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyBool, PyByteArray, PyBytes, PyDict, PyFloat, PyInt, PyList, PySequence, PyString},
};

use crate::error::protocol_err;

fn py_hash(value: &impl Hash) -> isize {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish() as isize
}

/// Extract bytes from Python `bytes`, `bytearray`, or UTF-8 `str`.
pub(crate) fn extract_bytes(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<u8>> {
    if let Ok(b) = obj.cast::<PyBytes>() {
        return Ok(b.as_bytes().to_vec());
    }
    if let Ok(ba) = obj.cast::<PyByteArray>() {
        return Ok(ba.to_vec());
    }
    if let Ok(s) = obj.cast::<PyString>() {
        return Ok(s.to_str()?.as_bytes().to_vec());
    }
    Err(PyTypeError::new_err(format!(
        "{name} must be bytes, bytearray, or str"
    )))
}

fn extract_i8(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<i8> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an int, not bool"
        )));
    }
    obj.extract::<i8>().map_err(|err| {
        if err.is_instance_of::<PyOverflowError>(obj.py()) {
            PyValueError::new_err(format!("{name} must be in -128..=127"))
        } else {
            err
        }
    })
}

fn extract_u32(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u32> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an int, not bool"
        )));
    }
    obj.extract::<u32>().map_err(|err| {
        if err.is_instance_of::<PyOverflowError>(obj.py()) {
            PyValueError::new_err(format!("{name} must be in 0..={}", u32::MAX))
        } else {
            err
        }
    })
}

fn extract_u64(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u64> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an int, not bool"
        )));
    }
    obj.extract::<u64>().map_err(|err| {
        if err.is_instance_of::<PyOverflowError>(obj.py()) {
            PyValueError::new_err(format!("{name} must be in 0..={}", u64::MAX))
        } else {
            err
        }
    })
}

/// Convert a `serde_json::Value` into native Python objects.
pub(crate) fn json_to_py(py: Python<'_>, val: &serde_json::Value) -> PyResult<Py<PyAny>> {
    match val {
        serde_json::Value::Null => Ok(py.None()),
        serde_json::Value::Bool(b) => Ok(PyBool::new(py, *b).to_owned().into_any().unbind()),
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(i.into_pyobject(py)?.into_any().unbind())
            } else if let Some(u) = n.as_u64() {
                Ok(u.into_pyobject(py)?.into_any().unbind())
            } else if let Some(f) = n.as_f64() {
                Ok(f.into_pyobject(py)?.into_any().unbind())
            } else {
                Ok(py.None())
            }
        }
        serde_json::Value::String(s) => Ok(PyString::new(py, s).into_any().unbind()),
        serde_json::Value::Array(arr) => {
            let list = PyList::empty(py);
            for item in arr {
                list.append(json_to_py(py, item)?)?;
            }
            Ok(list.into_any().unbind())
        }
        serde_json::Value::Object(map) => {
            let dict = PyDict::new(py);
            for (k, v) in map {
                dict.set_item(k, json_to_py(py, v)?)?;
            }
            Ok(dict.into_any().unbind())
        }
    }
}

/// Convert a Python object into a `serde_json::Value` (bounded to depth 32).
pub(crate) fn py_to_json(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<serde_json::Value> {
    py_to_json_depth(obj, name, 0)
}

fn py_to_json_depth(
    obj: &Bound<'_, PyAny>,
    name: &str,
    depth: usize,
) -> PyResult<serde_json::Value> {
    if depth > 32 {
        return Err(protocol_err(CoreProtocolError::Limit));
    }
    if obj.is_none() {
        return Ok(serde_json::Value::Null);
    }
    if obj.is_instance_of::<PyBool>() {
        return Ok(serde_json::Value::Bool(obj.extract::<bool>()?));
    }
    if obj.is_instance_of::<PyInt>() {
        if let Ok(i) = obj.extract::<i64>() {
            return Ok(serde_json::Value::Number(i.into()));
        }
        if let Ok(u) = obj.extract::<u64>() {
            return Ok(serde_json::Value::Number(u.into()));
        }
        return Err(PyValueError::new_err(format!(
            "{name} contains an integer outside 64-bit JSON range"
        )));
    }
    if obj.is_instance_of::<PyFloat>() {
        let f = obj.extract::<f64>()?;
        let Some(num) = serde_json::Number::from_f64(f) else {
            return Err(PyValueError::new_err(format!(
                "{name} contains non-finite float"
            )));
        };
        return Ok(serde_json::Value::Number(num));
    }
    if obj.is_instance_of::<PyString>() {
        return Ok(serde_json::Value::String(obj.extract::<String>()?));
    }
    if let Ok(dict) = obj.cast::<PyDict>() {
        let mut map = serde_json::Map::with_capacity(dict.len());
        for (k, v) in dict.iter() {
            let key: String = k
                .extract()
                .map_err(|_| PyTypeError::new_err(format!("{name} dict keys must be str")))?;
            map.insert(key, py_to_json_depth(&v, name, depth + 1)?);
        }
        return Ok(serde_json::Value::Object(map));
    }
    if let Ok(seq) = obj.cast::<PySequence>() {
        if obj.is_instance_of::<PyBytes>() || obj.is_instance_of::<PyByteArray>() {
            return Err(PyTypeError::new_err(format!(
                "{name} contains bytes, which is not a JSON type"
            )));
        }
        let len = seq.len()?;
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let item = seq.get_item(i)?;
            out.push(py_to_json_depth(&item, name, depth + 1)?);
        }
        return Ok(serde_json::Value::Array(out));
    }
    Err(PyTypeError::new_err(format!(
        "{name} contains unsupported Python object type"
    )))
}

fn parse_effect(raw: &str) -> PyResult<Effect> {
    match raw {
        "read" => Ok(Effect::Read),
        "write" => Ok(Effect::Write),
        "stream" => Ok(Effect::Stream),
        _ => Err(protocol_err(CoreProtocolError::Effect)),
    }
}

fn parse_signal(raw: &str) -> PyResult<Signal> {
    match raw {
        "ack" => Ok(Signal::Ack),
        "fyi" => Ok(Signal::Fyi),
        "ask" => Ok(Signal::Ask),
        "urgent" => Ok(Signal::Urgent),
        _ => Err(protocol_err(CoreProtocolError::Payload)),
    }
}

/// Extract a `CorePrincipal` from either a `Principal` object or a `str`.
pub(crate) fn extract_principal(obj: &Bound<'_, PyAny>) -> PyResult<CorePrincipal> {
    if let Ok(p) = obj.cast::<Principal>() {
        return Ok(p.get().inner.clone());
    }
    let text: String = obj.extract()?;
    CorePrincipal::new(&text).map_err(|_| protocol_err(CoreProtocolError::Principal))
}

fn extract_topic(obj: &Bound<'_, PyAny>) -> PyResult<CoreTopic> {
    if let Ok(t) = obj.cast::<Topic>() {
        return Ok(t.get().inner.clone());
    }
    let text: String = obj.extract()?;
    CoreTopic::new(&text).map_err(|_| protocol_err(CoreProtocolError::Payload))
}

fn extract_idempotency(obj: &Bound<'_, PyAny>) -> PyResult<CoreIdempotency> {
    if let Ok(k) = obj.cast::<Idempotency>() {
        return Ok(k.get().inner.clone());
    }
    let text: String = obj.extract()?;
    CoreIdempotency::new(&text).map_err(|_| protocol_err(CoreProtocolError::Identity))
}

fn extract_thread_ref(obj: &Bound<'_, PyAny>) -> PyResult<CoreThreadRef> {
    if let Ok(t) = obj.cast::<ThreadRef>() {
        return Ok(t.get().inner.clone());
    }
    let text: String = obj.extract()?;
    CoreThreadRef::new(&text).map_err(|_| protocol_err(CoreProtocolError::Payload))
}

fn extract_cursor(obj: &Bound<'_, PyAny>) -> PyResult<CoreCursor> {
    if let Ok(c) = obj.cast::<Cursor>() {
        return Ok(c.get().inner.clone());
    }
    let text: String = obj.extract()?;
    CoreCursor::new(&text).map_err(|_| protocol_err(CoreProtocolError::Payload))
}

fn extract_nice(obj: Option<&Bound<'_, PyAny>>) -> PyResult<CoreNice> {
    let Some(obj) = obj else {
        return Ok(CoreNice::default());
    };
    if let Ok(n) = obj.cast::<Nice>() {
        return Ok(n.get().inner);
    }
    let val = extract_i8(obj, "nice")?;
    CoreNice::try_from(val).map_err(|_| protocol_err(CoreProtocolError::Payload))
}

fn extract_recipients(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Recipients> {
    if obj.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a sequence of principals, not str"
        )));
    }
    let seq = obj
        .cast::<PySequence>()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be a sequence of principals")))?;
    let mut names = Vec::with_capacity(seq.len()?);
    for item in seq.try_iter()? {
        names.push(extract_principal(&item?)?);
    }
    Recipients::new(names).map_err(|err| match err {
        wire::RecipientError::TooMany => protocol_err(CoreProtocolError::Limit),
        wire::RecipientError::Name(_) => protocol_err(CoreProtocolError::Principal),
        _ => protocol_err(CoreProtocolError::Payload),
    })
}

fn extract_selection(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Selection> {
    let Some(obj) = obj else {
        return Ok(Selection::default());
    };
    if obj.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a sequence of selectors, not str"
        )));
    }
    let seq = obj
        .cast::<PySequence>()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be a sequence of selectors")))?;
    let mut items = Vec::with_capacity(seq.len()?);
    for entry in seq.try_iter()? {
        let entry = entry?;
        if let Ok(p) = entry.cast::<Principal>() {
            items.push(Selector::Agent(p.get().inner.clone()));
        } else if let Ok(t) = entry.cast::<ThreadRef>() {
            items.push(Selector::Thread(t.get().inner.clone()));
        } else if let Ok(dict) = entry.cast::<PyDict>() {
            if dict.len() != 1 {
                return Err(protocol_err(CoreProtocolError::Payload));
            }
            if let Some(agent) = dict.get_item("agent")? {
                items.push(Selector::Agent(extract_principal(&agent)?));
            } else if let Some(thread) = dict.get_item("thread")? {
                items.push(Selector::Thread(extract_thread_ref(&thread)?));
            } else {
                return Err(protocol_err(CoreProtocolError::Payload));
            }
        } else if let Ok(text) = entry.extract::<String>() {
            let thread =
                CoreThreadRef::new(&text).map_err(|_| protocol_err(CoreProtocolError::Payload))?;
            items.push(Selector::Thread(thread));
        } else {
            return Err(PyTypeError::new_err(format!(
                "each selector in {name} must be a Principal, ThreadRef, str thread ref, or {{\"agent\": ...}} dict"
            )));
        }
    }
    Selection::new(items).map_err(protocol_err)
}

fn extract_origin(
    start: Option<&Bound<'_, PyAny>>,
    cont: Option<&Bound<'_, PyAny>>,
) -> PyResult<Origin> {
    match (start, cont) {
        (None, None) => Ok(Origin::Beginning),
        (Some(s), None) => Ok(Origin::Start(extract_cursor(s)?)),
        (None, Some(c)) => Ok(Origin::Continue(extract_cursor(c)?)),
        (Some(_), Some(_)) => Err(protocol_err(CoreProtocolError::Payload)),
    }
}

fn extract_view(
    focus: bool,
    only: Option<&Bound<'_, PyAny>>,
    mute: Option<&Bound<'_, PyAny>>,
    min_signal: Option<&str>,
) -> PyResult<Option<wire::View>> {
    let has_filter = only.is_some() || mute.is_some() || min_signal.is_some();
    if focus && has_filter {
        return Err(protocol_err(CoreProtocolError::Payload));
    }
    if focus {
        return Ok(Some(wire::View::Focus));
    }
    if !has_filter {
        return Ok(None);
    }
    let filter = Filter {
        only: extract_selection(only, "only")?,
        mute: extract_selection(mute, "mute")?,
        min: min_signal.map(parse_signal).transpose()?,
    };
    Ok(Some(wire::View::Filter(filter)))
}

fn coord_to_py(py: Python<'_>, coord: &Coordinate) -> PyResult<Py<PyAny>> {
    let dict = PyDict::new(py);
    dict.set_item("thread", coord.thread.as_str())?;
    dict.set_item("entry", coord.entry)?;
    Ok(dict.into_any().unbind())
}

/// Validated participant name in `[a-z0-9._:-]`, 1 to 64 bytes.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Principal {
    pub(crate) inner: CorePrincipal,
}

impl Principal {
    pub(crate) const fn from_core(inner: CorePrincipal) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Principal {
    #[new]
    fn new(name: &str) -> PyResult<Self> {
        let inner =
            CorePrincipal::new(name).map_err(|_| protocol_err(CoreProtocolError::Principal))?;
        Ok(Self { inner })
    }

    /// The exact participant name.
    #[getter]
    fn value(&self) -> &str {
        self.inner.as_str()
    }

    fn __str__(&self) -> &str {
        self.inner.as_str()
    }

    fn __repr__(&self) -> String {
        format!("Principal({:?})", self.inner.as_str())
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Principal>() else {
            return Ok(py.NotImplemented());
        };
        let result = match op {
            CompareOp::Eq => self.inner == other.get().inner,
            CompareOp::Ne => self.inner != other.get().inner,
            CompareOp::Lt => self.inner < other.get().inner,
            CompareOp::Le => self.inner <= other.get().inner,
            CompareOp::Gt => self.inner > other.get().inner,
            CompareOp::Ge => self.inner >= other.get().inner,
        };
        Ok(PyBool::new(py, result).to_owned().into_any().unbind())
    }
}

/// Validated topic name in `[a-z0-9._:-]`, 1 to 59 bytes.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Topic {
    inner: CoreTopic,
}

#[pymethods]
impl Topic {
    #[new]
    fn new(topic: &str) -> PyResult<Self> {
        let inner = CoreTopic::new(topic).map_err(|_| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self { inner })
    }

    /// The exact topic name.
    #[getter]
    fn value(&self) -> &str {
        self.inner.as_str()
    }

    fn __str__(&self) -> &str {
        self.inner.as_str()
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Topic>() else {
            return Ok(py.NotImplemented());
        };
        let result = match op {
            CompareOp::Eq => self.inner == other.get().inner,
            CompareOp::Ne => self.inner != other.get().inner,
            CompareOp::Lt => self.inner < other.get().inner,
            CompareOp::Le => self.inner <= other.get().inner,
            CompareOp::Gt => self.inner > other.get().inner,
            CompareOp::Ge => self.inner >= other.get().inner,
        };
        Ok(PyBool::new(py, result).to_owned().into_any().unbind())
    }
}

/// Validated caller idempotency key in `[a-z0-9._:-]`, 1 to 128 bytes.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Idempotency {
    inner: CoreIdempotency,
}

#[pymethods]
impl Idempotency {
    #[new]
    fn new(key: &str) -> PyResult<Self> {
        let inner =
            CoreIdempotency::new(key).map_err(|_| protocol_err(CoreProtocolError::Identity))?;
        Ok(Self { inner })
    }

    /// The caller's original key string.
    #[getter]
    fn value(&self) -> &str {
        self.inner.as_str()
    }

    fn __str__(&self) -> &str {
        self.inner.as_str()
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Idempotency>() else {
            return Ok(py.NotImplemented());
        };
        let result = match op {
            CompareOp::Eq => self.inner == other.get().inner,
            CompareOp::Ne => self.inner != other.get().inner,
            CompareOp::Lt => self.inner < other.get().inner,
            CompareOp::Le => self.inner <= other.get().inner,
            CompareOp::Gt => self.inner > other.get().inner,
            CompareOp::Ge => self.inner >= other.get().inner,
        };
        Ok(PyBool::new(py, result).to_owned().into_any().unbind())
    }
}

/// Opaque kernel-issued thread handle in `[A-Za-z0-9._:-]`, 1 to 128 bytes.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct ThreadRef {
    inner: CoreThreadRef,
}

#[pymethods]
impl ThreadRef {
    #[new]
    fn new(value: &str) -> PyResult<Self> {
        let inner =
            CoreThreadRef::new(value).map_err(|_| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self { inner })
    }

    /// Exact thread handle spelling.
    #[getter]
    fn value(&self) -> &str {
        self.inner.as_str()
    }

    fn __str__(&self) -> &str {
        self.inner.as_str()
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<ThreadRef>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Opaque kernel-issued continuation cursor in `[A-Za-z0-9._:-]`, 1 to 128 bytes.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Cursor {
    inner: CoreCursor,
}

#[pymethods]
impl Cursor {
    #[new]
    fn new(value: &str) -> PyResult<Self> {
        let inner = CoreCursor::new(value).map_err(|_| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self { inner })
    }

    /// Exact cursor spelling.
    #[getter]
    fn value(&self) -> &str {
        self.inner.as_str()
    }

    fn __str__(&self) -> &str {
        self.inner.as_str()
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Cursor>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Requested priority in `-20..=19` (lower numbers request higher urgency).
#[pyclass(frozen, module = "polisd")]
#[derive(Clone, Copy)]
pub(crate) struct Nice {
    inner: CoreNice,
}

#[pymethods]
impl Nice {
    /// Highest urgency (`-20`).
    #[classattr]
    const MIN: i8 = CoreNice::MIN.get();

    /// Lowest urgency (`19`).
    #[classattr]
    const MAX: i8 = CoreNice::MAX.get();

    #[new]
    fn new(value: &Bound<'_, PyAny>) -> PyResult<Self> {
        let raw = extract_i8(value, "nice")?;
        let inner =
            CoreNice::try_from(raw).map_err(|_| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self { inner })
    }

    /// Parse a decimal priority string in `-20..=19`.
    #[staticmethod]
    fn parse(text: &str) -> PyResult<Self> {
        let inner: CoreNice = text
            .parse()
            .map_err(|_| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self { inner })
    }

    /// Signed integer priority value.
    #[getter]
    fn value(&self) -> i8 {
        self.inner.get()
    }

    fn __int__(&self) -> i8 {
        self.inner.get()
    }

    fn __str__(&self) -> String {
        self.inner.to_string()
    }

    fn __repr__(&self) -> String {
        format!("Nice({})", self.inner.get())
    }

    fn __hash__(&self) -> isize {
        py_hash(&self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Nice>() else {
            return Ok(py.NotImplemented());
        };
        let result = match op {
            CompareOp::Eq => self.inner == other.get().inner,
            CompareOp::Ne => self.inner != other.get().inner,
            CompareOp::Lt => self.inner < other.get().inner,
            CompareOp::Le => self.inner <= other.get().inner,
            CompareOp::Gt => self.inner > other.get().inner,
            CompareOp::Ge => self.inner >= other.get().inner,
        };
        Ok(PyBool::new(py, result).to_owned().into_any().unbind())
    }
}

/// Announcement audience: all participants or a canonical nonempty recipient list.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Audience {
    inner: CoreAudience,
}

#[pymethods]
impl Audience {
    /// Broadcast to all enrolled participants.
    #[staticmethod]
    fn all() -> Self {
        Self {
            inner: CoreAudience::All,
        }
    }

    /// Scope to an explicit nonempty set of up to 256 distinct principals.
    #[staticmethod]
    fn scoped(names: &Bound<'_, PyAny>) -> PyResult<Self> {
        let recipients = extract_recipients(names, "names")?;
        Ok(Self {
            inner: CoreAudience::Scoped(recipients),
        })
    }

    /// Parse a comma-separated recipient list into a scoped `Audience`.
    #[staticmethod]
    fn from_csv(text: &str) -> PyResult<Self> {
        let recipients: Recipients = text.parse().map_err(|err| match err {
            wire::RecipientError::TooMany => protocol_err(CoreProtocolError::Limit),
            wire::RecipientError::Name(_) => protocol_err(CoreProtocolError::Principal),
            _ => protocol_err(CoreProtocolError::Payload),
        })?;
        Ok(Self {
            inner: CoreAudience::Scoped(recipients),
        })
    }

    /// Whether this audience targets all participants.
    #[getter]
    fn is_all(&self) -> bool {
        matches!(self.inner, CoreAudience::All)
    }

    /// Canonical sorted recipient list, or `None` when `is_all` is `True`.
    #[getter]
    fn recipients(&self) -> Option<Vec<Principal>> {
        match &self.inner {
            CoreAudience::All => None,
            CoreAudience::Scoped(names) => Some(
                names
                    .as_slice()
                    .iter()
                    .cloned()
                    .map(Principal::from_core)
                    .collect(),
            ),
        }
    }

    /// Test whether `who` is covered by this audience.
    fn includes(&self, who: &Bound<'_, PyAny>) -> PyResult<bool> {
        let principal = extract_principal(who)?;
        Ok(self.inner.includes(&principal))
    }

    fn __repr__(&self) -> String {
        match &self.inner {
            CoreAudience::All => "Audience.all()".to_owned(),
            CoreAudience::Scoped(names) => {
                let items: Vec<&str> = names.as_slice().iter().map(CorePrincipal::as_str).collect();
                format!("Audience.scoped({items:?})")
            }
        }
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Audience>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Caller-controlled retry identity for writes (`key` or 16-byte `request` token).
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Retry {
    pub(crate) inner: CoreRetry,
}

impl Retry {
    pub(crate) const fn from_core(inner: CoreRetry) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Retry {
    /// Construct a keyed retry identity from an `Idempotency` or `str`.
    #[staticmethod]
    fn key(key: &Bound<'_, PyAny>) -> PyResult<Self> {
        let id = extract_idempotency(key)?;
        Ok(Self {
            inner: CoreRetry::Key(id),
        })
    }

    /// Construct a request-token retry identity from 16 raw bytes or 32 lowercase hex chars.
    #[staticmethod]
    fn request(token: &Bound<'_, PyAny>) -> PyResult<Self> {
        if let Ok(b) = token.cast::<PyBytes>() {
            let slice = b.as_bytes();
            let arr: [u8; 16] = slice
                .try_into()
                .map_err(|_| protocol_err(CoreProtocolError::Identity))?;
            return Ok(Self {
                inner: CoreRetry::Request(arr),
            });
        }
        if let Ok(ba) = token.cast::<PyByteArray>() {
            let vec = ba.to_vec();
            let arr: [u8; 16] = vec
                .as_slice()
                .try_into()
                .map_err(|_| protocol_err(CoreProtocolError::Identity))?;
            return Ok(Self {
                inner: CoreRetry::Request(arr),
            });
        }
        if let Ok(s) = token.cast::<PyString>() {
            let hex = s.to_str()?;
            if hex.len() != 32
                || !hex
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                return Err(protocol_err(CoreProtocolError::Identity));
            }
            let num = u128::from_str_radix(hex, 16)
                .map_err(|_| protocol_err(CoreProtocolError::Identity))?;
            return Ok(Self {
                inner: CoreRetry::Request(num.to_be_bytes()),
            });
        }
        Err(PyTypeError::new_err(
            "token must be 16-byte bytes/bytearray or a 32-char lowercase hex str",
        ))
    }

    /// Either `"key"` or `"request"`.
    #[getter]
    fn kind(&self) -> &'static str {
        match &self.inner {
            CoreRetry::Key(_) => "key",
            CoreRetry::Request(_) => "request",
        }
    }

    /// Key string if `kind == "key"`, else `None`.
    #[getter]
    fn key_value(&self) -> Option<&str> {
        match &self.inner {
            CoreRetry::Key(id) => Some(id.as_str()),
            CoreRetry::Request(_) => None,
        }
    }

    /// Lowercase 32-char hex string if `kind == "request"`, else `None`.
    #[getter]
    fn request_hex(&self) -> Option<String> {
        match &self.inner {
            CoreRetry::Key(_) => None,
            CoreRetry::Request(bytes) => Some(format!("{:032x}", u128::from_be_bytes(*bytes))),
        }
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Retry>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Strictly ordered set of up to 64 dotted capability identifiers.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Capabilities {
    inner: CoreCapabilities,
}

impl Capabilities {
    pub(crate) const fn from_core(inner: CoreCapabilities) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Capabilities {
    #[new]
    #[pyo3(signature = (names = None))]
    fn new(names: Option<&Bound<'_, PyAny>>) -> PyResult<Self> {
        let Some(names) = names else {
            return Ok(Self {
                inner: CoreCapabilities::default(),
            });
        };
        if names.is_instance_of::<PyString>() {
            return Err(PyTypeError::new_err(
                "names must be a sequence of capability strings, not str",
            ));
        }
        let seq = names
            .cast::<PySequence>()
            .map_err(|_| PyTypeError::new_err("names must be a sequence of capability strings"))?;
        let mut parsed = Vec::with_capacity(seq.len()?);
        for item in seq.try_iter()? {
            let s: String = item?.extract()?;
            parsed.push(CoreCapability::new(&s).map_err(protocol_err)?);
        }
        let inner = CoreCapabilities::new(parsed).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Parse a canonical `capabilities` response frame.
    #[staticmethod]
    fn discover(answer: &Bound<'_, PyAny>) -> PyResult<Self> {
        let bytes = extract_bytes(answer, "answer")?;
        let inner = CoreCapabilities::discover(&bytes).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Canonical list of capability identifier strings.
    #[getter]
    fn names(&self) -> Vec<String> {
        self.inner
            .as_slice()
            .iter()
            .map(|c| c.as_str().to_owned())
            .collect()
    }

    /// Return `True` if every capability required by `envelope` is advertised.
    fn supports(&self, envelope: &Envelope) -> bool {
        self.inner.supports(&envelope.inner).is_ok()
    }

    fn __len__(&self) -> usize {
        self.inner.as_slice().len()
    }

    fn __contains__(&self, name: &str) -> bool {
        self.inner.as_slice().iter().any(|c| c.as_str() == name)
    }

    fn __repr__(&self) -> String {
        format!("Capabilities({:?})", self.names())
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Capabilities>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Explicit contract for a registered extension verb.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Extension {
    inner: CoreExtension,
}

#[pymethods]
impl Extension {
    #[new]
    fn new(name: &str, effect: &str) -> PyResult<Self> {
        let cap = CoreCapability::new(name).map_err(protocol_err)?;
        let eff = parse_effect(effect)?;
        let inner = CoreExtension::new(cap, eff).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Declare an extension with a distinct wire verb bound to a primary capability.
    #[staticmethod]
    fn for_verb(verb: &str, name: &str, effect: &str) -> PyResult<Self> {
        let cap = CoreCapability::new(name).map_err(protocol_err)?;
        let eff = parse_effect(effect)?;
        let inner = CoreExtension::for_verb(verb, cap, eff).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Return a new `Extension` requiring an additional `core.*` capability.
    fn with_requirement(&self, extra: &str) -> PyResult<Self> {
        let cap = CoreCapability::new(extra).map_err(protocol_err)?;
        let inner = self
            .inner
            .clone()
            .with_requirement(cap)
            .map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Wire verb spelling.
    #[getter]
    fn verb(&self) -> &str {
        self.inner.verb()
    }

    /// Primary capability name.
    #[getter]
    fn name(&self) -> &str {
        self.inner.name().as_str()
    }

    /// All required capabilities in canonical order.
    #[getter]
    fn requires(&self) -> Vec<String> {
        self.inner
            .requires()
            .as_slice()
            .iter()
            .map(|c| c.as_str().to_owned())
            .collect()
    }

    /// Allowed effect (`"read"`, `"write"`, or `"stream"`).
    #[getter]
    fn effect(&self) -> &'static str {
        self.inner.effect().as_str()
    }

    fn __repr__(&self) -> String {
        format!(
            "Extension(verb={:?}, name={:?}, effect={:?})",
            self.inner.verb(),
            self.inner.name().as_str(),
            self.inner.effect().as_str()
        )
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Extension>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Canonical `polis.local.v2` request envelope.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Envelope {
    pub(crate) inner: CoreEnvelope,
}

impl Envelope {
    pub(crate) const fn from_core(inner: CoreEnvelope) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Envelope {
    /// Decode canonical `polis.local.v2` bytes, failing closed on unknown extensions.
    #[staticmethod]
    #[pyo3(signature = (data, slots = None))]
    fn decode(data: &Bound<'_, PyAny>, slots: Option<&Bound<'_, PyAny>>) -> PyResult<Self> {
        let bytes = extract_bytes(data, "data")?;
        let mut ext_slots = Vec::new();
        if let Some(slots) = slots {
            let seq = slots
                .cast::<PySequence>()
                .map_err(|_| PyTypeError::new_err("slots must be a sequence of Extension"))?;
            for item in seq.try_iter()? {
                let ext = item?.cast::<Extension>()?.get().inner.clone();
                ext_slots.push(ext);
            }
        }
        let inner = CoreEnvelope::decode(&bytes, &ext_slots).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Construct a canonical envelope for a registered extension slot.
    #[staticmethod]
    #[pyo3(signature = (caller, extension, payload, identity = None))]
    fn for_extension(
        caller: &Bound<'_, PyAny>,
        extension: &Extension,
        payload: &Bound<'_, PyAny>,
        identity: Option<&Retry>,
    ) -> PyResult<Self> {
        let principal = extract_principal(caller)?;
        let json_val = py_to_json(payload, "payload")?;
        if !json_val.is_object() {
            return Err(protocol_err(CoreProtocolError::Payload));
        }
        let mut sorted = json_val;
        sorted.sort_all_objects();
        let bytes =
            serde_json::to_vec(&sorted).map_err(|_| protocol_err(CoreProtocolError::Encoding))?;
        let parsed = Payload::parse(&bytes).map_err(protocol_err)?;
        let inner = CoreEnvelope::new(
            principal,
            Verb::Extension(extension.inner.clone()),
            identity.map(|r| r.inner.clone()),
            parsed,
        )
        .map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Claimed caller principal.
    #[getter]
    fn caller(&self) -> Principal {
        Principal::from_core(self.inner.caller().clone())
    }

    /// Canonical wire verb name.
    #[getter]
    fn verb(&self) -> &str {
        self.inner.verb().as_str()
    }

    /// Canonical wire effect (`"read"`, `"write"`, or `"stream"`).
    #[getter]
    fn effect(&self) -> &'static str {
        self.inner.verb().effect().as_str()
    }

    /// Caller retry identity, or `None` for reads and streams.
    #[getter]
    fn identity(&self) -> Option<Retry> {
        self.inner.identity().cloned().map(Retry::from_core)
    }

    /// Required capabilities in canonical order.
    #[getter]
    fn requires(&self) -> Vec<String> {
        self.inner
            .required()
            .as_slice()
            .iter()
            .map(|c| c.as_str().to_owned())
            .collect()
    }

    /// Decoded payload dictionary.
    #[getter]
    fn payload(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let val: serde_json::Value = serde_json::from_slice(&self.inner.payload().encode())
            .map_err(|_| protocol_err(CoreProtocolError::Encoding))?;
        json_to_py(py, &val)
    }

    /// Canonical UTF-8 JSON bytes ready to sign, send, or retry verbatim.
    fn encode<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.encode())
    }

    /// Canonical JSON text representation.
    fn to_json(&self) -> PyResult<String> {
        String::from_utf8(self.inner.encode())
            .map_err(|_| protocol_err(CoreProtocolError::Encoding))
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Envelope>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Typed write operation (`post`, `ack`, `read`, `announce`, or `clear`).
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Write {
    pub(crate) inner: CoreWrite,
}

#[pymethods]
impl Write {
    /// Open or reuse a two-party note message.
    #[staticmethod]
    #[pyo3(signature = (to, topic, body, *, nice = None, decision = false, reuse = false))]
    fn note(
        to: &Bound<'_, PyAny>,
        topic: &Bound<'_, PyAny>,
        body: &str,
        nice: Option<&Bound<'_, PyAny>>,
        decision: bool,
        reuse: bool,
    ) -> PyResult<Self> {
        let dest = wire::Destination::Note {
            to: extract_principal(to)?,
            topic: extract_topic(topic)?,
            reuse,
        };
        let kind = MessageKind::Post {
            nice: extract_nice(nice)?,
            decision,
        };
        let body = MessageBody::new(body).map_err(protocol_err)?;
        let msg = Message::new(dest, kind, body).map_err(protocol_err)?;
        Ok(Self {
            inner: CoreWrite::Message(msg),
        })
    }

    /// Post or reply on an existing thread.
    #[staticmethod]
    #[pyo3(signature = (thread, body, *, nice = None, decision = false, reply = None, to = None))]
    fn post(
        thread: &Bound<'_, PyAny>,
        body: &str,
        nice: Option<&Bound<'_, PyAny>>,
        decision: bool,
        reply: Option<&Bound<'_, PyAny>>,
        to: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let dest = wire::Destination::Thread {
            thread: extract_thread_ref(thread)?,
            reply: reply.map(|v| extract_u64(v, "reply")).transpose()?,
            to: to.map(|v| extract_recipients(v, "to")).transpose()?,
        };
        let kind = MessageKind::Post {
            nice: extract_nice(nice)?,
            decision,
        };
        let body = MessageBody::new(body).map_err(protocol_err)?;
        let msg = Message::new(dest, kind, body).map_err(protocol_err)?;
        Ok(Self {
            inner: CoreWrite::Message(msg),
        })
    }

    /// Acknowledge a named entry on an existing thread.
    #[staticmethod]
    #[pyo3(signature = (thread, reply, body, *, to = None))]
    fn ack(
        thread: &Bound<'_, PyAny>,
        reply: &Bound<'_, PyAny>,
        body: &str,
        to: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let dest = wire::Destination::Thread {
            thread: extract_thread_ref(thread)?,
            reply: Some(extract_u64(reply, "reply")?),
            to: to.map(|v| extract_recipients(v, "to")).transpose()?,
        };
        let body = MessageBody::new(body).map_err(protocol_err)?;
        let msg = Message::new(dest, MessageKind::Ack, body).map_err(protocol_err)?;
        Ok(Self {
            inner: CoreWrite::Message(msg),
        })
    }

    /// Send a semantic heartbeat on an existing thread or two-party note.
    #[staticmethod]
    #[pyo3(signature = (body, *, thread = None, reply = None, to = None, note_to = None, topic = None, reuse = false))]
    #[allow(clippy::too_many_arguments)]
    fn heartbeat(
        body: &str,
        thread: Option<&Bound<'_, PyAny>>,
        reply: Option<&Bound<'_, PyAny>>,
        to: Option<&Bound<'_, PyAny>>,
        note_to: Option<&Bound<'_, PyAny>>,
        topic: Option<&Bound<'_, PyAny>>,
        reuse: bool,
    ) -> PyResult<Self> {
        let dest = match (thread, note_to, topic) {
            (Some(t), None, None) => {
                if reuse {
                    return Err(protocol_err(CoreProtocolError::Payload));
                }
                wire::Destination::Thread {
                    thread: extract_thread_ref(t)?,
                    reply: reply.map(|v| extract_u64(v, "reply")).transpose()?,
                    to: to.map(|v| extract_recipients(v, "to")).transpose()?,
                }
            }
            (None, Some(recipient), Some(subj)) => {
                if reply.is_some() || to.is_some() {
                    return Err(protocol_err(CoreProtocolError::Payload));
                }
                wire::Destination::Note {
                    to: extract_principal(recipient)?,
                    topic: extract_topic(subj)?,
                    reuse,
                }
            }
            _ => return Err(protocol_err(CoreProtocolError::Payload)),
        };
        let body = MessageBody::new(body).map_err(protocol_err)?;
        let msg = Message::new(dest, MessageKind::Heartbeat, body).map_err(protocol_err)?;
        Ok(Self {
            inner: CoreWrite::Message(msg),
        })
    }

    /// Acknowledge items bound to an outstanding inbox receipt handle.
    #[staticmethod]
    fn read(inbox: &Bound<'_, PyAny>) -> PyResult<Self> {
        Ok(Self {
            inner: CoreWrite::Read {
                inbox: extract_u64(inbox, "inbox")?,
            },
        })
    }

    /// Publish or replace an announcement on a topic.
    #[staticmethod]
    #[pyo3(signature = (topic, audience, body, *, nice = None, for_seconds = None))]
    fn announce(
        topic: &Bound<'_, PyAny>,
        audience: &Audience,
        body: &str,
        nice: Option<&Bound<'_, PyAny>>,
        for_seconds: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let secs = match for_seconds {
            None => None,
            Some(v) => {
                let raw = extract_u64(v, "for_seconds")?;
                let nz =
                    NonZeroU64::new(raw).ok_or_else(|| protocol_err(CoreProtocolError::Payload))?;
                if nz.get() > u64::MAX / 1_000_000_000 {
                    return Err(protocol_err(CoreProtocolError::Limit));
                }
                Some(nz)
            }
        };
        let ann = Announcement {
            topic: extract_topic(topic)?,
            audience: audience.inner.clone(),
            nice: extract_nice(nice)?,
            for_seconds: secs,
            body: MessageBody::new(body).map_err(protocol_err)?,
        };
        Ok(Self {
            inner: CoreWrite::Announce(ann),
        })
    }

    /// Clear a specific publication identified by topic, thread, and source entry.
    #[staticmethod]
    fn clear(
        topic: &Bound<'_, PyAny>,
        thread: &Bound<'_, PyAny>,
        source: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        let raw_source = extract_u64(source, "source")?;
        let nz =
            NonZeroU64::new(raw_source).ok_or_else(|| protocol_err(CoreProtocolError::Payload))?;
        Ok(Self {
            inner: CoreWrite::Clear {
                topic: extract_topic(topic)?,
                thread: extract_thread_ref(thread)?,
                source: nz,
            },
        })
    }

    /// Decode and validate a write operation from a canonical `Envelope`.
    #[staticmethod]
    fn decode(envelope: &Envelope) -> PyResult<Self> {
        let inner = CoreWrite::decode(&envelope.inner).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Bind this write to `caller` and `identity`, returning a canonical `Envelope`.
    fn prepare(&self, caller: &Bound<'_, PyAny>, identity: &Retry) -> PyResult<Envelope> {
        let principal = extract_principal(caller)?;
        let env = self
            .inner
            .prepare(principal, identity.inner.clone())
            .map_err(protocol_err)?;
        Ok(Envelope::from_core(env))
    }

    /// Variant tag (`"post"`, `"ack"`, `"heartbeat"`, `"read"`, `"announce"`, or `"clear"`).
    #[getter]
    fn kind(&self) -> &'static str {
        match &self.inner {
            CoreWrite::Message(m) => match m.kind() {
                MessageKind::Post { .. } => "post",
                MessageKind::Ack => "ack",
                MessageKind::Heartbeat => "heartbeat",
                _ => "message",
            },
            CoreWrite::Read { .. } => "read",
            CoreWrite::Announce(_) => "announce",
            CoreWrite::Clear { .. } => "clear",
            _ => "write",
        }
    }

    /// Convert this write to a plain Python dictionary.
    fn to_dict(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let dict = PyDict::new(py);
        dict.set_item("kind", self.kind())?;
        match &self.inner {
            CoreWrite::Message(msg) => {
                dict.set_item("body", msg.body().as_str())?;
                match msg.destination() {
                    wire::Destination::Note { to, topic, reuse } => {
                        dict.set_item("destination", "note")?;
                        dict.set_item("to", to.as_str())?;
                        dict.set_item("topic", topic.as_str())?;
                        dict.set_item("reuse", *reuse)?;
                    }
                    wire::Destination::Thread { thread, reply, to } => {
                        dict.set_item("destination", "thread")?;
                        dict.set_item("thread", thread.as_str())?;
                        dict.set_item("reply", *reply)?;
                        let names = to.as_ref().map(|r| {
                            r.as_slice()
                                .iter()
                                .map(|p| p.as_str().to_owned())
                                .collect::<Vec<_>>()
                        });
                        dict.set_item("to", names)?;
                    }
                    _ => {}
                }
                if let MessageKind::Post { nice, decision } = msg.kind() {
                    dict.set_item("nice", nice.get())?;
                    dict.set_item("decision", decision)?;
                }
            }
            CoreWrite::Read { inbox } => {
                dict.set_item("inbox", *inbox)?;
            }
            CoreWrite::Announce(ann) => {
                dict.set_item("topic", ann.topic.as_str())?;
                dict.set_item("nice", ann.nice.get())?;
                dict.set_item("for_seconds", ann.for_seconds.map(NonZeroU64::get))?;
                dict.set_item("body", ann.body.as_str())?;
                match &ann.audience {
                    CoreAudience::All => dict.set_item("audience", "all")?,
                    CoreAudience::Scoped(r) => {
                        let names: Vec<&str> =
                            r.as_slice().iter().map(CorePrincipal::as_str).collect();
                        dict.set_item("audience", names)?;
                    }
                }
            }
            CoreWrite::Clear {
                topic,
                thread,
                source,
            } => {
                dict.set_item("topic", topic.as_str())?;
                dict.set_item("thread", thread.as_str())?;
                dict.set_item("source", source.get())?;
            }
            _ => {}
        }
        Ok(dict.into_any().unbind())
    }

    fn __repr__(&self) -> String {
        format!("Write(kind={:?})", self.kind())
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Write>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Typed read or stream query (`capabilities`, `resolve_clear`, `board`, `inspect`, `inbox`, `watch`, or `resume`).
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Query {
    pub(crate) inner: CoreQuery,
}

#[pymethods]
impl Query {
    /// Discover supported peer capabilities.
    #[staticmethod]
    fn capabilities() -> Self {
        Self {
            inner: CoreQuery::Capabilities,
        }
    }

    /// Resolve the current or previously cleared publication for `(key, topic)`.
    #[staticmethod]
    fn resolve_clear(key: &Bound<'_, PyAny>, topic: &Bound<'_, PyAny>) -> PyResult<Self> {
        Ok(Self {
            inner: CoreQuery::ResolveClear {
                key: extract_idempotency(key)?,
                topic: extract_topic(topic)?,
            },
        })
    }

    /// List board announcements in descending order.
    #[staticmethod]
    #[pyo3(signature = (*, topic = None, expired = false, seals = false, before = None))]
    fn board(
        topic: Option<&Bound<'_, PyAny>>,
        expired: bool,
        seals: bool,
        before: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreQuery::Board {
                topic: topic.map(extract_topic).transpose()?,
                expired,
                seals,
                before: before.map(extract_cursor).transpose()?,
            },
        })
    }

    /// Inspect a thread from the beginning, an explicit cursor, or continuation cursor.
    #[staticmethod]
    #[pyo3(signature = (thread, *, start = None, from_cursor = None, tail = None, seals = false))]
    fn inspect(
        thread: &Bound<'_, PyAny>,
        start: Option<&Bound<'_, PyAny>>,
        from_cursor: Option<&Bound<'_, PyAny>>,
        tail: Option<&Bound<'_, PyAny>>,
        seals: bool,
    ) -> PyResult<Self> {
        let origin = extract_origin(start, from_cursor)?;
        let tail_val = tail.map(|v| extract_u64(v, "tail")).transpose()?;
        if tail_val.is_some() && matches!(origin, Origin::Continue(_)) {
            return Err(protocol_err(CoreProtocolError::Payload));
        }
        Ok(Self {
            inner: CoreQuery::Inspect {
                thread: extract_thread_ref(thread)?,
                origin,
                tail: tail_val,
                seals,
            },
        })
    }

    /// Request one bounded page of inbox mail.
    #[staticmethod]
    #[pyo3(signature = (
        *,
        start = None,
        since = None,
        skip = None,
        focus = false,
        only = None,
        mute = None,
        min_signal = None,
        urgent = false,
        all_mail = false,
        notices = false,
        seals = false,
        receipt = false,
        delivery = "mail",
    ))]
    #[allow(clippy::too_many_arguments)]
    fn inbox(
        start: Option<&Bound<'_, PyAny>>,
        since: Option<&Bound<'_, PyAny>>,
        skip: Option<&Bound<'_, PyAny>>,
        focus: bool,
        only: Option<&Bound<'_, PyAny>>,
        mute: Option<&Bound<'_, PyAny>>,
        min_signal: Option<&str>,
        urgent: bool,
        all_mail: bool,
        notices: bool,
        seals: bool,
        receipt: bool,
        delivery: &str,
    ) -> PyResult<Self> {
        let origin = extract_origin(start, since)?;
        let skip_val = match skip {
            None => None,
            Some(v) => {
                let raw = extract_u64(v, "skip")?;
                Some(NonZeroU64::new(raw).ok_or_else(|| protocol_err(CoreProtocolError::Payload))?)
            }
        };
        let view = extract_view(focus, only, mute, min_signal)?;
        let delivery_mode = match delivery {
            "mail" => Delivery::Mail {
                all: all_mail,
                notices,
                seals,
                receipt,
            },
            "active" => {
                if all_mail || notices || receipt {
                    return Err(protocol_err(CoreProtocolError::Payload));
                }
                Delivery::Active
            }
            "pending" => {
                if all_mail || notices {
                    return Err(protocol_err(CoreProtocolError::Payload));
                }
                Delivery::Pending { receipt }
            }
            _ => return Err(protocol_err(CoreProtocolError::Payload)),
        };
        Ok(Self {
            inner: CoreQuery::Inbox(Inbox {
                origin,
                skip: skip_val,
                view,
                urgent,
                delivery: delivery_mode,
            }),
        })
    }

    /// Pull one streaming event for matching publications without issuing receipts.
    #[staticmethod]
    #[pyo3(signature = (*, start = None, since = None, focus = false, only = None, mute = None, min_signal = None, urgent = false))]
    #[allow(clippy::too_many_arguments)]
    fn watch(
        start: Option<&Bound<'_, PyAny>>,
        since: Option<&Bound<'_, PyAny>>,
        focus: bool,
        only: Option<&Bound<'_, PyAny>>,
        mute: Option<&Bound<'_, PyAny>>,
        min_signal: Option<&str>,
        urgent: bool,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: CoreQuery::Watch {
                origin: extract_origin(start, since)?,
                view: extract_view(focus, only, mute, min_signal)?,
                urgent,
            },
        })
    }

    /// Request a bounded startup packet (`max_bytes` in `256..=65536`).
    #[staticmethod]
    #[pyo3(signature = (*, max_bytes, thread = None, since = None, at = None))]
    fn resume(
        max_bytes: &Bound<'_, PyAny>,
        thread: Option<&Bound<'_, PyAny>>,
        since: Option<&Bound<'_, PyAny>>,
        at: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let limit = extract_u32(max_bytes, "max_bytes")?;
        if !(256..=65536).contains(&limit) {
            return Err(protocol_err(CoreProtocolError::Limit));
        }
        Ok(Self {
            inner: CoreQuery::Resume {
                thread: thread.map(extract_thread_ref).transpose()?,
                since: since.map(extract_cursor).transpose()?,
                at: at.map(extract_cursor).transpose()?,
                max_bytes: limit,
            },
        })
    }

    /// Decode and validate a query from a canonical `Envelope`.
    #[staticmethod]
    fn decode(envelope: &Envelope) -> PyResult<Self> {
        let inner = CoreQuery::decode(&envelope.inner).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Bind this query to `caller`, returning a canonical `Envelope`.
    fn prepare(&self, caller: &Bound<'_, PyAny>) -> PyResult<Envelope> {
        let principal = extract_principal(caller)?;
        let env = self.inner.prepare(principal).map_err(protocol_err)?;
        Ok(Envelope::from_core(env))
    }

    /// Variant tag (`"capabilities"`, `"resolve_clear"`, `"board"`, `"inspect"`, `"inbox"`, `"watch"`, or `"resume"`).
    #[getter]
    fn kind(&self) -> &'static str {
        match &self.inner {
            CoreQuery::Capabilities => "capabilities",
            CoreQuery::ResolveClear { .. } => "resolve_clear",
            CoreQuery::Board { .. } => "board",
            CoreQuery::Inspect { .. } => "inspect",
            CoreQuery::Inbox(_) => "inbox",
            CoreQuery::Watch { .. } => "watch",
            CoreQuery::Resume { .. } => "resume",
            _ => "query",
        }
    }

    /// Convert this query into its canonical payload dictionary plus `"kind"`.
    fn to_dict(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let dummy = CorePrincipal::new("reader").expect("static principal");
        let env = self.inner.prepare(dummy).map_err(protocol_err)?;
        let payload_val: serde_json::Value = serde_json::from_slice(&env.payload().encode())
            .map_err(|_| protocol_err(CoreProtocolError::Encoding))?;
        let dict = PyDict::new(py);
        dict.set_item("kind", self.kind())?;
        dict.set_item("payload", json_to_py(py, &payload_val)?)?;
        Ok(dict.into_any().unbind())
    }

    fn __repr__(&self) -> String {
        format!("Query(kind={:?})", self.kind())
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Query>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Confirmed publication receipt correlated against its original write.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Receipt {
    inner: CoreReceipt,
}

impl Receipt {
    pub(crate) const fn from_core(inner: CoreReceipt) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Receipt {
    /// Thread where the publication landed.
    #[getter]
    fn thread(&self) -> &str {
        self.inner.at.thread.as_str()
    }

    /// Log entry index where the publication landed.
    #[getter]
    fn entry(&self) -> u64 {
        self.inner.at.entry
    }

    /// Whether this retry matched an earlier act.
    #[getter]
    fn duplicate(&self) -> bool {
        self.inner.duplicate
    }

    /// Whether the publication reused an existing note thread.
    #[getter]
    fn reused(&self) -> bool {
        self.inner.reused
    }

    /// Whether the host retained seal evidence.
    #[getter]
    fn sealed(&self) -> bool {
        self.inner.sealed
    }

    /// Decoded kernel thread state (`"note"`, `"closed"`, or object).
    #[getter]
    fn state(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let val: serde_json::Value = serde_json::from_slice(&self.inner.state.encode())
            .map_err(|_| protocol_err(CoreProtocolError::Answer))?;
        json_to_py(py, &val)
    }

    /// Untrusted secondary diagnostic faults reported alongside the commit.
    #[getter]
    fn faults(&self) -> Vec<String> {
        self.inner.faults().to_vec()
    }

    /// Convert this receipt to a plain Python dictionary.
    fn to_dict(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let dict = PyDict::new(py);
        dict.set_item("thread", self.thread())?;
        dict.set_item("entry", self.entry())?;
        dict.set_item("duplicate", self.duplicate())?;
        dict.set_item("reused", self.reused())?;
        dict.set_item("sealed", self.sealed())?;
        dict.set_item("state", self.state(py)?)?;
        dict.set_item("faults", self.faults())?;
        Ok(dict.into_any().unbind())
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Receipt>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Structured peer refusal diagnostic.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Refusal {
    inner: CoreRefusal,
}

impl Refusal {
    pub(crate) const fn from_core(inner: CoreRefusal) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Refusal {
    #[new]
    fn new(code: &str, text: &str) -> PyResult<Self> {
        let inner = CoreRefusal::new(code, text).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Machine-readable refusal code.
    #[getter]
    fn code(&self) -> &str {
        self.inner.code()
    }

    /// Untrusted peer diagnostic text.
    #[getter]
    fn text(&self) -> &str {
        self.inner.text()
    }

    /// Optional coordinate `{"thread": str, "entry": int}` of an earlier act.
    #[getter]
    fn first(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        match self.inner.first() {
            Some(coord) => coord_to_py(py, coord),
            None => Ok(py.None()),
        }
    }

    /// Optional application-specific state value.
    #[getter]
    fn state(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        match self.inner.state() {
            Some(body) => {
                let val: serde_json::Value = serde_json::from_slice(&body.encode())
                    .map_err(|_| protocol_err(CoreProtocolError::Answer))?;
                json_to_py(py, &val)
            }
            None => Ok(py.None()),
        }
    }

    /// Encode this refusal as canonical `polis.local.v2` JSON bytes.
    fn encode<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.encode())
    }

    /// Convert this refusal to a plain Python dictionary.
    fn to_dict(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let dict = PyDict::new(py);
        dict.set_item("code", self.code())?;
        dict.set_item("text", self.text())?;
        dict.set_item("first", self.first(py)?)?;
        dict.set_item("state", self.state(py)?)?;
        Ok(dict.into_any().unbind())
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Refusal>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Correlated decoded reply for a specific `Envelope`.
#[pyclass(frozen, module = "polisd")]
#[derive(Clone)]
pub(crate) struct Reply {
    inner: CoreReply,
}

impl Reply {
    pub(crate) const fn from_core(inner: CoreReply) -> Self {
        Self { inner }
    }
}

#[pymethods]
impl Reply {
    /// Decode and correlate one reply line (without trailing newline) against `request`.
    #[staticmethod]
    fn decode(request: &Envelope, data: &Bound<'_, PyAny>) -> PyResult<Self> {
        let bytes = extract_bytes(data, "data")?;
        let inner = CoreReply::decode(&request.inner, &bytes).map_err(protocol_err)?;
        Ok(Self { inner })
    }

    /// Variant tag (`"capabilities"`, `"done"`, `"read"`, `"clear_target"`, `"data"`, or `"refused"`).
    #[getter]
    fn kind(&self) -> &'static str {
        match &self.inner {
            CoreReply::Capabilities(_) => "capabilities",
            CoreReply::Done(_) => "done",
            CoreReply::Read => "read",
            CoreReply::ClearTarget(_) => "clear_target",
            CoreReply::Data(_) => "data",
            CoreReply::Refused(_) => "refused",
            _ => "unknown",
        }
    }

    /// Advertised `Capabilities` when `kind == "capabilities"`, else `None`.
    #[getter]
    fn capabilities(&self) -> Option<Capabilities> {
        match &self.inner {
            CoreReply::Capabilities(caps) => Some(Capabilities::from_core(caps.clone())),
            _ => None,
        }
    }

    /// Confirmed `Receipt` when `kind == "done"`, else `None`.
    #[getter]
    fn receipt(&self) -> Option<Receipt> {
        match &self.inner {
            CoreReply::Done(r) => Some(Receipt::from_core(r.clone())),
            _ => None,
        }
    }

    /// Coordinate dict `{"thread": str, "entry": int}` when `kind == "clear_target"`, else `None`.
    #[getter]
    fn clear_target(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        match &self.inner {
            CoreReply::ClearTarget(coord) => coord_to_py(py, coord),
            _ => Ok(py.None()),
        }
    }

    /// Decoded JSON object when `kind == "data"`, else `None`.
    #[getter]
    fn data(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        match &self.inner {
            CoreReply::Data(body) => {
                let val: serde_json::Value = serde_json::from_slice(&body.encode())
                    .map_err(|_| protocol_err(CoreProtocolError::Answer))?;
                json_to_py(py, &val)
            }
            _ => Ok(py.None()),
        }
    }

    /// Structured `Refusal` when `kind == "refused"`, else `None`.
    #[getter]
    fn refusal(&self) -> Option<Refusal> {
        match &self.inner {
            CoreReply::Refused(r) => Some(Refusal::from_core(r.clone())),
            _ => None,
        }
    }

    /// Convert this reply into a plain Python dictionary.
    fn to_dict(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let dict = PyDict::new(py);
        dict.set_item("kind", self.kind())?;
        match &self.inner {
            CoreReply::Capabilities(caps) => {
                let names: Vec<&str> = caps.as_slice().iter().map(|c| c.as_str()).collect();
                dict.set_item("capabilities", names)?;
            }
            CoreReply::Done(r) => {
                dict.set_item("receipt", Receipt::from_core(r.clone()).to_dict(py)?)?;
            }
            CoreReply::Read => {}
            CoreReply::ClearTarget(coord) => {
                dict.set_item("clear_target", coord_to_py(py, coord)?)?;
            }
            CoreReply::Data(_) => {
                dict.set_item("data", self.data(py)?)?;
            }
            CoreReply::Refused(r) => {
                dict.set_item("refusal", Refusal::from_core(r.clone()).to_dict(py)?)?;
            }
            _ => {}
        }
        Ok(dict.into_any().unbind())
    }

    fn __repr__(&self) -> String {
        format!("Reply(kind={:?})", self.kind())
    }

    fn __richcmp__(&self, other: &Bound<'_, PyAny>, op: CompareOp) -> PyResult<Py<PyAny>> {
        let py = other.py();
        let Ok(other) = other.cast::<Reply>() else {
            return Ok(py.NotImplemented());
        };
        match op {
            CompareOp::Eq => Ok(PyBool::new(py, self.inner == other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            CompareOp::Ne => Ok(PyBool::new(py, self.inner != other.get().inner)
                .to_owned()
                .into_any()
                .unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }
}

/// Register all wire types and protocol constants on `module`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add("SCHEMA", SCHEMA)?;
    module.add("MAX_REQUEST_BYTES", MAX_REQUEST_BYTES)?;
    module.add("MAX_ANSWER_BYTES", MAX_ANSWER_BYTES)?;
    module.add("MAX_PRINCIPAL_BYTES", MAX_PRINCIPAL_BYTES)?;
    module.add("MAX_TOPIC_BYTES", MAX_TOPIC_BYTES)?;
    module.add("MAX_KEY_BYTES", MAX_KEY_BYTES)?;
    module.add("MAX_HANDLE_BYTES", MAX_HANDLE_BYTES)?;
    module.add("MAX_PRINCIPALS", MAX_PRINCIPALS)?;
    module.add("MAX_MESSAGE_BODY_BYTES", MessageBody::LIMIT)?;

    module.add_class::<Principal>()?;
    module.add_class::<Topic>()?;
    module.add_class::<Idempotency>()?;
    module.add_class::<ThreadRef>()?;
    module.add_class::<Cursor>()?;
    module.add_class::<Nice>()?;
    module.add_class::<Audience>()?;
    module.add_class::<Retry>()?;
    module.add_class::<Capabilities>()?;
    module.add_class::<Extension>()?;
    module.add_class::<Envelope>()?;
    module.add_class::<Write>()?;
    module.add_class::<Query>()?;
    module.add_class::<Receipt>()?;
    module.add_class::<Refusal>()?;
    module.add_class::<Reply>()?;
    Ok(())
}
