//! Bounds are checked before allocating Rust buffers or entering a writer.

use pyo3::{
    Borrowed,
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyBytes, PyInt, PyList, PySequence, PyString, PyTuple},
};
use rhapsode::text::{Change, Claim, Snapshot, TextLimits};

use crate::error;

// Reject bool, int subclasses and user-defined __index__ conversions.
#[derive(Clone, Copy)]
pub(crate) struct Int<T>(pub T);

impl<'a, 'py, T: FromPyObject<'a, 'py>> FromPyObject<'a, 'py> for Int<T> {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        if !obj.is_exact_instance_of::<PyInt>() {
            return Err(PyTypeError::new_err("expected an exact int"));
        }
        T::extract(obj).map(Self).map_err(Into::into)
    }
}

pub(crate) fn limits(max: usize) -> PyResult<TextLimits> {
    if max > TextLimits::MAX.max_retained() {
        return Err(PyValueError::new_err("max_retained exceeds 1,000,000"));
    }
    Ok(TextLimits::MAX.with_max_retained(max))
}

pub(crate) fn replacement<'a>(value: &'a Bound<'_, PyString>) -> PyResult<&'a str> {
    if !value.is_exact_instance_of::<PyString>() {
        return Err(PyTypeError::new_err("expected an exact str"));
    }
    if value.len()? > TextLimits::MAX.max_retained() {
        return Err(PyValueError::new_err(
            "replacement exceeds 1,000,000 characters",
        ));
    }
    // UTF-8 conversion must refuse lone surrogates, including on exact retry.
    value.to_str()
}

pub(crate) fn bytes<'a>(value: &'a Bound<'_, PyAny>, max: usize) -> PyResult<&'a [u8]> {
    let bytes = value.cast_exact::<PyBytes>()?.as_bytes();
    if bytes.len() > max {
        return Err(PyValueError::new_err(format!(
            "expected at most {max} bytes"
        )));
    }
    Ok(bytes)
}

pub(crate) fn encoded(py: Python<'_>, bytes: &[u8]) -> PyResult<Py<PyBytes>> {
    PyBytes::new_with(py, bytes.len(), |dst| {
        dst.copy_from_slice(bytes);
        Ok(())
    })
    .map(Bound::unbind)
}

/// Builds a Python tuple using only fallible CPython allocations (never panicking on OOM).
pub(crate) fn fallible_tuple<T>(
    py: Python<'_>,
    items: impl IntoIterator<Item = PyResult<Py<T>>>,
) -> PyResult<Py<PyTuple>> {
    let list = py.get_type::<PyList>().call0()?.cast_into::<PyList>()?;
    for item in items {
        list.append(item?.into_any())?;
    }
    let tuple = list.as_any().cast::<PySequence>()?.to_tuple()?;
    Ok(tuple.unbind())
}

pub(crate) fn snapshot(frame: &Bound<'_, PyBytes>, limits: TextLimits) -> PyResult<Snapshot> {
    let bytes = bytes(frame, TextLimits::MAX.max_bytes())?;
    frame
        .py()
        .detach(|| Snapshot::from_bytes(bytes, limits))
        .map_err(error::frame)
}

pub(crate) fn change(frame: &Bound<'_, PyBytes>, limits: TextLimits) -> PyResult<Change> {
    let bytes = bytes(frame, TextLimits::MAX.max_bytes())?;
    frame
        .py()
        .detach(|| Change::from_bytes(bytes, limits))
        .map_err(error::frame)
}

pub(crate) fn claim(frame: &Bound<'_, PyBytes>, limits: TextLimits) -> PyResult<Claim> {
    let bytes = bytes(frame, TextLimits::MAX.max_claim_bytes())?;
    frame
        .py()
        .detach(|| Claim::from_bytes(bytes, limits))
        .map_err(error::frame)
}
