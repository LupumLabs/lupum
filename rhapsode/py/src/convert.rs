//! Bounds are checked before allocating Rust buffers or entering a writer.

use pyo3::{
    Borrowed,
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyBytes, PyInt, PyString},
};
use rhapsode::{Claim, Limits, Snapshot, Update};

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

pub(crate) fn limits(max: usize) -> PyResult<Limits> {
    if max > Limits::MAX_RETAINED {
        return Err(PyValueError::new_err("max_retained exceeds 1,000,000"));
    }
    Ok(Limits::at_most(max))
}

pub(crate) fn replacement<'a>(value: &'a Bound<'_, PyString>) -> PyResult<&'a str> {
    if !value.is_exact_instance_of::<PyString>() {
        return Err(PyTypeError::new_err("expected an exact str"));
    }
    if value.len()? > Limits::MAX_RETAINED {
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

pub(crate) fn snapshot(frame: &Bound<'_, PyBytes>, limits: Limits) -> PyResult<Snapshot> {
    let bytes = bytes(frame, Snapshot::MAX_BYTES)?;
    frame
        .py()
        .detach(|| Snapshot::from_bytes(bytes, limits))
        .map_err(error::frame)
}

pub(crate) fn update(frame: &Bound<'_, PyBytes>, limits: Limits) -> PyResult<Update> {
    let bytes = bytes(frame, Update::MAX_BYTES)?;
    frame
        .py()
        .detach(|| Update::from_bytes(bytes, limits))
        .map_err(error::frame)
}

pub(crate) fn claim(frame: &Bound<'_, PyBytes>, limits: Limits) -> PyResult<Claim> {
    let bytes = bytes(frame, Claim::MAX_BYTES)?;
    frame
        .py()
        .detach(|| Claim::from_bytes(bytes, limits))
        .map_err(error::frame)
}
