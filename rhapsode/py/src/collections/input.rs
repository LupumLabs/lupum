//! Parse built-in data before preparing any edit.

use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyList, PyString, PyTuple},
};
use rhapsode::collections::{FrameLimits, MapEdit, RegisterEdit, SetEdit};
use rhapsode::domain;

use super::{Bytes, records::Scope};
use crate::convert::{Int, bytes};

/// A scope, or an int for the object of that number in domain 0 and generation 0.
pub(super) fn scope(value: &Bound<'_, PyAny>) -> PyResult<domain::Scope> {
    if let Ok(scope) = value.cast_exact::<Scope>() {
        return Ok((*scope.get()).into());
    }
    let Int(object) = value.extract()?;
    Ok(domain::Scope {
        object,
        domain: 0,
        generation: 0,
    })
}

pub(super) fn frame<'a>(value: &'a Bound<'_, PyAny>) -> PyResult<&'a [u8]> {
    bytes(value, FrameLimits::default().max_bytes())
}

pub(super) fn item(value: &Bound<'_, PyAny>) -> PyResult<Bytes> {
    bytes(value, FrameLimits::default().max_item_bytes).map(Bytes::from)
}

/// One item of a frame holds the length of the key in four bytes, the key and the value.
pub(super) fn put(
    key: &Bound<'_, PyAny>,
    value: &Bound<'_, PyAny>,
) -> PyResult<MapEdit<Bytes, Bytes>> {
    let max = FrameLimits::default().max_item_bytes - 4;
    let (key, value) = (item(key)?, item(value)?);
    if key.len() + value.len() > max {
        return Err(PyValueError::new_err(format!(
            "expected at most {max} bytes in a key and its value together"
        )));
    }
    Ok(MapEdit::Put(key, value))
}

pub(super) fn edits<E>(
    input: &Bound<'_, PyAny>,
    parse: fn(&str, &Bound<'_, PyTuple>) -> PyResult<E>,
) -> PyResult<Vec<E>> {
    if !input.is_exact_instance_of::<PyList>() && !input.is_exact_instance_of::<PyTuple>() {
        return Err(PyTypeError::new_err("expected a list or tuple of edits"));
    }
    input
        .try_iter()?
        .map(|row| {
            let row = row?;
            let row = row.cast_exact::<PyTuple>()?;
            if row.is_empty() {
                return Err(PyTypeError::new_err("expected a tagged edit tuple"));
            }
            let kind = row.get_item(0)?;
            let kind = kind.cast_exact::<PyString>()?;
            // Bound Python's UTF-8 conversion to the longest supported tag.
            if kind.len()? > "assign".len() {
                return Err(PyTypeError::new_err("unknown collection edit"));
            }
            parse(kind.to_str()?, row)
        })
        .collect()
}

pub(super) fn register(kind: &str, row: &Bound<'_, PyTuple>) -> PyResult<RegisterEdit<Bytes>> {
    match (kind, row.len()) {
        ("assign", 2) => Ok(RegisterEdit::Assign(item(&row.get_item(1)?)?)),
        ("clear", 1) => Ok(RegisterEdit::Clear),
        _ => Err(PyTypeError::new_err(
            "expected ('assign', value) or ('clear',)",
        )),
    }
}

pub(super) fn set(kind: &str, row: &Bound<'_, PyTuple>) -> PyResult<SetEdit<Bytes>> {
    match (kind, row.len()) {
        ("insert", 2) => Ok(SetEdit::Insert(item(&row.get_item(1)?)?)),
        ("remove", 2) => Ok(SetEdit::Remove(item(&row.get_item(1)?)?)),
        _ => Err(PyTypeError::new_err(
            "expected ('insert', key) or ('remove', key)",
        )),
    }
}

pub(super) fn map(kind: &str, row: &Bound<'_, PyTuple>) -> PyResult<MapEdit<Bytes, Bytes>> {
    match (kind, row.len()) {
        ("put", 3) => put(&row.get_item(1)?, &row.get_item(2)?),
        ("remove", 2) => Ok(MapEdit::Remove(item(&row.get_item(1)?)?)),
        _ => Err(PyTypeError::new_err(
            "expected ('put', key, value) or ('remove', key)",
        )),
    }
}
