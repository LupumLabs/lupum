//! Parse bounded built-in data before allocating events.

use pyo3::{
    exceptions::PyTypeError,
    prelude::*,
    types::{PyList, PyString, PyTuple},
};
use rhapsody::{Error, RegisterEdit, Resource, SetEdit};

use super::{Bytes, MAX_BATCH, MAX_FRAME, MAX_ITEM, error, records::bounded};
use crate::convert::{Int, bytes};

pub(super) fn frame<'a>(value: &'a Bound<'_, PyAny>) -> PyResult<&'a [u8]> {
    bytes(value, MAX_FRAME)
}

pub(super) fn item(value: &Bound<'_, PyAny>) -> PyResult<Bytes> {
    bytes(value, MAX_ITEM).map(Bytes::from)
}

pub(super) fn edits<E>(
    input: &Bound<'_, PyAny>,
    max_operations: Int<usize>,
    parse: fn(&str, &Bound<'_, PyTuple>) -> PyResult<E>,
) -> PyResult<Vec<E>> {
    let limit = bounded("max_operations", max_operations, MAX_BATCH)?;
    if !input.is_exact_instance_of::<PyList>() && !input.is_exact_instance_of::<PyTuple>() {
        return Err(PyTypeError::new_err("expected a list or tuple of edits"));
    }
    let count = input.len()?;
    if count > limit {
        return Err(error::domain(Error::LimitExceeded {
            resource: Resource::BatchOperations,
            limit,
            required: count as u128,
        }));
    }
    (0..count)
        .map(|i| {
            let row = input.get_item(i)?;
            let row = row.cast_exact::<PyTuple>()?;
            if !(1..=2).contains(&row.len()) {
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
