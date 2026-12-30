//! What any frame says it is.

use pyo3::{prelude::*, types::PyAny};

use crate::{collections::Scope, convert, error};

/// What a frame says it is, as `peek` reads it.
#[pyclass(module = "rhapsode", frozen, eq, hash, get_all)]
#[derive(PartialEq, Eq, Hash)]
struct Header {
    family: &'static str,
    kind: &'static str,
    scope: Scope,
}

#[pymethods]
impl Header {
    fn __repr__(&self) -> String {
        let (family, kind, scope) = (self.family, self.kind, self.scope.__repr__());
        format!("Header(family='{family}', kind='{kind}', scope={scope})")
    }
}

/// Read what a frame says it is, to find the replica that it is for. Nothing is verified.
///
/// A text has no domain or generation. Its scope has 0 for both, so route by ``family`` first.
#[pyfunction]
fn peek(frame: &Bound<'_, PyAny>) -> PyResult<Header> {
    let header = rhapsode::peek(convert::bytes(frame, usize::MAX)?).map_err(error::frame)?;
    Ok(Header {
        family: header.family.name(),
        kind: header.kind.name(),
        scope: header.scope.into(),
    })
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Header>()?;
    m.add_function(wrap_pyfunction!(peek, m)?)
}
