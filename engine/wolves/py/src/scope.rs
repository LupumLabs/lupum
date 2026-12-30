//! Classes over `wolves::scope`. A path and a scope are a `str`.

use pyo3::{create_exception, prelude::*, types::PyTuple};
use wolves::{
    PrincipalId,
    scope::{self as kernel, LeaseError, MAX_LEASE_SCOPES, PathScope, ScopeError, ScopePath},
};

use crate::{
    class,
    convert::{Arg, Argument, Checked, MAX_JSON_BYTES, Many, from_json, text, tuple},
    error::{Coded, WolvesError, coded, refused},
};

impl Coded for ScopeError {
    fn code(&self) -> &'static str {
        match self {
            Self::Empty => "empty",
            Self::TooLong { .. } => "too_long",
            Self::TooManySegments => "too_many_segments",
            Self::EmptySegment { .. } => "empty_segment",
            Self::DotSegment { .. } => "dot_segment",
            Self::InvalidByte { .. } => "invalid_character",
            Self::SegmentTooLong { .. } => "segment_too_long",
            Self::TrailingDotOrSpace { .. } => "trailing_dot_or_space",
            Self::TooManyScopes => "too_many",
            // The kernel may get more reasons.
            _ => "refused",
        }
    }
}

create_exception!(
    wolves.scope,
    LeaseConflict,
    WolvesError,
    "Another holder has a scope that overlaps: `held` by `holder` against `requested`."
);

/// Bytes that the JSON of a full table never exceeds (17 MiB).
const MAX_TABLE_JSON_BYTES: usize = 17 * 1024 * 1024;

name!(ScopePath, kernel::MAX_SCOPE_PATH_BYTES);

impl Argument for PathScope {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        Self::parse(text(object, kernel::MAX_SCOPE_PATH_BYTES)?).checked()
    }
}

value! {
    /// Set of scopes. It holds none that another one covers. "/" is everything.
    hash ScopeSet(kernel::ScopeSet) in "wolves.scope";

    #[new]
    #[pyo3(signature = (scopes = Arg(Many::default())))]
    fn new(scopes: Arg<Many<PathScope, MAX_LEASE_SCOPES>>) -> PyResult<Self> {
        kernel::ScopeSet::new(scopes.0.0).checked().map(Self)
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn scopes<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.as_slice().iter().map(PathScope::as_str))
    }

    /// Whether one of the scopes covers `path`. Letter case counts.
    fn covers(&self, path: Arg<ScopePath>) -> bool {
        self.0.covers(&path.0)
    }

    /// Whether writers in the two sets could collide. The case of ASCII letters is ignored.
    fn overlaps(&self, other: Arg<Py<ScopeSet>>) -> bool {
        self.0.overlaps(&other.0.get().0)
    }

    /// The set that covers what both cover.
    fn attenuate(&self, other: Arg<Py<ScopeSet>>) -> PyResult<Self> {
        self.0.attenuate(&other.0.get().0).checked().map(Self)
    }
}

value! {
    /// Right of one holder to write in some scopes.
    hash WriteLease(kernel::WriteLease) in "wolves.scope";

    #[new]
    fn new(holder: Arg<PrincipalId>, scopes: Arg<kernel::ScopeSet>) -> Self {
        Self(kernel::WriteLease::new(holder.0, scopes.0))
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn holder(&self) -> &str {
        self.0.holder().as_str()
    }

    #[getter]
    fn scopes(&self) -> ScopeSet {
        self.0.scopes().clone().into()
    }

    /// Whether one of the scopes covers `path`. Letter case counts. Whether the lease is in force, is
    /// for `LeaseTable.permits`.
    fn covers(&self, path: Arg<ScopePath>) -> bool {
        self.0.covers(&path.0)
    }

    /// Whether writers under the two leases could collide, whoever holds them. The case of ASCII
    /// letters is ignored.
    fn overlaps(&self, other: Arg<Py<WriteLease>>) -> bool {
        self.0.overlaps(&other.0.get().0)
    }

    /// What both leases permit, for the holder of `narrower`.
    fn attenuate(&self, narrower: Arg<Py<WriteLease>>) -> PyResult<Self> {
        self.0.attenuate(&narrower.0.get().0).checked().map(Self)
    }
}

/// Leases in force, of which no two holders overlap. It has an identity and no copy.
#[pyclass(module = "wolves.scope")]
pub(crate) struct LeaseTable(kernel::LeaseTable);

#[pymethods]
impl LeaseTable {
    #[new]
    fn new() -> Self {
        Self(kernel::LeaseTable::new())
    }

    /// Decode at most 17825792 bytes, which is more than a full table has. Leases that could not all be
    /// granted are refused.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_TABLE_JSON_BYTES).map(Self)
    }

    /// Put `lease` in place of what its holder had, and return that. If it overlaps the lease of
    /// another holder, raise `LeaseConflict` and change nothing. If it overlaps none, a table of 256
    /// holders still refuses another with a `WolvesError`, whose code is `table_full`.
    fn grant(
        &mut self,
        py: Python<'_>,
        lease: Arg<kernel::WriteLease>,
    ) -> PyResult<Option<WriteLease>> {
        match self.0.grant(lease.0) {
            Ok(replaced) => Ok(replaced.map(WriteLease)),
            Err(LeaseError::Conflict(conflict)) => Err(conflicting(py, &conflict)?),
            Err(full @ LeaseError::TableFull) => Err(refused("table_full", full)),
            // The kernel may get more reasons.
            Err(other) => Err(refused("refused", other)),
        }
    }

    /// Remove and return the lease of `holder`.
    fn release(&mut self, holder: Arg<PrincipalId>) -> Option<WriteLease> {
        self.0.release(&holder.0).map(WriteLease)
    }

    /// Whether `principal` holds a lease that covers `path`.
    fn permits(&self, principal: Arg<PrincipalId>, path: Arg<ScopePath>) -> bool {
        self.0.permits(&principal.0, &path.0)
    }

    /// The leases, by holder.
    #[getter]
    fn leases<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let lease = |(holder, scopes): (&PrincipalId, &kernel::ScopeSet)| {
            WriteLease(kernel::WriteLease::new(holder.clone(), scopes.clone()))
        };
        tuple(py, self.0.iter().map(lease))
    }

    fn to_json(&self) -> PyResult<String> {
        class::json(&self.0)
    }

    fn __repr__(&self) -> String {
        format!("LeaseTable({} leases)", self.0.len())
    }
}

fn conflicting(py: Python<'_>, conflict: &kernel::LeaseConflict) -> PyResult<PyErr> {
    let error = coded(
        LeaseConflict::new_err(conflict.to_string()),
        "lease_conflict",
    );
    let value = error.value(py);
    value.setattr("holder", conflict.holder().as_str())?;
    value.setattr("held", conflict.held().as_str())?;
    value.setattr("requested", conflict.requested().as_str())?;
    Ok(error)
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("LeaseConflict", m.py().get_type::<LeaseConflict>())?;
    m.add_class::<ScopeSet>()?;
    m.add_class::<WriteLease>()?;
    m.add_class::<LeaseTable>()
}
