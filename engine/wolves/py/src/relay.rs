//! Classes over `wolves::relay`. An axis is the `str` that names it.

use pyo3::{create_exception, prelude::*, types::PyTuple};
use wolves::{
    lineage,
    relay::{self as kernel, Axis, MAX_RELAY_BYTES, RelayError},
    scope,
};

use crate::{
    capability::PolicyGrant,
    class::json,
    convert::{Arg, from_json, tuple},
    error::{Coded, WolvesError, coded, refuse},
    lineage::{Clearance, Lineage, Trail},
    scope::{ScopeSet, WriteLease},
};

create_exception!(
    wolves.relay,
    RelayRefused,
    WolvesError,
    "A claim was not admitted. `axes` lists where it exceeds its parent, if that is why."
);

impl Coded for RelayError {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidGrant(error) => error.code(),
            Self::TooManyTools | Self::TooManySources | Self::TooManyScopes => "too_many",
            Self::WrongIssuer => "wrong_issuer",
            Self::Exceeds { .. } => "exceeds_parent",
            // The kernel may get more reasons.
            _ => "refused",
        }
    }

    fn message(&self) -> String {
        match self {
            Self::InvalidGrant(error) => error.message(),
            _ => self.to_string(),
        }
    }
}

value! {
    /// Everything that limits one principal, who is the principal of the grant.
    unwritten Bounds(kernel::Bounds) in "wolves.relay";

    /// The clearance bars at most 127 sources by name. A floor that names more than that is one of every source.
    #[new]
    #[pyo3(signature = (grant, *, writes, clearance, floor))]
    fn new(
        grant: Arg<wolves::PolicyGrant>,
        writes: Arg<scope::ScopeSet>,
        clearance: Arg<lineage::Clearance>,
        floor: Arg<lineage::Lineage>,
    ) -> PyResult<Self> {
        kernel::Bounds::new(grant.0, writes.0, clearance.0, floor.0)
            .map(Self)
            .map_err(refuse)
    }

    #[getter]
    fn principal(&self) -> &str {
        self.0.principal().as_str()
    }

    #[getter]
    fn grant(&self) -> PolicyGrant {
        self.0.grant().clone().into()
    }

    /// Where the principal may write.
    #[getter]
    fn writes(&self) -> ScopeSet {
        self.0.writes().clone().into()
    }

    /// The clearance of the principal's sinks.
    #[getter]
    fn clearance(&self) -> Clearance {
        self.0.clearance().clone().into()
    }

    /// The lineage that the principal's trail starts from.
    #[getter]
    fn floor(&self) -> Lineage {
        self.0.floor().clone().into()
    }

    /// The principal's write scopes, for a `LeaseTable`.
    fn write_lease(&self) -> WriteLease {
        self.0.write_lease().into()
    }

    /// The meet on every axis, for the principal of `narrower`. If both together name more than 127 sources in
    /// the floor, or bar more, that is every source.
    fn attenuate(&self, narrower: Arg<Py<Bounds>>) -> PyResult<Self> {
        self.0.attenuate(&narrower.0.get().0).map(Self).map_err(refuse)
    }

    /// The axes on which this is not within `outer`.
    fn excess_over<'py>(
        &self,
        py: Python<'py>,
        outer: Arg<Py<Bounds>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.excess_over(&outer.0.get().0).map(Axis::as_str))
    }

    /// Whether this is within `outer` on every axis, whoever the principals are.
    fn is_within(&self, outer: Arg<Py<Bounds>>) -> bool {
        self.0.is_within(&outer.0.get().0)
    }

    fn to_json(&self) -> PyResult<String> {
        json(&self.0)
    }

    fn __repr__(&self) -> String {
        format!("Bounds(principal={})", self.0.principal())
    }
}

value! {
    /// Bounds that an issuer passed to a principal.
    unwritten Relay(kernel::Relay) in "wolves.relay";

    /// Start a chain from bounds that the caller itself trusts.
    #[staticmethod]
    fn root(bounds: Arg<kernel::Bounds>) -> Self {
        Self(kernel::Relay::root(bounds.0))
    }

    /// Pass the meet of these bounds and `request` to the principal of `request`. `trail` is the
    /// live one of the delegator's session, and what that has read joins the floor.
    fn delegate(
        &self,
        py: Python<'_>,
        trail: Arg<Py<Trail>>,
        request: Arg<Py<Bounds>>,
    ) -> PyResult<Self> {
        let trail = trail.0.try_borrow(py)?;
        self.0.delegate(&trail.0, &request.0.get().0).map(Self).map_err(refuse)
    }

    #[getter]
    fn issuer(&self) -> &str {
        self.0.issuer().as_str()
    }

    #[getter]
    fn bounds(&self) -> Bounds {
        self.0.bounds().clone().into()
    }

    /// Start the principal's trail at the floor. Keep it for the whole session, because each call starts
    /// another one, which knows nothing of what was read since.
    fn start_trail(&self) -> Trail {
        Trail(self.0.start_trail())
    }

    /// What to send to the process of the principal, which reads it by `RelayClaim.from_json`.
    fn to_json(&self) -> PyResult<String> {
        json(&self.0.claim())
    }

    fn __repr__(&self) -> String {
        format!("Relay(issuer={}, principal={})", self.0.issuer(), self.0.bounds().principal())
    }
}

/// Relay as a peer states it. It carries no authority until a parent admits it. Who the peer is, is
/// for the caller to authenticate.
#[pyclass(frozen, module = "wolves.relay")]
pub(crate) struct RelayClaim(kernel::RelayClaim);

#[pymethods]
impl RelayClaim {
    /// Decode a claim of at most 131072 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_RELAY_BYTES).map(Self)
    }

    /// Who claims to have issued the relay, which tells which parent to use.
    #[getter]
    fn issuer(&self) -> &str {
        self.0.issuer().as_str()
    }

    #[getter]
    fn principal(&self) -> &str {
        self.0.principal().as_str()
    }

    fn to_json(&self) -> PyResult<String> {
        json(&self.0)
    }

    /// Turn the claim into a `Relay` if `parent` could have delegated it, and raise `RelayRefused`
    /// if not. `trail` is the live one of the parent's principal, and joins the floor.
    fn admit(
        &self,
        py: Python<'_>,
        parent: Arg<Py<Relay>>,
        trail: Arg<Py<Trail>>,
    ) -> PyResult<Relay> {
        let trail = trail.0.try_borrow(py)?;
        self.0
            .clone()
            .admit(&parent.0.get().0, &trail.0)
            .map(Relay)
            .map_err(|refusal| admission(py, &refusal))
    }

    fn __repr__(&self) -> String {
        let (issuer, principal) = (self.0.issuer(), self.0.principal());
        format!("RelayClaim(issuer={issuer}, principal={principal})")
    }
}

fn admission(py: Python<'_>, refusal: &RelayError) -> PyErr {
    let error = coded(RelayRefused::new_err(refusal.message()), refusal.code());
    let axes = match refusal {
        RelayError::Exceeds { axes } => &axes[..],
        _ => &[],
    };
    let axes = tuple(py, axes.iter().map(|axis| axis.as_str()));
    match axes.and_then(|axes| error.value(py).setattr("axes", axes)) {
        Ok(()) => error,
        Err(error) => error,
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("RelayRefused", m.py().get_type::<RelayRefused>())?;
    m.add_class::<Bounds>()?;
    m.add_class::<Relay>()?;
    m.add_class::<RelayClaim>()
}
