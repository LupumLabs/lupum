//! Classes over `wolves::spoor`. A source is an `int`, and a set of sources a `frozenset`.

use pyo3::{create_exception, prelude::*, types::PyFrozenSet};
use wolves::{self as kernel, MAX_SOURCES, SourceId, SourceSet};

use crate::{
    capability::DataClassification,
    class::kind,
    convert::{Arg, Argument, Many, number, tuple},
    error::{WolvesError, coded},
};

create_exception!(
    wolves,
    FlowDenied,
    WolvesError,
    "A clearance does not admit a label. `violations` lists every reason."
);

impl Argument for SourceId {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        number(object, Self::new, 0, MAX_SOURCES - 1)
    }
}

impl Argument for SourceSet {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        let sources = Many::<SourceId, MAX_SOURCES>::read(object)?.0;
        Ok(sources.into_iter().fold(Self::EMPTY, Self::with))
    }
}

choice! {
    /// Whether an adversary may have authored the content.
    Integrity(kernel::Integrity) in "wolves" {
        Untrusted = "untrusted",
        Trusted = "trusted",
    }
}

choice! {
    /// Whether a sink is inside the trust boundary. An external one gets less data. This is no
    /// permission to send there, which is `Capability.DATA_EGRESS`.
    Reach(kernel::Reach) in "wolves" {
        Local = "local",
        External = "external",
    }
}

pub(crate) fn indexes(py: Python<'_>, set: SourceSet) -> PyResult<Bound<'_, PyFrozenSet>> {
    PyFrozenSet::new(py, set.iter().map(SourceId::index))
}

value! {
    /// Label of what was read: how confidential, whether trusted, and from which sources.
    hash Spoor(kernel::Spoor) in "wolves";

    #[new]
    #[pyo3(signature = (confidentiality, integrity, sources = Arg(SourceSet::EMPTY)))]
    fn new(
        confidentiality: Arg<kernel::DataClassification>,
        integrity: Arg<kernel::Integrity>,
        sources: Arg<SourceSet>,
    ) -> Self {
        Self(kernel::Spoor::new(confidentiality.0, integrity.0, sources.0))
    }

    /// The label of a session that has read nothing.
    #[classattr]
    #[pyo3(name = "PRISTINE")]
    fn pristine() -> Self {
        Self(kernel::Spoor::PRISTINE)
    }

    /// The highest label, for evidence that cannot be read or trusted.
    #[classattr]
    #[pyo3(name = "TOP")]
    fn top() -> Self {
        Self(kernel::Spoor::TOP)
    }

    #[getter]
    fn confidentiality(&self) -> DataClassification {
        self.0.confidentiality().into()
    }

    #[getter]
    fn integrity(&self) -> Integrity {
        self.0.integrity().into()
    }

    #[getter]
    fn sources<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyFrozenSet>> {
        indexes(py, self.0.sources())
    }

    /// The least label above both.
    fn join(&self, other: Arg<kernel::Spoor>) -> Self {
        Self(self.0.join(other.0))
    }

    /// Whether `other` is at or above this label.
    fn flows_to(&self, other: Arg<kernel::Spoor>) -> bool {
        self.0.flows_to(other.0)
    }
}

value! {
    /// Label of a trail before and after it was raised.
    hash Rise(kernel::Rise) in "wolves";

    #[getter]
    fn before(&self) -> Spoor {
        Spoor(self.0.before())
    }

    #[getter]
    fn after(&self) -> Spoor {
        Spoor(self.0.after())
    }

    #[getter]
    fn changed(&self) -> bool {
        self.0.changed()
    }
}

/// Label of a session, which only rises. It has an identity and no copy.
#[pyclass(module = "wolves")]
pub(crate) struct Trail(pub(crate) kernel::Trail);

#[pymethods]
impl Trail {
    /// Start at `floor`.
    #[new]
    fn new(floor: Arg<kernel::Spoor>) -> Self {
        Self(kernel::Trail::new(floor.0))
    }

    #[getter]
    fn current(&self) -> Spoor {
        Spoor(self.0.current())
    }

    /// Join `spoor` to the label.
    fn raise_(&mut self, spoor: Arg<kernel::Spoor>) -> Rise {
        Rise(self.0.raise(spoor.0))
    }

    /// Hand out the right to raise this trail, without the trail itself.
    fn raiser(slf: Py<Self>) -> Raiser {
        Raiser(slf)
    }

    fn __repr__(&self) -> PyResult<String> {
        Ok(format!("Trail({})", crate::class::json(&self.0.current())?))
    }
}

/// Right to raise one trail.
#[pyclass(frozen, module = "wolves")]
pub(crate) struct Raiser(Py<Trail>);

#[pymethods]
impl Raiser {
    #[getter]
    fn current(&self, py: Python<'_>) -> PyResult<Spoor> {
        Ok(self.0.try_borrow(py)?.current())
    }

    /// Join `spoor` to the label of the trail.
    fn raise_(&self, py: Python<'_>, spoor: Arg<kernel::Spoor>) -> PyResult<Rise> {
        Ok(self.0.try_borrow_mut(py)?.raise_(spoor))
    }
}

value! {
    /// What a sink accepts.
    hash Clearance(kernel::Clearance) in "wolves";

    #[new]
    fn new(
        max_confidentiality: Arg<kernel::DataClassification>,
        min_integrity: Arg<kernel::Integrity>,
        barred_sources: Arg<SourceSet>,
        reach: Arg<kernel::Reach>,
    ) -> Self {
        Self(kernel::Clearance::new(
            max_confidentiality.0,
            min_integrity.0,
            barred_sources.0,
            reach.0,
        ))
    }

    /// The clearance that is within every other.
    #[classattr]
    #[pyo3(name = "STRICTEST")]
    fn strictest() -> Self {
        Self(kernel::Clearance::STRICTEST)
    }

    #[getter]
    fn max_confidentiality(&self) -> DataClassification {
        self.0.max_confidentiality().into()
    }

    #[getter]
    fn min_integrity(&self) -> Integrity {
        self.0.min_integrity().into()
    }

    #[getter]
    fn barred_sources<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyFrozenSet>> {
        indexes(py, self.0.barred_sources())
    }

    #[getter]
    fn reach(&self) -> Reach {
        self.0.reach().into()
    }

    /// The highest label that is admitted.
    #[getter]
    fn ceiling(&self) -> Spoor {
        Spoor(self.0.ceiling())
    }

    /// The strictest of both on every bound.
    fn attenuate(&self, other: Arg<kernel::Clearance>) -> Self {
        Self(self.0.attenuate(other.0))
    }

    /// Return if the sink accepts `spoor`, and raise `FlowDenied` if not.
    fn admit(&self, py: Python<'_>, spoor: Arg<kernel::Spoor>) -> PyResult<()> {
        self.0.admit(spoor.0).or_else(|denial| {
            let violations = denial.violations().map(FlowViolation);
            Err(denied(py, denial.to_string(), violations)?)
        })
    }
}

pub(crate) fn denied<'py, V: IntoPyObject<'py>>(
    py: Python<'py>,
    message: String,
    violations: impl Iterator<Item = V>,
) -> PyResult<PyErr> {
    let error = coded(FlowDenied::new_err(message), "flow_denied");
    let violations = tuple(py, violations)?;
    error.value(py).setattr("violations", violations)?;
    Ok(error)
}

value! {
    /// One bound of a clearance that a label exceeds.
    hash FlowViolation(kernel::FlowViolation) in "wolves";

    #[getter]
    fn kind(&self) -> PyResult<String> {
        kind(&self.0)
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("FlowDenied", m.py().get_type::<FlowDenied>())?;
    m.add_class::<Integrity>()?;
    m.add_class::<Reach>()?;
    m.add_class::<Spoor>()?;
    m.add_class::<Rise>()?;
    m.add_class::<Trail>()?;
    m.add_class::<Raiser>()?;
    m.add_class::<Clearance>()?;
    m.add_class::<FlowViolation>()
}
