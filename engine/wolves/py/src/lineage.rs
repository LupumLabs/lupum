//! Classes over `wolves::lineage`. The name of a source is a `str`.

use pyo3::{
    prelude::*,
    types::{PyFrozenSet, PyTuple},
};
use wolves::{
    SourceId,
    lineage::{
        self as kernel, LineageError, MAX_LINEAGE_SOURCES, MAX_REGISTRY_SOURCES,
        MAX_SOURCE_NAME_BYTES, SourceName, Sources,
    },
    relay::MAX_RELAY_BYTES,
};

use crate::{
    capability::DataClassification,
    class::{json, kind},
    convert::{Arg, Argument, Checked, Many, from_json, tuple},
    error::Coded,
    spoor::{Integrity, Reach, Spoor, denied, indexes},
};

mod parcel;
pub(crate) use parcel::Parcel;

impl Coded for LineageError {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyName => "empty",
            Self::NameTooLong { .. } => "too_long",
            Self::InvalidNameByte { .. } => "invalid_character",
            Self::TooManySources | Self::TooManyNames => "too_many",
            Self::UnknownSource { .. } => "unknown_source",
            // The kernel may get more reasons.
            _ => "refused",
        }
    }
}

name!(SourceName, MAX_SOURCE_NAME_BYTES);

/// An iterable of names, or `None` for every source.
impl Argument for Sources {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        if object.is_none() {
            return Ok(Self::ALL);
        }
        let names = Many::<SourceName, MAX_LINEAGE_SOURCES>::read(object)?;
        Self::new(names.0).checked()
    }
}

/// The names in order, or `None` for every source.
fn names<'py>(py: Python<'py>, sources: &Sources) -> PyResult<Option<Bound<'py, PyTuple>>> {
    let names = sources.names();
    names
        .map(|names| tuple(py, names.iter().map(SourceName::as_str)))
        .transpose()
}

value! {
    /// What a value descends from: how confidential it is, whether to trust it, and its sources by name.
    hash Lineage(kernel::Lineage) in "wolves.lineage";

    /// At most 512 sources, repeats included, or `None` for every source.
    #[new]
    #[pyo3(signature = (confidentiality, integrity, sources = Arg(Sources::EMPTY)))]
    fn new(
        confidentiality: Arg<wolves::DataClassification>,
        integrity: Arg<wolves::Integrity>,
        sources: Arg<Sources>,
    ) -> Self {
        Self(kernel::Lineage::new(confidentiality.0, integrity.0, sources.0))
    }

    /// Decode at most 131072 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_RELAY_BYTES).map(Self)
    }

    /// The lowest lineage: public, trusted, no sources.
    #[classattr]
    #[pyo3(name = "PRISTINE")]
    fn pristine() -> Self {
        Self(kernel::Lineage::PRISTINE)
    }

    /// The highest lineage: restricted, untrusted, every source.
    #[classattr]
    #[pyo3(name = "TOP")]
    fn top() -> Self {
        Self(kernel::Lineage::TOP)
    }

    #[getter]
    fn confidentiality(&self) -> DataClassification {
        self.0.confidentiality().into()
    }

    #[getter]
    fn integrity(&self) -> Integrity {
        self.0.integrity().into()
    }

    /// The names in order, or `None` for every source.
    #[getter]
    fn sources<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyTuple>>> {
        names(py, self.0.sources())
    }

    /// The least lineage above both. It has every source if the names of both are more than 512.
    fn join(&self, other: Arg<Py<Lineage>>) -> Self {
        Self(self.0.join(&other.0.get().0))
    }

    /// Whether `other` is at or above this lineage.
    fn flows_to(&self, other: Arg<Py<Lineage>>) -> bool {
        self.0.flows_to(&other.0.get().0)
    }
}

value! {
    /// What a sink accepts, with the sources that it bars by name. `wolves.Clearance` is the one by number.
    hash Clearance(kernel::Clearance) in "wolves.lineage";

    /// At most 512 barred sources, repeats included, or `None` to bar every source.
    #[new]
    fn new(
        max_confidentiality: Arg<wolves::DataClassification>,
        min_integrity: Arg<wolves::Integrity>,
        barred_sources: Arg<Sources>,
        reach: Arg<wolves::Reach>,
    ) -> Self {
        Self(kernel::Clearance::new(
            max_confidentiality.0,
            min_integrity.0,
            barred_sources.0,
            reach.0,
        ))
    }

    /// Decode at most 131072 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_RELAY_BYTES).map(Self)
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

    /// The names in order, or `None` for every source.
    #[getter]
    fn barred_sources<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyTuple>>> {
        names(py, self.0.barred_sources())
    }

    #[getter]
    fn reach(&self) -> Reach {
        self.0.reach().into()
    }

    /// The strictest of both on every bound. It bars every source if both bar more than 512.
    fn attenuate(&self, other: Arg<Py<Clearance>>) -> Self {
        Self(self.0.attenuate(&other.0.get().0))
    }

    /// Return if the sink accepts `lineage`, and raise `FlowDenied` if not.
    fn admit(&self, py: Python<'_>, lineage: Arg<Py<Lineage>>) -> PyResult<()> {
        self.0.admit(&lineage.0.get().0).or_else(|denial| {
            let violations = denial.violations().map(FlowViolation);
            Err(denied(py, denial.to_string(), violations)?)
        })
    }
}

value! {
    /// One bound of a clearance that a lineage exceeds. `to_json` names the barred sources that the lineage
    /// has. `str` and `repr` only count them, because a peer may have chosen the names.
    unwritten FlowViolation(kernel::FlowViolation) in "wolves.lineage";

    #[getter]
    fn kind(&self) -> PyResult<String> {
        kind(&self.0)
    }

    fn to_json(&self) -> PyResult<String> {
        json(&self.0)
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.0)
    }
}

/// Lineage of a session, which only rises. It has an identity and no copy. `wolves.Trail` is the one by number.
#[pyclass(module = "wolves.lineage")]
pub(crate) struct Trail(pub(crate) kernel::Trail);

#[pymethods]
impl Trail {
    /// Start at `floor`.
    #[new]
    fn new(floor: Arg<kernel::Lineage>) -> Self {
        Self(kernel::Trail::new(floor.0))
    }

    #[getter]
    fn current(&self) -> Lineage {
        Lineage(self.0.current().clone())
    }

    /// Join `lineage` to the lineage of the trail. Return the one from before, or `None` if nothing changed.
    fn raise_(&mut self, lineage: Arg<Py<Lineage>>) -> Option<Lineage> {
        self.0.raise(&lineage.0.get().0).map(Lineage)
    }

    fn __repr__(&self) -> PyResult<String> {
        Ok(format!("Trail({})", json(self.0.current())?))
    }
}

/// The sources that one host knows, each with a number that means something only within its registry.
/// It has an identity and no copy.
#[pyclass(module = "wolves.lineage")]
pub(crate) struct SourceRegistry(pub(crate) kernel::SourceRegistry);

#[pymethods]
impl SourceRegistry {
    /// At most 127 names, repeats included. They are numbered in sorted order.
    #[new]
    #[pyo3(signature = (names = Arg(Many::default())))]
    fn new(names: Arg<Many<SourceName, MAX_REGISTRY_SOURCES>>) -> PyResult<Self> {
        kernel::SourceRegistry::new(names.0.0).checked().map(Self)
    }

    /// Give the next numbers to those of `names` that have none, for a lineage from elsewhere. `resolve`
    /// is then exact for them, and `describe` can say them again. No number changes.
    ///
    /// At most 512 names, repeats included. Return `False` and change nothing if the registry would
    /// have more than 127. That needs no handling, because a lineage with a name that is not registered
    /// rises.
    fn learn(slf: &Bound<'_, Self>, names: &Bound<'_, PyAny>) -> PyResult<bool> {
        // Reading `names` can run any code, also some that uses this registry, so it comes first.
        let names = Many::<SourceName, MAX_LINEAGE_SOURCES>::read(names)?;
        Ok(slf.try_borrow_mut()?.0.learn(&names.0))
    }

    /// The names in the order of their numbers.
    #[getter]
    fn names<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.iter().map(|(_, name)| name.as_str()))
    }

    /// The number of the source called `name`, or `None` if it is not registered.
    fn id(&self, name: Arg<SourceName>) -> Option<u8> {
        self.0.id(name.0.as_str()).map(SourceId::index)
    }

    /// The name of the source numbered `id`, or `None` if it has none.
    fn name(&self, id: Arg<SourceId>) -> Option<&str> {
        self.0.name(id.0).map(SourceName::as_str)
    }

    /// The numbers of `names`, for a `wolves.Clearance` or a `Spoor`. A name that is not registered is
    /// refused.
    fn select<'py>(
        slf: &Bound<'py, Self>,
        names: &Bound<'py, PyAny>,
    ) -> PyResult<Bound<'py, PyFrozenSet>> {
        let names = Many::<SourceName, MAX_REGISTRY_SOURCES>::read(names)?;
        let names = names.0.iter().map(SourceName::as_str);
        let selected = slf.try_borrow()?.0.select(names).checked()?;
        indexes(slf.py(), selected)
    }

    /// The names of `sources` in order, or `None`, which stands for every source, if one has none.
    fn names_of<'py>(
        slf: &Bound<'py, Self>,
        sources: &Bound<'py, PyAny>,
    ) -> PyResult<Option<Bound<'py, PyTuple>>> {
        let sources = wolves::SourceSet::read(sources)?;
        let named = slf.try_borrow()?.0.names_of(sources);
        names(slf.py(), &named)
    }

    /// Name the sources of `spoor`. A number without a name becomes every source.
    fn describe(&self, spoor: Arg<wolves::Spoor>) -> Lineage {
        Lineage(self.0.describe(spoor.0))
    }

    /// Number the sources of `lineage`, to raise a trail with. Names that are not registered become all
    /// the numbers without a name, of which there is always one.
    fn resolve(&self, lineage: Arg<Py<Lineage>>) -> Spoor {
        Spoor(self.0.resolve(&lineage.0.get().0))
    }

    fn __repr__(&self) -> String {
        format!("SourceRegistry({} names)", self.0.iter().len())
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Lineage>()?;
    // Only in here. `wolves.lineage` gives each the name that the class itself has.
    m.add("LineageClearance", m.py().get_type::<Clearance>())?;
    m.add("LineageFlowViolation", m.py().get_type::<FlowViolation>())?;
    m.add("LineageTrail", m.py().get_type::<Trail>())?;
    m.add_class::<Parcel>()?;
    m.add_class::<SourceRegistry>()
}
