//! Classes over `wolves_stack::stack`. A package and a domain are a `str`.

use pyo3::{prelude::*, types::PyTuple};
use wolves::PrincipalId;
use wolves_stack::{
    date::{self, CalendarDate},
    stack::{
        self as kernel, CapabilityDomain, ExceptionSubject, MAX_DEPENDENCIES, MAX_EXCEPTIONS,
        MAX_OWNERS, MAX_PACKAGES, PackageName, StackError,
    },
};

use crate::{
    assessment::{Assessment, Finding, Severity},
    class::kind,
    convert::{Arg, Argument, Checked, MAX_JSON_BYTES, Many, each, from_json, tuple},
    date::DateWindow,
    error::{Coded, refuse},
};

impl Coded for StackError {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidPackageName { .. } => "invalid_package_name",
            Self::InvalidDomain { .. } => "invalid_domain",
            Self::DuplicatePackage { .. } => "duplicate_package",
            Self::TooManyPackages
            | Self::TooManyDependencies
            | Self::TooManyOwners
            | Self::TooManyExceptions => "too_many",
        }
    }
}

name!(PackageName, kernel::MAX_PACKAGE_NAME_BYTES);
name!(CapabilityDomain, kernel::MAX_DOMAIN_BYTES);

choice! {
    /// What a license asks of the packages that build on it.
    LicenseClass(kernel::LicenseClass) in "wolves.stack" {
        Permissive = "permissive",
        WeakCopyleft = "weak_copyleft",
        StrongCopyleft = "strong_copyleft",
        NetworkCopyleft = "network_copyleft",
        Proprietary = "proprietary",
        Unknown = "unknown",
    }

    /// Whether a package of this class may depend on one of class `dependency`.
    fn may_depend_on(&self, dependency: Arg<kernel::LicenseClass>) -> bool {
        kernel::LicenseClass::from(*self).may_depend_on(dependency.0)
    }
}

value! {
    /// One package, its license, and what it depends on.
    PackageEntry(kernel::PackageEntry) in "wolves.stack";

    #[new]
    #[pyo3(signature = (name, license, dependencies = Arg(Many::default())))]
    fn new(
        name: Arg<PackageName>,
        license: Arg<kernel::LicenseClass>,
        dependencies: Arg<Many<PackageName, MAX_PACKAGES>>,
    ) -> PyResult<Self> {
        kernel::PackageEntry::new(name.0, license.0, dependencies.0.0).checked().map(Self)
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn name(&self) -> &str {
        self.0.name().as_str()
    }

    #[getter]
    fn license(&self) -> LicenseClass {
        self.0.license().into()
    }

    #[getter]
    fn dependencies<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.dependencies().iter().map(PackageName::as_str))
    }
}

value! {
    /// Statement that a package owns a domain.
    hash OwnershipEntry(kernel::OwnershipEntry) in "wolves.stack";

    #[new]
    fn new(domain: Arg<CapabilityDomain>, owner: Arg<PackageName>) -> Self {
        Self(kernel::OwnershipEntry::new(domain.0, owner.0))
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn domain(&self) -> &str {
        self.0.domain().as_str()
    }

    #[getter]
    fn owner(&self) -> &str {
        self.0.owner().as_str()
    }
}

value! {
    /// Decision of an approver to accept one subject for a window of days.
    hash ExceptionEntry(kernel::ExceptionEntry) in "wolves.stack";

    /// Accept one dependency whose license the table refuses.
    #[staticmethod]
    #[pyo3(signature = (dependent, dependency, *, window, approver))]
    fn license(
        dependent: Arg<PackageName>,
        dependency: Arg<PackageName>,
        window: Arg<date::DateWindow>,
        approver: Arg<PrincipalId>,
    ) -> Self {
        let subject = ExceptionSubject::License {
            dependent: dependent.0,
            dependency: dependency.0,
        };
        Self(kernel::ExceptionEntry::new(subject, window.0, approver.0))
    }

    /// Accept one owner of a domain beyond the first.
    #[staticmethod]
    #[pyo3(signature = (domain, owner, *, window, approver))]
    fn ownership(
        domain: Arg<CapabilityDomain>,
        owner: Arg<PackageName>,
        window: Arg<date::DateWindow>,
        approver: Arg<PrincipalId>,
    ) -> Self {
        let subject = ExceptionSubject::Ownership {
            domain: domain.0,
            owner: owner.0,
        };
        Self(kernel::ExceptionEntry::new(subject, window.0, approver.0))
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn kind(&self) -> &'static str {
        match self.0.subject() {
            ExceptionSubject::License { .. } => "license",
            ExceptionSubject::Ownership { .. } => "ownership",
        }
    }

    /// The two names it was made with.
    #[getter]
    fn subject(&self) -> (&str, &str) {
        match self.0.subject() {
            ExceptionSubject::License { dependent, dependency } => {
                (dependent.as_str(), dependency.as_str())
            }
            ExceptionSubject::Ownership { domain, owner } => (domain.as_str(), owner.as_str()),
        }
    }

    #[getter]
    fn window(&self) -> DateWindow {
        self.0.window().into()
    }

    #[getter]
    fn approver(&self) -> &str {
        self.0.approver().as_str()
    }
}

/// Packages with at most `MAX_DEPENDENCIES` in all. They are counted one by one, so an iterable is
/// not read past the package that is too much.
struct Packages(Vec<Py<PackageEntry>>);

impl Argument for Packages {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        let mut dependencies = 0;
        let count = |item: &Bound<'_, PyAny>| {
            let package = Py::<PackageEntry>::read(item)?;
            dependencies += package.get().0.dependencies().len();
            if dependencies > MAX_DEPENDENCIES {
                return Err(refuse(StackError::TooManyDependencies));
            }
            Ok(package)
        };
        each(object, MAX_PACKAGES, count).map(Self)
    }
}

value! {
    /// Packages, owners, and exceptions as the caller declares them.
    StackLedger(kernel::StackLedger) in "wolves.stack";

    #[new]
    #[pyo3(signature = (
        packages,
        *,
        ownership = Arg(Many::default()),
        exceptions = Arg(Many::default()),
    ))]
    fn new(
        packages: Arg<Packages>,
        ownership: Arg<Many<kernel::OwnershipEntry, MAX_OWNERS>>,
        exceptions: Arg<Many<kernel::ExceptionEntry, MAX_EXCEPTIONS>>,
    ) -> PyResult<Self> {
        let packages = packages.0.0.iter().map(|package| package.get().0.clone());
        kernel::StackLedger::new(packages, ownership.0.0, exceptions.0.0).checked().map(Self)
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    /// The packages, by name.
    #[getter]
    fn packages<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.packages().iter().cloned().map(PackageEntry))
    }

    /// The ownership entries, by domain and then owner.
    #[getter]
    fn ownership<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.ownership().iter().cloned().map(OwnershipEntry))
    }

    #[getter]
    fn exceptions<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.exceptions().iter().cloned().map(ExceptionEntry))
    }

    /// List every broken invariant on the day `today`, the most severe first.
    fn audit<'py>(&self, py: Python<'py>, today: Arg<CalendarDate>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.audit(today.0).into_iter().map(StackFinding))
    }

    /// State the audit as an `Assessment`, for a gate. If there are more than 1024 findings, it keeps
    /// the first of them and is incomplete, so no gate passes it.
    fn assess(&self, today: Arg<CalendarDate>) -> Assessment {
        self.0.assess(today.0).into()
    }
}

value! {
    /// Broken invariant of a ledger.
    hash StackFinding(kernel::StackFinding) in "wolves.stack";

    #[getter]
    fn kind(&self) -> PyResult<String> {
        kind(&self.0)
    }

    #[getter]
    fn rule(&self) -> &'static str {
        self.0.rule()
    }

    #[getter]
    fn severity(&self) -> Severity {
        self.0.severity().into()
    }

    fn to_finding(&self) -> Finding {
        self.0.to_finding().into()
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }
}

/// Summarize `ledger` on the day `today` in at most 4096 bytes of ASCII, the most urgent first.
#[pyfunction]
fn render_brief(ledger: Arg<Py<StackLedger>>, today: Arg<CalendarDate>) -> String {
    kernel::render_brief(&ledger.0.get().0, today.0)
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<LicenseClass>()?;
    m.add_class::<PackageEntry>()?;
    m.add_class::<OwnershipEntry>()?;
    m.add_class::<ExceptionEntry>()?;
    m.add_class::<StackLedger>()?;
    m.add_class::<StackFinding>()?;
    m.add_function(wrap_pyfunction!(render_brief, m)?)
}
