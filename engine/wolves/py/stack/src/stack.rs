//! Which package may depend on which, who owns which capability, and who decided otherwise.
//!
//! Invariants:
//! - A [`StackLedger`] is what the host declares. This module reads no manifest and no license text.
//! - What the ledger does not say is a finding: an undeclared name, or a license that is
//!   [`LicenseClass::Unknown`]. It is never taken for permission.
//! - An [`ExceptionEntry`] excuses one edge or one owner, on the days of its window. It excuses no
//!   cycle, no undeclared name, and no unknown license.
//! - [`StackLedger::audit`] and [`render_brief`] do not depend on the order of the entries.
//!
//! The license table is a project invariant and not legal advice.
//!
//! ```
//! use wolves_stack::assessment::{GatePolicy, Outcome};
//! use wolves_stack::date::CalendarDate;
//! use wolves_stack::stack::{LicenseClass, PackageEntry, PackageName, StackLedger};
//!
//! let name = |raw| PackageName::new(raw).unwrap();
//! let kernel = PackageEntry::new(name("kernel"), LicenseClass::Permissive, [name("service")]);
//! let service = PackageEntry::new(name("service"), LicenseClass::NetworkCopyleft, []);
//! let ledger = StackLedger::new([kernel.unwrap(), service.unwrap()], [], []).unwrap();
//!
//! let today = CalendarDate::new(2026, 12, 26).unwrap();
//! let verdict = GatePolicy::STRICT.evaluate(&ledger.assess(today), today);
//! assert_eq!(verdict.outcome(), Outcome::Block);
//! assert_eq!(
//!     verdict.blocking()[0].to_string(),
//!     "P1 stack.incompatible-license at kernel/service"
//! );
//! ```

use alloc::{borrow::ToOwned, format, string::String, vec, vec::Vec};
use core::fmt;

#[cfg(feature = "serde")]
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{EnumAccess, Error as _, SeqAccess, Visitor},
};

#[cfg(feature = "serde")]
use crate::decode;
use crate::{
    assessment::{Assessment, Finding, Location, RuleId, collect},
    capability::PrincipalId,
    date::{CalendarDate, DateWindow},
    scope::ScopePath,
    security::Severity,
};

mod brief;
pub use brief::{MAX_BRIEF_BYTES, render_brief};

/// Maximum length in bytes of a [`PackageName`].
pub const MAX_PACKAGE_NAME_BYTES: usize = 128;
/// Maximum length in bytes of a [`CapabilityDomain`].
pub const MAX_DOMAIN_BYTES: usize = 64;
/// Maximum number of packages in a [`StackLedger`], and of dependencies in a [`PackageEntry`].
pub const MAX_PACKAGES: usize = 512;
/// Maximum number of dependencies in a [`StackLedger`], over all its packages. A decoder counts
/// repeats too.
pub const MAX_DEPENDENCIES: usize = 8192;
/// Maximum number of ownership entries in a [`StackLedger`], counted as given.
pub const MAX_OWNERS: usize = 512;
/// Maximum number of exceptions in a [`StackLedger`], counted as given.
pub const MAX_EXCEPTIONS: usize = 256;

/// `[A-Za-z0-9._-]`, beginning with a letter, digit, or `_`, and not ending with `.`.
fn is_name_part(raw: &str) -> bool {
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    raw.bytes().next().is_some_and(word)
        && !raw.ends_with('.')
        && raw.bytes().all(|byte| word(byte) || b".-".contains(&byte))
}

/// Name of a package: `name` or `@scope/name`, at most [`MAX_PACKAGE_NAME_BYTES`].
///
/// Each part is `[A-Za-z0-9._-]`, begins with a letter, digit, or `_`, and does not end with `.`.
/// So every name is [`ScopePath`] text, and a list of names joined by `/` splits in one way.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct PackageName(String);

impl PackageName {
    /// Validates `raw`.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, StackError> {
        let raw = raw.as_ref();
        let is_name = || match raw.strip_prefix('@').map(|rest| rest.split_once('/')) {
            Some(Some((scope, name))) => is_name_part(scope) && is_name_part(name),
            Some(None) => false,
            None => is_name_part(raw),
        };
        if raw.len() > MAX_PACKAGE_NAME_BYTES || !is_name() {
            return Err(StackError::InvalidPackageName { len: raw.len() });
        }
        Ok(Self(raw.to_owned()))
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for PackageName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Name of something that one package should own, such as `secret-scanning`: one part of a
/// [`PackageName`], at most [`MAX_DOMAIN_BYTES`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct CapabilityDomain(String);

impl CapabilityDomain {
    /// Validates `raw`.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, StackError> {
        let raw = raw.as_ref();
        if raw.len() > MAX_DOMAIN_BYTES || !is_name_part(raw) {
            return Err(StackError::InvalidDomain { len: raw.len() });
        }
        Ok(Self(raw.to_owned()))
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for CapabilityDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// What a license asks of the packages that build on it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum LicenseClass {
    /// Asks for attribution at most, such as `MIT`.
    Permissive,
    /// Asks for the source of the licensed files, such as `MPL-2.0`.
    WeakCopyleft,
    /// Asks for the source of the whole distributed work, such as `GPL-3.0`.
    StrongCopyleft,
    /// Asks for that of a work offered over a network too, such as `AGPL-3.0`.
    NetworkCopyleft,
    /// Grants no right to redistribute.
    Proprietary,
    /// The host could not classify the license.
    Unknown,
}

impl LicenseClass {
    /// Stable snake_case identifier for diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Permissive => "permissive",
            Self::WeakCopyleft => "weak_copyleft",
            Self::StrongCopyleft => "strong_copyleft",
            Self::NetworkCopyleft => "network_copyleft",
            Self::Proprietary => "proprietary",
            Self::Unknown => "unknown",
        }
    }

    /// Returns `true` when a package of this class may depend on one of class `dependency`.
    ///
    /// Copyleft may depend on copyleft that asks no more, everything known may depend on
    /// permissive, and only proprietary may depend on proprietary. With [`Self::Unknown`] on either
    /// side the answer is `false`.
    pub const fn may_depend_on(self, dependency: Self) -> bool {
        match (self, dependency) {
            (Self::Unknown, _) | (_, Self::Unknown) => false,
            (_, Self::Permissive) | (Self::Proprietary, Self::Proprietary) => true,
            (Self::Proprietary, _) | (_, Self::Proprietary) => false,
            // Declared in the order of what they ask.
            _ => self as u8 >= dependency as u8,
        }
    }
}

/// One package, its license, and what it depends on.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct PackageEntry {
    name: PackageName,
    license: LicenseClass,
    dependencies: Vec<PackageName>,
}

impl PackageEntry {
    /// Collects at most [`MAX_PACKAGES`] dependencies, given in any order.
    pub fn new(
        name: PackageName,
        license: LicenseClass,
        dependencies: impl IntoIterator<Item = PackageName>,
    ) -> Result<Self, StackError> {
        Ok(Self {
            name,
            license,
            dependencies: collect::<_, _, MAX_PACKAGES>(
                dependencies,
                StackError::TooManyDependencies,
            )?,
        })
    }

    /// Returns the name.
    pub const fn name(&self) -> &PackageName {
        &self.name
    }

    /// Returns the license class.
    pub const fn license(&self) -> LicenseClass {
        self.license
    }

    /// Returns the dependencies, sorted and without repeats.
    pub fn dependencies(&self) -> &[PackageName] {
        &self.dependencies
    }
}

/// Statement that a package owns a domain.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct OwnershipEntry {
    domain: CapabilityDomain,
    owner: PackageName,
}

impl OwnershipEntry {
    /// States that `owner` owns `domain`.
    pub const fn new(domain: CapabilityDomain, owner: PackageName) -> Self {
        Self { domain, owner }
    }

    /// Returns the domain.
    pub const fn domain(&self) -> &CapabilityDomain {
        &self.domain
    }

    /// Returns the owner.
    pub const fn owner(&self) -> &PackageName {
        &self.owner
    }
}

/// What an [`ExceptionEntry`] excuses.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum ExceptionSubject {
    /// One dependency whose license the table refuses.
    License {
        /// Package that depends.
        dependent: PackageName,
        /// Package that it depends on.
        dependency: PackageName,
    },
    /// One owner of a domain beyond the first.
    Ownership {
        /// Domain that has several owners.
        domain: CapabilityDomain,
        /// Owner that does not count.
        owner: PackageName,
    },
}

impl fmt::Display for ExceptionSubject {
    /// Writes the kind and the location of the finding it is about, such as `license a/b`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::License {
                dependent,
                dependency,
            } => write!(f, "license {dependent}/{dependency}"),
            Self::Ownership { domain, owner } => write!(f, "ownership {domain}/{owner}"),
        }
    }
}

/// Decision of an approver to accept one subject for a window of days.
///
/// The window is the only condition that this crate can check. A host that waits for something else,
/// such as a release, records that beside the ledger and drops the entry when it happens.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct ExceptionEntry {
    subject: ExceptionSubject,
    window: DateWindow,
    approver: PrincipalId,
}

impl ExceptionEntry {
    /// States that `approver` accepts `subject` on the days of `window`.
    pub const fn new(subject: ExceptionSubject, window: DateWindow, approver: PrincipalId) -> Self {
        Self {
            subject,
            window,
            approver,
        }
    }

    /// Returns what is excused.
    pub const fn subject(&self) -> &ExceptionSubject {
        &self.subject
    }

    /// Returns when it is excused.
    pub const fn window(&self) -> DateWindow {
        self.window
    }

    /// Returns who answers for it.
    pub const fn approver(&self) -> &PrincipalId {
        &self.approver
    }
}

/// Packages, owners, and exceptions as the host declares them.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct StackLedger {
    packages: Vec<PackageEntry>,
    ownership: Vec<OwnershipEntry>,
    exceptions: Vec<ExceptionEntry>,
}

impl StackLedger {
    /// Collects the entries, each list in any order and within its limit.
    ///
    /// A package has one entry, because an edge to it needs one license. A second one is refused
    /// even if it is equal. Repeated ownership entries and exceptions reduce.
    pub fn new(
        packages: impl IntoIterator<Item = PackageEntry>,
        ownership: impl IntoIterator<Item = OwnershipEntry>,
        exceptions: impl IntoIterator<Item = ExceptionEntry>,
    ) -> Result<Self, StackError> {
        let mut sorted: Vec<PackageEntry> = Vec::new();
        let mut dependencies = 0;
        for (index, entry) in packages.into_iter().enumerate() {
            if sorted.len() == MAX_PACKAGES {
                return Err(StackError::TooManyPackages);
            }
            dependencies += entry.dependencies.len();
            if dependencies > MAX_DEPENDENCIES {
                return Err(StackError::TooManyDependencies);
            }
            match sorted.binary_search_by(|other| other.name.cmp(&entry.name)) {
                Ok(_) => return Err(StackError::DuplicatePackage { index }),
                Err(place) => sorted.insert(place, entry),
            }
        }
        Ok(Self {
            packages: sorted,
            ownership: collect::<_, _, MAX_OWNERS>(ownership, StackError::TooManyOwners)?,
            exceptions: collect::<_, _, MAX_EXCEPTIONS>(exceptions, StackError::TooManyExceptions)?,
        })
    }

    /// Returns the packages by name.
    pub fn packages(&self) -> &[PackageEntry] {
        &self.packages
    }

    /// Returns the ownership entries by domain, then owner.
    pub fn ownership(&self) -> &[OwnershipEntry] {
        &self.ownership
    }

    /// Returns the exceptions in canonical order.
    pub fn exceptions(&self) -> &[ExceptionEntry] {
        &self.exceptions
    }

    /// Lists every broken invariant on the day `today`, in the order of [`Self::assess`].
    pub fn audit(&self, today: CalendarDate) -> Vec<StackFinding> {
        let mut findings = self.cycles();
        self.audit_packages(today, &mut findings);
        self.audit_ownership(today, &mut findings);
        findings.sort_by_cached_key(StackFinding::to_finding);
        findings
    }

    /// States the audit as an [`Assessment`], so that the gate of a review also gates the stack.
    ///
    /// It is complete unless the audit has more than
    /// [`MAX_FINDINGS`](crate::assessment::MAX_FINDINGS). Then it keeps the first of them.
    pub fn assess(&self, today: CalendarDate) -> Assessment {
        let findings = self.audit(today);
        Assessment::of_all(findings.iter().map(StackFinding::to_finding).collect())
    }

    fn index_of(&self, name: &PackageName) -> Option<usize> {
        self.packages
            .binary_search_by(|entry| entry.name.cmp(name))
            .ok()
    }

    fn excused(&self, today: CalendarDate, is: impl Fn(&ExceptionSubject) -> bool) -> bool {
        self.exceptions
            .iter()
            .any(|entry| is(&entry.subject) && entry.window.contains(today))
    }

    fn audit_packages(&self, today: CalendarDate, findings: &mut Vec<StackFinding>) {
        for entry in &self.packages {
            if entry.license == LicenseClass::Unknown {
                findings.push(StackFinding::UnknownLicense {
                    package: entry.name.clone(),
                });
            }
            for dependency in &entry.dependencies {
                let edge = || (entry.name.clone(), dependency.clone());
                let Some(index) = self.index_of(dependency) else {
                    let (dependent, dependency) = edge();
                    findings.push(StackFinding::UndeclaredDependency {
                        dependent,
                        dependency,
                    });
                    continue;
                };
                let licenses = (entry.license, self.packages[index].license);
                // An unknown license has its own finding. Until it is known, there is no edge to judge.
                if licenses.0 == LicenseClass::Unknown
                    || licenses.1 == LicenseClass::Unknown
                    || licenses.0.may_depend_on(licenses.1)
                {
                    continue;
                }
                let excused = self.excused(today, |subject| {
                    matches!(subject, ExceptionSubject::License { dependent: a, dependency: b }
                        if *a == entry.name && b == dependency)
                });
                if !excused {
                    let (dependent, dependency) = edge();
                    findings.push(StackFinding::IncompatibleLicense {
                        dependent,
                        dependency,
                        licenses,
                    });
                }
            }
        }
    }

    fn audit_ownership(&self, today: CalendarDate, findings: &mut Vec<StackFinding>) {
        for entry in &self.ownership {
            if self.index_of(&entry.owner).is_none() {
                findings.push(StackFinding::UndeclaredOwner {
                    domain: entry.domain.clone(),
                    owner: entry.owner.clone(),
                });
            }
        }
        for owned in self.ownership.chunk_by(|a, b| a.domain == b.domain) {
            let counts = |entry: &&OwnershipEntry| {
                !self.excused(today, |subject| {
                    matches!(subject, ExceptionSubject::Ownership { domain, owner }
                        if *domain == entry.domain && *owner == entry.owner)
                })
            };
            let owners = owned.iter().filter(counts).count();
            if owners > 1 {
                findings.push(StackFinding::ContestedDomain {
                    domain: owned[0].domain.clone(),
                    owners,
                });
            }
        }
    }

    /// Finds the strongly connected components that have an edge inside them.
    fn cycles(&self) -> Vec<StackFinding> {
        // Which packages each one reaches over at least one edge, by Warshall's algorithm.
        type Row = [u64; MAX_PACKAGES.div_ceil(64)];
        let has = |row: &Row, index: usize| row[index / 64] & (1 << (index % 64)) != 0;
        let count = self.packages.len();
        let mut reach: Vec<Row> = vec![[0; MAX_PACKAGES.div_ceil(64)]; count];
        for (row, entry) in reach.iter_mut().zip(&self.packages) {
            for index in entry.dependencies.iter().filter_map(|d| self.index_of(d)) {
                row[index / 64] |= 1 << (index % 64);
            }
        }
        for via in 0..count {
            let beyond = reach[via];
            for row in &mut reach {
                if has(row, via) {
                    row.iter_mut().zip(beyond).for_each(|(a, b)| *a |= b);
                }
            }
        }

        let mut findings = Vec::new();
        for (index, entry) in self.packages.iter().enumerate() {
            let peers = || (0..count).filter(|&j| has(&reach[index], j) && has(&reach[j], index));
            // A package is its own peer exactly when it is on a cycle. The least one reports it.
            if peers().next() == Some(index) {
                findings.push(StackFinding::DependencyCycle {
                    least: entry.name.clone(),
                    members: peers().count(),
                });
            }
        }
        findings
    }
}

/// Broken invariant of a [`StackLedger`]. Only an audit makes one.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(tag = "kind", rename_all = "snake_case"))]
pub enum StackFinding {
    /// More than one owner of a domain is not excused.
    #[non_exhaustive]
    ContestedDomain {
        /// Domain in question.
        domain: CapabilityDomain,
        /// Number of owners that are not excused.
        owners: usize,
    },
    /// Packages depend on each other, or one on itself.
    #[non_exhaustive]
    DependencyCycle {
        /// First member by name.
        least: PackageName,
        /// Number of packages that all depend on one another.
        members: usize,
    },
    /// The license of a package does not permit the dependency.
    #[non_exhaustive]
    IncompatibleLicense {
        /// Package that depends.
        dependent: PackageName,
        /// Package that it depends on.
        dependency: PackageName,
        /// Classes of the two, in that order.
        licenses: (LicenseClass, LicenseClass),
    },
    /// A package depends on one that the ledger does not declare.
    #[non_exhaustive]
    UndeclaredDependency {
        /// Package that depends.
        dependent: PackageName,
        /// Name that is not declared.
        dependency: PackageName,
    },
    /// The owner of a domain is a package that the ledger does not declare.
    #[non_exhaustive]
    UndeclaredOwner {
        /// Domain in question.
        domain: CapabilityDomain,
        /// Name that is not declared.
        owner: PackageName,
    },
    /// The license of a declared package is [`LicenseClass::Unknown`].
    #[non_exhaustive]
    UnknownLicense {
        /// Package in question.
        package: PackageName,
    },
}

impl StackFinding {
    /// Returns the rule that names this kind of finding, such as `stack.contested-domain`.
    pub const fn rule(&self) -> &'static str {
        match self {
            Self::ContestedDomain { .. } => "stack.contested-domain",
            Self::DependencyCycle { .. } => "stack.dependency-cycle",
            Self::IncompatibleLicense { .. } => "stack.incompatible-license",
            Self::UndeclaredDependency { .. } => "stack.undeclared-dependency",
            Self::UndeclaredOwner { .. } => "stack.undeclared-owner",
            Self::UnknownLicense { .. } => "stack.unknown-license",
        }
    }

    /// Returns [`Severity::Medium`] for an unknown license, where nothing is known to be broken, and
    /// [`Severity::High`] for the rest.
    pub const fn severity(&self) -> Severity {
        match self {
            Self::UnknownLicense { .. } => Severity::Medium,
            _ => Severity::High,
        }
    }

    /// States this as a [`Finding`]. Distinct findings of one audit stay distinct.
    ///
    /// The location is the package or domain, or both names of a pair joined by `/`. A gate waiver
    /// on a dependent's name thus covers all its dependencies.
    pub fn to_finding(&self) -> Finding {
        let path = match self {
            Self::ContestedDomain { domain, .. } => domain.0.clone(),
            Self::DependencyCycle { least, .. } => least.0.clone(),
            Self::IncompatibleLicense {
                dependent,
                dependency,
                ..
            }
            | Self::UndeclaredDependency {
                dependent,
                dependency,
            } => format!("{dependent}/{dependency}"),
            Self::UndeclaredOwner { domain, owner } => format!("{domain}/{owner}"),
            Self::UnknownLicense { package } => package.0.clone(),
        };
        // Names are valid scope text. If one were not, the finding would lose its place and still
        // block.
        let location = ScopePath::new(path).ok();
        Finding::new(
            RuleId::known(self.rule()),
            self.severity(),
            location.map(|path| Location::new(path, None)),
        )
    }
}

impl fmt::Display for StackFinding {
    /// Writes the [`Finding`] on one line, and what else is known.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_finding().fmt(f)?;
        match self {
            Self::ContestedDomain { owners, .. } => write!(f, " ({owners} owners)"),
            Self::DependencyCycle { members, .. } => write!(f, " (packages: {members})"),
            Self::IncompatibleLicense { licenses, .. } => {
                write!(f, " ({} on {})", licenses.0.as_str(), licenses.1.as_str())
            }
            _ => Ok(()),
        }
    }
}

/// Refusal of a name or a ledger. It never holds the refused text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StackError {
    /// The text is not a [`PackageName`].
    InvalidPackageName {
        /// Observed byte length.
        len: usize,
    },
    /// The text is not a [`CapabilityDomain`].
    InvalidDomain {
        /// Observed byte length.
        len: usize,
    },
    /// A package has a second entry.
    DuplicatePackage {
        /// Position of the second entry, from 0.
        index: usize,
    },
    /// There were more than [`MAX_PACKAGES`] packages.
    TooManyPackages,
    /// One package had more than [`MAX_PACKAGES`] dependencies, or all together had more than
    /// [`MAX_DEPENDENCIES`].
    TooManyDependencies,
    /// There were more than [`MAX_OWNERS`] ownership entries.
    TooManyOwners,
    /// There were more than [`MAX_EXCEPTIONS`] exceptions.
    TooManyExceptions,
}

impl fmt::Display for StackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPackageName { len } => write!(f, "invalid package name of length {len}"),
            Self::InvalidDomain { len } => write!(f, "invalid capability domain of length {len}"),
            Self::DuplicatePackage { index } => {
                write!(f, "package entry {index} repeats an earlier name")
            }
            Self::TooManyPackages => write!(f, "more than {MAX_PACKAGES} packages"),
            Self::TooManyDependencies => write!(
                f,
                "more than {MAX_PACKAGES} dependencies of one package or {MAX_DEPENDENCIES} in all"
            ),
            Self::TooManyOwners => write!(f, "more than {MAX_OWNERS} ownership entries"),
            Self::TooManyExceptions => write!(f, "more than {MAX_EXCEPTIONS} exceptions"),
        }
    }
}

impl core::error::Error for StackError {}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PackageName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a package name", |raw| Self::new(raw))
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for CapabilityDomain {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a capability domain", |raw| Self::new(raw))
    }
}

#[cfg(feature = "serde")]
decode::decode_word!(LicenseClass {
    Permissive,
    WeakCopyleft,
    StrongCopyleft,
    NetworkCopyleft,
    Proprietary,
    Unknown,
});

#[cfg(feature = "serde")]
decode::decode_by_name!(OwnershipEntry {
    domain: CapabilityDomain,
    owner: PackageName,
});

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for ExceptionSubject {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(variant_identifier, rename_all = "snake_case")]
        enum Kind {
            License,
            Ownership,
        }

        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct License {
            dependent: PackageName,
            dependency: PackageName,
        }

        struct Subject {
            human_readable: bool,
        }

        impl<'de> Visitor<'de> for Subject {
            type Value = ExceptionSubject;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("what an exception excuses")
            }

            fn visit_enum<A: EnumAccess<'de>>(self, data: A) -> Result<Self::Value, A::Error> {
                let (kind, variant) = data.variant()?;
                let fields = decode::Fields {
                    variant,
                    human_readable: self.human_readable,
                };
                Ok(match kind {
                    Kind::License => {
                        let License {
                            dependent,
                            dependency,
                        } = decode::strictly(fields)?;
                        ExceptionSubject::License {
                            dependent,
                            dependency,
                        }
                    }
                    Kind::Ownership => {
                        let OwnershipEntry { domain, owner } = Deserialize::deserialize(fields)?;
                        ExceptionSubject::Ownership { domain, owner }
                    }
                })
            }
        }

        let human_readable = deserializer.is_human_readable();
        let kinds = &["license", "ownership"];
        deserializer.deserialize_enum("ExceptionSubject", kinds, Subject { human_readable })
    }
}

#[cfg(feature = "serde")]
decode::decode_by_name!(ExceptionEntry {
    subject: ExceptionSubject,
    window: DateWindow,
    #[serde(deserialize_with = "decode::principal")]
    approver: PrincipalId,
});

#[cfg(feature = "serde")]
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename = "PackageEntry")]
struct RawPackageEntry {
    name: PackageName,
    license: LicenseClass,
    dependencies: decode::Bounded<PackageName, MAX_PACKAGES>,
}

#[cfg(feature = "serde")]
impl TryFrom<RawPackageEntry> for PackageEntry {
    type Error = StackError;

    fn try_from(raw: RawPackageEntry) -> Result<Self, StackError> {
        Self::new(raw.name, raw.license, raw.dependencies.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PackageEntry {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = RawPackageEntry::deserialize(decode::Strict(deserializer))?;
        raw.try_into().map_err(D::Error::custom)
    }
}

/// Packages of one ledger. They share a limit, so they are counted while they are read: the first
/// one that passes [`MAX_DEPENDENCIES`] is the last one read.
#[cfg(feature = "serde")]
struct RawPackages(Vec<PackageEntry>);

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for RawPackages {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Packages;

        impl<'de> Visitor<'de> for Packages {
            type Value = RawPackages;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "a list of at most {MAX_PACKAGES} packages")
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<RawPackages, A::Error> {
                let mut packages = Vec::new();
                let mut dependencies = 0;
                while let Some(decode::Strictly(raw)) =
                    seq.next_element::<decode::Strictly<RawPackageEntry>>()?
                {
                    if packages.len() == MAX_PACKAGES {
                        return Err(A::Error::custom(StackError::TooManyPackages));
                    }
                    dependencies += raw.dependencies.0.len();
                    if dependencies > MAX_DEPENDENCIES {
                        return Err(A::Error::custom(StackError::TooManyDependencies));
                    }
                    packages.push(raw.try_into().map_err(A::Error::custom)?);
                }
                Ok(RawPackages(packages))
            }
        }

        deserializer.deserialize_seq(Packages)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for StackLedger {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "StackLedger")]
        struct RawStackLedger {
            packages: RawPackages,
            ownership: decode::Bounded<OwnershipEntry, MAX_OWNERS>,
            exceptions: decode::Bounded<ExceptionEntry, MAX_EXCEPTIONS>,
        }
        let raw = RawStackLedger::deserialize(decode::Strict(deserializer))?;
        Self::new(raw.packages.0, raw.ownership.0, raw.exceptions.0).map_err(D::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        collections::{BTreeMap, BTreeSet},
        string::ToString,
    };

    use proptest::{collection, prelude::*, sample::select};

    use super::*;
    use crate::{
        assessment::{Completion, GatePolicy, MAX_FINDINGS, Outcome, Waiver},
        scope::PathScope,
    };
    use LicenseClass::{
        NetworkCopyleft, Permissive, Proprietary, StrongCopyleft, Unknown, WeakCopyleft,
    };

    const CLASSES: [LicenseClass; 6] = [
        Permissive,
        WeakCopyleft,
        StrongCopyleft,
        NetworkCopyleft,
        Proprietary,
        Unknown,
    ];

    fn name(raw: &str) -> PackageName {
        PackageName::new(raw).unwrap()
    }

    fn package(raw: &str, license: LicenseClass, dependencies: &[&str]) -> PackageEntry {
        PackageEntry::new(name(raw), license, dependencies.iter().map(|d| name(d))).unwrap()
    }

    fn owner(domain: &str, owner: &str) -> OwnershipEntry {
        OwnershipEntry::new(CapabilityDomain::new(domain).unwrap(), name(owner))
    }

    fn day(day: u8) -> CalendarDate {
        CalendarDate::new(2026, 6, day).unwrap()
    }

    fn except(subject: ExceptionSubject, first: u8, last: u8) -> ExceptionEntry {
        let window = DateWindow::new(day(first), day(last)).unwrap();
        ExceptionEntry::new(subject, window, PrincipalId::new("will").unwrap())
    }

    fn license(dependent: &str, dependency: &str) -> ExceptionSubject {
        ExceptionSubject::License {
            dependent: name(dependent),
            dependency: name(dependency),
        }
    }

    fn ownership(domain: &str, owner: &str) -> ExceptionSubject {
        ExceptionSubject::Ownership {
            domain: CapabilityDomain::new(domain).unwrap(),
            owner: name(owner),
        }
    }

    fn audit(ledger: &StackLedger, today: u8) -> Vec<String> {
        let findings = ledger.audit(day(today));
        findings.iter().map(ToString::to_string).collect()
    }

    /// One of every kind of finding, and one of every kind of exception.
    pub(super) fn troubled() -> StackLedger {
        StackLedger::new(
            [
                package("app", Permissive, &["core", "gpl", "agpl", "gone"]),
                package("core", Permissive, &["util"]),
                package("util", Permissive, &["core"]),
                package("gpl", StrongCopyleft, &["vendored"]),
                package("agpl", NetworkCopyleft, &["gpl", "agpl"]),
                package("vendored", Unknown, &["agpl"]),
            ],
            [
                owner("auth", "core"),
                owner("auth", "util"),
                owner("search", "app"),
                owner("search", "missing"),
            ],
            [
                except(license("app", "agpl"), 10, 20),
                except(ownership("auth", "util"), 10, 12),
            ],
        )
        .unwrap()
    }

    #[test]
    fn the_license_table_is_the_one_in_the_design() {
        let table = [
            (Permissive, &[Permissive][..]),
            (WeakCopyleft, &[Permissive, WeakCopyleft]),
            (StrongCopyleft, &[Permissive, WeakCopyleft, StrongCopyleft]),
            (
                NetworkCopyleft,
                &[Permissive, WeakCopyleft, StrongCopyleft, NetworkCopyleft],
            ),
            (Proprietary, &[Permissive, Proprietary]),
            (Unknown, &[]),
        ];
        for (dependent, permitted) in table {
            for dependency in CLASSES {
                assert_eq!(
                    dependent.may_depend_on(dependency),
                    permitted.contains(&dependency),
                    "{dependent:?} on {dependency:?}"
                );
            }
        }
    }

    #[test]
    fn k1_the_license_relation_is_transitive_and_reflexive_where_known() {
        for a in CLASSES {
            assert_eq!(a.may_depend_on(a), a != Unknown);
            for b in CLASSES {
                for c in CLASSES {
                    let chained = a.may_depend_on(b) && b.may_depend_on(c);
                    assert!(!chained || a.may_depend_on(c), "{a:?} {b:?} {c:?}");
                }
            }
        }
    }

    #[test]
    fn names_split_in_one_way_and_are_scope_text() {
        let longest = "n".repeat(MAX_PACKAGE_NAME_BYTES);
        for raw in ["serde", "_x", "9p", "a.b-c_d", "@scope/no-any", &longest] {
            assert_eq!(name(raw).as_str(), raw);
            assert!(ScopePath::new(raw).is_ok());
        }
        let too_long = "n".repeat(MAX_PACKAGE_NAME_BYTES + 1);
        for raw in [
            "",
            "a/b",
            "@a",
            "@/b",
            "@a/",
            "@a/b/c",
            "@@a/b",
            "a@b",
            "-a",
            ".a",
            "a.",
            "@a./b",
            "a b",
            "a\nb",
            "a:b",
            "caf\u{e9}",
            &too_long,
        ] {
            let len = raw.len();
            let refused = Err(StackError::InvalidPackageName { len });
            assert_eq!(PackageName::new(raw), refused, "{raw:?}");
        }
        assert!(CapabilityDomain::new("d".repeat(MAX_DOMAIN_BYTES)).is_ok());
        for raw in [
            "",
            "@a/b",
            "a/b",
            "-a",
            "a.",
            &"d".repeat(MAX_DOMAIN_BYTES + 1),
        ] {
            let len = raw.len();
            let refused = Err(StackError::InvalidDomain { len });
            assert_eq!(CapabilityDomain::new(raw), refused, "{raw:?}");
        }
    }

    #[test]
    fn an_audit_names_every_broken_invariant_once_and_in_order() {
        let ledger = troubled();
        assert_eq!(
            audit(&ledger, 9),
            [
                "P1 stack.contested-domain at auth (2 owners)",
                "P1 stack.contested-domain at search (2 owners)",
                "P1 stack.dependency-cycle at agpl (packages: 3)",
                "P1 stack.dependency-cycle at core (packages: 2)",
                "P1 stack.incompatible-license at app/agpl (permissive on network_copyleft)",
                "P1 stack.incompatible-license at app/gpl (permissive on strong_copyleft)",
                "P1 stack.undeclared-dependency at app/gone",
                "P1 stack.undeclared-owner at search/missing",
                "P2 stack.unknown-license at vendored",
            ]
        );
        // The exceptions excuse one owner and one edge, each on its own days.
        let without = |today, gone: &[&str]| {
            let mut left = audit(&ledger, 9);
            left.retain(|line| !gone.iter().any(|at| line.contains(at)));
            assert_eq!(audit(&ledger, today), left, "{today}");
        };
        without(10, &["at auth", "at app/agpl"]);
        without(12, &["at auth", "at app/agpl"]);
        without(13, &["at app/agpl"]);
        without(20, &["at app/agpl"]);
        without(21, &[]);
    }

    #[test]
    fn no_exception_excuses_a_cycle_an_unknown_license_or_an_undeclared_name() {
        let ledger = StackLedger::new(
            [
                package("a", Permissive, &["a", "b", "gone"]),
                package("b", Unknown, &[]),
            ],
            [owner("d", "a"), owner("d", "gone")],
            [
                except(license("a", "a"), 1, 9),
                except(license("a", "b"), 1, 9),
                except(license("a", "gone"), 1, 9),
                except(ownership("d", "gone"), 1, 9),
            ],
        )
        .unwrap();
        assert_eq!(
            audit(&ledger, 5),
            [
                "P1 stack.dependency-cycle at a (packages: 1)",
                "P1 stack.undeclared-dependency at a/gone",
                "P1 stack.undeclared-owner at d/gone",
                "P2 stack.unknown-license at b",
            ]
        );
    }

    #[test]
    fn a_gate_decides_whether_unknown_licenses_block() {
        let packages = [
            package("app", Permissive, &["vendored"]),
            package("vendored", Unknown, &[]),
        ];
        let assessment = StackLedger::new(packages, [], []).unwrap().assess(day(1));
        let judge = |gate: GatePolicy| gate.evaluate(&assessment, day(1)).outcome();
        assert_eq!(judge(GatePolicy::STRICT), Outcome::Block);
        assert_eq!(judge(GatePolicy::tolerating(Severity::Low)), Outcome::Block);
        assert_eq!(
            judge(GatePolicy::tolerating(Severity::Medium)),
            Outcome::Pass
        );
    }

    #[test]
    fn a_gate_waiver_reaches_one_edge_one_package_or_all() {
        let packages = [
            package("a", Permissive, &["x", "y"]),
            package("ab", Permissive, &["x"]),
            package("x", StrongCopyleft, &[]),
            package("y", StrongCopyleft, &[]),
        ];
        let assessment = StackLedger::new(packages, [], []).unwrap().assess(day(1));
        for (scope, left) in [("a/x", &["a/y", "ab/x"][..]), ("a", &["ab/x"]), ("/", &[])] {
            let waiver = Waiver::new(
                RuleId::new("stack.incompatible-license").unwrap(),
                PathScope::parse(scope).unwrap(),
                Severity::High,
                DateWindow::new(day(1), day(1)).unwrap(),
                PrincipalId::new("will").unwrap(),
            );
            let gate = GatePolicy::STRICT.with_waivers(Severity::High, [waiver]);
            let verdict = gate.unwrap().evaluate(&assessment, day(1));
            let blocking = verdict.blocking().iter();
            let places: Vec<_> = blocking
                .map(|f| f.location().unwrap().to_string())
                .collect();
            assert_eq!(places, left, "{scope}");
        }
    }

    #[test]
    fn more_findings_than_an_assessment_holds_block_whatever_the_waivers() {
        let gone: Vec<PackageName> = (0..MAX_FINDINGS / 2)
            .map(|i| name(&format!("gone{i}")))
            .collect();
        let entry = |raw: &str| PackageEntry::new(name(raw), Permissive, gone.clone()).unwrap();
        let full = StackLedger::new([entry("a"), entry("b")], [], []).unwrap();
        let assessment = full.assess(day(1));
        assert_eq!(assessment.completion(), Completion::Complete);
        assert_eq!(assessment.findings().len(), MAX_FINDINGS);

        let packages = [entry("a"), entry("b"), package("c", Unknown, &["c"])];
        let over = StackLedger::new(packages, [], []).unwrap();
        assert_eq!(over.audit(day(1)).len(), MAX_FINDINGS + 2);
        let assessment = over.assess(day(1));
        assert_eq!(assessment.completion(), Completion::Incomplete);
        assert_eq!(assessment.findings().len(), MAX_FINDINGS);
        assert_eq!(
            assessment.findings()[0].to_string(),
            "P1 stack.dependency-cycle at c"
        );
        let gate = GatePolicy::tolerating(Severity::Critical);
        assert!(!gate.evaluate(&assessment, day(1)).passes());
    }

    #[test]
    fn limits_hold_at_the_limit_and_fail_one_past_it() {
        let names = |count: usize| {
            (0..count)
                .map(|i| name(&format!("p{i}")))
                .collect::<Vec<_>>()
        };
        let of = |deps: usize| PackageEntry::new(name("a"), Permissive, names(deps));
        assert_eq!(of(MAX_PACKAGES).unwrap().dependencies().len(), MAX_PACKAGES);
        assert_eq!(of(MAX_PACKAGES + 1), Err(StackError::TooManyDependencies));

        let packages = |count: usize, deps: &[PackageName]| {
            let entry = |name| PackageEntry::new(name, Permissive, deps.iter().cloned()).unwrap();
            let entries: Vec<_> = names(count).into_iter().map(entry).collect();
            StackLedger::new(entries, [], [])
        };
        assert_eq!(
            packages(MAX_PACKAGES, &[]).unwrap().packages().len(),
            MAX_PACKAGES
        );
        assert_eq!(
            packages(MAX_PACKAGES + 1, &[]),
            Err(StackError::TooManyPackages)
        );
        let (each, most) = (names(MAX_PACKAGES), MAX_DEPENDENCIES / MAX_PACKAGES);
        assert!(packages(most, &each).is_ok());
        assert_eq!(
            packages(most + 1, &each),
            Err(StackError::TooManyDependencies)
        );

        let owners = |count| StackLedger::new([], vec![owner("d", "a"); count], []);
        assert_eq!(owners(MAX_OWNERS).unwrap().ownership().len(), 1);
        assert_eq!(owners(MAX_OWNERS + 1), Err(StackError::TooManyOwners));
        let one = except(license("a", "b"), 1, 1);
        let exceptions = |count| StackLedger::new([], [], vec![one.clone(); count]);
        assert_eq!(exceptions(MAX_EXCEPTIONS).unwrap().exceptions().len(), 1);
        assert_eq!(
            exceptions(MAX_EXCEPTIONS + 1),
            Err(StackError::TooManyExceptions)
        );
    }

    #[test]
    fn a_second_entry_for_a_package_is_refused_even_if_equal() {
        let entries = [
            package("b", Permissive, &[]),
            package("a", Permissive, &[]),
            package("b", Permissive, &[]),
        ];
        let refused = StackLedger::new(entries, [], []);
        assert_eq!(refused, Err(StackError::DuplicatePackage { index: 2 }));
    }

    #[test]
    fn a_cycle_through_every_package_is_one_finding() {
        let raw = |i: usize| format!("p{:03}", i % MAX_PACKAGES);
        let ring = (0..MAX_PACKAGES).map(|i| package(&raw(i), Permissive, &[&raw(i + 1)]));
        let ledger = StackLedger::new(ring.clone(), [], []).unwrap();
        assert_eq!(
            audit(&ledger, 1),
            ["P1 stack.dependency-cycle at p000 (packages: 512)"]
        );
        // Without its last package, the ring is a chain that ends in an undeclared name.
        let chain = StackLedger::new(ring.take(MAX_PACKAGES - 1), [], []).unwrap();
        assert_eq!(
            audit(&chain, 1),
            ["P1 stack.undeclared-dependency at p510/p511"]
        );
    }

    const NAMES: [&str; 6] = ["a", "a.b", "@a/b", "b", "c", "d"];
    const DOMAINS: [&str; 2] = ["d", "e"];

    type Raw = (
        BTreeMap<&'static str, (LicenseClass, BTreeSet<&'static str>)>,
        Vec<OwnershipEntry>,
        Vec<ExceptionEntry>,
    );

    pub(super) fn arb_raw() -> impl Strategy<Value = Raw> {
        let any_name = || select(NAMES.to_vec());
        let domain = || select(DOMAINS.to_vec());
        let packages = collection::btree_map(
            any_name(),
            (
                select(CLASSES.to_vec()),
                collection::btree_set(any_name(), 0..4),
            ),
            0..6,
        );
        let owners = collection::vec((domain(), any_name()), 0..5)
            .prop_map(|all| all.into_iter().map(|(d, o)| owner(d, o)).collect());
        let subject = prop_oneof![
            (any_name(), any_name()).prop_map(|(a, b)| license(a, b)),
            (domain(), any_name()).prop_map(|(d, o)| ownership(d, o)),
        ];
        let exceptions = collection::vec((subject, 1..9u8, 0..4u8), 0..8).prop_map(|all| {
            let entry = |(subject, first, more)| except(subject, first, first + more);
            all.into_iter().map(entry).collect()
        });
        (packages, owners, exceptions)
    }

    pub(super) fn ledger((packages, owners, exceptions): &Raw) -> StackLedger {
        let entry = |(raw, (license, deps)): (&&str, &(LicenseClass, BTreeSet<&str>))| {
            package(raw, *license, &deps.iter().copied().collect::<Vec<_>>())
        };
        let packages = packages.iter().map(entry);
        StackLedger::new(packages, owners.clone(), exceptions.clone()).unwrap()
    }

    /// The table of the design, one row at a time and without regard to order or speed.
    fn model((packages, owners, exceptions): &Raw, today: CalendarDate) -> BTreeSet<String> {
        let excused = |subject: &ExceptionSubject| {
            exceptions.iter().any(|e| {
                e.subject() == subject && e.window().first() <= today && today <= e.window().last()
            })
        };
        let mut found = BTreeSet::new();
        for (dependent, (class, deps)) in packages {
            if *class == Unknown {
                found.insert(format!("P2 stack.unknown-license at {dependent}"));
            }
            for on in deps {
                match packages.get(on) {
                    None => found.insert(format!(
                        "P1 stack.undeclared-dependency at {dependent}/{on}"
                    )),
                    Some((other, _)) => {
                        *class != Unknown
                            && *other != Unknown
                            && !class.may_depend_on(*other)
                            && !excused(&license(dependent, on))
                            && found.insert(format!(
                                "P1 stack.incompatible-license at {dependent}/{on}"
                            ))
                    }
                };
            }
        }
        let owned: BTreeSet<(&str, &str)> = owners
            .iter()
            .map(|e| (e.domain().as_str(), e.owner().as_str()))
            .collect();
        for (domain, by) in &owned {
            if !packages.contains_key(by) {
                found.insert(format!("P1 stack.undeclared-owner at {domain}/{by}"));
            }
        }
        for domain in DOMAINS {
            let counted = |&&(d, by): &&(&str, &str)| d == domain && !excused(&ownership(d, by));
            if owned.iter().filter(counted).count() > 1 {
                found.insert(format!("P1 stack.contested-domain at {domain}"));
            }
        }
        let reaches = |from: &'static str| {
            let mut seen = BTreeSet::new();
            let mut next = vec![from];
            while let Some(at) = next.pop() {
                for &on in packages.get(at).into_iter().flat_map(|(_, deps)| deps) {
                    if packages.contains_key(on) && seen.insert(on) {
                        next.push(on);
                    }
                }
            }
            seen
        };
        for &from in packages.keys() {
            let mut peers = reaches(from);
            peers.retain(|on| reaches(on).contains(from));
            if peers.first() == Some(&from) {
                found.insert(format!("P1 stack.dependency-cycle at {from}"));
            }
        }
        found
    }

    proptest! {
        #[test]
        fn an_audit_finds_exactly_what_the_design_lists(raw in arb_raw(), today in 1..13u8) {
            let ledger = ledger(&raw);
            let audit = ledger.audit(day(today));
            let findings: Vec<Finding> = audit.iter().map(StackFinding::to_finding).collect();
            prop_assert!(findings.iter().all(|found| found.location().is_some()));
            prop_assert!(findings.is_sorted());
            let lines: BTreeSet<String> = findings.iter().map(ToString::to_string).collect();
            prop_assert_eq!(lines.len(), findings.len());
            prop_assert_eq!(lines, model(&raw, day(today)));

            let assessment = ledger.assess(day(today));
            prop_assert_eq!(assessment.completion(), Completion::Complete);
            prop_assert_eq!(assessment.findings(), findings);
        }

        #[test]
        fn k2_the_order_of_the_entries_does_not_matter(raw in arb_raw(), today in 1..13u8) {
            let forward = ledger(&raw);
            let packages: Vec<_> = forward.packages().iter().rev().cloned().collect();
            let twice = |entries: &[OwnershipEntry]| -> Vec<_> {
                entries.iter().chain(entries).rev().cloned().collect()
            };
            let exceptions: Vec<_> = raw.2.iter().chain(&raw.2).rev().cloned().collect();
            let backward = StackLedger::new(packages, twice(&raw.1), exceptions).unwrap();
            prop_assert_eq!(&backward, &forward);
            prop_assert_eq!(backward.audit(day(today)), forward.audit(day(today)));
            prop_assert_eq!(
                render_brief(&backward, day(today)),
                render_brief(&forward, day(today))
            );
        }

        #[test]
        fn k4_outside_every_window_exceptions_do_nothing(raw in arb_raw()) {
            let bare = ledger(&(raw.0.clone(), raw.1.clone(), vec![]));
            let ledger = ledger(&raw);
            for today in [CalendarDate::new(1970, 1, 1).unwrap(), day(30)] {
                prop_assert_eq!(ledger.audit(today), bare.audit(today));
            }
        }

        #[test]
        fn any_text_is_a_name_or_a_refusal_without_it(raw in "@?[a-z./_-]{0,8}|.{0,12}") {
            match PackageName::new(&raw) {
                Ok(name) => {
                    prop_assert_eq!(name.as_str(), &raw);
                    prop_assert!(ScopePath::new(&raw).is_ok());
                    let slashes = raw.matches('/').count();
                    prop_assert_eq!(slashes, usize::from(raw.starts_with('@')));
                }
                Err(error) => {
                    prop_assert_eq!(error, StackError::InvalidPackageName { len: raw.len() });
                }
            }
        }
    }

    #[cfg(feature = "serde")]
    mod serialized {
        use super::*;

        #[test]
        fn ledgers_round_trip_and_findings_name_their_kind() {
            let ledger = troubled();
            let json = serde_json::to_string(&ledger).unwrap();
            assert_eq!(serde_json::from_str::<StackLedger>(&json).unwrap(), ledger);
            assert!(json.contains(
                r#"{"subject":{"license":{"dependent":"app","dependency":"agpl"}},"window":{"first":"2026-06-10","last":"2026-06-20"},"approver":"will"}"#
            ));
            let findings = serde_json::to_value(ledger.audit(day(9))).unwrap();
            assert_eq!(
                findings[4],
                serde_json::json!({
                    "kind": "incompatible_license",
                    "dependent": "app",
                    "dependency": "agpl",
                    "licenses": ["permissive", "network_copyleft"]
                })
            );
        }

        #[test]
        fn hostile_json_is_refused_by_the_same_rules_as_code() {
            let ledger = |packages: &str, ownership: &str, exceptions: &str| {
                serde_json::from_str::<StackLedger>(&format!(
                    r#"{{"packages":[{packages}],"ownership":[{ownership}],"exceptions":[{exceptions}]}}"#
                ))
            };
            let a = r#"{"name":"a","license":"permissive","dependencies":[]}"#;
            let owned = r#"{"domain":"d","owner":"a"}"#;
            let window = r#""window":{"first":"2026-06-01","last":"2026-06-02"}"#;
            let subject = r#""subject":{"ownership":{"domain":"d","owner":"a"}}"#;
            let excused = format!(r#"{{{subject},{window},"approver":"will"}}"#);
            assert!(ledger(a, owned, &excused).is_ok());

            for packages in [
                format!("{a},{a}"),
                a.replace("permissive", "mit"),
                a.replace(r#","dependencies":[]"#, ""),
                a.replace("[]", r#"["a/b"]"#),
                a.replace("[]", r#"[],"version":"1""#),
                a.replace(
                    "[]",
                    &format!("[{}]", vec![r#""b""#; MAX_PACKAGES + 1].join(",")),
                ),
            ] {
                assert!(ledger(&packages, "", "").is_err(), "{packages}");
            }
            let many = vec![owned; MAX_OWNERS + 1].join(",");
            for ownership in [
                r#"{"domain":"d"}"#,
                r#"{"domain":"@d/e","owner":"a"}"#,
                &many,
            ] {
                assert!(ledger("", ownership, "").is_err());
            }
            let many = vec![excused.as_str(); MAX_EXCEPTIONS + 1].join(",");
            for exceptions in [
                format!("{{{subject},{window}}}"),
                format!(r#"{{{subject},"approver":"will"}}"#),
                excused.replace(r#""owner":"a""#, r#""owner":"a","dependent":"a""#),
                excused.replace("ownership", "cycle"),
                excused.replace("will", &"w".repeat(129)),
                many,
            ] {
                assert!(ledger("", "", &exceptions).is_err());
            }
            assert!(serde_json::from_str::<StackLedger>(r#"{"packages":[]}"#).is_err());
        }

        #[test]
        fn packages_are_counted_while_they_are_read() {
            let refusal = |count: usize, dependencies: &[PackageName], rest: &str| {
                let list = serde_json::to_string(dependencies).unwrap();
                let entry =
                    |i| format!(r#"{{"name":"n{i}","license":"unknown","dependencies":{list}}},"#);
                let packages: String = (0..count).map(entry).collect();
                let json = format!(r#"{{"packages":[{packages}{rest}"#);
                let error = serde_json::from_str::<StackLedger>(&json).unwrap_err();
                error.to_string()
            };
            let distinct: Vec<_> = (0..MAX_PACKAGES).map(|i| name(&format!("d{i}"))).collect();
            let repeated = vec![name("d"); MAX_PACKAGES];
            let most = MAX_DEPENDENCIES / MAX_PACKAGES;
            // What follows is not JSON, so the error tells whether the reader got that far.
            for (count, dependencies, stops) in [
                (most, &distinct[..], false),
                (most + 1, &distinct[..], true),
                (most, &repeated[..], false),
                (most + 1, &repeated[..], true),
                (MAX_PACKAGES, &[], false),
                (MAX_PACKAGES + 1, &[], true),
            ] {
                let error = refusal(count, dependencies, "!");
                assert_eq!(error.starts_with("more than"), stops, "{error}");
            }
        }
    }
}
