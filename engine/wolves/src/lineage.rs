//! What a value descends from, by the names of its sources.
//!
//! A [`Lineage`] says how confidential a value is, whether to trust it, and which sources it comes from. It is what the
//! literature on information flow calls a label. A [`Trail`] is the lineage of all that an agent has read so far, and a
//! [`Clearance`] is what a sink accepts. A [`Parcel`] keeps a value together with its lineage, and gives it only to
//! whoever has a trail, which rises first.
//!
//! All other modules go by these, and so does whatever leaves a process. For decisions of a host inside of one process,
//! [`compact`] has a [`Trail`](compact::Trail) and a [`Clearance`](compact::Clearance) that know sources by number.
//!
//! Invariants:
//! - [`Sources`] says whether a set is some names or every source. A set that would hold more than
//!   [`MAX_LINEAGE_SOURCES`] names is every source, instead of losing one.
//! - A lineage only rises. [`Lineage::join`] is a least upper bound, and a clearance that admits a lineage admits every
//!   lower one.
//! - A [`Clearance`] decides as a [`compact::Clearance`] would if every name had a number.
//! - [`SourceRegistry::describe`] and [`SourceRegistry::resolve`] never lower anything. A source that the registry does
//!   not know stays a source, so a sink that bars every source still refuses it.
//! - A number keeps its meaning for as long as its registry lives. [`SourceRegistry::learn`] only gives names to
//!   numbers that had none, and one number never gets a name.
//! - A lineage has one written form: an object with the three axes, the names sorted, and `null` for every source. So
//!   has a clearance.
//!
//! ```
//! use wolves::lineage::{Clearance, Integrity, Lineage, Reach, SourceName, Sources, Trail};
//! use wolves::policy::DataClassification;
//!
//! let from = |name| SourceName::new(name).map(Sources::from);
//! let mail = Lineage::new(DataClassification::Confidential, Integrity::Trusted, from("mail")?);
//! let page = Lineage::new(DataClassification::Public, Integrity::Untrusted, from("web")?);
//!
//! // What is sent may hold private data, so nothing from the web may have had a say in it.
//! let send = Clearance::new(
//!     DataClassification::Confidential,
//!     Integrity::Untrusted,
//!     from("web")?,
//!     Reach::External,
//! );
//! let mut trail = Trail::new(Lineage::PRISTINE);
//! trail.raise(&mail);
//! assert!(send.admit(trail.current()).is_ok());
//! trail.raise(&page);
//! let denial = send.admit(trail.current()).unwrap_err();
//! assert_eq!(denial.to_string(), "flow denied: 1 barred source(s) in provenance");
//! # Ok::<(), wolves::lineage::LineageError>(())
//! ```

use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use core::{fmt, mem};

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize};

use crate::capability::DataClassification;
#[cfg(feature = "serde")]
use crate::decode;

mod clearance;
pub mod compact;
mod parcel;

pub use clearance::{Clearance, FlowDenial, FlowViolation};
use compact::{MAX_SOURCES, SourceId, SourceSet, Spoor};
pub use parcel::Parcel;

#[doc(inline)]
pub use crate::spoor::{Integrity, Reach};

/// Maximum length in bytes of a [`SourceName`].
pub const MAX_SOURCE_NAME_BYTES: usize = 64;
/// Maximum number of names in a [`SourceRegistry`]. [`SourceRegistry::new`] and
/// [`SourceRegistry::select`] count them as given.
///
/// One less than [`MAX_SOURCES`], so that a number is left for the sources it does not know.
pub const MAX_REGISTRY_SOURCES: usize = MAX_SOURCES - 1;
/// Maximum number of names in [`Sources`].
///
/// More than a registry holds, because one lineage may join those of several.
pub const MAX_LINEAGE_SOURCES: usize = 512;

/// Name of a source: 1 to 64 bytes of `[a-z0-9_.-]`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct SourceName(String);

impl SourceName {
    /// Validates `raw`.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, LineageError> {
        let raw = raw.as_ref();
        if raw.is_empty() {
            return Err(LineageError::EmptyName);
        }
        if raw.len() > MAX_SOURCE_NAME_BYTES {
            return Err(LineageError::NameTooLong { len: raw.len() });
        }
        let allowed =
            |byte: u8| byte.is_ascii_lowercase() || byte.is_ascii_digit() || b"_.-".contains(&byte);
        if let Some(offset) = raw.bytes().position(|byte| !allowed(byte)) {
            return Err(LineageError::InvalidNameByte { offset });
        }
        Ok(Self(raw.to_owned()))
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SourceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Every number, in order.
const NUMBERS: [SourceId; MAX_SOURCES] = {
    let mut numbers = [SourceId::new(0).unwrap(); MAX_SOURCES];
    let mut index = 1;
    while index < MAX_SOURCES {
        numbers[index] = SourceId::new(index as u8).unwrap();
        index += 1;
    }
    numbers
};

/// The sources that one host knows, each with a number.
///
/// Another registry may number them differently, so a [`SourceId`] must not outlive its own.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SourceRegistry {
    // In the order of their numbers.
    names: Vec<SourceName>,
    // The numbers, in the order of their names.
    sorted: Vec<u8>,
}

impl SourceRegistry {
    /// Builds the registry of `names`, given in any order and with repeats. Numbers them in sorted
    /// order.
    ///
    /// Reads at most one name past [`MAX_REGISTRY_SOURCES`].
    pub fn new(names: impl IntoIterator<Item = SourceName>) -> Result<Self, LineageError> {
        let mut given = Vec::new();
        for name in names {
            if given.len() == MAX_REGISTRY_SOURCES {
                return Err(LineageError::TooManySources);
            }
            given.push(name);
        }
        given.sort_unstable();
        given.dedup();
        Ok(Self {
            sorted: (0..given.len() as u8).collect(),
            names: given,
        })
    }

    /// Gives the next numbers to those of `names` that have none, for a lineage from elsewhere.
    ///
    /// [`Self::resolve`] is exact for a name that was learned before, and [`Self::describe`] can say
    /// it again. No number changes, so trails and clearances stay valid. One that was made while a name
    /// was unknown still covers it, and may also cover names that were learned since.
    ///
    /// Returns `false` and changes nothing if the registry would have more than
    /// [`MAX_REGISTRY_SOURCES`] names, or if more than [`MAX_LINEAGE_SOURCES`] are given, repeats
    /// included. That needs no handling: what is not learned stays unknown, and a lineage that has it
    /// rises. Reads at most one name past the first limit that it meets.
    ///
    /// Whoever writes the lineages can use up the room. So a host gives its own names to [`Self::new`],
    /// and learns only from whom it has authenticated.
    pub fn learn<'a>(&mut self, names: impl IntoIterator<Item = &'a SourceName>) -> bool {
        let mut new: Vec<&SourceName> = Vec::new();
        for (index, name) in names.into_iter().enumerate() {
            if index == MAX_LINEAGE_SOURCES {
                return false;
            }
            if self.place(name.as_str()).is_ok() {
                continue;
            }
            if let Err(place) = new.binary_search(&name) {
                if self.names.len() + new.len() == MAX_REGISTRY_SOURCES {
                    return false;
                }
                new.insert(place, name);
            }
        }
        for name in new {
            if let Err(place) = self.place(name.as_str()) {
                self.sorted.insert(place, self.names.len() as u8);
                self.names.push(name.clone());
            }
        }
        true
    }

    /// Finds `name` in `sorted`, or the place where it belongs.
    fn place(&self, name: &str) -> Result<usize, usize> {
        self.sorted
            .binary_search_by(|&number| self.names[usize::from(number)].as_str().cmp(name))
    }

    /// Iterates the numbers in order, each with its name.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (SourceId, &SourceName)> {
        NUMBERS.into_iter().zip(&self.names)
    }

    /// Returns the number of the source called `name`.
    pub fn id(&self, name: &str) -> Option<SourceId> {
        SourceId::new(self.sorted[self.place(name).ok()?])
    }

    /// Returns the name of the source numbered `id`.
    pub fn name(&self, id: SourceId) -> Option<&SourceName> {
        self.names.get(usize::from(id.index()))
    }

    /// Returns the set of `names`, and refuses the first one that is not registered.
    ///
    /// For what a host configures, such as the sources that a sink bars. There, a name that nobody
    /// knows is a mistake, and leaving it out would open the sink.
    ///
    /// Reads at most one name past [`MAX_REGISTRY_SOURCES`].
    pub fn select<N: AsRef<str>>(
        &self,
        names: impl IntoIterator<Item = N>,
    ) -> Result<SourceSet, LineageError> {
        let mut set = SourceSet::EMPTY;
        for (index, name) in names.into_iter().enumerate() {
            if index == MAX_REGISTRY_SOURCES {
                return Err(LineageError::TooManySources);
            }
            let id = self.id(name.as_ref());
            set = set.with(id.ok_or(LineageError::UnknownSource { index })?);
        }
        Ok(set)
    }

    /// Names the sources of `spoor`.
    ///
    /// A number that is not registered becomes every source, because its name is lost.
    pub fn describe(&self, spoor: Spoor) -> Lineage {
        Lineage {
            confidentiality: spoor.confidentiality(),
            integrity: spoor.integrity(),
            sources: self.names_of(spoor.sources()),
        }
    }

    /// Names `sources`, such as those that a sink bars or that a denial reports.
    ///
    /// They become every source if one of them has no name.
    pub fn names_of(&self, sources: SourceSet) -> Sources {
        let names = sources.iter().map(|id| self.name(id).cloned());
        let mut names: Option<Vec<_>> = names.collect();
        names.iter_mut().for_each(|names| names.sort_unstable());
        Sources(names)
    }

    /// Numbers the sources of `lineage`, to raise a trail with.
    ///
    /// Names that are not registered become all the numbers that this registry does not use. A sink
    /// that bars registered sources decides as if they were absent, and one that bars every source
    /// refuses them. What they were called is lost, and [`Self::describe`] then says every source. To
    /// pass a lineage on, [`Self::learn`] its names first.
    pub fn resolve(&self, lineage: &Lineage) -> Spoor {
        let sources = self.numbers(lineage.sources());
        Spoor::new(lineage.confidentiality, lineage.integrity, sources)
    }

    /// Returns the numbers of `sources`.
    fn numbers(&self, sources: &Sources) -> SourceSet {
        let unused = self.unused();
        sources.names().map_or(SourceSet::ALL, |names| {
            names
                .iter()
                .map(|name| self.id(name.as_str()).map_or(unused, SourceSet::single))
                .fold(SourceSet::EMPTY, SourceSet::union)
        })
    }

    /// The numbers without a name. There is always one.
    fn unused(&self) -> SourceSet {
        (0..MAX_SOURCES as u8)
            .skip(self.names.len())
            .filter_map(SourceId::new)
            .fold(SourceSet::EMPTY, SourceSet::with)
    }
}

/// Set of sources by name: some names, or every source there is.
///
/// Every source is a state of its own. It stands for a set that outgrew [`MAX_LINEAGE_SOURCES`], and for
/// evidence whose sources are not known.
///
/// In JSON that state is `null`. So an `Option` of this in a type of your own does not keep it: `Some(ALL)` is read
/// back as `None`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
// Sorted and without repeats. `None` is every source.
pub struct Sources(Option<Vec<SourceName>>);

impl Sources {
    /// No source.
    pub const EMPTY: Self = Self(Some(Vec::new()));
    /// Every source, also those that nobody has named yet.
    pub const ALL: Self = Self(None);

    /// Collects `names`, given in any order and with repeats.
    ///
    /// Reads at most one name past [`MAX_LINEAGE_SOURCES`].
    pub fn new(names: impl IntoIterator<Item = SourceName>) -> Result<Self, LineageError> {
        let mut given = Vec::new();
        for name in names {
            if given.len() == MAX_LINEAGE_SOURCES {
                return Err(LineageError::TooManyNames);
            }
            given.push(name);
        }
        given.sort_unstable();
        given.dedup();
        Ok(Self(Some(given)))
    }

    /// Returns the names in order, or `None` for every source.
    pub fn names(&self) -> Option<&[SourceName]> {
        self.0.as_deref()
    }

    /// Returns `true` when there is no source.
    pub fn is_empty(&self) -> bool {
        self.names().is_some_and(<[_]>::is_empty)
    }

    /// Returns `true` when `name` is one of the sources.
    pub fn contains(&self, name: &SourceName) -> bool {
        self.names()
            .is_none_or(|names| names.binary_search(name).is_ok())
    }

    /// Returns `true` when `other` has all of these sources.
    pub fn is_subset(&self, other: &Self) -> bool {
        match (self.names(), other.names()) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(mine), Some(_)) => mine.iter().all(|name| other.contains(name)),
        }
    }

    /// The sources of both. More than [`MAX_LINEAGE_SOURCES`] names become every source.
    #[must_use]
    pub fn union(&self, other: &Self) -> Self {
        let (Some(mine), Some(theirs)) = (self.names(), other.names()) else {
            return Self::ALL;
        };
        let new = theirs.iter().filter(|name| !self.contains(name));
        if mine.len() + new.clone().count() > MAX_LINEAGE_SOURCES {
            return Self::ALL;
        }
        let mut names: Vec<_> = mine.iter().chain(new).cloned().collect();
        names.sort_unstable();
        Self(Some(names))
    }

    /// The sources that are in both.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self {
        match (self.names(), other.names()) {
            (None, _) => other.clone(),
            (_, None) => self.clone(),
            (Some(mine), Some(_)) => {
                let shared = mine.iter().filter(|name| other.contains(name));
                Self(Some(shared.cloned().collect()))
            }
        }
    }
}

/// The set of that one source.
impl From<SourceName> for Sources {
    fn from(name: SourceName) -> Self {
        Self(Some(vec![name]))
    }
}

/// Writes the names with a comma between them, or `every source`, or `no source`.
impl fmt::Display for Sources {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.names() {
            None => f.write_str("every source"),
            Some([]) => f.write_str("no source"),
            Some([first, more @ ..]) => {
                write!(f, "{first}")?;
                more.iter().try_for_each(|name| write!(f, ", {name}"))
            }
        }
    }
}

/// What a value descends from: how confidential it is, whether to trust it, and its sources by name.
///
/// It is evidence, as a [`Spoor`] is. To act on one, raise a trail with it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Lineage {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: Sources,
}

impl Lineage {
    /// The lowest lineage: public, trusted, no sources.
    pub const PRISTINE: Self = Self::new(
        DataClassification::Public,
        Integrity::Trusted,
        Sources::EMPTY,
    );

    /// The highest lineage: restricted, untrusted, every source.
    ///
    /// For evidence that cannot be read or trusted.
    pub const TOP: Self = Self::new(
        DataClassification::Restricted,
        Integrity::Untrusted,
        Sources::ALL,
    );

    /// Constructs a lineage from its three axes.
    pub const fn new(
        confidentiality: DataClassification,
        integrity: Integrity,
        sources: Sources,
    ) -> Self {
        Self {
            confidentiality,
            integrity,
            sources,
        }
    }

    /// Returns the confidentiality axis.
    pub const fn confidentiality(&self) -> DataClassification {
        self.confidentiality
    }

    /// Returns the integrity axis.
    pub const fn integrity(&self) -> Integrity {
        self.integrity
    }

    /// Returns the provenance axis.
    pub const fn sources(&self) -> &Sources {
        &self.sources
    }

    /// Least upper bound: the higher confidentiality, the weaker integrity, the sources of both.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        Self {
            confidentiality: self.confidentiality.max(other.confidentiality),
            integrity: self.integrity.min(other.integrity),
            sources: self.sources.union(&other.sources),
        }
    }

    /// Returns `true` when `other` is at least as high on every axis.
    pub fn flows_to(&self, other: &Self) -> bool {
        self.confidentiality <= other.confidentiality
            && self.integrity >= other.integrity
            && self.sources.is_subset(&other.sources)
    }
}

/// The lineage of one agent session, which only rises. [`compact::Trail`] is the one by number.
///
/// It is the only record that a host needs of what the session has read. What the host decides,
/// reports, or asks a person about is [`Self::current`], or its [join](Lineage::join) with what is
/// about to be read. It cannot be cloned, because a copy taken before a read would know less.
#[derive(Debug, Eq, PartialEq)]
pub struct Trail {
    current: Lineage,
}

impl Trail {
    /// Starts a trail at `floor`, the lineage of what the session holds before it reads anything.
    pub const fn new(floor: Lineage) -> Self {
        Self { current: floor }
    }

    /// Returns the current lineage.
    pub const fn current(&self) -> &Lineage {
        &self.current
    }

    /// Joins `lineage` into the trail. Returns the lineage from before if this changed it.
    ///
    /// The order in which lineages come makes no difference, nor does joining some of them first.
    pub fn raise(&mut self, lineage: &Lineage) -> Option<Lineage> {
        if lineage.flows_to(&self.current) {
            return None;
        }
        let raised = self.current.join(lineage);
        Some(mem::replace(&mut self.current, raised))
    }
}

impl Spoor {
    /// The highest label: restricted, untrusted, every source.
    ///
    /// For evidence that cannot be read or trusted.
    pub const TOP: Self = Self::new(
        DataClassification::Restricted,
        Integrity::Untrusted,
        SourceSet::ALL,
    );
}

/// Error returned for a name, registry, or lineage that is refused. Never holds the rejected text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum LineageError {
    /// The source name was empty.
    EmptyName,
    /// The source name exceeded [`MAX_SOURCE_NAME_BYTES`].
    NameTooLong {
        /// Length in bytes of the rejected name.
        len: usize,
    },
    /// The source name held a byte outside `[a-z0-9_.-]`.
    InvalidNameByte {
        /// Offset of the first such byte.
        offset: usize,
    },
    /// A registry, or a selection from one, was given more than [`MAX_REGISTRY_SOURCES`] names.
    TooManySources,
    /// [`Sources`] were given more than [`MAX_LINEAGE_SOURCES`] names.
    TooManyNames,
    /// A name is not in the registry.
    UnknownSource {
        /// Position of the first such name.
        index: usize,
    },
}

impl fmt::Display for LineageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyName => f.write_str("source name must not be empty"),
            Self::NameTooLong { len } => write!(
                f,
                "source name length {len} exceeds maximum of {MAX_SOURCE_NAME_BYTES} bytes"
            ),
            Self::InvalidNameByte { offset } => {
                write!(f, "source name has an invalid byte at offset {offset}")
            }
            Self::TooManySources => {
                write!(f, "more than {MAX_REGISTRY_SOURCES} sources for a registry")
            }
            Self::TooManyNames => write!(f, "more than {MAX_LINEAGE_SOURCES} names in a set"),
            Self::UnknownSource { index } => write!(f, "source {index} is not registered"),
        }
    }
}

impl core::error::Error for LineageError {}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for SourceName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a source name", |raw| Self::new(raw))
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for Sources {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let names: Option<decode::Bounded<_, MAX_LINEAGE_SOURCES>> =
            Option::deserialize(deserializer)?;
        names.map_or(Ok(Self::ALL), |names| {
            Self::new(names.0).map_err(serde::de::Error::custom)
        })
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for Lineage {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "Lineage")]
        struct RawLineage {
            #[serde(deserialize_with = "decode::strictly")]
            confidentiality: DataClassification,
            #[serde(deserialize_with = "decode::strictly")]
            integrity: Integrity,
            // Named here, so that a missing field is an error and not every source.
            #[serde(deserialize_with = "Sources::deserialize")]
            sources: Sources,
        }
        let raw = RawLineage::deserialize(decode::Strict(deserializer))?;
        Ok(Self::new(raw.confidentiality, raw.integrity, raw.sources))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use alloc::{format, string::ToString};

    use proptest::prelude::*;

    use super::{DataClassification::*, Integrity::*, *};

    fn name(raw: &str) -> SourceName {
        SourceName::new(raw).unwrap()
    }

    fn registry(names: &[&str]) -> SourceRegistry {
        SourceRegistry::new(names.iter().map(name_of)).unwrap()
    }

    fn name_of(raw: &&str) -> SourceName {
        name(raw)
    }

    pub(crate) fn sources(names: &[&str]) -> Sources {
        Sources::new(names.iter().map(name_of)).unwrap()
    }

    pub(crate) fn lineage(
        class: DataClassification,
        integrity: Integrity,
        names: &[&str],
    ) -> Lineage {
        Lineage::new(class, integrity, sources(names))
    }

    /// `count` different names from `first` on.
    pub(crate) fn numbered(first: usize, count: usize) -> impl Iterator<Item = SourceName> {
        (first..first + count).map(|index| name(&format!("s{index}")))
    }

    #[test]
    fn a_name_has_one_spelling() {
        for raw in ["a", "mail", "web-1", "a_b.c", "0", "-", &"x".repeat(64)] {
            assert_eq!(name(raw).as_str(), raw);
            assert_eq!(name(raw).to_string(), raw);
        }
        assert_eq!(SourceName::new(""), Err(LineageError::EmptyName));
        let long = SourceName::new("x".repeat(65));
        assert_eq!(long, Err(LineageError::NameTooLong { len: 65 }));
        for (raw, offset) in [
            ("Mail", 0),
            ("a b", 1),
            ("a/b", 1),
            ("ma\u{ef}l", 2),
            ("a\n", 1),
        ] {
            let refused = SourceName::new(raw);
            assert_eq!(
                refused,
                Err(LineageError::InvalidNameByte { offset }),
                "{raw}"
            );
        }
    }

    #[test]
    fn a_registry_numbers_names_in_order() {
        let known = registry(&["web", "mail", "web", "calendar"]);
        assert_eq!(known.names, ["calendar", "mail", "web"].map(name));
        assert_eq!(known.iter().len(), 3);
        for (index, (id, name)) in known.iter().enumerate() {
            assert_eq!(usize::from(id.index()), index);
            assert_eq!(known.id(name.as_str()), Some(id));
            assert_eq!(known.name(id), Some(name));
        }
        assert_eq!(known.id("Web"), None);
        assert_eq!(known.name(SourceId::new(3).unwrap()), None);
        assert_eq!(SourceRegistry::default().id("web"), None);
    }

    #[test]
    fn a_registry_of_any_size_has_a_number_for_what_it_does_not_know() {
        for size in 0..=MAX_REGISTRY_SOURCES {
            let known = SourceRegistry::new(numbered(0, size)).unwrap();
            let every = known.select(known.iter().map(|(_, name)| name.as_str()));
            let stranger = known.resolve(&lineage(Public, Trusted, &["stranger"]));
            assert_eq!(
                stranger.sources(),
                SourceSet::ALL.difference(every.unwrap())
            );
            assert!(!stranger.sources().is_empty(), "{size}");
            assert_eq!(known.describe(stranger).sources(), &Sources::ALL);
        }
        let full = SourceRegistry::new(numbered(0, MAX_SOURCES));
        assert_eq!(full, Err(LineageError::TooManySources));
        // The iterator has no end, so it is read to one past the limit and no further.
        let endless = SourceRegistry::new(core::iter::repeat_with(|| name("a")));
        assert_eq!(endless, Err(LineageError::TooManySources));
    }

    #[test]
    fn a_learned_name_can_be_passed_on() {
        let mut ours = registry(&["mail", "web"]);
        let read = lineage(Internal, Trusted, &["web", "drive", "calendar"]);
        assert_eq!(ours.describe(ours.resolve(&read)).sources(), &Sources::ALL);

        let before = ours.clone();
        assert!(ours.learn(read.sources().names().unwrap()));
        assert_eq!(ours.describe(ours.resolve(&read)), read);
        // The new names follow, and are sorted however they came.
        let numbered = ["mail", "web", "calendar", "drive"].map(name);
        assert_eq!(ours.names, numbered);
        let mut other_way = before.clone();
        assert!(other_way.learn(&["drive", "web", "calendar", "drive"].map(name)));
        assert_eq!(other_way, ours);
        for (index, name) in numbered.iter().enumerate() {
            let id = SourceId::new(index as u8).unwrap();
            assert_eq!(ours.id(name.as_str()), Some(id));
            assert_eq!(ours.name(id), Some(name));
        }
        // Nothing here is new.
        assert!(ours.learn(&numbered) && ours.learn(&[]));
        assert_eq!(ours, other_way);

        // What it still does not know, and what descends from everything, stays every source.
        let more = read.join(&lineage(Public, Trusted, &["dns"]));
        assert_eq!(ours.describe(ours.resolve(&more)).sources(), &Sources::ALL);
        assert_eq!(ours.describe(Spoor::TOP), Lineage::TOP);
    }

    #[test]
    fn a_registry_learns_all_of_the_names_or_none() {
        for size in [0, 1, 100, MAX_REGISTRY_SOURCES] {
            let known = SourceRegistry::new(numbered(0, size)).unwrap();
            let room = MAX_REGISTRY_SOURCES - size;
            // Names that are known, and repeats, take no room.
            let names = |count| {
                let new: Vec<_> = numbered(size, count).collect();
                let old = known.names.iter().cloned();
                old.chain(new.clone()).chain(new).collect::<Vec<_>>()
            };
            let mut full = known.clone();
            assert!(full.learn(&names(room)));
            assert_eq!(full.names.len(), MAX_REGISTRY_SOURCES);
            assert_eq!(&full.names[..size], &known.names[..]);

            let mut same = known.clone();
            assert!(!same.learn(&names(room + 1)));
            assert_eq!(same, known);
            // It reads no further than the first name that does not fit.
            let new: Vec<_> = numbered(size, room + 1).collect();
            assert!(
                !same.learn(
                    new.iter()
                        .chain(core::iter::repeat_with(|| panic!("read on")))
                )
            );
            assert_eq!(same, known);

            // Even then, the last number has no name, and stands for a stranger.
            let last = SourceId::new(MAX_SOURCES as u8 - 1).unwrap();
            assert!(!full.learn(&[name("stranger")]));
            assert_eq!(full.name(last), None);
            let stranger = full.resolve(&lineage(Public, Trusted, &["stranger"]));
            assert_eq!(stranger.sources(), SourceSet::single(last));
            assert_eq!(full.describe(stranger).sources(), &Sources::ALL);
        }
    }

    #[test]
    fn a_registry_reads_no_more_names_than_a_lineage_has() {
        // Neither a known name nor a repeated one takes room, so only their number ends the reading.
        let (web, mail) = (name("web"), name("mail"));
        for (given, len) in [(&web, 1), (&mail, 2)] {
            let mut known = registry(&["web"]);
            let same = known.clone();
            assert!(!known.learn(core::iter::repeat_n(given, MAX_LINEAGE_SOURCES + 1)));
            assert!(!known.learn(core::iter::repeat(given)));
            assert_eq!(known, same);
            assert!(known.learn(core::iter::repeat_n(given, MAX_LINEAGE_SOURCES)));
            assert_eq!(known.names.len(), len);
        }
    }

    #[test]
    fn a_set_of_sources_is_named_in_order_or_not_at_all() {
        let mut known = registry(&["mail", "web"]);
        assert!(known.learn(&[name("drive")]));
        let all = known.select(["web", "drive", "mail"]).unwrap();
        assert_eq!(known.names_of(all), sources(&["web", "mail", "drive"]));
        assert_eq!(known.names_of(SourceSet::EMPTY), Sources::EMPTY);
        let unnamed = all.with(SourceId::new(3).unwrap());
        assert_eq!(known.names_of(unnamed), Sources::ALL);
        assert_eq!(known.names_of(SourceSet::ALL), Sources::ALL);
    }

    #[test]
    fn an_unknown_name_in_a_configuration_is_refused() {
        let known = registry(&["mail", "web"]);
        let web = SourceSet::single(known.id("web").unwrap());
        assert_eq!(known.select(["web", "web"]), Ok(web));
        assert_eq!(known.select::<&str>([]), Ok(SourceSet::EMPTY));
        let refused = known.select(["web", "wbe", "x"]);
        assert_eq!(refused, Err(LineageError::UnknownSource { index: 1 }));

        // Repeats count as given, and an endless iterator is read to one past the limit.
        let repeated = core::iter::repeat_n("web", MAX_REGISTRY_SOURCES);
        assert_eq!(known.select(repeated.clone()), Ok(web));
        let refused = known.select(repeated.chain(["wbe"]));
        assert_eq!(refused, Err(LineageError::TooManySources));
        let refused = known.select(core::iter::repeat("web"));
        assert_eq!(refused, Err(LineageError::TooManySources));
    }

    #[test]
    fn describing_and_resolving_never_lower_a_label() {
        let known = registry(&["mail", "web"]);
        let ids = [0, 1, 2, 127].map(|index| SourceId::new(index).unwrap());
        for members in 0..16u8 {
            let sources = (0..4)
                .filter(|bit| members & (1 << bit) != 0)
                .fold(SourceSet::EMPTY, |set, bit| set.with(ids[bit]));
            let spoor = Spoor::new(Internal, Untrusted, sources);
            let back = known.resolve(&known.describe(spoor));
            assert!(spoor.flows_to(back));
            // Exact as long as every number has a name.
            assert_eq!(back == spoor, members < 4, "{sources:?}");
        }
        assert_eq!(known.describe(Spoor::PRISTINE), Lineage::PRISTINE);
        assert_eq!(known.describe(Spoor::TOP), Lineage::TOP);
        assert_eq!(known.resolve(&Lineage::TOP), Spoor::TOP);
        assert!(Spoor::new(Restricted, Untrusted, SourceSet::ALL).flows_to(Spoor::TOP));
    }

    #[test]
    fn a_name_crosses_registries_that_number_it_differently() {
        let sender = registry(&["mail", "web"]);
        let receiver = registry(&["calendar", "drive", "web"]);
        assert_ne!(sender.id("web"), receiver.id("web"));

        let read = Spoor::new(Public, Untrusted, sender.select(["mail", "web"]).unwrap());
        let sent = sender.describe(read);
        let barred = receiver.select(["web"]).unwrap();
        let sink = compact::Clearance::new(Confidential, Untrusted, barred, Reach::Local);
        let mut trail = compact::Trail::new(Spoor::PRISTINE);
        trail.raise(receiver.resolve(&sent));
        let denial = sink.admit(trail.current()).unwrap_err();
        assert_eq!(denial.violations().count(), 1);
        // What is passed on still has the name that the receiver does not know.
        assert_eq!(sent.sources(), &sources(&["mail", "web"]));
    }

    #[test]
    fn too_many_names_become_every_source_and_not_fewer() {
        let of = |first, count| {
            let sources = Sources::new(numbered(first, count)).unwrap();
            Lineage::new(Internal, Trusted, sources)
        };
        let full = of(0, 256).join(&of(256, 256));
        assert_eq!(full.sources().names().unwrap().len(), MAX_LINEAGE_SOURCES);
        assert_eq!(full.join(&of(0, 512)), full);

        let over = full.join(&of(512, 1));
        // The other axes are known, and stay.
        assert_eq!(over, Lineage::new(Internal, Trusted, Sources::ALL));
        assert!(full.flows_to(&over) && !over.flows_to(&full));
        assert_eq!(over.join(&Lineage::PRISTINE), over);

        let over = Sources::new(numbered(0, MAX_LINEAGE_SOURCES + 1));
        assert_eq!(over, Err(LineageError::TooManyNames));
        let endless = Sources::new(core::iter::repeat_with(|| name("a")));
        assert_eq!(endless, Err(LineageError::TooManyNames));
    }

    #[test]
    fn a_trail_reaches_one_lineage_however_its_reads_are_grouped() {
        let floor = lineage(Internal, Trusted, &["ambient"]);
        // Together with the floor, the first two fill a lineage, and the last is one name too many.
        for (counts, full) in [([300, 211, 0], true), ([300, 211, 1], false)] {
            let [a, b, c] = counts.map(|count| {
                let first = 1000 * count;
                let sources = Sources::new(numbered(first, count)).unwrap();
                Lineage::new(Public, Trusted, sources)
            });
            let mut one_by_one = Trail::new(floor.clone());
            for read in [&a, &b, &c, &a] {
                one_by_one.raise(read);
            }
            let mut at_once = Trail::new(floor.clone());
            at_once.raise(&c.join(&b).join(&a));
            assert_eq!(one_by_one, at_once);
            let names = at_once.current().sources().names();
            assert_eq!(names.map(<[_]>::len), full.then_some(MAX_LINEAGE_SOURCES));
        }
    }

    #[test]
    fn a_trail_says_what_it_was_when_it_rises() {
        let floor = lineage(Internal, Trusted, &["mail"]);
        let mut trail = Trail::new(floor.clone());
        assert_eq!(trail.raise(&Lineage::PRISTINE), None);
        assert_eq!(trail.raise(&floor), None);
        // Each axis alone is a rise.
        let rises = [
            lineage(Confidential, Trusted, &[]),
            lineage(Public, Untrusted, &[]),
            lineage(Public, Trusted, &["web"]),
        ];
        let mut before = floor;
        for rise in rises {
            let next = before.join(&rise);
            assert_eq!(trail.raise(&rise), Some(before));
            assert_eq!(trail.current(), &next);
            before = next;
        }
        assert_eq!(before, lineage(Confidential, Untrusted, &["mail", "web"]));
    }

    #[test]
    fn a_set_says_whether_it_is_every_source() {
        for (set, text) in [
            (Sources::ALL, "every source"),
            (Sources::EMPTY, "no source"),
            (sources(&["web"]), "web"),
            (sources(&["web", "mail", "web"]), "mail, web"),
        ] {
            assert_eq!(set.to_string(), text);
            assert_eq!(set.is_empty(), set == Sources::EMPTY);
        }
        assert_eq!(Sources::from(name("web")), sources(&["web"]));
        assert!(Sources::ALL.contains(&name("anything")));
        assert!(!sources(&["mail"]).contains(&name("web")));
    }

    #[test]
    fn errors_say_what_and_where_but_not_the_text() {
        let known = registry(&["web"]);
        for (error, text) in [
            (
                SourceName::new("").unwrap_err(),
                "source name must not be empty",
            ),
            (
                SourceName::new("SECRET").unwrap_err(),
                "source name has an invalid byte at offset 0",
            ),
            (
                SourceName::new("x".repeat(70)).unwrap_err(),
                "source name length 70 exceeds maximum of 64 bytes",
            ),
            (
                known.select(["secret"]).unwrap_err(),
                "source 0 is not registered",
            ),
            (
                LineageError::TooManySources,
                "more than 127 sources for a registry",
            ),
            (LineageError::TooManyNames, "more than 512 names in a set"),
        ] {
            assert_eq!(error.to_string(), text);
        }
    }

    /// Every source, or some of `s0` to `s5`.
    fn arb_sources() -> impl Strategy<Value = Sources> {
        let names = proptest::collection::vec(0..6usize, 0..5);
        proptest::option::weighted(0.9, names).prop_map(|indexes| {
            indexes.map_or(Sources::ALL, |indexes| {
                let names = indexes.iter().map(|index| name(&format!("s{index}")));
                Sources::new(names).unwrap()
            })
        })
    }

    pub(crate) fn lineages() -> impl Strategy<Value = Lineage> {
        (0..4usize, any::<bool>(), arb_sources()).prop_map(|(class, trusted, sources)| {
            let integrity = if trusted { Trusted } else { Untrusted };
            Lineage::new(DataClassification::ALL[class], integrity, sources)
        })
    }

    proptest! {
        #[test]
        fn join_is_the_least_upper_bound(a in lineages(), b in lineages(), c in lineages()) {
            let both = a.join(&b);
            prop_assert_eq!(&both, &b.join(&a));
            prop_assert_eq!(&a.join(&a), &a);
            prop_assert_eq!(both.join(&c), a.join(&b.join(&c)));
            prop_assert!(a.flows_to(&both) && b.flows_to(&both));
            prop_assert_eq!(both.flows_to(&c), a.flows_to(&c) && b.flows_to(&c));
            prop_assert_eq!(a.flows_to(&b), both == b);
            prop_assert!(Lineage::PRISTINE.flows_to(&a) && a.flows_to(&Lineage::TOP));
        }

        #[test]
        fn a_set_is_what_it_contains(a in arb_sources(), b in arb_sources()) {
            // `s6` stands for the names that neither has.
            for member in numbered(0, 7) {
                let (mine, theirs) = (a.contains(&member), b.contains(&member));
                prop_assert_eq!(a.union(&b).contains(&member), mine || theirs);
                prop_assert_eq!(a.intersect(&b).contains(&member), mine && theirs);
            }
            prop_assert_eq!(a.is_subset(&b), a.union(&b) == b);
            prop_assert_eq!(a.is_subset(&b), a.intersect(&b) == a);
        }

        #[test]
        fn any_text_is_refused_or_kept_as_it_is(raw in "[a-z0-9_.-]{0,70}|.{0,20}") {
            let valid = !raw.is_empty()
                && raw.len() <= MAX_SOURCE_NAME_BYTES
                && raw.chars().all(|c| matches!(c, 'a'..='z' | '0'..='9' | '_' | '.' | '-'));
            let read = SourceName::new(&raw);
            prop_assert_eq!(read.is_ok(), valid);
            prop_assert!(!read.is_ok_and(|name| name.as_str() != raw));
        }

        #[test]
        fn a_registry_keeps_joins_and_order(a in lineages(), b in lineages()) {
            let known = registry(&["s0", "s2", "s4"]);
            prop_assert!(a.flows_to(&known.describe(known.resolve(&a))));
            let (low, high) = (known.resolve(&a), known.resolve(&b));
            prop_assert_eq!(known.resolve(&a.join(&b)), low.join(high));
            prop_assert!(!a.flows_to(&b) || low.flows_to(high));
        }

        #[test]
        fn l6_learning_keeps_what_was_numbered_before(
            all in proptest::collection::vec(lineages(), 1..5),
            barred in lineages()
        ) {
            let mut known = registry(&["s0", "s2", "s4"]);
            let bar = |known: &SourceRegistry| known.numbers(barred.sources());
            let mut bars = vec![bar(&known)];
            let mut trails = Vec::new();
            for lineage in &all {
                let old = known.clone();
                trails.push((lineage, old.resolve(lineage)));
                prop_assert!(known.learn(lineage.sources().names().unwrap_or_default()));
                let new = known.resolve(lineage);
                prop_assert_eq!(&known.describe(new), lineage);
                prop_assert_eq!(&known.names[..old.names.len()], &old.names[..]);
                // The number that it has now is among those that stood for it.
                prop_assert!(new.flows_to(old.resolve(lineage)));
                trails.push((lineage, new));
                bars.push(bar(&known));
            }
            // Whatever was numbered first, the clearance or the trail, a barred name is found.
            for (lineage, trail) in trails {
                let shared = !lineage.sources().intersect(barred.sources()).is_empty();
                for &bars in &bars {
                    let sink = compact::Clearance::new(Restricted, Untrusted, bars, Reach::Local);
                    prop_assert!(!shared || sink.admit(trail).is_err());
                }
            }
        }

        #[test]
        fn a_registry_decides_like_one_that_knows_every_name(a in lineages(), bar in 0..9u8) {
            let known = registry(&["s0", "s2", "s4"]);
            let everyone = registry(&["s0", "s1", "s2", "s3", "s4", "s5"]);
            let decide = |registry: &SourceRegistry| {
                let names = known.names.iter().enumerate();
                let listed = names.filter(|(index, _)| bar & (1 << index) != 0);
                let barred = if bar == 8 {
                    SourceSet::ALL
                } else {
                    registry.select(listed.map(|(_, name)| name.as_str())).unwrap()
                };
                compact::Clearance::new(Internal, Untrusted, barred, Reach::External)
                    .admit(registry.resolve(&a))
                    .is_ok()
            };
            prop_assert_eq!(decide(&known), decide(&everyone));
        }
    }

    #[cfg(feature = "serde")]
    mod wire {
        use serde::de::DeserializeOwned;
        use serde_json::Value;

        use super::*;

        fn read<T: DeserializeOwned>(json: &str) -> Result<T, serde_json::Error> {
            serde_json::from_str(json)
        }

        /// As its docs say. By itself it keeps that every source is in it.
        #[test]
        fn all_sources_in_an_option_are_read_back_as_none() {
            let json = serde_json::to_string(&Some(Sources::ALL)).unwrap();
            assert_eq!(read::<Option<Sources>>(&json).unwrap(), None);
            assert_eq!(read::<Sources>(&json).unwrap(), Sources::ALL);
        }

        #[test]
        fn a_lineage_has_one_written_form() {
            for (value, json) in [
                (
                    lineage(Confidential, Untrusted, &["web", "mail"]),
                    r#"{"confidentiality":"confidential","integrity":"untrusted","sources":["mail","web"]}"#,
                ),
                (
                    Lineage::PRISTINE,
                    r#"{"confidentiality":"public","integrity":"trusted","sources":[]}"#,
                ),
                (
                    Lineage::TOP,
                    r#"{"confidentiality":"restricted","integrity":"untrusted","sources":null}"#,
                ),
            ] {
                assert_eq!(serde_json::to_string(&value).unwrap(), json);
                assert_eq!(read::<Lineage>(json).unwrap(), value);
            }
        }

        #[test]
        fn another_form_of_a_lineage_is_refused() {
            let long = format!("{:?}", vec!["a"; MAX_LINEAGE_SOURCES + 1]);
            for (confidentiality, integrity, sources) in [
                (r#""Public""#, r#""trusted""#, "[]"),
                (r#"{"public":null}"#, r#""trusted""#, "[]"),
                (r#""public""#, r#"{"trusted":null}"#, "[]"),
                ("0", r#""trusted""#, "[]"),
                (r#""public""#, "null", "[]"),
                (r#""public""#, r#""trusted""#, r#""all""#),
                (r#""public""#, r#""trusted""#, r#"["Web"]"#),
                (r#""public""#, r#""trusted""#, r#"[""]"#),
                (r#""public""#, r#""trusted""#, "[1]"),
                (r#""public""#, r#""trusted""#, "[null]"),
                (r#""public""#, r#""trusted""#, &long),
            ] {
                let json = format!(
                    r#"{{"confidentiality":{confidentiality},"integrity":{integrity},"sources":{sources}}}"#
                );
                assert!(read::<Lineage>(&json).is_err(), "{json:.120}");
            }
            for json in [
                // The same values as a list, which a derived decoder takes.
                r#"["public","trusted",[]]"#,
                r#"{"confidentiality":"public","integrity":"trusted"}"#,
                r#"{"confidentiality":"public","sources":[]}"#,
                r#"{"confidentiality":"public","integrity":"trusted","sources":[],"note":1}"#,
                r#"{"confidentiality":"public","integrity":"trusted","sources":[],"sources":[]}"#,
                "null",
                r#""public""#,
            ] {
                assert!(read::<Lineage>(json).is_err(), "{json}");
            }
            // Names in any order, and with repeats, are a set like any other here.
            let loose =
                r#"{"sources":["b","a","b"],"integrity":"trusted","confidentiality":"public"}"#;
            assert_eq!(
                read::<Lineage>(loose).unwrap(),
                lineage(Public, Trusted, &["a", "b"])
            );
        }

        #[test]
        fn a_name_is_measured_before_it_is_copied() {
            use crate::decode::tests::Lent;

            assert_eq!(SourceName::deserialize(Lent("web")).unwrap(), name("web"));
            assert!(SourceName::deserialize(Lent("Web")).is_err());
        }

        /// JSON shaped much like a lineage, with parts that are not.
        fn arb_json() -> impl Strategy<Value = Value> {
            let leaf = prop_oneof![
                Just(Value::Null),
                any::<i64>().prop_map(Value::from),
                proptest::sample::select(vec!["public", "restricted", "trusted", "web", "Web", ""])
                    .prop_map(Value::from),
            ];
            let field =
                proptest::sample::select(vec!["confidentiality", "integrity", "sources", "note"]);
            leaf.prop_recursive(3, 24, 5, move |inner| {
                prop_oneof![
                    proptest::collection::vec(inner.clone(), 0..5).prop_map(Value::from),
                    proptest::collection::vec((field.clone(), inner), 0..5).prop_map(|fields| {
                        let fields = fields.into_iter().map(|(name, value)| (name.into(), value));
                        Value::Object(fields.collect())
                    }),
                ]
            })
        }

        proptest! {
            #[test]
            fn any_json_is_refused_or_reads_as_what_it_is_written_as(json in arb_json()) {
                if let Ok(lineage) = serde_json::from_value::<Lineage>(json) {
                    let again = serde_json::to_string(&lineage).unwrap();
                    prop_assert_eq!(read::<Lineage>(&again).unwrap(), lineage);
                }
            }

            #[test]
            fn a_lineage_survives_the_wire(lineage in lineages()) {
                let json = serde_json::to_string(&lineage).unwrap();
                prop_assert_eq!(read::<Lineage>(&json).unwrap(), lineage);
            }
        }
    }
}
