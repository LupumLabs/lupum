//! Canonical resource names, prefix scopes, and write leases that cannot collide.
//!
//! Invariants:
//! - A [`ScopePath`] has one spelling. The constructor refuses every other instead of rewriting
//!   it, so equal values are equal names.
//! - A [`PathScope`] is a path and everything below it, or the root. A [`ScopeSet`] holds no scope
//!   below another, so sets that cover the same paths are equal values.
//! - [`ScopeSet::attenuate`] covers a path exactly when both operands do.
//! - Authority compares names exactly and conflict folds ASCII case. On a file system that ignores
//!   case, `README` and `readme` are one file: refusing one is safe, and leasing both is not.
//! - No two holders in a [`LeaseTable`] overlap, whatever was granted or released before.
//!
//! A lease is a claim. It states who may write where, and only the host's own table says whether it
//! is active. The host also resolves what a name cannot show: links, mounts, short names, device
//! names, and the letter case on disk.
//!
//! ```
//! use wolves::policy::PrincipalId;
//! use wolves::scope::{LeaseTable, PathScope, ScopePath, ScopeSet, WriteLease};
//!
//! let lease = |holder: &str, scope: &str| {
//!     let scopes = ScopeSet::new([PathScope::parse(scope).unwrap()]).unwrap();
//!     WriteLease::new(PrincipalId::new(holder).unwrap(), scopes)
//! };
//! let mut table = LeaseTable::new();
//! table.grant(lease("ada", "engine/wolves")).unwrap();
//! table.grant(lease("bea", "docs")).unwrap();
//!
//! assert!(table.grant(lease("bea", "engine")).is_err());
//! let path = ScopePath::new("docs/guide.md").unwrap();
//! assert!(table.permits(&PrincipalId::new("bea").unwrap(), &path));
//! ```

use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec::Vec};
use core::{cmp::Ordering, fmt};

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error as _};

use crate::capability::PrincipalId;
#[cfg(feature = "serde")]
use crate::decode;

/// Maximum length in bytes of a [`ScopePath`].
pub const MAX_SCOPE_PATH_BYTES: usize = 1024;
/// Maximum number of segments in a [`ScopePath`].
pub const MAX_SCOPE_SEGMENTS: usize = 64;
/// Maximum length in bytes of one segment.
pub const MAX_SCOPE_SEGMENT_BYTES: usize = 255;
/// Maximum number of scopes in a [`ScopeSet`], counted as given.
pub const MAX_LEASE_SCOPES: usize = 64;
/// Maximum number of holders in a [`LeaseTable`].
pub const MAX_LEASES: usize = 256;

/// Text form of [`PathScope::Root`].
const ROOT: &str = "/";

/// Name of one resource below a root that the host defines, such as `src/lib.rs`.
///
/// Segments are separated by `/`. Each is a portable file name: printable ASCII without
/// `< > : " | ? * \`, and without a final `.` or space.
///
/// Ordered segment by segment, so everything below a path follows it directly.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ScopePath(String);

impl ScopePath {
    /// Validates `raw`, which must already be canonical.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, ScopeError> {
        let raw = raw.as_ref();
        if raw.is_empty() {
            return Err(ScopeError::Empty);
        }
        if raw.len() > MAX_SCOPE_PATH_BYTES {
            return Err(ScopeError::TooLong { len: raw.len() });
        }
        let mut offset = 0;
        for (index, segment) in raw.split('/').enumerate() {
            if index == MAX_SCOPE_SEGMENTS {
                return Err(ScopeError::TooManySegments);
            }
            check_segment(index, segment, offset)?;
            offset += segment.len() + 1;
        }
        Ok(Self(raw.to_owned()))
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Iterates the segments from the root down.
    pub fn segments(&self) -> impl Iterator<Item = &str> {
        self.0.split('/')
    }
}

fn check_segment(segment: usize, text: &str, offset: usize) -> Result<(), ScopeError> {
    if text.is_empty() {
        return Err(ScopeError::EmptySegment { segment });
    }
    if matches!(text, "." | "..") {
        return Err(ScopeError::DotSegment { segment });
    }
    if let Some(at) = text.bytes().position(|byte| !is_portable(byte)) {
        return Err(ScopeError::InvalidByte {
            offset: offset + at,
        });
    }
    if text.len() > MAX_SCOPE_SEGMENT_BYTES {
        return Err(ScopeError::SegmentTooLong {
            segment,
            len: text.len(),
        });
    }
    if text.ends_with(['.', ' ']) {
        return Err(ScopeError::TrailingDotOrSpace { segment });
    }
    Ok(())
}

const fn is_portable(byte: u8) -> bool {
    matches!(byte, b' '..=b'~')
        && !matches!(
            byte,
            b'<' | b'>' | b':' | b'"' | b'|' | b'?' | b'*' | b'\\' | b'/'
        )
}

impl Ord for ScopePath {
    fn cmp(&self, other: &Self) -> Ordering {
        self.segments().cmp(other.segments())
    }
}

impl PartialOrd for ScopePath {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ScopePath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// A path and everything below it, or everything.
///
/// A file has nothing below it, so a scope on a file is that file alone.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum PathScope {
    /// Every path, spelled `/`.
    Root,
    /// The path and everything below it.
    Under(ScopePath),
}

impl PathScope {
    /// Parses `/` as the root and any other text as a [`ScopePath`].
    ///
    /// Empty text is refused, so that an unset value never means everything.
    pub fn parse(raw: impl AsRef<str>) -> Result<Self, ScopeError> {
        match raw.as_ref() {
            ROOT => Ok(Self::Root),
            path => ScopePath::new(path).map(Self::Under),
        }
    }

    /// Returns the text that [`PathScope::parse`] reads back.
    pub fn as_str(&self) -> &str {
        match self {
            Self::Root => ROOT,
            Self::Under(path) => path.as_str(),
        }
    }

    /// Returns `true` when `path` is in this scope. Letter case counts.
    pub fn covers(&self, path: &ScopePath) -> bool {
        match self {
            Self::Root => true,
            Self::Under(top) => is_at_or_below(path.as_str(), top.as_str(), str::eq),
        }
    }

    /// Returns `true` when every path in `other` is in this scope.
    fn includes(&self, other: &Self) -> bool {
        match other {
            Self::Root => matches!(self, Self::Root),
            Self::Under(path) => self.covers(path),
        }
    }

    /// Returns `true` when writers in the two scopes could collide: one lies at or below the
    /// other, whatever the case of ASCII letters.
    pub fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Root, _) | (_, Self::Root) => true,
            (Self::Under(a), Self::Under(b)) => {
                let (a, b) = (a.as_str(), b.as_str());
                is_at_or_below(a, b, str::eq_ignore_ascii_case)
                    || is_at_or_below(b, a, str::eq_ignore_ascii_case)
            }
        }
    }
}

/// Whether `path` is `top` or lies below it, with `same` comparing the shared prefix.
fn is_at_or_below(path: &str, top: &str, same: fn(&str, &str) -> bool) -> bool {
    path.split_at_checked(top.len())
        .is_some_and(|(head, rest)| (rest.is_empty() || rest.starts_with('/')) && same(head, top))
}

impl From<ScopePath> for PathScope {
    fn from(path: ScopePath) -> Self {
        Self::Under(path)
    }
}

impl fmt::Display for PathScope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Set of paths, held as at most [`MAX_LEASE_SCOPES`] scopes, sorted and none below another.
///
/// The default is empty and covers nothing.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct ScopeSet(Vec<PathScope>);

impl ScopeSet {
    /// The set that covers nothing.
    pub const EMPTY: Self = Self(Vec::new());

    /// Builds the set of all paths in `scopes`, given in any order and with repeats.
    ///
    /// Reads at most one scope past [`MAX_LEASE_SCOPES`].
    pub fn new(scopes: impl IntoIterator<Item = PathScope>) -> Result<Self, ScopeError> {
        let mut given = Vec::new();
        for scope in scopes {
            if given.len() == MAX_LEASE_SCOPES {
                return Err(ScopeError::TooManyScopes);
            }
            given.push(scope);
        }
        given.sort_unstable();
        // What a scope includes follows it directly, so comparing neighbours finds all of it.
        given.dedup_by(|next, kept| kept.includes(next));
        Ok(Self(given))
    }

    /// Returns the scopes in canonical order.
    pub fn as_slice(&self) -> &[PathScope] {
        &self.0
    }

    /// Returns `true` when the set covers nothing.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Returns `true` when some scope covers `path`. Letter case counts.
    pub fn covers(&self, path: &ScopePath) -> bool {
        self.0.iter().any(|scope| scope.covers(path))
    }

    /// Returns `true` when writers in the two sets could collide.
    pub fn overlaps(&self, other: &Self) -> bool {
        self.first_overlap(other).is_some()
    }

    fn first_overlap<'a>(&'a self, other: &'a Self) -> Option<(&'a PathScope, &'a PathScope)> {
        self.0.iter().find_map(|mine| {
            let theirs = other.0.iter().find(|theirs| mine.overlaps(theirs))?;
            Some((mine, theirs))
        })
    }

    /// Intersection: covers exactly the paths that both sets cover.
    ///
    /// Refuses with [`ScopeError::TooManyScopes`] when the result needs more than
    /// [`MAX_LEASE_SCOPES`]. That is possible when each set holds the parent of what the other
    /// lists.
    pub fn attenuate(&self, other: &Self) -> Result<Self, ScopeError> {
        let narrower = self.0.iter().flat_map(|a| {
            other.0.iter().filter_map(move |b| {
                if a.includes(b) {
                    Some(b)
                } else if b.includes(a) {
                    Some(a)
                } else {
                    None
                }
            })
        });
        Self::new(narrower.cloned())
    }
}

/// Statement that `holder` may write in `scopes`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct WriteLease {
    holder: PrincipalId,
    scopes: ScopeSet,
}

impl WriteLease {
    /// Binds `scopes` to `holder`.
    pub const fn new(holder: PrincipalId, scopes: ScopeSet) -> Self {
        Self { holder, scopes }
    }

    /// Returns who may write.
    pub const fn holder(&self) -> &PrincipalId {
        &self.holder
    }

    /// Returns where the holder may write.
    pub const fn scopes(&self) -> &ScopeSet {
        &self.scopes
    }

    /// Returns `true` when the lease lets its holder write `path`. Letter case counts.
    pub fn covers(&self, path: &ScopePath) -> bool {
        self.scopes.covers(path)
    }

    /// Returns `true` when writers under the two leases could collide, whoever holds them.
    pub fn overlaps(&self, other: &Self) -> bool {
        self.scopes.overlaps(&other.scopes)
    }

    /// Intersects the scopes and keeps the holder of `narrower`, as
    /// [`PolicyGrant::attenuate`](crate::policy::PolicyGrant::attenuate) keeps its principal.
    pub fn attenuate(&self, narrower: &Self) -> Result<Self, ScopeError> {
        Ok(Self {
            holder: narrower.holder.clone(),
            scopes: self.scopes.attenuate(&narrower.scopes)?,
        })
    }
}

/// One lease for each holder, no two of them overlapping.
///
/// A pure decision structure: it reads no clock, expires nothing, and mints no token.
///
/// It is written as the list of its leases by holder. Decoding refuses a list in which leases of two
/// holders overlap, or in which one holder has two, where [`LeaseTable::grant`] would replace the first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LeaseTable {
    leases: BTreeMap<PrincipalId, ScopeSet>,
}

impl LeaseTable {
    /// Creates a table without leases.
    pub const fn new() -> Self {
        Self {
            leases: BTreeMap::new(),
        }
    }

    /// Makes `lease` the one lease of its holder and returns the lease it replaces.
    ///
    /// Refuses, and changes nothing, when it overlaps the lease of another holder. If it overlaps
    /// none, it is still refused when a new holder would exceed [`MAX_LEASES`].
    pub fn grant(&mut self, lease: WriteLease) -> Result<Option<WriteLease>, LeaseError> {
        if let Some(conflict) = self.conflict(&lease) {
            return Err(LeaseError::Conflict(conflict));
        }
        let WriteLease { holder, scopes } = lease;
        if self.leases.len() >= MAX_LEASES && !self.leases.contains_key(&holder) {
            return Err(LeaseError::TableFull);
        }
        let replaced = self.leases.insert(holder.clone(), scopes);
        Ok(replaced.map(|scopes| WriteLease { holder, scopes }))
    }

    /// Ends the lease of `holder` and returns it.
    pub fn release(&mut self, holder: &PrincipalId) -> Option<WriteLease> {
        let (holder, scopes) = self.leases.remove_entry(holder)?;
        Some(WriteLease { holder, scopes })
    }

    /// Returns `true` when `principal` holds a lease that covers `path`.
    pub fn permits(&self, principal: &PrincipalId, path: &ScopePath) -> bool {
        self.leases
            .get(principal)
            .is_some_and(|scopes| scopes.covers(path))
    }

    /// Iterates the leases by holder.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&PrincipalId, &ScopeSet)> {
        self.leases.iter()
    }

    /// Returns the number of holders.
    pub fn len(&self) -> usize {
        self.leases.len()
    }

    /// Returns `true` when nobody holds a lease.
    pub fn is_empty(&self) -> bool {
        self.leases.is_empty()
    }

    /// Whether no two holders overlap, found in one pass over all scopes.
    ///
    /// Granting the leases one by one would go through all of them again for each, and whoever wrote the
    /// list chose how many there are.
    #[cfg(feature = "serde")]
    fn is_disjoint(&self) -> bool {
        let mut scopes: Vec<_> = self
            .leases
            .iter()
            .flat_map(|(holder, scopes)| scopes.0.iter().map(move |scope| (holder, scope)))
            .collect();
        scopes.sort_unstable_by(|(_, a), (_, b)| folded(a).cmp(folded(b)));
        let mut above: Option<(&PrincipalId, &PathScope)> = None;
        scopes.into_iter().all(|(holder, scope)| match above {
            Some((other, top)) if top.overlaps(scope) => holder == other,
            _ => {
                above = Some((holder, scope));
                true
            }
        })
    }

    /// The first conflict by holder, then requested scope, then held scope.
    ///
    /// Looks each held scope up among the requested ones. Comparing every pair takes seconds in a
    /// full table of long paths, and whoever asks for a lease chose the paths.
    fn conflict(&self, lease: &WriteLease) -> Option<LeaseConflict> {
        let requested = Overlapped::by(&lease.scopes);
        self.leases
            .iter()
            .filter(|(holder, held)| {
                *holder != &lease.holder && held.0.iter().any(|scope| requested.has(scope))
            })
            .find_map(|(holder, held)| {
                let (requested, held) = lease.scopes.first_overlap(held)?;
                Some(LeaseConflict {
                    holder: holder.clone(),
                    requested: requested.clone(),
                    held: held.clone(),
                })
            })
    }
}

/// Orders scopes segment by segment and without case, so that all below one follows it.
fn folded(scope: &PathScope) -> impl Iterator<Item = u8> {
    let bytes = scope.as_str().bytes();
    bytes.map(|byte| match byte {
        b'/' => 0,
        other => other.to_ascii_lowercase(),
    })
}

/// Everything that overlaps a set of scopes.
struct Overlapped<'a>(Vec<&'a PathScope>);

impl<'a> Overlapped<'a> {
    /// Sorts the scopes of `set` by their folded form, without those below another.
    fn by(set: &'a ScopeSet) -> Self {
        let mut scopes: Vec<_> = set.0.iter().collect();
        scopes.sort_unstable_by(|a, b| folded(a).cmp(folded(b)));
        scopes.dedup_by(|below, top| top.overlaps(below));
        Self(scopes)
    }

    /// Whether `scope` overlaps the set.
    ///
    /// Of the set, only the scope before its place can lie above it, and those below it start right
    /// after that place. It is compared where it is, because a table has megabytes of paths.
    fn has(&self, scope: &PathScope) -> bool {
        let sorts_after = |known: &&PathScope| folded(known).cmp(folded(scope)).is_le();
        let next = self.0.partition_point(sorts_after);
        let near = &self.0[next.saturating_sub(1)..self.0.len().min(next + 1)];
        near.iter().any(|known| known.overlaps(scope))
    }
}

/// The overlap that made [`LeaseTable::grant`] refuse a lease.
///
/// `Display` and `Debug` leave out the holder and both scopes, because what one principal holds is
/// not for the requester's log. The accessors give them to the host.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct LeaseConflict {
    holder: PrincipalId,
    requested: PathScope,
    held: PathScope,
}

impl LeaseConflict {
    /// Returns who holds the lease in the way.
    pub const fn holder(&self) -> &PrincipalId {
        &self.holder
    }

    /// Returns the refused scope.
    pub const fn requested(&self) -> &PathScope {
        &self.requested
    }

    /// Returns the scope in the way.
    pub const fn held(&self) -> &PathScope {
        &self.held
    }
}

impl fmt::Display for LeaseConflict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("requested scope overlaps the lease of another holder")
    }
}

impl fmt::Debug for LeaseConflict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("LeaseConflict")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl core::error::Error for LeaseConflict {}

/// Refusal from [`LeaseTable::grant`].
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum LeaseError {
    /// Another holder's lease is in the way.
    Conflict(LeaseConflict),
    /// The table already has [`MAX_LEASES`] holders.
    TableFull,
}

impl fmt::Display for LeaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Conflict(conflict) => conflict.fmt(f),
            Self::TableFull => write!(f, "lease table already has {MAX_LEASES} holders"),
        }
    }
}

impl core::error::Error for LeaseError {}

/// Refusal of a name or of a set of scopes. It never holds the refused text.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ScopeError {
    /// The text was empty.
    Empty,
    /// The text exceeded [`MAX_SCOPE_PATH_BYTES`].
    TooLong {
        /// Observed byte length.
        len: usize,
    },
    /// The path had more than [`MAX_SCOPE_SEGMENTS`] segments.
    TooManySegments,
    /// A segment was empty: a leading, trailing, or doubled `/`.
    EmptySegment {
        /// Zero-based index of the segment.
        segment: usize,
    },
    /// A segment was `.` or `..`.
    DotSegment {
        /// Zero-based index of the segment.
        segment: usize,
    },
    /// A byte was not allowed in a portable file name.
    InvalidByte {
        /// Offset of the byte in the text.
        offset: usize,
    },
    /// A segment exceeded [`MAX_SCOPE_SEGMENT_BYTES`].
    SegmentTooLong {
        /// Zero-based index of the segment.
        segment: usize,
        /// Observed byte length.
        len: usize,
    },
    /// A segment ended with `.` or a space, which some file systems drop.
    TrailingDotOrSpace {
        /// Zero-based index of the segment.
        segment: usize,
    },
    /// A set had, or an intersection needed, more than [`MAX_LEASE_SCOPES`] scopes.
    TooManyScopes,
}

impl fmt::Display for ScopeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("scope path must not be empty"),
            Self::TooLong { len } => write!(
                f,
                "scope path length {len} exceeds maximum {MAX_SCOPE_PATH_BYTES}"
            ),
            Self::TooManySegments => {
                write!(f, "scope path has more than {MAX_SCOPE_SEGMENTS} segments")
            }
            Self::EmptySegment { segment } => write!(f, "scope path segment {segment} is empty"),
            Self::DotSegment { segment } => {
                write!(f, "scope path segment {segment} is a relative reference")
            }
            Self::InvalidByte { offset } => {
                write!(f, "scope path byte {offset} is not portable in a file name")
            }
            Self::SegmentTooLong { segment, len } => write!(
                f,
                "scope path segment {segment} length {len} exceeds maximum {MAX_SCOPE_SEGMENT_BYTES}"
            ),
            Self::TrailingDotOrSpace { segment } => {
                write!(f, "scope path segment {segment} ends with a dot or space")
            }
            Self::TooManyScopes => write!(f, "more than {MAX_LEASE_SCOPES} scopes"),
        }
    }
}

impl core::error::Error for ScopeError {}

#[cfg(feature = "serde")]
impl Serialize for ScopePath {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for ScopePath {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a canonical scope path", |raw| Self::new(raw))
    }
}

#[cfg(feature = "serde")]
impl Serialize for PathScope {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PathScope {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "`/` or a canonical scope path", |raw| {
            Self::parse(raw)
        })
    }
}

#[cfg(feature = "serde")]
impl Serialize for ScopeSet {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(&self.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for ScopeSet {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let given = decode::Bounded::<_, MAX_LEASE_SCOPES>::deserialize(deserializer)?;
        Self::new(given.0).map_err(serde::de::Error::custom)
    }
}

#[cfg(feature = "serde")]
decode::decode_by_name!(WriteLease {
    #[serde(deserialize_with = "decode::principal")]
    holder: PrincipalId,
    scopes: ScopeSet,
});

#[cfg(feature = "serde")]
impl Serialize for LeaseTable {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        /// A [`WriteLease`] that borrows.
        #[derive(Serialize)]
        #[serde(rename = "WriteLease")]
        struct Lease<'a> {
            holder: &'a PrincipalId,
            scopes: &'a ScopeSet,
        }
        serializer.collect_seq(self.iter().map(|(holder, scopes)| Lease { holder, scopes }))
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for LeaseTable {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let given = decode::Bounded::<WriteLease, MAX_LEASES>::deserialize(deserializer)?;
        let mut table = Self::new();
        for WriteLease { holder, scopes } in given.0 {
            if table.leases.insert(holder, scopes).is_some() {
                return Err(D::Error::custom("two leases of one holder"));
            }
        }
        if table.is_disjoint() {
            Ok(table)
        } else {
            Err(D::Error::custom("leases of two holders overlap"))
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        collections::BTreeSet,
        format,
        string::{String, ToString},
        vec,
        vec::Vec,
    };

    use proptest::prelude::*;

    use super::*;

    fn path(raw: &str) -> ScopePath {
        ScopePath::new(raw).unwrap()
    }

    fn scope(raw: &str) -> PathScope {
        PathScope::parse(raw).unwrap()
    }

    fn set(raw: &[&str]) -> ScopeSet {
        ScopeSet::new(raw.iter().map(|raw| scope(raw))).unwrap()
    }

    fn principal(raw: &str) -> PrincipalId {
        PrincipalId::new(raw).unwrap()
    }

    fn lease(holder: &str, scopes: &[&str]) -> WriteLease {
        WriteLease::new(principal(holder), set(scopes))
    }

    fn texts(set: &ScopeSet) -> Vec<&str> {
        set.as_slice().iter().map(PathScope::as_str).collect()
    }

    #[test]
    fn aliases_and_escapes_are_refused_with_their_position() {
        use ScopeError::*;
        let cases = [
            ("", Empty),
            ("/", EmptySegment { segment: 0 }),
            ("/etc/passwd", EmptySegment { segment: 0 }),
            ("src/", EmptySegment { segment: 1 }),
            ("src//lib.rs", EmptySegment { segment: 1 }),
            (".", DotSegment { segment: 0 }),
            ("./src", DotSegment { segment: 0 }),
            ("src/../secret", DotSegment { segment: 1 }),
            ("src/.", DotSegment { segment: 1 }),
            ("a\0b", InvalidByte { offset: 1 }),
            ("a/b\nc", InvalidByte { offset: 3 }),
            ("a\x7f", InvalidByte { offset: 1 }),
            ("src\\..\\secret", InvalidByte { offset: 3 }),
            ("C:/x", InvalidByte { offset: 1 }),
            ("notes::$DATA", InvalidByte { offset: 5 }),
            ("src/*", InvalidByte { offset: 4 }),
            ("caf\u{e9}", InvalidByte { offset: 3 }),
            ("cafe\u{301}", InvalidByte { offset: 4 }),
            ("src/lib.rs.", TrailingDotOrSpace { segment: 1 }),
            ("src /lib.rs", TrailingDotOrSpace { segment: 0 }),
            ("...", TrailingDotOrSpace { segment: 0 }),
        ];
        for (raw, error) in cases {
            assert_eq!(ScopePath::new(raw), Err(error), "{raw:?}");
        }
        for raw in [
            "src",
            ".git/config",
            "a b/c",
            "[slug].tsx",
            "@scope/name",
            "~",
            "..a/b",
        ] {
            assert_eq!(path(raw).as_str(), raw);
        }
    }

    #[test]
    fn every_length_limit_holds_at_the_limit_and_fails_one_past_it() {
        let segment = "s".repeat(MAX_SCOPE_SEGMENT_BYTES);
        assert!(ScopePath::new(&segment).is_ok());
        assert_eq!(
            ScopePath::new(format!("a/{segment}s")),
            Err(ScopeError::SegmentTooLong {
                segment: 1,
                len: MAX_SCOPE_SEGMENT_BYTES + 1
            })
        );

        let deep = vec!["d"; MAX_SCOPE_SEGMENTS].join("/");
        assert_eq!(path(&deep).segments().count(), MAX_SCOPE_SEGMENTS);
        assert_eq!(
            ScopePath::new(format!("{deep}/d")),
            Err(ScopeError::TooManySegments)
        );

        let long = [segment.as_str(); 4].join("/") + "/";
        assert_eq!(long.len(), MAX_SCOPE_PATH_BYTES);
        let long = format!("{}/x", &long[..long.len() - 2]);
        assert_eq!(long.len(), MAX_SCOPE_PATH_BYTES);
        assert!(ScopePath::new(&long).is_ok());
        assert_eq!(
            ScopePath::new(format!("{long}x")),
            Err(ScopeError::TooLong {
                len: MAX_SCOPE_PATH_BYTES + 1
            })
        );
    }

    #[test]
    fn the_root_is_only_ever_spelled_as_a_slash() {
        assert_eq!(scope("/"), PathScope::Root);
        assert_eq!(PathScope::Root.as_str(), "/");
        for unset in ["", ".", "//", "*", "**"] {
            assert!(PathScope::parse(unset).is_err(), "{unset:?}");
        }
        assert!(PathScope::Root.covers(&path("any/thing")));
    }

    #[test]
    fn a_scope_ends_at_a_segment_boundary() {
        let src = scope("src");
        assert!(src.covers(&path("src")));
        assert!(src.covers(&path("src/lib.rs")));
        for outside in ["src-old/lib.rs", "srcs", "sr", "lib/src", "Src/lib.rs"] {
            assert!(!src.covers(&path(outside)), "{outside}");
        }
        assert!(!src.overlaps(&scope("src-old")));
        assert!(src.overlaps(&scope("src/a")) && scope("src/a").overlaps(&src));
    }

    #[test]
    fn letter_case_separates_authority_but_not_conflict() {
        let (upper, lower) = (set(&["docs/README.md"]), set(&["docs/readme.md"]));
        assert!(!upper.covers(&path("docs/readme.md")));
        assert!(upper.attenuate(&lower).unwrap().is_empty());
        assert!(upper.overlaps(&lower));

        let mut table = LeaseTable::new();
        table.grant(lease("ada", &["docs/README.md"])).unwrap();
        assert!(table.grant(lease("bea", &["DOCS"])).is_err());
        assert!(!table.permits(&principal("ada"), &path("docs/readme.md")));
    }

    #[test]
    fn a_request_meets_what_is_above_below_or_equal_to_one_of_its_scopes() {
        for (requested, held, overlap) in [
            // `a/b` sorts between the two that overlap.
            (&["A", "a/b"][..], "a/c", true),
            (&["a/b", "a/d"], "A/B/c", true),
            (&["a/b", "a/d"], "a/D", true),
            (&["a/b", "a/d"], "A", true),
            (&["a/b", "a/d"], "a/c", false),
            (&["a/b", "a/d"], "a/b-c", false),
            (&["a/b", "a/d"], "a/a", false),
            (&["a/b", "a/d"], "a/e", false),
            (&["/"], "a", true),
            (&["a/b", "a/d"], "/", true),
            (&[], "/", false),
        ] {
            let mut table = LeaseTable::new();
            table.grant(lease("ada", &[held])).unwrap();
            let granted = table.grant(lease("bea", requested));
            assert_eq!(granted.is_err(), overlap, "{requested:?} {held}");
        }
    }

    #[test]
    fn sets_reduce_to_their_topmost_scopes_in_segment_order() {
        // Bytewise, `src-gen` sorts between `src` and `src/a`. By segment it does not.
        let reduced = set(&[
            "src/a/b",
            "src-gen",
            "src/a",
            "docs",
            "src",
            "docs",
            "src-gen/x",
        ]);
        assert_eq!(texts(&reduced), ["docs", "src", "src-gen"]);
        assert_eq!(texts(&set(&["a", "/", "b"])), ["/"]);
        assert_eq!(set(&[]), ScopeSet::EMPTY);
        assert!(!ScopeSet::EMPTY.covers(&path("a")));
        assert!(!ScopeSet::EMPTY.overlaps(&set(&["/"])));
    }

    #[test]
    fn sets_are_counted_as_given_and_read_one_past_the_limit() {
        assert!(ScopeSet::new(vec![scope("a"); MAX_LEASE_SCOPES]).is_ok());
        let mut read = 0;
        let endless = core::iter::repeat_with(|| {
            read += 1;
            scope("a")
        });
        assert_eq!(ScopeSet::new(endless), Err(ScopeError::TooManyScopes));
        assert_eq!(read, MAX_LEASE_SCOPES + 1);
    }

    #[test]
    fn an_intersection_that_outgrows_the_limit_is_refused() {
        let half = |parent: &str, listed: &str, count: usize| {
            let listed = (0..count).map(|i| scope(&format!("{listed}/{i}")));
            ScopeSet::new(listed.chain([scope(parent)])).unwrap()
        };
        let fits = half("a", "b", 32).attenuate(&half("b", "a", 32)).unwrap();
        assert_eq!(fits.as_slice().len(), MAX_LEASE_SCOPES);
        assert_eq!(
            half("a", "b", 33).attenuate(&half("b", "a", 32)),
            Err(ScopeError::TooManyScopes)
        );
    }

    #[test]
    fn attenuating_a_lease_keeps_the_narrower_holder() {
        let parent = lease("lead", &["engine", "docs"]);
        let child = parent
            .attenuate(&lease("worker", &["engine/wolves", "secrets"]))
            .unwrap();
        assert_eq!(child, lease("worker", &["engine/wolves"]));
        assert!(child.overlaps(&parent));
    }

    #[test]
    fn a_refused_grant_changes_nothing_and_names_the_first_conflict() {
        let mut table = LeaseTable::new();
        assert_eq!(table.grant(lease("cid", &["z"])), Ok(None));
        assert_eq!(table.grant(lease("bea", &["m/1", "m/2"])), Ok(None));
        let before = table.clone();

        let refused = table.grant(lease("ada", &["z/deep", "m"]));
        let Err(LeaseError::Conflict(conflict)) = refused else {
            panic!("expected a conflict");
        };
        assert_eq!(conflict.holder(), &principal("bea"));
        assert_eq!(conflict.requested(), &scope("m"));
        assert_eq!(conflict.held(), &scope("m/1"));
        assert_eq!(table, before);
    }

    #[test]
    fn a_holder_replaces_its_own_lease_and_release_frees_it() {
        let mut table = LeaseTable::new();
        table.grant(lease("ada", &["src"])).unwrap();
        let widened = table.grant(lease("ada", &["src/a", "docs"])).unwrap();
        assert_eq!(widened, Some(lease("ada", &["src"])));
        assert!(!table.permits(&principal("ada"), &path("src/b")));
        assert!(table.grant(lease("bea", &["src/b"])).is_ok());

        assert_eq!(
            table.release(&principal("ada")),
            Some(lease("ada", &["src/a", "docs"]))
        );
        assert_eq!(table.release(&principal("ada")), None);
        assert!(table.grant(lease("bea", &["docs"])).is_ok());
        assert_eq!(table.len(), 1);
    }

    #[test]
    fn a_full_table_refuses_new_holders_only() {
        let mut table = LeaseTable::new();
        for i in 0..MAX_LEASES {
            let (holder, scope) = (format!("p{i}"), format!("s{i}"));
            table.grant(lease(&holder, &[&scope])).unwrap();
        }
        let before = table.clone();
        assert_eq!(
            table.grant(lease("late", &["free"])),
            Err(LeaseError::TableFull)
        );
        // A conflict is reported first, since freeing a place would not resolve it.
        assert!(matches!(
            table.grant(lease("late", &["s7"])),
            Err(LeaseError::Conflict(_))
        ));
        assert_eq!(table, before);
        assert!(table.grant(lease("p0", &["free"])).is_ok());
    }

    #[test]
    fn refusals_do_not_disclose_text_or_the_other_holder() {
        let secret = "sk-proj-abcdef*";
        let error = ScopePath::new(secret).unwrap_err();
        assert!(!format!("{error} {error:?}").contains("sk-proj"));

        let mut table = LeaseTable::new();
        table.grant(lease("rival", &["merger/acme"])).unwrap();
        let error = table.grant(lease("ada", &["merger"])).unwrap_err();
        let shown = format!("{error} {error:?}");
        assert!(
            !shown.contains("rival") && !shown.contains("merger"),
            "{shown}"
        );
    }

    // A closed universe of paths, small enough to enumerate, stands in for "every path".
    const ALPHABET: [&str; 3] = ["a", "A", "a-b"];
    const DEPTH: u32 = 3;

    fn universe() -> Vec<ScopePath> {
        let mut all: Vec<String> = Vec::new();
        let mut level: Vec<String> = vec![String::new()];
        for _ in 0..DEPTH {
            level = level
                .iter()
                .flat_map(|top| {
                    ALPHABET.map(|name| match top.as_str() {
                        "" => name.into(),
                        top => format!("{top}/{name}"),
                    })
                })
                .collect();
            all.extend(level.iter().cloned());
        }
        all.iter().map(|raw| path(raw)).collect()
    }

    fn arb_scope() -> impl Strategy<Value = PathScope> {
        let below = proptest::sample::select(universe()).prop_map(PathScope::Under);
        prop_oneof![1 => Just(PathScope::Root), 24 => below]
    }

    fn arb_scopes() -> impl Strategy<Value = Vec<PathScope>> {
        proptest::collection::vec(arb_scope(), 0..5)
    }

    fn arb_set() -> impl Strategy<Value = ScopeSet> {
        arb_scopes().prop_map(|scopes| ScopeSet::new(scopes).unwrap())
    }

    /// The covered part of the universe, found by comparing segments one by one.
    fn model(scopes: &[PathScope]) -> BTreeSet<ScopePath> {
        let covers = |scope: &PathScope, path: &ScopePath| match scope {
            PathScope::Root => true,
            PathScope::Under(top) => {
                let top: Vec<&str> = top.segments().collect();
                path.segments().collect::<Vec<_>>().starts_with(&top)
            }
        };
        universe()
            .into_iter()
            .filter(|path| scopes.iter().any(|scope| covers(scope, path)))
            .collect()
    }

    fn folded(paths: &BTreeSet<ScopePath>) -> BTreeSet<String> {
        paths
            .iter()
            .map(|path| path.as_str().to_ascii_lowercase())
            .collect()
    }

    #[derive(Clone, Debug)]
    enum Step {
        Grant(usize, Vec<PathScope>),
        Release(usize),
    }

    fn arb_step() -> impl Strategy<Value = Step> {
        prop_oneof![
            3 => (0..4usize, arb_scopes()).prop_map(|(who, scopes)| Step::Grant(who, scopes)),
            1 => (0..4usize).prop_map(Step::Release),
        ]
    }

    proptest! {
        #[test]
        fn s1_intersection_is_associative_commutative_and_idempotent(
            a in arb_set(), b in arb_set(), c in arb_set()
        ) {
            let meet = |x: &ScopeSet, y: &ScopeSet| x.attenuate(y).unwrap();
            prop_assert_eq!(meet(&a, &b), meet(&b, &a));
            prop_assert_eq!(meet(&meet(&a, &b), &c), meet(&a, &meet(&b, &c)));
            prop_assert_eq!(meet(&a, &a), a);
        }

        #[test]
        fn s2_intersection_covers_exactly_what_both_cover(a in arb_set(), b in arb_set()) {
            let meet = a.attenuate(&b).unwrap();
            for path in universe() {
                prop_assert_eq!(meet.covers(&path), a.covers(&path) && b.covers(&path));
            }
        }

        #[test]
        fn s3_overlap_is_a_shared_path_up_to_letter_case(a in arb_set(), b in arb_set()) {
            let (in_a, in_b) = (model(a.as_slice()), model(b.as_slice()));
            prop_assert_eq!(a.overlaps(&b), !folded(&in_a).is_disjoint(&folded(&in_b)));
            prop_assert_eq!(a.overlaps(&b), b.overlaps(&a));
            if !in_a.is_disjoint(&in_b) {
                prop_assert!(a.overlaps(&b));
            }
        }

        #[test]
        fn s4_s5_no_history_leaves_two_holders_overlapping(
            steps in proptest::collection::vec(arb_step(), 0..24)
        ) {
            let holders = ["ada", "bea", "cid", "dov"].map(principal);
            let mut table = LeaseTable::new();
            for step in steps {
                let before = table.clone();
                match step {
                    Step::Grant(who, scopes) => {
                        let lease = WriteLease::new(
                            holders[who].clone(),
                            ScopeSet::new(scopes).unwrap(),
                        );
                        let wanted = folded(&model(lease.scopes().as_slice()));
                        let in_the_way = before.iter().find(|(holder, held)| {
                            *holder != lease.holder()
                                && !folded(&model(held.as_slice())).is_disjoint(&wanted)
                        });
                        match table.grant(lease) {
                            Err(LeaseError::Conflict(conflict)) => {
                                let holder = in_the_way.map(|(holder, _)| holder);
                                prop_assert_eq!(Some(conflict.holder()), holder);
                                prop_assert_eq!(&table, &before);
                            }
                            granted => prop_assert!(granted.is_ok() && in_the_way.is_none()),
                        }
                    }
                    Step::Release(who) => {
                        table.release(&holders[who]);
                        prop_assert!(!table.permits(&holders[who], &path("a")));
                    }
                }
                let active: Vec<_> = table.iter().map(|(_, held)| held.clone()).collect();
                for (i, a) in active.iter().enumerate() {
                    for b in &active[i + 1..] {
                        prop_assert!(!a.overlaps(b));
                    }
                }
            }
        }

        #[test]
        fn sets_cover_what_was_given_and_equal_coverage_is_equality(
            given in arb_scopes(), other in arb_scopes()
        ) {
            let (a, b) = (ScopeSet::new(given.clone()).unwrap(), ScopeSet::new(other).unwrap());
            prop_assert_eq!(model(a.as_slice()), model(&given));
            // The root also covers what no finite list of scopes does.
            let rooted = |set: &ScopeSet| set.as_slice() == [PathScope::Root];
            prop_assert_eq!(
                a == b,
                model(a.as_slice()) == model(b.as_slice()) && rooted(&a) == rooted(&b)
            );
            let reversed: Vec<_> = given.into_iter().rev().collect();
            prop_assert_eq!(ScopeSet::new(reversed).unwrap(), a);
        }

        #[test]
        fn accepted_text_is_kept_verbatim_and_has_no_other_reading(
            raw in "[ -~\u{0}\u{e9}/.\\\\]{0,24}|([a-c.]{1,3}/){0,3}[a-c. ]{1,3}|.*"
        ) {
            match ScopePath::new(&raw) {
                Ok(path) => {
                    prop_assert_eq!(path.as_str(), raw.as_str());
                    for segment in raw.split('/') {
                        prop_assert!(!segment.is_empty() && segment.is_ascii());
                        prop_assert!(!segment.ends_with(['.', ' ']));
                        prop_assert!(!segment.contains(['\\', ':', '*', '?', '\0']));
                    }
                }
                Err(error) => prop_assert!(error.to_string().is_ascii()),
            }
        }
    }

    #[cfg(feature = "serde")]
    mod serialized {
        use super::*;

        fn read_table(leases: &[WriteLease]) -> Result<LeaseTable, serde_json::Error> {
            serde_json::from_str(&serde_json::to_string(leases).unwrap())
        }

        #[test]
        fn a_table_is_its_leases_by_holder() {
            let mut table = LeaseTable::new();
            table.grant(lease("bea", &["py"])).unwrap();
            table.grant(lease("ada", &["src", "docs"])).unwrap();
            let json =
                r#"[{"holder":"ada","scopes":["docs","src"]},{"holder":"bea","scopes":["py"]}]"#;
            assert_eq!(serde_json::to_string(&table).unwrap(), json);
            let given = [lease("bea", &["py"]), lease("ada", &["src", "docs"])];
            assert_eq!(read_table(&given).unwrap(), table);
        }

        #[test]
        fn a_table_that_could_not_be_granted_is_refused_without_names() {
            for (leases, reason) in [
                (
                    [lease("ada", &["src"]), lease("ada", &["docs"])],
                    "two leases of one holder",
                ),
                (
                    [lease("ada", &["py", "src"]), lease("bea", &["SRC/lib.rs"])],
                    "leases of two holders overlap",
                ),
                (
                    [lease("ada", &["docs"]), lease("bea", &["/"])],
                    "leases of two holders overlap",
                ),
                // `a/b` sorts between the two that overlap, and has the holder of the first.
                (
                    [lease("ada", &["A", "a/b"]), lease("bea", &["a/c"])],
                    "leases of two holders overlap",
                ),
            ] {
                let error = read_table(&leases).unwrap_err().to_string();
                assert!(error.starts_with(reason), "{error}");
            }
        }

        #[test]
        fn a_table_reads_as_many_leases_as_it_grants() {
            let leases = |count: usize| -> Vec<_> {
                (0..count)
                    .map(|index| lease(&format!("h{index}"), &[&format!("d{index}")]))
                    .collect()
            };
            assert_eq!(read_table(&leases(MAX_LEASES)).unwrap().len(), MAX_LEASES);
            assert!(read_table(&leases(MAX_LEASES + 1)).is_err());
        }

        #[test]
        fn the_largest_table_is_as_long_as_documented_and_decodes() {
            let long = "s".repeat(MAX_SCOPE_SEGMENT_BYTES);
            let table: Vec<_> = (0..MAX_LEASES)
                .map(|holder| {
                    let scopes: Vec<_> = (0..MAX_LEASE_SCOPES)
                        .map(|scope| format!("{holder:0>127}{scope:0>127}/{long}/{long}/{long}/s"))
                        .collect();
                    assert_eq!(scopes[0].len(), MAX_SCOPE_PATH_BYTES);
                    let scopes: Vec<_> = scopes.iter().map(String::as_str).collect();
                    lease(&format!("{holder:0>128}"), &scopes)
                })
                .collect();
            let json = serde_json::to_string(&table).unwrap();
            assert!(
                (16_000_000..17_000_000).contains(&json.len()),
                "{}",
                json.len()
            );
            let read: LeaseTable = serde_json::from_str(&json).unwrap();
            assert_eq!(read.len(), MAX_LEASES);
            assert!(serde_json::to_string(&read).unwrap() == json);
        }

        proptest! {
            #[test]
            fn s6_a_table_decodes_exactly_when_its_leases_can_be_granted(
                given in proptest::collection::vec(
                    (
                        0..6usize,
                        proptest::sample::subsequence(
                            vec!["a", "A", "a/b", "A/B/c", "a/c", "a b", "a-b", "a-b/c", "a0", "b", "/"],
                            0..3,
                        ),
                    ),
                    0..5,
                ),
            ) {
                let leases: Vec<_> = given
                    .iter()
                    .map(|(holder, scopes)| lease(&format!("h{holder}"), scopes))
                    .collect();
                let mut granted = LeaseTable::new();
                let all = leases.iter().all(|lease| granted.grant(lease.clone()) == Ok(None));
                let read = read_table(&leases);
                prop_assert_eq!(read.is_ok(), all);
                prop_assert!(read.is_err() || read.is_ok_and(|table| table == granted));
            }
        }

        #[test]
        fn a_lease_round_trips_in_canonical_form() {
            let lease = lease("ada", &["src/b", "docs", "src/a"]);
            let json = serde_json::to_string(&lease).unwrap();
            assert_eq!(
                json,
                r#"{"holder":"ada","scopes":["docs","src/a","src/b"]}"#
            );
            assert_eq!(serde_json::from_str::<WriteLease>(&json).unwrap(), lease);
            let root: ScopeSet = serde_json::from_str(r#"["src","/"]"#).unwrap();
            assert_eq!(serde_json::to_string(&root).unwrap(), r#"["/"]"#);
        }

        #[test]
        fn hostile_json_is_refused_by_the_same_rules_as_code() {
            let refused = [
                r#"{"holder":"ada","scopes":["../etc"]}"#,
                r#"{"holder":"ada","scopes":["src\u002f..\u002fsecret"]}"#,
                r#"{"holder":"ada","scopes":[""]}"#,
                r#"{"holder":"ada","scopes":"/"}"#,
                r#"{"holder":"ada","scopes":["src"],"active":true}"#,
                r#"{"holder":"ada","scopes":["src"],"scopes":["/"]}"#,
                r#"{"holder":"ada"}"#,
                r#"{"holder":"a b","scopes":[]}"#,
                r#"{"holder":"ada","scopes":[null]}"#,
            ];
            for json in refused {
                assert!(serde_json::from_str::<WriteLease>(json).is_err(), "{json}");
            }
            let error = serde_json::from_str::<ScopePath>(r#""sk-proj-abcdef*""#).unwrap_err();
            assert!(!format!("{error}").contains("sk-proj"));
        }

        #[test]
        fn a_long_holder_is_refused_without_a_copy() {
            use crate::{capability::MAX_PRINCIPAL_ID_BYTES, decode::tests::Lent};
            use serde::de::value::MapDeserializer;

            let long = "a".repeat(MAX_PRINCIPAL_ID_BYTES + 1);
            let fields = MapDeserializer::new([("holder", Lent(&long))].into_iter());
            let error = WriteLease::deserialize(fields).unwrap_err();
            assert_eq!(
                error.to_string(),
                "principal_id length 129 exceeds maximum 128"
            );
        }

        #[test]
        fn a_sequence_is_refused_at_the_limit_not_at_its_end() {
            let list = |count: usize| format!("[{}]", vec![r#""a""#; count].join(","));
            assert!(serde_json::from_str::<ScopeSet>(&list(MAX_LEASE_SCOPES)).is_ok());
            assert!(serde_json::from_str::<ScopeSet>(&list(MAX_LEASE_SCOPES + 1)).is_err());
            // The invalid tail is never reached.
            let tail = list(MAX_LEASE_SCOPES + 1).replace(']', ",!!!");
            let error = serde_json::from_str::<ScopeSet>(&tail).unwrap_err();
            assert!(format!("{error}").starts_with("more than 64 elements"));
        }
    }
}
