//! Names, audience and priority shared by clients and the local protocol.
//! Only the issuing kernel interprets thread and continuation handles.

use alloc::{boxed::Box, collections::BTreeSet, vec::Vec};
use core::{fmt, str::FromStr};

use super::{Principal, PrincipalError};

/// Maximum number of distinct principals in a wire audience.
pub const MAX_PRINCIPALS: usize = 256;

/// Maximum encoded length of one opaque coordinate.
pub const MAX_HANDLE_BYTES: usize = 128;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Handle {
    text: Box<str>,
}

impl Handle {
    fn new(value: &str) -> Result<Self, HandleError> {
        if !(1..=MAX_HANDLE_BYTES).contains(&value.len())
            || !value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b':'))
        {
            return Err(HandleError);
        }
        Ok(Self { text: value.into() })
    }
}

/// A handle is empty, oversized or outside the protocol alphabet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandleError;

impl fmt::Display for HandleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a handle is 1 to {MAX_HANDLE_BYTES} bytes of [A-Za-z0-9._:-]"
        )
    }
}

impl core::error::Error for HandleError {}

/// An opaque thread address. Equality is byte equality, independent of display format.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct ThreadRef(Handle);

impl ThreadRef {
    /// Accepts a protocol spelling. The issuing kernel checks the namespace.
    ///
    /// # Errors
    ///
    /// Returns [`HandleError`] for an invalid spelling.
    pub fn new(value: &str) -> Result<Self, HandleError> {
        Handle::new(value).map(Self)
    }

    /// The exact coordinate to send back to the kernel.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0.text
    }
}

impl fmt::Debug for ThreadRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ThreadRef({} bytes)", self.as_str().len())
    }
}

/// A continuation issued by a kernel for a particular selection.
/// It has no client-side order, successor or conversion to a thread.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Cursor(Handle);

impl Cursor {
    /// Accepts a protocol spelling. The issuing kernel checks the selection.
    ///
    /// # Errors
    ///
    /// Returns [`HandleError`] for an invalid spelling.
    pub fn new(value: &str) -> Result<Self, HandleError> {
        Handle::new(value).map(Self)
    }

    /// The exact continuation to return to the kernel.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0.text
    }
}

impl fmt::Debug for Cursor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Cursor({} bytes)", self.as_str().len())
    }
}

/// Exact requested priority. Lower numbers request higher urgency.
/// Semantic acknowledgements and legacy signals have no numeric priority.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Nice(i8);

impl Nice {
    /// Highest urgency.
    pub const MIN: Self = Self(-20);
    /// Lowest urgency.
    pub const MAX: Self = Self(19);

    /// The signed value, preserved even when several values wake the same audience.
    #[must_use]
    pub const fn get(self) -> i8 {
        self.0
    }
}

impl TryFrom<i8> for Nice {
    type Error = NiceError;

    fn try_from(value: i8) -> Result<Self, Self::Error> {
        if (Self::MIN.0..=Self::MAX.0).contains(&value) {
            Ok(Self(value))
        } else {
            Err(NiceError)
        }
    }
}

impl FromStr for Nice {
    type Err = NiceError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let value = text.parse::<i8>().map_err(|_| NiceError)?;
        Self::try_from(value)
    }
}

impl fmt::Display for Nice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// An invalid priority, including a value outside the signed range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NiceError;

impl fmt::Display for NiceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("nice is an integer from -20 to 19")
    }
}

impl core::error::Error for NiceError {}

/// Omission and explicit scope are distinct. An explicit empty set is invalid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Audience {
    /// All participants.
    All,
    /// Only the named participants.
    Scoped(Recipients),
}

impl Audience {
    /// Whether this audience includes `who`. Enrolment is checked by the kernel.
    #[must_use]
    pub fn includes(&self, who: &Principal) -> bool {
        match self {
            Self::All => true,
            Self::Scoped(names) => names.as_slice().binary_search(who).is_ok(),
        }
    }
}

/// A nonempty, bounded set in canonical byte order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recipients(Box<[Principal]>);

impl Recipients {
    /// Canonicalizes a scope, stopping at the first invalid or excess principal.
    ///
    /// # Errors
    ///
    /// Rejects duplicates, missing names and lists over [`MAX_PRINCIPALS`].
    pub fn new(names: impl IntoIterator<Item = Principal>) -> Result<Self, RecipientError> {
        Self::collect(names.into_iter().map(Ok))
    }

    fn collect(
        names: impl Iterator<Item = Result<Principal, RecipientError>>,
    ) -> Result<Self, RecipientError> {
        let mut held = BTreeSet::new();
        for name in names {
            if held.len() == MAX_PRINCIPALS {
                return Err(RecipientError::TooMany);
            }
            if !held.insert(name?) {
                return Err(RecipientError::Duplicate);
            }
        }
        if held.is_empty() {
            return Err(RecipientError::Empty);
        }
        Ok(Self(held.into_iter().collect()))
    }

    /// The canonical order used on the wire and in signed requests.
    #[must_use]
    pub fn as_slice(&self) -> &[Principal] {
        &self.0
    }

    /// Transfers the names to a request without cloning them.
    #[must_use]
    pub fn into_vec(self) -> Vec<Principal> {
        self.0.into_vec()
    }
}

impl FromStr for Recipients {
    type Err = RecipientError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        if text.is_empty() {
            return Err(RecipientError::Empty);
        }
        Self::collect(
            text.split(',')
                .map(|s| Principal::new(s).map_err(RecipientError::Name)),
        )
    }
}

/// A scope that would be ambiguous or unrepresentable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RecipientError {
    /// No recipient was provided.
    Empty,
    /// A component is not a principal.
    Name(PrincipalError),
    /// One principal was named twice.
    Duplicate,
    /// The scope exceeds the protocol limit.
    TooMany,
}

impl fmt::Display for RecipientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("at least one principal is required"),
            Self::Name(error) => error.fmt(f),
            Self::Duplicate => f.write_str("each principal can be named only once"),
            Self::TooMany => write!(f, "at most {MAX_PRINCIPALS} principals can be named"),
        }
    }
}

impl core::error::Error for RecipientError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Name(why) => Some(why),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
