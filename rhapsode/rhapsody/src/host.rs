//! What a host assigns before anything replicates.

use core::fmt;

/// Names one replicated object.
///
/// Objects, causal domains and generations whose traffic must not mix need different scopes. A
/// scope routes traffic and authenticates nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Scope {
    /// The object.
    pub object: u128,
    /// The causal domain.
    pub domain: u128,
    /// The generation.
    pub generation: u64,
}

/// The object, domain and generation in decimal: `42/7/0`.
impl fmt::Display for Scope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}/{}", self.object, self.domain, self.generation)
    }
}

/// The caller's exclusive assignment of a station within one replicated object.
///
/// Starting a writer requires either a fresh station or the latest durable
/// state for a previously used station. Exclusivity spans processes.
///
/// ```compile_fail,E0599
/// use rhapsody::domain::Writer;
///
/// let writer = Writer::assume_exclusive(1);
/// let twin = writer.clone();
/// ```
#[derive(Debug)]
pub struct Writer(u32);

impl Writer {
    /// Asserts exclusive use of this station within the object.
    #[must_use]
    pub const fn assume_exclusive(station: u32) -> Self {
        Self(station)
    }

    /// The assigned station.
    #[must_use]
    pub const fn station(&self) -> u32 {
        self.0
    }
}
