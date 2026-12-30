//! The words for a level of confidentiality, of integrity, and of reach, and reading them back.

use core::{fmt, str::FromStr};

use crate::{
    capability::DataClassification,
    spoor::{Integrity, Reach},
};

/// The text is no word for a level of what it was read as, such as a [`DataClassification`], an
/// [`Integrity`], or a [`Reach`].
///
/// Letter case counts. The text is not in here, since it could be anything.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct UnknownLevel;

impl fmt::Display for UnknownLevel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not a level of this axis")
    }
}

impl core::error::Error for UnknownLevel {}

impl DataClassification {
    pub(crate) const ALL: [Self; 4] = [
        Self::Public,
        Self::Internal,
        Self::Confidential,
        Self::Restricted,
    ];

    /// Stable snake_case identifier, which [`FromStr`] reads back.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Public => "public",
            Self::Internal => "internal",
            Self::Confidential => "confidential",
            Self::Restricted => "restricted",
        }
    }
}

impl Reach {
    /// Stable snake_case identifier, which [`FromStr`] reads back.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Local => "local",
            Self::External => "external",
        }
    }
}

/// Reads the one spelling of `values` that is `raw`. Letter case counts.
fn spelled<T: Copy, const N: usize>(
    raw: &str,
    values: [T; N],
    spelling: fn(T) -> &'static str,
) -> Result<T, UnknownLevel> {
    values
        .into_iter()
        .find(|&value| spelling(value) == raw)
        .ok_or(UnknownLevel)
}

impl FromStr for DataClassification {
    type Err = UnknownLevel;

    fn from_str(raw: &str) -> Result<Self, UnknownLevel> {
        spelled(raw, Self::ALL, Self::as_str)
    }
}

impl FromStr for Integrity {
    type Err = UnknownLevel;

    fn from_str(raw: &str) -> Result<Self, UnknownLevel> {
        spelled(raw, [Self::Untrusted, Self::Trusted], Self::as_str)
    }
}

impl FromStr for Reach {
    type Err = UnknownLevel;

    fn from_str(raw: &str) -> Result<Self, UnknownLevel> {
        spelled(raw, [Self::Local, Self::External], Self::as_str)
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use super::{DataClassification::*, Integrity::*, *};

    #[test]
    fn a_level_has_one_spelling() {
        for (class, word) in [
            (Public, "public"),
            (Internal, "internal"),
            (Confidential, "confidential"),
            (Restricted, "restricted"),
        ] {
            assert_eq!(class.as_str(), word);
            assert_eq!(word.parse(), Ok(class));
        }
        for (integrity, word) in [(Untrusted, "untrusted"), (Trusted, "trusted")] {
            assert_eq!(integrity.as_str(), word);
            assert_eq!(word.parse(), Ok(integrity));
        }
        for (reach, word) in [(Reach::Local, "local"), (Reach::External, "external")] {
            assert_eq!(reach.as_str(), word);
            assert_eq!(word.parse(), Ok(reach));
        }
        for raw in ["", "Public", " public", "public ", "trusted", "secret"] {
            let refused = raw.parse::<DataClassification>();
            assert_eq!(refused, Err(UnknownLevel), "{raw}");
        }
        assert_eq!("TRUSTED".parse::<Integrity>(), Err(UnknownLevel));
        assert_eq!("remote".parse::<Reach>(), Err(UnknownLevel));
        assert_eq!(UnknownLevel.to_string(), "not a level of this axis");
    }
}
