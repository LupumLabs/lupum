//! Validated names: one bounded ASCII grammar, one type per role.

use alloc::sync::Arc;
use core::fmt;
use core::str::FromStr;

use thiserror::Error;

/// Longest accepted name in bytes.
pub const MAX_NAME_BYTES: usize = 64;

/// A name outside the grammar `[a-z0-9._:-]{1,64}`.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum NameError {
    /// The name was empty.
    #[error("name is empty")]
    Empty,
    /// The name exceeded [`MAX_NAME_BYTES`].
    #[error("name is {actual} bytes, past {MAX_NAME_BYTES}")]
    TooLong {
        /// Offered length in bytes.
        actual: usize,
    },
    /// A byte fell outside the grammar.
    #[error("name byte {byte:#04x} at offset {offset} is outside [a-z0-9._:-]")]
    Byte {
        /// Offset of the first refused byte.
        offset: usize,
        /// The refused byte.
        byte: u8,
    },
}

pub(crate) fn check(raw: &str) -> Result<(), NameError> {
    if raw.is_empty() {
        return Err(NameError::Empty);
    }
    if raw.len() > MAX_NAME_BYTES {
        return Err(NameError::TooLong { actual: raw.len() });
    }
    let refused = |&(_, byte): &(usize, u8)| !matches!(byte, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'-');
    match raw.bytes().enumerate().find(refused) {
        Some((offset, byte)) => Err(NameError::Byte { offset, byte }),
        None => Ok(()),
    }
}

macro_rules! names {
    ($($(#[$doc:meta])* $name:ident;)+) => {$(
        $(#[$doc])*
        ///
        /// Grammar: `[a-z0-9._:-]{1,64}`. Cloning is a reference-count bump.
        #[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub struct $name(Arc<str>);

        impl $name {
            /// Validates `raw`.
            ///
            /// # Errors
            ///
            /// [`NameError`] when `raw` is outside the grammar.
            pub fn new(raw: &str) -> Result<Self, NameError> {
                check(raw)?;
                Ok(Self(raw.into()))
            }

            /// The canonical spelling.
            #[must_use]
            pub fn as_str(&self) -> &str {
                &self.0
            }
        }

        impl FromStr for $name {
            type Err = NameError;

            fn from_str(raw: &str) -> Result<Self, NameError> {
                Self::new(raw)
            }
        }

        impl TryFrom<&str> for $name {
            type Error = NameError;

            fn try_from(raw: &str) -> Result<Self, NameError> {
                Self::new(raw)
            }
        }

        impl AsRef<str> for $name {
            fn as_ref(&self) -> &str {
                &self.0
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!(stringify!($name), "({})"), self.0)
            }
        }
    )+};
}

names! {
    /// A principal's address: recipient mailbox, sender, reader, or label owner.
    Address;
    /// A topic: a name to file messages under, without spaces or capitals. It is not a title.
    Topic;
    /// A label an owner files messages, threads, or topics under.
    Label;
}

impl Label {
    /// Conventional spelling for a pinned subject.
    pub const PIN: &str = "pin";
    /// Conventional spelling for a muted subject.
    pub const MUTE: &str = "mute";
    /// Conventional spelling for an archived subject.
    pub const ARCHIVE: &str = "archive";
}
