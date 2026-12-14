//! Validated identifiers and names.
//!
//! Each kind of identifier is its own type, so a claim id cannot be passed
//! where an evidence id is expected. Spellings are checked once, at parse time.

use std::fmt;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::Refusal;

/// Longest accepted identifier or name, in bytes.
pub const MAX_NAME: usize = 160;

fn id_spelling(text: &str) -> bool {
    let mut bytes = text.bytes();
    matches!(bytes.next(), Some(first) if first.is_ascii_alphanumeric())
        && text.len() <= MAX_NAME
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
}

macro_rules! id {
    ($(#[$doc:meta])* $name:ident, $kind:literal) => {
        $(#[$doc])*
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(Box<str>);

        impl $name {
            /// Accepts `[A-Za-z0-9][A-Za-z0-9._-]*` of at most [`MAX_NAME`] bytes.
            ///
            /// # Errors
            ///
            /// Refuses any other spelling.
            pub fn new(text: &str) -> Result<Self, Refusal> {
                if id_spelling(text) {
                    Ok(Self(text.into()))
                } else {
                    Err(Refusal::Spelling { kind: $kind, text: text.into() })
                }
            }

            /// The validated spelling.
            #[must_use]
            pub fn as_str(&self) -> &str {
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
                write!(f, "{}({:?})", stringify!($name), &*self.0)
            }
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_str(&self.0)
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let text = String::deserialize(deserializer)?;
                Self::new(&text).map_err(serde::de::Error::custom)
            }
        }
    };
}

id!(
    /// A claim: a statement about one component or one model.
    ClaimId,
    "claim id"
);
id!(
    /// A unit of software in the pinned project.
    ComponentId,
    "component id"
);
id!(
    /// A recorded check by one checker.
    EvidenceId,
    "evidence id"
);
id!(
    /// A formal model of a component.
    ModelId,
    "model id"
);
id!(
    /// A link from an implementation to a model.
    CorrespondenceId,
    "correspondence id"
);
id!(
    /// A premise that no checker discharges.
    AssumptionId,
    "assumption id"
);
id!(
    /// A pinned set of tools and target properties.
    ConfigurationId,
    "configuration id"
);

/// A project: lowercase ASCII, digits, and inner hyphens. It names a directory
/// and a site path, so its spelling is stricter than other identifiers.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ProjectId(Box<str>);

impl ProjectId {
    /// Accepts `[a-z][a-z0-9-]*` of at most 64 bytes, without a trailing hyphen.
    ///
    /// # Errors
    ///
    /// Refuses any other spelling.
    pub fn new(text: &str) -> Result<Self, Refusal> {
        let mut bytes = text.bytes();
        let valid = matches!(bytes.next(), Some(b'a'..=b'z'))
            && text.len() <= 64
            && !text.ends_with('-')
            && bytes.all(|byte| matches!(byte, b'a'..=b'z' | b'0'..=b'9' | b'-'));
        if valid {
            Ok(Self(text.into()))
        } else {
            Err(Refusal::Spelling {
                kind: "project id",
                text: text.into(),
            })
        }
    }

    /// The validated spelling.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for ProjectId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Serialize for ProjectId {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for ProjectId {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Self::new(&text).map_err(serde::de::Error::custom)
    }
}

/// Dot-separated components, each matching `segment`.
fn dotted(text: &str, separator: &str, segment: impl Fn(&str) -> bool) -> bool {
    !text.is_empty() && text.len() <= MAX_NAME && text.split(separator).all(segment)
}

fn identifier(segment: &str) -> bool {
    let mut chars = segment.chars();
    matches!(chars.next(), Some(first) if first.is_ascii_alphabetic() || first == '_')
        && chars.all(|char| char.is_ascii_alphanumeric() || char == '_')
}

macro_rules! name {
    ($(#[$doc:meta])* $name:ident, $kind:literal, $check:expr) => {
        $(#[$doc])*
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(Box<str>);

        impl $name {
            /// Parses and validates a spelling.
            ///
            /// # Errors
            ///
            /// Refuses spellings outside the documented grammar.
            pub fn new(text: &str) -> Result<Self, Refusal> {
                let check: fn(&str) -> bool = $check;
                if check(text) {
                    Ok(Self(text.into()))
                } else {
                    Err(Refusal::Spelling { kind: $kind, text: text.into() })
                }
            }

            /// The validated spelling.
            #[must_use]
            pub fn as_str(&self) -> &str {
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
                write!(f, "{}({:?})", stringify!($name), &*self.0)
            }
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_str(&self.0)
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let text = String::deserialize(deserializer)?;
                Self::new(&text).map_err(serde::de::Error::custom)
            }
        }
    };
}

name!(
    /// A Lean module, such as `Merci.Marcellus.Budget.Funs`. Segments are
    /// ASCII identifiers, so a module maps to exactly one relative file.
    LeanModule,
    "Lean module",
    |text| dotted(text, ".", |segment| {
        identifier(segment) && segment.starts_with(|c: char| c.is_ascii_uppercase())
    })
);
name!(
    /// A fully qualified Lean declaration of ASCII identifier segments.
    LeanName,
    "Lean name",
    |text| dotted(text, ".", identifier)
);
name!(
    /// A Rust path such as `crate::correspondence::audit`.
    RustPath,
    "Rust path",
    |text| dotted(text, "::", identifier)
);
name!(
    /// A Rust identifier, such as a crate or harness name.
    RustIdent,
    "Rust identifier",
    identifier
);

impl LeanModule {
    /// `self.<leaf>` for a constant leaf. Total: a derived name may exceed
    /// [`MAX_NAME`], which bounds only parsed text.
    #[must_use]
    pub fn child(&self, leaf: &'static str) -> Self {
        debug_assert!(identifier(leaf) && leaf.starts_with(|c: char| c.is_ascii_uppercase()));
        Self(format!("{}.{leaf}", self.0).into())
    }

    /// The source file under a Lean root: `A.B.C` is `A/B/C.lean`.
    #[must_use]
    pub fn file(&self) -> String {
        format!("{}.lean", self.0.replace('.', "/"))
    }
}

impl RustPath {
    /// The path with its first segment replaced by `crate`.
    #[must_use]
    pub fn crate_relative(&self) -> String {
        match self.0.split_once("::") {
            Some((_, rest)) => format!("crate::{rest}"),
            None => "crate".into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifiers_refuse_separators_and_overlong_spellings() {
        assert!(ClaimId::new("BUDGET-TRANSACTIONAL").is_ok());
        assert!(ClaimId::new("a.b_c-1").is_ok());
        for bad in ["", "-a", ".a", "a b", "a/b", "a:b", "é"] {
            assert!(ClaimId::new(bad).is_err(), "{bad:?}");
        }
        assert!(ClaimId::new(&"a".repeat(MAX_NAME)).is_ok());
        assert!(ClaimId::new(&"a".repeat(MAX_NAME + 1)).is_err());
    }

    #[test]
    fn project_ids_are_path_and_url_safe() {
        assert!(ProjectId::new("marcellus").is_ok());
        assert!(ProjectId::new("minerva-2").is_ok());
        for bad in ["", "Marcellus", "2x", "a-", "a_b", "a.b", "a/b"] {
            assert!(ProjectId::new(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn lean_modules_map_to_one_file() {
        let module = LeanModule::new("Merci.Marcellus.Budget.Funs").unwrap();
        assert_eq!(module.file(), "Merci/Marcellus/Budget/Funs.lean");
        for bad in ["", "merci.X", "A..B", "A.B.", "A/B", "A.B-C"] {
            assert!(LeanModule::new(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn rust_paths_rebase_on_crate() {
        let path = RustPath::new("marcellus::correspondence::audit").unwrap();
        assert_eq!(path.crate_relative(), "crate::correspondence::audit");
        assert!(RustPath::new("a::::b").is_err());
        assert!(RustPath::new("a::b<T>").is_err());
    }
}
