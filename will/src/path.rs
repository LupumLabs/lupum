//! Relative paths and the artifacts a check reads or writes.
//!
//! Every path in a manifest, pin, or record is untrusted text. [`RelPath`]
//! admits only normalized relative paths, so joining one under a root can
//! never leave that root.

use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::Refusal;

/// Longest accepted relative path, in bytes.
pub const MAX_PATH: usize = 1024;

/// A normalized relative path: `/`-separated, non-empty components, none of
/// them `.` or `..`, and no control characters or backslashes.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelPath(Box<str>);

impl RelPath {
    /// Validates a path spelling without normalizing it: a path that would
    /// need normalization is refused, so every path has one spelling.
    ///
    /// # Errors
    ///
    /// Refuses absolute, empty, traversing, or non-canonical spellings.
    pub fn new(text: &str) -> Result<Self, Refusal> {
        let valid = !text.is_empty()
            && text.len() <= MAX_PATH
            && !text.chars().any(|char| char.is_control() || char == '\\')
            && text
                .split('/')
                .all(|component| !matches!(component, "" | "." | ".."));
        if valid {
            Ok(Self(text.into()))
        } else {
            Err(Refusal::Spelling {
                kind: "relative path",
                text: text.into(),
            })
        }
    }

    /// The validated spelling.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// The components, in order.
    pub fn components(&self) -> impl Iterator<Item = &str> {
        self.0.split('/')
    }

    /// `self/other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        Self(format!("{}/{}", self.0, other.0).into())
    }

    /// Whether `self` is `prefix` or lies under it.
    #[must_use]
    pub fn starts_with(&self, prefix: &Self) -> bool {
        self.0
            .strip_prefix(&*prefix.0)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
    }
}

impl fmt::Display for RelPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Debug for RelPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RelPath({:?})", &*self.0)
    }
}

impl Serialize for RelPath {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for RelPath {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::new(&String::deserialize(deserializer)?).map_err(serde::de::Error::custom)
    }
}

/// A file a check depends on, named by where its bytes come from.
///
/// The two origins have different owners. A pinned file belongs to the
/// project and changes only when the pin moves. A Merci file belongs to this
/// repository, such as a generated model or a proof, and changes by commit.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Artifact {
    /// `pin:<path>`: a file of the project at its pinned revision.
    Pinned(RelPath),
    /// `merci:<path>`: a file under the Merci root.
    Merci(RelPath),
}

impl Artifact {
    /// The path within its origin.
    #[must_use]
    pub const fn path(&self) -> &RelPath {
        match self {
            Self::Pinned(path) | Self::Merci(path) => path,
        }
    }
}

impl FromStr for Artifact {
    type Err = Refusal;

    fn from_str(text: &str) -> Result<Self, Refusal> {
        match text.split_once(':') {
            Some(("pin", path)) => RelPath::new(path).map(Self::Pinned),
            Some(("merci", path)) => RelPath::new(path).map(Self::Merci),
            _ => Err(Refusal::Spelling {
                kind: "artifact (pin:<path> or merci:<path>)",
                text: text.into(),
            }),
        }
    }
}

impl fmt::Display for Artifact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pinned(path) => write!(f, "pin:{path}"),
            Self::Merci(path) => write!(f, "merci:{path}"),
        }
    }
}

impl fmt::Debug for Artifact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Artifact({self})")
    }
}

impl Serialize for Artifact {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Artifact {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        String::deserialize(deserializer)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn refuses_paths_that_could_leave_a_root() {
        for bad in [
            "",
            "/etc/passwd",
            "a/../b",
            "..",
            "./a",
            "a/./b",
            "a//b",
            "a/",
            "a\\b",
            "a\0b",
            "a\nb",
        ] {
            assert!(RelPath::new(bad).is_err(), "{bad:?}");
        }
        assert!(RelPath::new("src/correspondence/budget.rs").is_ok());
        assert!(RelPath::new(".gitignore").is_ok());
        assert!(RelPath::new("a/..b/c..").is_ok());
    }

    #[test]
    fn prefixes_respect_component_boundaries() {
        let path = RelPath::new("lean/Merci/A.lean").unwrap();
        assert!(path.starts_with(&RelPath::new("lean").unwrap()));
        assert!(path.starts_with(&RelPath::new("lean/Merci/A.lean").unwrap()));
        assert!(!path.starts_with(&RelPath::new("le").unwrap()));
    }

    #[test]
    fn artifacts_name_their_origin() {
        let pinned: Artifact = "pin:src/lib.rs".parse().unwrap();
        assert_eq!(
            pinned,
            Artifact::Pinned(RelPath::new("src/lib.rs").unwrap())
        );
        assert_eq!(pinned.to_string(), "pin:src/lib.rs");
        for bad in [
            "src/lib.rs",
            "repo:src/lib.rs",
            "pin:",
            "pin:/abs",
            "merci:../x",
        ] {
            assert!(bad.parse::<Artifact>().is_err(), "{bad:?}");
        }
    }

    proptest! {
        #[test]
        fn accepted_paths_never_traverse(text in "[a-z./\\\\]{0,12}") {
            if let Ok(path) = RelPath::new(&text) {
                prop_assert!(!text.starts_with('/'));
                prop_assert!(path.components().all(|c| !c.is_empty() && c != "." && c != ".."));
                let rejoined: Vec<_> = path.components().collect();
                prop_assert_eq!(rejoined.join("/"), text);
            }
        }

        #[test]
        fn artifact_spelling_round_trips(path in "[a-z]{1,4}(/[a-z.]{1,4}){0,3}", pinned: bool) {
            prop_assume!(RelPath::new(&path).is_ok());
            let text = format!("{}:{path}", if pinned { "pin" } else { "merci" });
            let artifact: Artifact = text.parse().unwrap();
            prop_assert_eq!(artifact.to_string(), text);
        }
    }
}
