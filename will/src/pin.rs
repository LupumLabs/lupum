//! The pinned revision of a project and the digest of every tracked file.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::{ProjectId, Refusal, RelPath, Revision, Sha256};

/// One project revision: its commit and the SHA-256 of each tracked file.
///
/// A pin covers the whole tree, not only the files checks read, so a pin
/// move can tell changes that stale evidence from changes that touch only
/// software edges.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pin {
    /// The pinned project.
    pub project: ProjectId,
    /// Where the revision can be fetched. Informational: identity is the
    /// commit and the file digests.
    pub origin: String,
    /// The pinned commit.
    pub revision: Revision,
    /// Every tracked file at that commit.
    pub files: BTreeMap<RelPath, Sha256>,
}

impl Pin {
    /// Parses a pin document.
    ///
    /// # Errors
    ///
    /// Refuses malformed JSON, unknown fields, invalid spellings, and an
    /// empty tree.
    pub fn from_json(text: &str) -> Result<Self, Refusal> {
        let pin: Self = serde_json::from_str(text).map_err(|error| Refusal::Syntax {
            document: "pin",
            message: error.to_string(),
        })?;
        if pin.files.is_empty() {
            return Err(Refusal::rule("pin", "a pin names at least one file"));
        }
        Ok(pin)
    }

    /// The canonical document: sorted keys, two-space indentation, final newline.
    #[must_use]
    pub fn to_json(&self) -> String {
        let mut text = serde_json::to_string_pretty(self).expect("a pin serializes");
        text.push('\n');
        text
    }

    /// Files whose digest differs between `self` and `other`, including files
    /// present in only one of them.
    #[must_use]
    pub fn changed(&self, other: &Self) -> Vec<(RelPath, Option<Sha256>, Option<Sha256>)> {
        let mut paths: Vec<&RelPath> = self.files.keys().chain(other.files.keys()).collect();
        paths.sort();
        paths.dedup();
        paths
            .into_iter()
            .filter_map(|path| {
                let before = self.files.get(path).copied();
                let after = other.files.get(path).copied();
                (before != after).then(|| (path.clone(), before, after))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pin(files: &[(&str, &[u8])]) -> Pin {
        Pin {
            project: ProjectId::new("demo").unwrap(),
            origin: "https://example.invalid/demo".into(),
            revision: "1111111111111111111111111111111111111111".parse().unwrap(),
            files: files
                .iter()
                .map(|(path, bytes)| (RelPath::new(path).unwrap(), Sha256::of(bytes)))
                .collect(),
        }
    }

    #[test]
    fn round_trips_canonically() {
        let original = pin(&[("b.rs", b"b"), ("a.rs", b"a")]);
        let text = original.to_json();
        assert!(text.find("a.rs").unwrap() < text.find("b.rs").unwrap());
        assert_eq!(Pin::from_json(&text).unwrap(), original);
    }

    #[test]
    fn refuses_traversal_unknown_fields_and_empty_trees() {
        let text = pin(&[("a.rs", b"a")]).to_json();
        assert!(Pin::from_json(&text.replace("a.rs", "../a.rs")).is_err());
        assert!(
            Pin::from_json(&text.replace("\"origin\"", "\"extra\": 1,\n  \"origin\"")).is_err()
        );
        let mut empty = pin(&[("a.rs", b"a")]);
        empty.files.clear();
        assert!(Pin::from_json(&empty.to_json()).is_err());
    }

    #[test]
    fn changes_cover_edits_additions_and_removals() {
        let before = pin(&[("kept", b"1"), ("edited", b"1"), ("removed", b"1")]);
        let after = pin(&[("kept", b"1"), ("edited", b"2"), ("added", b"1")]);
        let changed: Vec<_> = before
            .changed(&after)
            .into_iter()
            .map(|(path, before, after)| (path.to_string(), before.is_some(), after.is_some()))
            .collect();
        assert_eq!(
            changed,
            [
                ("added".into(), false, true),
                ("edited".into(), true, true),
                ("removed".into(), true, false),
            ]
        );
    }
}
