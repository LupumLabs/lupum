//! The recorded result of one check.
//!
//! A record holds what the checker read, what it wrote, and what it said.
//! It carries no timestamp, so rerunning an unchanged check reproduces the
//! same bytes and leaves no diff.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::{Artifact, EvidenceId, LeanModule, LeanName, Refusal, Sha256};

/// The record format version.
pub const RECORD_SCHEMA: u32 = 1;

/// Longest diagnostic kept in a record, in bytes.
pub const MAX_DIAGNOSTIC: usize = 4096;

/// A `sorry` reported by Lean while compiling a module.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SorrySite {
    /// The module that contains it.
    pub module: LeanModule,
    /// One-based line.
    pub line: u32,
    /// Zero-based column.
    pub column: u32,
}

/// What a checker concluded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Outcome {
    /// Accepted. For Lean, every named theorem compiled and depends on no
    /// axiom outside [`crate::AXIOM_CEILING`]. For Kani, every check passed.
    /// For a translation, regeneration reproduced the committed files.
    Pass {
        /// Axioms of each named theorem, as Lean printed them.
        #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
        theorems: BTreeMap<LeanName, Vec<String>>,
        /// Number of verification conditions Kani discharged.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        checks: Option<u32>,
    },
    /// Lean accepted every statement, and at least one proof is `sorry`.
    Open {
        /// Axioms of each named theorem; open ones include `sorryAx`.
        theorems: BTreeMap<LeanName, Vec<String>>,
        /// Where Lean reported `sorry`.
        sorry: Vec<SorrySite>,
        /// Declarations of the checked modules that depend on `sorryAx`,
        /// named or not, warned about or not.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        unfinished: Vec<String>,
    },
    /// The checker rejected the input, or the tool failed.
    Fail {
        /// The first lines of the checker's complaint.
        diagnostic: String,
    },
    /// A translator refused the source as outside its supported fragment.
    Refused {
        /// The translator's reason.
        diagnostic: String,
    },
}

impl Outcome {
    /// Truncates a diagnostic to `MAX_DIAGNOSTIC` bytes on a character boundary.
    #[must_use]
    pub fn bounded(text: &str) -> String {
        let text = text.trim();
        if text.len() <= MAX_DIAGNOSTIC {
            return text.into();
        }
        let mut end = MAX_DIAGNOSTIC;
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}…", &text[..end])
    }

    /// Short lowercase name of the verdict.
    #[must_use]
    pub const fn verdict(&self) -> &'static str {
        match self {
            Self::Pass { .. } => "pass",
            Self::Open { .. } => "open",
            Self::Fail { .. } => "fail",
            Self::Refused { .. } => "refused",
        }
    }
}

/// One check's inputs, outputs, tools, and outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    /// Always [`RECORD_SCHEMA`].
    pub schema: u32,
    /// The evidence this record answers.
    pub evidence: EvidenceId,
    /// Digest of the evidence definition and its configuration when checked.
    pub definition: Sha256,
    /// Digest of every input as the checker read it.
    pub inputs: BTreeMap<Artifact, Sha256>,
    /// Digest of every file the check produced and committed.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub outputs: BTreeMap<Artifact, Sha256>,
    /// Tool versions as the tools reported them.
    pub tools: BTreeMap<String, String>,
    /// The checker's conclusion.
    pub outcome: Outcome,
    /// For Lean, every declaration of the checked modules and what it uses
    /// directly, sorted by name. `None` when no graph was captured: other
    /// checkers, and Lean runs that stopped before the probe. A captured
    /// graph is empty when the checked modules define nothing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub graph: Option<Vec<Declaration>>,
}

/// What makes a recorded graph unusable: a declaration listed twice, or a
/// use of a checked declaration the graph does not list. A graph that
/// passes is closed, so following its edges never leaves it.
#[must_use]
pub fn graph_problem(graph: &[Declaration]) -> Option<String> {
    let mut names = std::collections::BTreeSet::new();
    for node in graph {
        if !names.insert(node.name.as_str()) {
            return Some(format!("graph lists {} twice", node.name));
        }
    }
    graph.iter().find_map(|node| {
        node.uses
            .iter()
            .find(|used| !names.contains(used.as_str()))
            .map(|used| format!("graph: {} uses {used}, which it does not list", node.name))
    })
}

/// One declaration of a Lean check's modules and its direct uses.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declaration {
    /// The declaration, as Lean prints its name.
    pub name: String,
    /// The checked module that defines it.
    pub module: LeanModule,
    /// Declarations of the checked modules it names in its statement or value.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub uses: Vec<String>,
    /// Other modules whose declarations it names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reaches: Vec<String>,
    /// Whether Lean derived it rather than a person naming it: some part of
    /// its name never appears in its module's source, as with recursors,
    /// matchers, auxiliary proofs, and `deriving` instances.
    #[serde(default, skip_serializing_if = "is_false")]
    pub derived: bool,
    /// Whether the checked sources name it beyond its own definition: a
    /// tactic such as `simp only [it]` can use a declaration that no proof
    /// term then mentions, so absence from the graph is not disuse.
    #[serde(default, skip_serializing_if = "is_false")]
    pub mentioned: bool,
}

#[allow(clippy::trivially_copy_pass_by_ref)]
const fn is_false(value: &bool) -> bool {
    !*value
}

impl Record {
    /// Parses a record document.
    ///
    /// # Errors
    ///
    /// Refuses malformed JSON, unknown fields, and other schema versions.
    pub fn from_json(text: &str) -> Result<Self, Refusal> {
        let record: Self = serde_json::from_str(text).map_err(|error| Refusal::Syntax {
            document: "record",
            message: error.to_string(),
        })?;
        if record.schema != RECORD_SCHEMA {
            return Err(Refusal::rule(
                format!("record {}", record.evidence),
                format!("schema {} is not {RECORD_SCHEMA}", record.schema),
            ));
        }
        if let Some(problem) = record.graph.as_deref().and_then(graph_problem) {
            return Err(Refusal::rule(
                format!("record {}", record.evidence),
                problem,
            ));
        }
        Ok(record)
    }

    /// The canonical document, refused when it is larger than a record may
    /// be read back: writing it would leave a record nothing can load.
    ///
    /// # Errors
    ///
    /// Refuses a document over [`crate::MAX_FILE`] bytes.
    pub fn to_json_bounded(&self) -> Result<String, Refusal> {
        let json = self.to_json();
        if json.len() as u64 > crate::MAX_FILE {
            return Err(Refusal::rule(
                format!("record {}", self.evidence),
                format!(
                    "is {} bytes, over the {} a record may be; split the check's modules",
                    json.len(),
                    crate::MAX_FILE
                ),
            ));
        }
        Ok(json)
    }

    /// The canonical document, with a final newline.
    #[must_use]
    pub fn to_json(&self) -> String {
        let mut text = serde_json::to_string_pretty(self).expect("a record serializes");
        text.push('\n');
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(outcome: Outcome) -> Record {
        Record {
            schema: RECORD_SCHEMA,
            evidence: EvidenceId::new("e").unwrap(),
            definition: Sha256::of(b"definition"),
            inputs: BTreeMap::from([("pin:a.rs".parse().unwrap(), Sha256::of(b"a"))]),
            outputs: BTreeMap::new(),
            tools: BTreeMap::from([("kani".into(), "kani 0.62.0".into())]),
            outcome,
            graph: None,
        }
    }

    #[test]
    fn a_captured_empty_graph_is_told_apart_from_none() {
        let mut record = record(Outcome::Pass {
            theorems: BTreeMap::new(),
            checks: None,
        });
        assert!(!record.to_json().contains("\"graph\""));
        assert_eq!(Record::from_json(&record.to_json()).unwrap().graph, None);
        record.graph = Some(Vec::new());
        assert!(
            record.to_json().contains("\"graph\": []"),
            "{}",
            record.to_json()
        );
        assert_eq!(
            Record::from_json(&record.to_json()).unwrap().graph,
            Some(Vec::new())
        );
    }

    #[test]
    fn a_record_too_large_to_read_back_is_refused() {
        let mut big = record(Outcome::Pass {
            theorems: BTreeMap::new(),
            checks: None,
        });
        assert!(big.to_json_bounded().is_ok());
        let name = "x".repeat(400);
        big.graph = Some(
            (0..50_000)
                .map(|index| Declaration {
                    name: format!("{name}{index}"),
                    module: crate::LeanModule::new("A").unwrap(),
                    uses: Vec::new(),
                    reaches: Vec::new(),
                    derived: false,
                    mentioned: false,
                })
                .collect(),
        );
        let refusal = big.to_json_bounded().unwrap_err().to_string();
        assert!(refusal.contains("over the"), "{refusal}");
    }

    #[test]
    fn every_outcome_round_trips() {
        let theorems = BTreeMap::from([(
            LeanName::new("A.b").unwrap(),
            vec!["propext".into(), "sorryAx".into()],
        )]);
        for outcome in [
            Outcome::Pass {
                theorems: BTreeMap::new(),
                checks: Some(24),
            },
            Outcome::Open {
                theorems,
                sorry: vec![SorrySite {
                    module: LeanModule::new("A").unwrap(),
                    line: 3,
                    column: 2,
                }],
                unfinished: vec!["_private.A.0.helper".into()],
            },
            Outcome::Fail {
                diagnostic: "no".into(),
            },
            Outcome::Refused {
                diagnostic: "unsupported".into(),
            },
        ] {
            let original = record(outcome);
            assert_eq!(Record::from_json(&original.to_json()).unwrap(), original);
        }
    }

    #[test]
    fn refuses_other_schemas_and_unknown_fields() {
        let text = record(Outcome::Fail {
            diagnostic: "x".into(),
        })
        .to_json();
        assert!(Record::from_json(&text.replace("\"schema\": 1", "\"schema\": 2")).is_err());
        assert!(
            Record::from_json(&text.replace("\"tools\"", "\"extra\": 0,\n  \"tools\"")).is_err()
        );
    }

    #[test]
    fn diagnostics_are_bounded_on_character_boundaries() {
        let long = "é".repeat(MAX_DIAGNOSTIC);
        let bounded = Outcome::bounded(&long);
        assert!(bounded.len() <= MAX_DIAGNOSTIC + '…'.len_utf8());
        assert!(bounded.ends_with('…'));
    }
}
