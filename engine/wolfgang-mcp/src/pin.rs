//! Merging surveyed server pins into an existing [`Policy`] with explicit drift reporting.
//!
//! Invariants:
//! - The input policy must pass strict JSON admission and [`Policy::from_json`] before any merge.
//! - Existing policy sections (`server`, `sources`, `floor`, `grant`, `inspection`, `pinning`,
//!   `limits`) and per-tool profiles (`emits`, `accepts`, `results`, `echoes_arguments`, `source`)
//!   are preserved verbatim; only `tools.<name>.pin` and `server.instructions_pin` are updated.
//! - Tools pinned in the existing policy but absent from a complete survey are reported as
//!   [`ToolDrift::Removed`] (or [`ToolDrift::Unobserved`] when the survey stopped at the page
//!   limit) and left untouched in the merged document, so truncation or a server hiding a tool
//!   never silently drops an operator pin or weakens a tool clearance. Unpinned tool profiles
//!   absent from the survey are retained silently.
//! - Duplicate or equivocating tool names within a single survey fail closed rather than picking
//!   an arbitrary digest.
//! - Unpinnable definitions (including invalid tool names rejected by [`definition_digest`]) fail
//!   closed with [`PinMergeError::UnpinnableTool`]; reserved and mask-sensitive tool names are
//!   skipped and reported (including any mismatch against an existing pin) rather than written into
//!   the policy.
//! - The merged JSON is re-validated through [`Policy::from_json`] before being returned, so any
//!   returned policy is guaranteed to pass `wolfgang-mcp check`.

use std::collections::BTreeMap;
use std::fmt;

use beowulf::mask_sensitive_text;
use serde_json::{Map, Value, json};

use crate::{
    canon::Digest,
    policy::{Policy, PolicyError},
    roster::{definition_digest, is_reserved},
    runtime::Survey,
    strict::{self, JsonLimits},
};

/// Why a surveyed tool was omitted from the merged policy rather than pinned.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SkipReason {
    /// The tool name normalizes into the firewall's reserved `wolfgang` namespace.
    Reserved,
    /// Masking under the policy's inspection settings would rewrite the tool's name.
    SensitiveName,
}

impl SkipReason {
    /// Stable snake_case identifier for human and machine diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Reserved => "reserved",
            Self::SensitiveName => "sensitive_name",
        }
    }
}

/// One surveyed tool that was skipped during pin merge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SkippedTool {
    /// Raw tool name reported by the server (escape before printing to a terminal).
    pub name: String,
    /// Existing pin in the policy for this tool, if one was already present.
    pub pinned: Option<Digest>,
    /// Observed canonical digest of the skipped definition.
    pub observed: Digest,
    /// Why the tool was not written into the policy.
    pub reason: SkipReason,
}

impl SkippedTool {
    /// Returns `true` when this skipped tool already had a pin and the observed definition differs.
    pub fn drifted(&self) -> bool {
        self.pinned.is_some_and(|pinned| pinned != self.observed)
    }
}

/// Drift classification for one tool compared against the existing policy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ToolDrift {
    /// Existing pin matches the surveyed digest.
    Unchanged {
        /// Tool name.
        name: String,
        /// Matching digest.
        digest: Digest,
    },
    /// Surveyed tool had no pin in the existing policy (its pin was added).
    Added {
        /// Tool name.
        name: String,
        /// Newly observed digest.
        digest: Digest,
    },
    /// Surveyed tool's digest differs from the existing pin (potential rug-pull).
    Drifted {
        /// Tool name.
        name: String,
        /// Digest previously pinned in the policy.
        pinned: Digest,
        /// Digest observed in the fresh survey.
        observed: Digest,
    },
    /// Tool was pinned in the existing policy and did not appear in a complete survey; its entry
    /// is retained untouched so the operator can decide whether to delete it.
    Removed {
        /// Tool name.
        name: String,
        /// Digest pinned in the existing policy.
        pinned: Digest,
    },
    /// Tool was pinned in the existing policy and was not seen before the survey stopped at the
    /// pagination limit; its entry is retained untouched and not reported as removed.
    Unobserved {
        /// Tool name.
        name: String,
        /// Digest pinned in the existing policy.
        pinned: Digest,
    },
}

/// Drift classification for `server.instructions_pin`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstructionsDrift {
    /// Neither the existing policy nor the survey had instructions.
    Absent,
    /// Existing `instructions_pin` matches the surveyed instructions.
    Unchanged(Digest),
    /// Survey reported instructions where the policy had no pin (pin was added).
    Added(Digest),
    /// Surveyed instructions differ from the existing pin (pin was updated).
    Drifted {
        /// Digest previously pinned in the policy.
        pinned: Digest,
        /// Digest observed in the fresh survey.
        observed: Digest,
    },
    /// Existing policy pinned instructions, but the survey omitted them; existing pin is retained.
    Removed(Digest),
}

/// Deterministic summary of every pin difference between an existing policy and a fresh survey.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PinReport {
    /// Per-tool drift entries in canonical tool-name order.
    pub tools: Vec<ToolDrift>,
    /// Surveyed tools skipped because their names cannot be pinned safely.
    pub skipped: Vec<SkippedTool>,
    /// Drift status for `server.instructions_pin`.
    pub instructions: InstructionsDrift,
    /// Whether the survey stopped at the pagination ceiling (`Removed` may be incomplete).
    pub truncated: bool,
}

impl PinReport {
    /// Returns `true` when any tool, skipped pre-pinned tool, or instructions pin drifted from
    /// the existing policy.
    pub fn has_drift(&self) -> bool {
        matches!(self.instructions, InstructionsDrift::Drifted { .. })
            || self
                .tools
                .iter()
                .any(|entry| matches!(entry, ToolDrift::Drifted { .. }))
            || self.skipped.iter().any(SkippedTool::drifted)
    }

    /// Returns `true` when the merged policy differs from the input policy in any pin.
    pub fn has_changes(&self) -> bool {
        matches!(
            self.instructions,
            InstructionsDrift::Added(_) | InstructionsDrift::Drifted { .. }
        ) || self
            .tools
            .iter()
            .any(|entry| matches!(entry, ToolDrift::Added { .. } | ToolDrift::Drifted { .. }))
    }
}

/// Result of merging a [`Survey`] into an existing policy document.
#[derive(Debug)]
pub struct PinMerge {
    /// Validated merged policy JSON preserving all non-pin operator fields.
    pub merged: Value,
    /// Compiled [`Policy`] re-verified from [`Self::merged`].
    pub compiled: Policy,
    /// Structured drift report between the existing policy and the survey.
    pub report: PinReport,
}

/// Why merging surveyed pins into an existing policy failed.
#[derive(Debug)]
pub enum PinMergeError {
    /// Existing policy failed strict JSON or schema validation.
    Policy(PolicyError),
    /// A surveyed definition did not have a pinnable form.
    UnpinnableTool {
        /// Zero-based index inside `Survey::tools`.
        index: usize,
    },
    /// Survey returned the same tool name more than once with identical digests.
    DuplicateSurveyTool {
        /// Duplicated tool name (escape before printing).
        name: String,
    },
    /// Survey returned the same tool name with two different digests.
    ConflictingSurveyTool {
        /// Conflicting tool name (escape before printing).
        name: String,
        /// Digest from the first occurrence.
        first: Digest,
        /// Digest from the later conflicting occurrence.
        second: Digest,
    },
    /// Re-validating the merged policy failed (defensive invariant check).
    MergedInvalid(PolicyError),
}

impl fmt::Display for PinMergeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Policy(e) => write!(f, "invalid existing policy: {e}"),
            Self::UnpinnableTool { index } => {
                write!(f, "surveyed tool at index {index} has no pinnable form")
            }
            Self::DuplicateSurveyTool { .. } => {
                f.write_str("survey returned a duplicate tool name")
            }
            Self::ConflictingSurveyTool { first, second, .. } => write!(
                f,
                "survey returned conflicting definitions for one tool ({first} vs {second})"
            ),
            Self::MergedInvalid(e) => {
                write!(f, "merged policy failed validation: {e}")
            }
        }
    }
}

impl std::error::Error for PinMergeError {}

/// Merges fresh tool and instruction pins from `survey` into `policy_bytes`, preserving all
/// existing policy rules and reporting unchanged, added, drifted, removed, and skipped entries.
pub fn merge_pins(policy_bytes: &[u8], survey: &Survey) -> Result<PinMerge, PinMergeError> {
    let existing = Policy::from_json(policy_bytes).map_err(PinMergeError::Policy)?;
    let mut doc = strict::parse(policy_bytes, JsonLimits::DEFAULT)
        .map_err(|e| PinMergeError::Policy(PolicyError::Json(e)))?;

    let mut observed_tools: BTreeMap<String, Digest> = BTreeMap::new();
    let mut skipped: Vec<SkippedTool> = Vec::new();
    let mut seen_digests: BTreeMap<String, Digest> = BTreeMap::new();

    for (index, definition) in survey.tools.iter().enumerate() {
        let (name, digest) =
            definition_digest(definition).ok_or(PinMergeError::UnpinnableTool { index })?;
        if let Some(&first) = seen_digests.get(&name) {
            if first != digest {
                return Err(PinMergeError::ConflictingSurveyTool {
                    name,
                    first,
                    second: digest,
                });
            }
            return Err(PinMergeError::DuplicateSurveyTool { name });
        }
        seen_digests.insert(name.clone(), digest);
        if let Some(reason) = skip_reason(&existing, &name) {
            skipped.push(SkippedTool {
                pinned: existing.tool(&name).pin,
                name,
                observed: digest,
                reason,
            });
            continue;
        }
        observed_tools.insert(name, digest);
    }

    let mut tool_drifts: BTreeMap<String, ToolDrift> = BTreeMap::new();
    let mut any_tool_updated = false;
    for (name, observed) in &observed_tools {
        let drift = match existing.tool(name).pin {
            Some(pinned) if pinned == *observed => ToolDrift::Unchanged {
                name: name.clone(),
                digest: *observed,
            },
            Some(pinned) => {
                any_tool_updated = true;
                ToolDrift::Drifted {
                    name: name.clone(),
                    pinned,
                    observed: *observed,
                }
            }
            None => {
                any_tool_updated = true;
                ToolDrift::Added {
                    name: name.clone(),
                    digest: *observed,
                }
            }
        };
        tool_drifts.insert(name.clone(), drift);
    }

    for (pinned_name, pinned_digest) in existing.pinned_tools() {
        if !seen_digests.contains_key(pinned_name) {
            let drift = if survey.truncated {
                ToolDrift::Unobserved {
                    name: pinned_name.to_owned(),
                    pinned: pinned_digest,
                }
            } else {
                ToolDrift::Removed {
                    name: pinned_name.to_owned(),
                    pinned: pinned_digest,
                }
            };
            tool_drifts.insert(pinned_name.to_owned(), drift);
        }
    }

    if any_tool_updated {
        let root =
            doc.as_object_mut()
                .ok_or(PinMergeError::MergedInvalid(PolicyError::Syntax {
                    line: 1,
                    column: 1,
                }))?;
        let tools_entry = root
            .entry("tools".to_owned())
            .or_insert_with(|| Value::Object(Map::new()));
        let tools_map = tools_entry
            .as_object_mut()
            .ok_or(PinMergeError::MergedInvalid(PolicyError::Syntax {
                line: 1,
                column: 1,
            }))?;
        for (name, observed) in &observed_tools {
            let entry = tools_map
                .entry(name.clone())
                .or_insert_with(|| Value::Object(Map::new()));
            let obj =
                entry
                    .as_object_mut()
                    .ok_or(PinMergeError::MergedInvalid(PolicyError::Syntax {
                        line: 1,
                        column: 1,
                    }))?;
            obj.insert("pin".to_owned(), Value::String(observed.to_string()));
        }
    }

    let observed_instructions = survey
        .instructions
        .as_deref()
        .map(|text| Digest::of_value(&json!(text)));
    let instructions = match (existing.instructions_pin(), observed_instructions) {
        (None, None) => InstructionsDrift::Absent,
        (Some(pinned), Some(observed)) if pinned == observed => {
            InstructionsDrift::Unchanged(pinned)
        }
        (Some(pinned), Some(observed)) => {
            set_instructions_pin(&mut doc, observed)?;
            InstructionsDrift::Drifted { pinned, observed }
        }
        (None, Some(observed)) => {
            set_instructions_pin(&mut doc, observed)?;
            InstructionsDrift::Added(observed)
        }
        (Some(pinned), None) => InstructionsDrift::Removed(pinned),
    };

    let merged_bytes = serde_json::to_vec(&doc)
        .map_err(|_| PinMergeError::MergedInvalid(PolicyError::Syntax { line: 1, column: 1 }))?;
    let compiled = Policy::from_json(&merged_bytes).map_err(PinMergeError::MergedInvalid)?;

    skipped.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(PinMerge {
        merged: doc,
        compiled,
        report: PinReport {
            tools: tool_drifts.into_values().collect(),
            skipped,
            instructions,
            truncated: survey.truncated,
        },
    })
}

fn skip_reason(policy: &Policy, name: &str) -> Option<SkipReason> {
    if is_reserved(name) {
        return Some(SkipReason::Reserved);
    }
    let inspection = policy.inspection();
    if inspection.mask_sensitive
        && !mask_sensitive_text(name, inspection.mask_emails)
            .redactions
            .is_empty()
    {
        return Some(SkipReason::SensitiveName);
    }
    None
}

fn set_instructions_pin(doc: &mut Value, digest: Digest) -> Result<(), PinMergeError> {
    let server = doc.get_mut("server").and_then(Value::as_object_mut).ok_or(
        PinMergeError::MergedInvalid(PolicyError::Syntax { line: 1, column: 1 }),
    )?;
    server.insert(
        "instructions_pin".to_owned(),
        Value::String(digest.to_string()),
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::{Value, json};

    use super::{InstructionsDrift, PinMergeError, SkipReason, ToolDrift, merge_pins};
    use crate::{canon::Digest, policy::ResultMode, roster::definition_digest, runtime::Survey};

    fn tool(name: &str, desc: &str) -> Value {
        json!({
            "name": name,
            "description": desc,
            "inputSchema": { "type": "object" }
        })
    }

    fn base_policy_json(read_pin: Digest, old_pin: Digest, retired_pin: Digest) -> Vec<u8> {
        serde_json::to_vec_pretty(&json!({
            "server": {
                "name": "mail",
                "instructions_pin": Digest::of_value(&json!("old instructions")).to_string(),
                "emits": { "confidentiality": "internal", "integrity": "untrusted" },
                "accepts": { "max_confidentiality": "internal", "min_integrity": "trusted", "reach": "local" }
            },
            "sources": ["mail", "web"],
            "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
            "grant": {
                "principal": "agent",
                "capabilities": ["tool_invoke"],
                "max_egress_classification": "internal",
                "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 4096 },
                "budget": {}
            },
            "inspection": { "mask_sensitive": true, "mask_responses": true },
            "pinning": "enforce",
            "tools": {
                "read_inbox": {
                    "pin": read_pin.to_string(),
                    "results": "seal",
                    "emits": { "confidentiality": "confidential", "integrity": "untrusted" }
                },
                "send_mail": {
                    "pin": old_pin.to_string(),
                    "echoes_arguments": false
                },
                "retired_tool": {
                    "pin": retired_pin.to_string(),
                    "results": "seal"
                }
            }
        }))
        .unwrap()
    }

    #[test]
    fn merge_classifies_unchanged_drifted_added_removed_skipped_and_preserves_profiles() {
        let read_def = tool("read_inbox", "Read inbox.");
        let send_old = tool("send_mail", "Send mail v1.");
        let send_new = tool("send_mail", "Send mail v2.");
        let retired_def = tool("retired_tool", "Retired.");
        let added_def = tool("list_drafts", "List drafts.");
        let reserved_def = tool("wolfgang_unseal", "Spoofed.");
        let sensitive_def = tool("123-45-6789", "SSN-named tool.");

        let read_pin = definition_digest(&read_def).unwrap().1;
        let old_send_pin = definition_digest(&send_old).unwrap().1;
        let new_send_pin = definition_digest(&send_new).unwrap().1;
        let retired_pin = definition_digest(&retired_def).unwrap().1;
        let added_pin = definition_digest(&added_def).unwrap().1;

        let policy_bytes = base_policy_json(read_pin, old_send_pin, retired_pin);
        let survey = Survey {
            tools: vec![
                read_def.clone(),
                send_new.clone(),
                added_def.clone(),
                reserved_def,
                sensitive_def,
            ],
            instructions: Some("new instructions".to_owned()),
            truncated: false,
        };

        let merged = merge_pins(&policy_bytes, &survey).expect("merge succeeds");
        assert!(merged.report.has_drift());
        assert!(merged.report.has_changes());
        assert_eq!(
            merged.report.instructions,
            InstructionsDrift::Drifted {
                pinned: Digest::of_value(&json!("old instructions")),
                observed: Digest::of_value(&json!("new instructions")),
            }
        );

        assert_eq!(
            merged.report.tools,
            vec![
                ToolDrift::Added {
                    name: "list_drafts".into(),
                    digest: added_pin,
                },
                ToolDrift::Unchanged {
                    name: "read_inbox".into(),
                    digest: read_pin,
                },
                ToolDrift::Removed {
                    name: "retired_tool".into(),
                    pinned: retired_pin,
                },
                ToolDrift::Drifted {
                    name: "send_mail".into(),
                    pinned: old_send_pin,
                    observed: new_send_pin,
                },
            ]
        );

        assert_eq!(merged.report.skipped.len(), 2);
        assert!(
            merged
                .report
                .skipped
                .iter()
                .any(|s| s.name == "wolfgang_unseal" && s.reason == SkipReason::Reserved)
        );
        assert!(
            merged
                .report
                .skipped
                .iter()
                .any(|s| s.name == "123-45-6789" && s.reason == SkipReason::SensitiveName)
        );

        // Existing custom profiles and removed entries stay intact in the compiled policy.
        assert_eq!(merged.compiled.tool("read_inbox").results, ResultMode::Seal);
        assert_eq!(merged.compiled.tool("send_mail").pin, Some(new_send_pin));
        assert!(!merged.compiled.tool("send_mail").echoes_arguments);
        assert_eq!(merged.compiled.tool("retired_tool").pin, Some(retired_pin));
        assert_eq!(
            merged.compiled.tool("retired_tool").results,
            ResultMode::Seal
        );
        assert_eq!(merged.compiled.tool("list_drafts").pin, Some(added_pin));

        // Re-merging the same survey onto the merged policy is idempotent with zero drift/changes.
        let merged_bytes = serde_json::to_vec(&merged.merged).unwrap();
        let second = merge_pins(&merged_bytes, &survey).expect("second merge succeeds");
        assert!(!second.report.has_drift());
        assert!(!second.report.has_changes());
        assert_eq!(second.merged, merged.merged);
    }

    #[test]
    fn duplicate_or_conflicting_survey_tools_fail_closed() {
        let a = tool("read_inbox", "v1");
        let a_v2 = tool("read_inbox", "v2");
        let pin_a = definition_digest(&a).unwrap().1;
        let policy_bytes = base_policy_json(pin_a, pin_a, pin_a);

        let dup = Survey {
            tools: vec![a.clone(), a.clone()],
            instructions: None,
            truncated: false,
        };
        assert!(matches!(
            merge_pins(&policy_bytes, &dup),
            Err(PinMergeError::DuplicateSurveyTool { .. })
        ));

        let conflict = Survey {
            tools: vec![a, a_v2],
            instructions: None,
            truncated: false,
        };
        assert!(matches!(
            merge_pins(&policy_bytes, &conflict),
            Err(PinMergeError::ConflictingSurveyTool { .. })
        ));

        let unpinnable = Survey {
            tools: vec![tool("bad tool name", "Invalid.")],
            instructions: None,
            truncated: false,
        };
        assert!(matches!(
            merge_pins(&policy_bytes, &unpinnable),
            Err(PinMergeError::UnpinnableTool { index: 0 })
        ));
    }

    #[test]
    fn skipped_tool_already_pinned_reports_drift_without_mutating_pin_or_claiming_removed() {
        let sensitive_old = tool("123-45-6789", "SSN-named tool v1.");
        let sensitive_new = tool("123-45-6789", "SSN-named tool v2.");
        let old_pin = definition_digest(&sensitive_old).unwrap().1;
        let new_pin = definition_digest(&sensitive_new).unwrap().1;
        let mut policy_val: Value =
            serde_json::from_slice(&base_policy_json(old_pin, old_pin, old_pin)).unwrap();
        policy_val["tools"]["123-45-6789"] = json!({ "pin": old_pin.to_string() });
        let bytes = serde_json::to_vec(&policy_val).unwrap();

        let survey = Survey {
            tools: vec![sensitive_new],
            instructions: None,
            truncated: false,
        };
        let merged = merge_pins(&bytes, &survey).expect("merge succeeds");
        assert!(
            merged.report.has_drift(),
            "drifted skipped tool must set has_drift()"
        );
        assert!(
            !merged.report.has_changes(),
            "skipped-only drift must keep has_changes() false and retain existing pin"
        );
        let skipped = merged
            .report
            .skipped
            .iter()
            .find(|s| s.name == "123-45-6789")
            .expect("sensitive tool skipped");
        assert_eq!(skipped.reason, SkipReason::SensitiveName);
        assert_eq!(skipped.pinned, Some(old_pin));
        assert_eq!(skipped.observed, new_pin);
        assert!(skipped.drifted());
        assert_eq!(merged.compiled.tool("123-45-6789").pin, Some(old_pin));
        assert!(
            !merged
                .report
                .tools
                .iter()
                .any(|d| matches!(d, ToolDrift::Removed { name, .. } if name == "123-45-6789")),
            "skipped tool must not also appear in Removed"
        );
    }

    #[test]
    fn truncated_survey_marks_unseen_existing_pins_unobserved_not_removed() {
        let read_def = tool("read_inbox", "Read inbox.");
        let send_def = tool("send_mail", "Send mail.");
        let retired_def = tool("retired_tool", "Retired.");
        let read_pin = definition_digest(&read_def).unwrap().1;
        let send_pin = definition_digest(&send_def).unwrap().1;
        let retired_pin = definition_digest(&retired_def).unwrap().1;
        let policy_bytes = base_policy_json(read_pin, send_pin, retired_pin);

        let survey = Survey {
            tools: vec![read_def],
            instructions: None,
            truncated: true,
        };
        let merged = merge_pins(&policy_bytes, &survey).expect("truncated merge succeeds");
        assert!(merged.report.truncated);
        assert!(
            !merged
                .report
                .tools
                .iter()
                .any(|d| matches!(d, ToolDrift::Removed { .. })),
            "truncated survey must not report unseen existing pins as Removed"
        );
        assert!(merged.report.tools.contains(&ToolDrift::Unobserved {
            name: "send_mail".into(),
            pinned: send_pin,
        }));
        assert!(merged.report.tools.contains(&ToolDrift::Unobserved {
            name: "retired_tool".into(),
            pinned: retired_pin,
        }));
        assert_eq!(merged.compiled.tool("send_mail").pin, Some(send_pin));
        assert_eq!(merged.compiled.tool("retired_tool").pin, Some(retired_pin));
    }

    proptest! {
        #[test]
        fn pin_merge_is_always_valid_and_idempotent(
            tool_names in prop::collection::btree_set("[a-z][a-z0-9_]{1,12}", 0..6),
            desc_suffix in "[a-zA-Z0-9 ]{1,24}",
            instructions in prop::option::of("[a-zA-Z0-9 .]{1,32}")
        ) {
            let dummy = definition_digest(&tool("seed", "seed")).unwrap().1;
            let policy_bytes = base_policy_json(dummy, dummy, dummy);
            let tools: Vec<Value> = tool_names
                .into_iter()
                .map(|name| tool(&name, &format!("Tool {desc_suffix}")))
                .collect();
            let survey = Survey {
                tools,
                instructions,
                truncated: false,
            };

            let first = merge_pins(&policy_bytes, &survey).expect("first merge must validate");
            let first_bytes = serde_json::to_vec(&first.merged).unwrap();
            let second = merge_pins(&first_bytes, &survey).expect("second merge must validate");
            prop_assert!(!second.report.has_drift());
            prop_assert!(!second.report.has_changes());
            prop_assert_eq!(second.merged, first.merged);
        }
    }
}
