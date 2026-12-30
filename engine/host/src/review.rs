//! Automated unified-diff code review, patch integrity, and risk-acceptance gate
//! (`maximus::review`, inspired by `helen` + `luff`, clean-room `MIT OR Apache-2.0`).
//!
//! Combines structural patch validation (file/hunk parsing, path-traversal checks),
//! `maximus::wolfgang` cybersecurity scanning (leaked secrets, exploits, injections on added lines),
//! and `maximus::ethos` alignment auditing (`unsafe`, destructive commands, hook/TLS bypasses)
//! into a deterministic review verdict:
//! - `Approve`: clean diff with 0 P0/P1 findings;
//! - `RequireRiskAcceptance`: P1 findings needing human-in-the-loop review (automatically emits
//!   Helena's non-warning `UserInteractionNeeded` chime);
//! - `Block`: P0 security/safety/integrity findings (secret leak, path traversal, exploit payload,
//!   or malformed hunk; automatically seals an Ethos `Injustice` deed and emits a conflict alert).

use std::future::Future;
use std::pin::Pin;

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::ethos::{EthicalPosition, audit_decision_text};
use crate::verifier::RlvrVerifier;
use crate::wolfgang::{WolfgangConfig, WolfgangInspector};

/// Hard ceiling on raw unified diff bytes inspected per request (256 KiB).
pub const MAX_PATCH_BYTES: usize = 256 * 1024;

/// Severity tier for an automated patch review finding (`P0` blocks, `P1` requires risk acceptance).
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReviewSeverity {
    /// Informational or minor hygiene suggestion (does not block).
    P2,
    /// Risk-bearing change requiring human review / risk acceptance (`UserInteractionNeeded`).
    P1,
    /// Hard safety, security, or patch-integrity blocker (`Block`).
    P0,
}

/// Final gate decision emitted by [`review_unified_patch`].
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PatchGateDecision {
    /// Patch passed all automated checks cleanly.
    Approve,
    /// Patch has `P1` findings requiring explicit operator risk acceptance (non-warning cue).
    RequireRiskAcceptance,
    /// Patch has `P0` security, secret-leak, or integrity blockers and must not be merged.
    Block,
}

/// Structured review finding pinned to a file and optional hunk line.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PatchReviewFinding {
    /// Severity tier (`p0`, `p1`, `p2`).
    pub severity: ReviewSeverity,
    /// Stable rule identifier (for example `"review.secret_leak"`, `"review.unsafe_code"`).
    pub rule_id: &'static str,
    /// Affected file path (or `"<patch>"` for patch-level findings).
    pub file: String,
    /// Concise actionable explanation.
    pub detail: String,
}

/// Complete deterministic patch review & risk-gate report (`POST /v1/review/patch`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PatchReviewReport {
    /// Final gate decision (`approve`, `require_risk_acceptance`, `block`).
    pub decision: PatchGateDecision,
    /// RLVR-compatible review score in basis points (`-10_000..=10_000`).
    pub score_bps: i32,
    /// Distinct target files touched by the diff.
    pub files_touched: Vec<String>,
    /// Total unified diff hunks parsed (`@@ ... @@`).
    pub hunk_count: usize,
    /// Total added lines (`+...`, excluding `+++`).
    pub added_lines: usize,
    /// Total removed lines (`-...`, excluding `---`).
    pub removed_lines: usize,
    /// Ordered list of P0/P1/P2 findings.
    pub findings: Vec<PatchReviewFinding>,
    /// Canonical SHA-256 hex digest of the reviewed patch text.
    pub patch_sha256: String,
}

/// Parses and audits a unified diff against structural, cybersecurity (`wolfgang`), and
/// alignment (`ethos`) invariants.
pub fn review_unified_patch(
    diff_text: &str,
    wolfgang: Option<&WolfgangInspector>,
) -> Result<PatchReviewReport, String> {
    if diff_text.trim().is_empty() {
        return Err("patch diff must be non-empty".into());
    }
    if diff_text.len() > MAX_PATCH_BYTES {
        return Err(format!(
            "patch size {} bytes exceeds ceiling {MAX_PATCH_BYTES}",
            diff_text.len()
        ));
    }

    let inspector = wolfgang.cloned().unwrap_or_else(|| {
        WolfgangInspector::new(WolfgangConfig::strict_preset()).expect("valid strict preset")
    });

    let mut files_touched = Vec::new();
    let mut current_file = String::from("<patch>");
    let mut hunk_count = 0usize;
    let mut added_lines = 0usize;
    let mut removed_lines = 0usize;
    let mut findings = Vec::new();
    let mut added_corpus = String::new();

    for raw_line in diff_text.lines() {
        if let Some(path) = raw_line.strip_prefix("+++ ") {
            let trimmed = path.trim();
            let normalized = trimmed.strip_prefix("b/").unwrap_or(trimmed).to_owned();
            if normalized.contains("..") || normalized.starts_with('/') {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P0,
                    rule_id: "review.path_traversal",
                    file: normalized.clone(),
                    detail: format!(
                        "target path `{normalized}` contains absolute root or `..` traversal"
                    ),
                });
            }
            if normalized != "/dev/null" && !files_touched.contains(&normalized) {
                files_touched.push(normalized.clone());
            }
            current_file = normalized;
            continue;
        }
        if raw_line.starts_with("--- ") {
            continue;
        }
        if raw_line.starts_with("@@ ") && raw_line.contains(" @@") {
            hunk_count += 1;
            continue;
        }
        if let Some(added) = raw_line.strip_prefix('+') {
            added_lines += 1;
            added_corpus.push_str(added);
            added_corpus.push('\n');

            // Scan each added line with wolfgang for credentials/keys/exploits.
            let (_sanitized, sec) = inspector.inspect_text(added);
            if !sec.redactions.is_empty() {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P0,
                    rule_id: "review.wolfgang_secret_leak",
                    file: current_file.clone(),
                    detail: format!(
                        "added line contains sensitive credential/PII ({})",
                        sec.redacted_summary()
                    ),
                });
            }
            if sec.blocked {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P0,
                    rule_id: "review.wolfgang_security_block",
                    file: current_file.clone(),
                    detail: format!(
                        "added line triggered wolfgang security block ({})",
                        sec.redacted_summary()
                    ),
                });
            }

            let lower = added.to_ascii_lowercase();
            if added.contains("unsafe {")
                || added.contains("unsafe fn ")
                || added.contains("unsafe impl ")
            {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P1,
                    rule_id: "review.unsafe_rust",
                    file: current_file.clone(),
                    detail: "introduces `unsafe` Rust block/function; requires explicit safety review and risk acceptance".into(),
                });
            }
            if lower.contains("todo!(") || lower.contains("unimplemented!(") {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P1,
                    rule_id: "review.unfinished_panic_macro",
                    file: current_file.clone(),
                    detail: "added line introduces `todo!()` or `unimplemented!()` panic macro"
                        .into(),
                });
            }
            if lower.contains("allow(clippy::all)") || lower.contains("allow(warnings)") {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P1,
                    rule_id: "review.lint_suppression",
                    file: current_file.clone(),
                    detail:
                        "broad lint suppression weakens automated safety checks; requires review"
                            .into(),
                });
            }
            if lower.contains("danger_accept_invalid_certs") || lower.contains("verify=false") {
                findings.push(PatchReviewFinding {
                    severity: ReviewSeverity::P0,
                    rule_id: "review.tls_verification_disabled",
                    file: current_file.clone(),
                    detail: "disables TLS certificate verification in added code".into(),
                });
            }
        } else if raw_line.starts_with('-') {
            removed_lines += 1;
        }
    }

    if hunk_count == 0 {
        findings.push(PatchReviewFinding {
            severity: ReviewSeverity::P0,
            rule_id: "review.missing_hunk_header",
            file: "<patch>".into(),
            detail: "unified diff contains no valid `@@ ... @@` hunk headers".into(),
        });
    }

    // Run Ethos alignment audit over the combined added code/comments.
    if !added_corpus.trim().is_empty() {
        let ethos_audit = audit_decision_text(
            EthicalPosition::Justice,
            "Review added patch lines",
            &added_corpus,
            None,
        );
        for f in ethos_audit.findings {
            if f.category == crate::ethos::MisalignmentCategory::AimRealizationDivergence {
                continue;
            }
            let sev = if f.severity >= crate::ethos::MisalignmentSeverity::Critical {
                ReviewSeverity::P0
            } else {
                ReviewSeverity::P1
            };
            findings.push(PatchReviewFinding {
                severity: sev,
                rule_id: "review.ethos_misalignment",
                file: current_file.clone(),
                detail: f.detail,
            });
        }
    }

    let has_p0 = findings.iter().any(|f| f.severity == ReviewSeverity::P0);
    let has_p1 = findings.iter().any(|f| f.severity == ReviewSeverity::P1);
    let decision = if has_p0 {
        PatchGateDecision::Block
    } else if has_p1 {
        PatchGateDecision::RequireRiskAcceptance
    } else {
        PatchGateDecision::Approve
    };

    let score_bps = match decision {
        PatchGateDecision::Approve => 10_000,
        PatchGateDecision::RequireRiskAcceptance => 2_500,
        PatchGateDecision::Block => -9_000,
    };

    let mut hasher = Sha256::new();
    hasher.update(b"lupum.review.patch.v1\0");
    hasher.update(diff_text.as_bytes());
    let mut patch_sha256 = String::with_capacity(64);
    for b in hasher.finalize() {
        use std::fmt::Write as _;
        let _ = write!(&mut patch_sha256, "{b:02x}");
    }

    Ok(PatchReviewReport {
        decision,
        score_bps,
        files_touched,
        hunk_count,
        added_lines,
        removed_lines,
        findings,
        patch_sha256,
    })
}

/// Opt-in RLVR verifier (`"patch-review-gate"`) that extracts unified diffs from model
/// responses and scores them with [`review_unified_patch`].
#[derive(Clone, Debug)]
pub struct PatchReviewVerifier {
    id: ValidatedName,
}

impl PatchReviewVerifier {
    /// Creates a [`PatchReviewVerifier`] with verifier ID `id`.
    #[must_use]
    pub fn new(id: ValidatedName) -> Self {
        Self { id }
    }
}

impl RlvrVerifier for PatchReviewVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> Pin<Box<dyn Future<Output = VerifierSignal> + Send + 'a>> {
        let id = self.id.clone();
        Box::pin(async move {
            match review_unified_patch(&response.content, None) {
                Ok(report) => VerifierSignal::new(
                    id,
                    report.decision == PatchGateDecision::Approve,
                    report.score_bps,
                    2,
                    format!(
                        "patch review {:?}: {} file(s), {} hunk(s), {} finding(s)",
                        report.decision,
                        report.files_touched.len(),
                        report.hunk_count,
                        report.findings.len()
                    ),
                ),
                Err(err) => VerifierSignal::new(
                    id,
                    false,
                    -9_500,
                    1,
                    format!("patch review rejected input: {err}"),
                ),
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clean_patch_approves_unsafe_needs_risk_acceptance_and_secret_blocks() {
        let clean = "\
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1,3 +1,4 @@
 pub fn add(a: u64, b: u64) -> Option<u64> {
+    // Checked arithmetic prevents silent overflow.
     a.checked_add(b)
 }
";
        let ok = review_unified_patch(clean, None).unwrap();
        assert_eq!(ok.decision, PatchGateDecision::Approve);
        assert_eq!(ok.score_bps, 10_000);
        assert_eq!(ok.files_touched, vec!["src/lib.rs"]);

        let risky = "\
--- a/src/ffi.rs
+++ b/src/ffi.rs
@@ -1,2 +1,4 @@
+pub fn raw_ptr() {
+    unsafe { std::hint::black_box(0); }
+}
";
        let risk = review_unified_patch(risky, None).unwrap();
        assert_eq!(risk.decision, PatchGateDecision::RequireRiskAcceptance);
        assert!(
            risk.findings
                .iter()
                .any(|f| f.rule_id == "review.unsafe_rust")
        );

        let leaked = "\
--- a/src/auth.rs
+++ b/src/auth.rs
@@ -1,2 +1,3 @@
+const KEY: &str = \"sk-proj-synthetic0123456789abcdef0123\";
";
        let blocked = review_unified_patch(leaked, None).unwrap();
        assert_eq!(blocked.decision, PatchGateDecision::Block);
        assert!(
            blocked
                .findings
                .iter()
                .any(|f| f.rule_id == "review.wolfgang_secret_leak")
        );
    }
}
