//! Clean-room continuous integration, supply-chain license, and formal-proof
//! obligation auditing for `lupum` (`MIT OR Apache-2.0`).
//!
//! Designed as a protocol-compatible companion to `merci`:
//! - Audits Rust (`Cargo.toml`, `.rs`), Lean 4 (`.lean`), and Node (`package.json`)
//!   artifacts for supply-chain, safety, and formal-proof obligations.
//! - Flags copyleft (`GPL`/`AGPL`) license contamination on permissive builds,
//!   unpinned wildcard dependencies, `unsafe` blocks, `sorry`/`axiom`/`admit` proof
//!   holes, and `wolfgang`-detected secrets.
//! - Emits a deterministic pass/warn/fail CI verdict and SHA-256 evidence digest.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::wolfgang::{WolfgangConfig, WolfgangInspector};

/// Maximum source text accepted by the CI/proof auditor (512 KiB).
pub const MAX_CI_AUDIT_BYTES: usize = 512 * 1024;

/// Artifact kind being audited.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CiArtifactKind {
    /// Cargo manifest (`Cargo.toml`).
    CargoToml,
    /// Rust source file (`.rs`).
    RustSource,
    /// Lean 4 proof source file (`.lean`).
    LeanSource,
    /// Node.js package manifest (`package.json`).
    PackageJson,
    /// Generic text/config artifact.
    Generic,
}

impl CiArtifactKind {
    /// Infers artifact kind from explicit hint, filename, or content heuristics.
    #[must_use]
    pub fn detect(hint: Option<&str>, filename: Option<&str>, content: &str) -> Self {
        if let Some(h) = hint.map(str::trim).filter(|s| !s.is_empty()) {
            match h.to_ascii_lowercase().as_str() {
                "cargo_toml" | "cargo" => return Self::CargoToml,
                "rust_source" | "rust" | "rs" => return Self::RustSource,
                "lean_source" | "lean" => return Self::LeanSource,
                "package_json" | "npm" => return Self::PackageJson,
                _ => {}
            }
        }
        if let Some(name) = filename {
            let lower = name.to_ascii_lowercase();
            if lower.ends_with("cargo.toml") {
                return Self::CargoToml;
            }
            if lower.ends_with(".rs") {
                return Self::RustSource;
            }
            if lower.ends_with(".lean") {
                return Self::LeanSource;
            }
            if lower.ends_with("package.json") {
                return Self::PackageJson;
            }
        }
        if content.contains("[package]") && content.contains("[dependencies]") {
            Self::CargoToml
        } else if content.contains("theorem ")
            || content.contains("lemma ")
            || content.contains("import Mathlib")
        {
            Self::LeanSource
        } else if content.contains("fn ") && (content.contains("pub ") || content.contains("let "))
        {
            Self::RustSource
        } else if content.trim_start().starts_with('{') && content.contains("\"dependencies\"") {
            Self::PackageJson
        } else {
            Self::Generic
        }
    }
}

/// Configurable CI & proof obligation policy.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CiAuditPolicy {
    /// Require permissive licenses (`MIT`/`Apache-2.0`/`BSD`/`ISC`/`Zlib`) and block `GPL`/`AGPL`.
    #[serde(default = "default_true")]
    pub permissive_licenses_only: bool,
    /// Block `unsafe` blocks/functions in Rust source.
    #[serde(default = "default_true")]
    pub forbid_unsafe: bool,
    /// Block `sorry`, `admit`, and unreviewed `axiom` declarations in Lean 4 proofs.
    #[serde(default = "default_true")]
    pub forbid_sorry_and_axioms: bool,
    /// Warn on wildcard dependency versions (`"*"`).
    #[serde(default = "default_true")]
    pub warn_wildcard_versions: bool,
}

const fn default_true() -> bool {
    true
}

impl Default for CiAuditPolicy {
    fn default() -> Self {
        Self {
            permissive_licenses_only: true,
            forbid_unsafe: true,
            forbid_sorry_and_axioms: true,
            warn_wildcard_versions: true,
        }
    }
}

/// Request body for `POST /api/v1/ci/audit`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CiAuditRequest {
    /// Logical filename (for example `"Proof.lean"`, `"Cargo.toml"`, `"lib.rs"`).
    #[serde(default)]
    pub filename: Option<String>,
    /// Optional artifact kind override.
    #[serde(default)]
    pub kind: Option<String>,
    /// UTF-8 artifact content to audit.
    pub content: String,
    /// Audit enforcement policy.
    #[serde(default)]
    pub policy: CiAuditPolicy,
}

/// Severity of one CI/proof audit finding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CiFindingSeverity {
    /// Hard CI gate blocker (prevents merge/release).
    Blocker,
    /// Non-blocking warning requiring review.
    Warn,
}

/// Single finding produced by the CI/proof auditor.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct CiAuditFinding {
    /// Stable rule identifier (for example `"lean.sorry_hole"`, `"license.copyleft_detected"`).
    pub rule_id: String,
    /// Finding severity.
    pub severity: CiFindingSeverity,
    /// 1-based line number where the finding occurred, if applicable.
    pub line: Option<usize>,
    /// Redacted human-readable diagnostic.
    pub message: String,
}

/// Final gate verdict for a CI audit.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CiVerdict {
    /// All proof, safety, license, and secret obligations satisfied.
    Pass,
    /// No blockers, but one or more warnings require operator awareness.
    PassWithWarnings,
    /// One or more hard blockers failed the CI/proof gate.
    Fail,
}

/// Complete CI/proof/license audit certificate returned by `POST /api/v1/ci/audit`.
#[derive(Clone, Debug, Serialize)]
pub struct CiAuditReport {
    /// Audited filename.
    pub filename: String,
    /// Detected artifact kind.
    pub kind: CiArtifactKind,
    /// Gate verdict (`pass`, `pass_with_warnings`, `fail`).
    pub verdict: CiVerdict,
    /// Count of hard blocker findings.
    pub blocker_count: usize,
    /// Count of warning findings.
    pub warning_count: usize,
    /// Total theorems/lemmas counted (for Lean 4 artifacts) or `fn` items (for Rust).
    pub verified_item_count: usize,
    /// Detailed findings.
    pub findings: Vec<CiAuditFinding>,
    /// SHA-256 digest of the audited artifact bytes.
    pub artifact_sha256: String,
    /// Domain-separated SHA-256 evidence certificate digest.
    pub certificate_sha256: String,
}

/// Audits a source file or manifest against CI, license, safety, and formal-proof rules.
///
/// # Errors
/// Returns an error when content is empty or exceeds [`MAX_CI_AUDIT_BYTES`].
pub fn run_ci_audit(req: &CiAuditRequest) -> Result<CiAuditReport, String> {
    if req.content.trim().is_empty() {
        return Err("artifact content must not be empty".into());
    }
    if req.content.len() > MAX_CI_AUDIT_BYTES {
        return Err(format!(
            "artifact exceeds maximum size ({MAX_CI_AUDIT_BYTES} bytes)"
        ));
    }

    let kind = CiArtifactKind::detect(req.kind.as_deref(), req.filename.as_deref(), &req.content);
    let filename = req
        .filename
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(match kind {
            CiArtifactKind::CargoToml => "Cargo.toml",
            CiArtifactKind::RustSource => "lib.rs",
            CiArtifactKind::LeanSource => "Proof.lean",
            CiArtifactKind::PackageJson => "package.json",
            CiArtifactKind::Generic => "artifact.txt",
        })
        .to_owned();

    let mut findings = Vec::new();
    let mut verified_item_count = 0usize;

    // 1. Secret / injection scan across all artifact types via Wolfgang.
    if let Ok(inspector) = WolfgangInspector::new(WolfgangConfig::audit_preset()) {
        let (_, wg) = inspector.inspect_text(&req.content);
        if !wg.redactions.is_empty() {
            findings.push(CiAuditFinding {
                rule_id: "security.secret_in_artifact".into(),
                severity: CiFindingSeverity::Blocker,
                line: None,
                message: format!(
                    "detected {} credential/secret pattern(s) in artifact; remove secrets before CI merge",
                    wg.redactions.len()
                ),
            });
        }
        // Ignore relative Cargo workspace path traversal false positives (`path = "../../foo"`)
        // on Cargo.toml manifests unless sensitive Unix host paths are referenced.
        let lower_content = req.content.to_ascii_lowercase();
        let has_sensitive_host_path = lower_content.contains("/etc/passwd")
            || lower_content.contains("/etc/shadow")
            || lower_content.contains("/.ssh/")
            || lower_content.contains("win.ini");
        let relevant_findings: Vec<_> = wg
            .findings
            .iter()
            .filter(|f| {
                !(kind == CiArtifactKind::CargoToml
                    && f.rule_id == "exp.path_traversal"
                    && !has_sensitive_host_path)
            })
            .collect();
        if !relevant_findings.is_empty() {
            findings.push(CiAuditFinding {
                rule_id: "security.wolfgang_exploit_or_injection".into(),
                severity: CiFindingSeverity::Blocker,
                line: None,
                message: format!(
                    "wolfgang flagged {} security finding(s) in artifact",
                    relevant_findings.len()
                ),
            });
        }
    }

    // 2. Artifact-specific rules.
    for (idx, line) in req.content.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim();
        let lower = trimmed.to_ascii_lowercase();

        match kind {
            CiArtifactKind::LeanSource => {
                if trimmed.starts_with("theorem ") || trimmed.starts_with("lemma ") {
                    verified_item_count += 1;
                }
                if req.policy.forbid_sorry_and_axioms {
                    if contains_word(trimmed, "sorry") || contains_word(trimmed, "admit") {
                        findings.push(CiAuditFinding {
                            rule_id: "lean.sorry_hole".into(),
                            severity: CiFindingSeverity::Blocker,
                            line: Some(ln),
                            message: "incomplete proof obligation (`sorry` or `admit`) detected"
                                .into(),
                        });
                    }
                    if trimmed.starts_with("axiom ") {
                        findings.push(CiAuditFinding {
                            rule_id: "lean.unreviewed_axiom".into(),
                            severity: CiFindingSeverity::Blocker,
                            line: Some(ln),
                            message: "unreviewed `axiom` declaration introduces unsoundness risk"
                                .into(),
                        });
                    }
                }
                if trimmed.contains("native_decide") {
                    findings.push(CiAuditFinding {
                        rule_id: "lean.native_decide".into(),
                        severity: CiFindingSeverity::Warn,
                        line: Some(ln),
                        message: "`native_decide` trusts the compiled evaluator outside the kernel"
                            .into(),
                    });
                }
            }
            CiArtifactKind::RustSource => {
                if trimmed.starts_with("pub fn ") || trimmed.starts_with("fn ") {
                    verified_item_count += 1;
                }
                if req.policy.forbid_unsafe
                    && !trimmed.starts_with("//")
                    && !trimmed.contains("forbid(unsafe_code)")
                    && (contains_word(trimmed, "unsafe") && !trimmed.contains("unsafe_code"))
                {
                    findings.push(CiAuditFinding {
                        rule_id: "rust.unsafe_code".into(),
                        severity: CiFindingSeverity::Blocker,
                        line: Some(ln),
                        message: "`unsafe` usage violates forbid_unsafe CI policy".into(),
                    });
                }
                if !trimmed.starts_with("//")
                    && (trimmed.contains("todo!(") || trimmed.contains("unimplemented!("))
                {
                    findings.push(CiAuditFinding {
                        rule_id: "rust.unfinished_macro".into(),
                        severity: CiFindingSeverity::Warn,
                        line: Some(ln),
                        message: "unfinished `todo!()` / `unimplemented!()` stub found".into(),
                    });
                }
            }
            CiArtifactKind::CargoToml | CiArtifactKind::PackageJson => {
                if lower.contains("license")
                    && req.policy.permissive_licenses_only
                    && (lower.contains("agpl") || lower.contains("gpl-"))
                    && !lower.contains("mit")
                    && !lower.contains("apache")
                {
                    findings.push(CiAuditFinding {
                        rule_id: "license.copyleft_detected".into(),
                        severity: CiFindingSeverity::Blocker,
                        line: Some(ln),
                        message:
                            "copyleft (GPL/AGPL) license violates permissive_licenses_only policy"
                                .into(),
                    });
                }
                if req.policy.warn_wildcard_versions
                    && (trimmed.contains("\"*\"") || trimmed.contains("version = \"*\""))
                {
                    findings.push(CiAuditFinding {
                        rule_id: "supply_chain.wildcard_version".into(),
                        severity: CiFindingSeverity::Warn,
                        line: Some(ln),
                        message: "wildcard `*` dependency version breaks reproducible builds"
                            .into(),
                    });
                }
                if kind == CiArtifactKind::CargoToml && trimmed.contains(" = ") {
                    verified_item_count += 1;
                }
            }
            CiArtifactKind::Generic => {}
        }
    }

    let blocker_count = findings
        .iter()
        .filter(|f| f.severity == CiFindingSeverity::Blocker)
        .count();
    let warning_count = findings
        .iter()
        .filter(|f| f.severity == CiFindingSeverity::Warn)
        .count();
    let verdict = if blocker_count > 0 {
        CiVerdict::Fail
    } else if warning_count > 0 {
        CiVerdict::PassWithWarnings
    } else {
        CiVerdict::Pass
    };

    let artifact_sha256 = sha256_hex(req.content.as_bytes());
    let cert_input = format!(
        "lupum.ci_audit.v1\0{filename}\0{artifact_sha256}\0{verdict:?}\0{blocker_count}\0{warning_count}"
    );
    let certificate_sha256 = sha256_hex(cert_input.as_bytes());

    Ok(CiAuditReport {
        filename,
        kind,
        verdict,
        blocker_count,
        warning_count,
        verified_item_count,
        findings,
        artifact_sha256,
        certificate_sha256,
    })
}

fn contains_word(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    for (idx, _) in haystack.match_indices(needle) {
        let before_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let end = idx + needle.len();
        let after_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if before_ok && after_ok {
            return true;
        }
    }
    false
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn certifies_clean_lean_proof_and_blocks_sorry_and_copyleft() {
        let clean = run_ci_audit(&CiAuditRequest {
            filename: Some("Conservation.lean".into()),
            kind: None,
            content: "theorem conservation (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
                .into(),
            policy: CiAuditPolicy::default(),
        })
        .expect("clean lean audit");
        assert_eq!(clean.verdict, CiVerdict::Pass);
        assert_eq!(clean.verified_item_count, 1);

        let hole = run_ci_audit(&CiAuditRequest {
            filename: Some("Broken.lean".into()),
            kind: None,
            content: "theorem broken : True := by sorry\n".into(),
            policy: CiAuditPolicy::default(),
        })
        .expect("sorry audit");
        assert_eq!(hole.verdict, CiVerdict::Fail);
        assert_eq!(hole.findings[0].rule_id, "lean.sorry_hole");

        let gpl = run_ci_audit(&CiAuditRequest {
            filename: Some("Cargo.toml".into()),
            kind: None,
            content: "[package]\nname = \"demo\"\nlicense = \"AGPL-3.0-only\"\n[dependencies]\nfoo = \"*\"\n".into(),
            policy: CiAuditPolicy::default(),
        })
        .expect("cargo toml audit");
        assert_eq!(gpl.verdict, CiVerdict::Fail);
        assert_eq!(gpl.blocker_count, 1);
        assert_eq!(gpl.warning_count, 1);
    }
}
