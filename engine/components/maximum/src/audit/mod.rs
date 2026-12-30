//! Bounded local inspection of text, source and manifests. The readers
//! check policy and proof obligations without executing any submitted code.

pub mod ci_audit;
mod code;
mod license;

pub use code::{is_in_a_lean_name, lean_code, names_doc_verso};
pub use license::toml_license;

use crate::input::Object;
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use beowulf::WolfgangInspector;
use ci_audit::{
    CiArtifactKind, CiAuditPolicy, CiAuditRequest, CiFindingSeverity, CiVerdict, run_ci_audit,
};
use core::fmt;
use lupum::{prelude::*, wolves::WolfgangConfig};
use serde::{Deserialize, Serialize};

/// Maximum artifact or inspection text in UTF-8 bytes.
pub const MAX_BYTES: usize = 32 * 1024;
/// Maximum lines in a source or manifest submission.
pub const MAX_LINES: usize = 512;
/// Reported evidence limit. Counts and verdict cover the full audit.
pub const MAX_FINDINGS: usize = 32;

/// Inspect one admitted text. A host denial always preempts the component.
pub struct Inspect;

/// Check a source file or manifest under the fixed CI policy.
pub struct Code;

/// Admitted text for local inspection.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Text {
    /// Nonblank UTF-8 text of at most 32 KiB.
    pub text: String,
}

/// Counts from inspecting exact input. The host refuses redacted submissions
/// before dispatch. No offsets, matched substrings or hashes are returned.
#[derive(Deserialize, Serialize)]
pub struct Inspection {
    /// Whether the local strict inspector refused this text.
    pub blocked: bool,
    /// Number of masked spans.
    pub total_redactions: usize,
    /// Number of reported policy indicators.
    pub total_findings: usize,
}

/// One artifact with an explicit non-generic reader. The caller cannot set a
/// filename, disable a rule or start an external compiler or proof checker.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Artifact {
    /// Rust, Lean, Cargo.toml or package.json.
    #[serde(deserialize_with = "crate::input::name")]
    pub kind: CiArtifactKind,
    /// Complete source or manifest.
    pub content: String,
}

/// One source-free rule reference.
#[derive(Deserialize, Serialize)]
pub struct Finding {
    /// Stable CI rule name.
    pub rule_id: String,
    /// Whether the finding blocks admission or warns.
    pub severity: CiFindingSeverity,
    /// One-based source line, if applicable.
    pub line: Option<usize>,
}

/// Summary of all rules with a bounded list of evidence.
#[derive(Deserialize, Serialize)]
pub struct Report {
    /// Selected reader.
    pub kind: CiArtifactKind,
    /// Aggregate CI policy result. This does not certify a proof.
    pub verdict: CiVerdict,
    /// All blocking findings.
    pub blocker_count: usize,
    /// All warnings.
    pub warning_count: usize,
    /// Rule references in deterministic audit order.
    #[serde(deserialize_with = "crate::input::list::<_, _, MAX_FINDINGS>")]
    pub findings: Vec<Finding>,
    /// Findings counted but absent from the bounded list.
    pub omitted_findings: usize,
}

fn manifest(name: &'static str) -> Result<Manifest, DefinitionError> {
    Manifest::new(
        name,
        CapabilitySet::EMPTY,
        Limits::new(16, 1 << 20, 64 * 1024)?,
    )
}

fn reserve(work: &mut Work<'_>, text: &str) -> Result<(), AuditError> {
    if text.len() > MAX_BYTES {
        return Err(AuditError::Size);
    }
    work.charge(text.len() as u32)
        .map_err(|_| AuditError::Budget)?;
    if text.trim().is_empty() {
        return Err(AuditError::Empty);
    }
    Ok(())
}

impl Component for Inspect {
    type State = ();
    type Input = Object<Text>;
    type Output = Inspection;
    type Error = AuditError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.audit.inspect")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Inspection>, AuditError> {
        let Event::Run(Object(input)) = event else {
            return Err(AuditError::Control);
        };
        reserve(work, &input.text)?;
        let inspector = WolfgangInspector::new(WolfgangConfig {
            mask_emails: true,
            max_scan_bytes: MAX_BYTES,
            ..WolfgangConfig::strict_preset()
        })
        .map_err(|_| AuditError::Inspection)?;
        let (_, report) = inspector.inspect_text(&input.text);
        if report.scan_truncated {
            return Err(AuditError::Inspection);
        }
        Ok(Step::new(
            (),
            Inspection {
                blocked: report.blocked,
                total_redactions: report.redactions.len(),
                total_findings: report.findings.len(),
            },
        ))
    }

    fn view(visible: &Inspection, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Blocked", u8::from(visible.blocked).into())?;
        frame.metric("Redactions", visible.total_redactions as f64)?;
        frame.metric("Findings", visible.total_findings as f64)
    }
}

impl Component for Code {
    type State = ();
    type Input = Object<Artifact>;
    type Output = Report;
    type Error = AuditError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        manifest("lupum.audit.code")
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Report>, AuditError> {
        let Event::Run(Object(input)) = event else {
            return Err(AuditError::Control);
        };
        reserve(work, &input.content)?;
        if input.content.lines().count() > MAX_LINES {
            return Err(AuditError::Size);
        }
        let filename = match input.kind {
            CiArtifactKind::RustSource => "lib.rs",
            CiArtifactKind::LeanSource => "Proof.lean",
            CiArtifactKind::CargoToml => "Cargo.toml",
            CiArtifactKind::PackageJson => "package.json",
            CiArtifactKind::Generic => return Err(AuditError::Kind),
        };
        let audit = run_ci_audit(&CiAuditRequest {
            filename: Some(filename.to_owned()),
            kind: None,
            content: input.content.clone(),
            policy: CiAuditPolicy::default(),
        })
        .map_err(|_| AuditError::Inspection)?;
        let omitted_findings = audit.findings.len().saturating_sub(MAX_FINDINGS);
        let findings = audit
            .findings
            .into_iter()
            .take(MAX_FINDINGS)
            .map(|finding| Finding {
                rule_id: finding.rule_id,
                severity: finding.severity,
                line: finding.line,
            })
            .collect();
        Ok(Step::new(
            (),
            Report {
                kind: audit.kind,
                verdict: audit.verdict,
                blocker_count: audit.blocker_count,
                warning_count: audit.warning_count,
                findings,
                omitted_findings,
            },
        ))
    }

    fn view(visible: &Report, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Blockers", visible.blocker_count as f64)?;
        frame.metric("Warnings", visible.warning_count as f64)?;
        frame.metric("Findings omitted", visible.omitted_findings as f64)
    }
}

/// Refusal without source, matched values or diagnostics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AuditError {
    /// No artifact or text was supplied.
    Empty,
    /// Byte or line limit exceeded.
    Size,
    /// The requested reader is not available.
    Kind,
    /// Inspection failed or was truncated.
    Inspection,
    /// No controls are available.
    Control,
    /// Work budget too low for a complete scan.
    Budget,
}

impl fmt::Display for AuditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "empty audit input",
            Self::Size => "audit input exceeds limits",
            Self::Kind => "unsupported audit reader",
            Self::Inspection => "incomplete inspection",
            Self::Control => "unexpected control",
            Self::Budget => "insufficient audit budget",
        })
    }
}

impl core::error::Error for AuditError {}
