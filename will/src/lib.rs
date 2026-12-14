//! Pure deterministic core for pinned project verification: claims, evidence,
//! staleness impact, and Lean declaration-graph analysis.
//!
//! A project names its revision in a [`Pin`] and its components, claims,
//! assumptions, models, and checks in a manifest. [`Project::new`] validates
//! the two together. [`Evaluator`] then answers three questions under a
//! build [`Target`]:
//!
//! - which claims a component relies on ([`Evaluator::relied_on`]),
//! - what evidence checks each claim ([`Evaluator::claim`]),
//! - what must run again when an input changes ([`Evaluator::impact`]).
//!
//! Software edges (`uses`) and proof edges (`premises`, `relies`) are kept
//! apart. A component may rely only on claims about code it uses, and a
//! theorem about a model supports an implementation only through a
//! [`Correspondence`] whose own evidence holds.
//!
//! Everything in `will` is pure and deterministic: no filesystem I/O, no
//! subprocesses, and no OS signal hooks. Host workspace loading, checker
//! execution, Git staging, and CLIs live in `wills`.

#![forbid(unsafe_code)]

mod digest;
mod evaluate;
#[cfg(any(test, feature = "fixture"))]
pub mod fixture;
pub mod less;
mod name;
mod output;
mod path;
mod pin;
mod project;
mod record;

pub use digest::{Revision, Sha256};
pub use evaluate::{
    ClaimEval, ClaimStatus, Drift, Evaluator, EvidenceState, Freshness, Impact, Observed,
    SupportEval, SupportStatus,
};
pub use name::{
    AssumptionId, ClaimId, ComponentId, ConfigurationId, CorrespondenceId, EvidenceId, LeanModule,
    LeanName, MAX_NAME, ModelId, ProjectId, RustIdent, RustPath,
};
pub use output::{
    AXIOM_CEILING, AXIOM_PROVIDER, KaniSummary, LeanAxioms, LeanMessage, Severity, aeneas_refusal,
    kani_summary, lean_axiom_probe, lean_axioms, lean_graph, lean_imports, lean_messages,
    lean_unfinished,
};
pub use path::{Artifact, MAX_PATH, RelPath};
pub use pin::Pin;
pub use project::{
    Assumption, AssumptionKind, Check, Claim, Component, ComponentKind, Configuration,
    Correspondence, CorrespondenceMethod, Edition, Evidence, ImplementationSupport, KaniCheck,
    LEAN_ROOT, LeanCheck, Model, ModelSupport, PointerWidth, Project, Subject, Target, ToolPin,
    TranslationCheck, Visibility, write_canonical,
};
pub use record::{Declaration, Outcome, RECORD_SCHEMA, Record, SorrySite};

/// Largest manifest, pin, record, or source document admitted by the bounded
/// parser and workspace layers, in bytes (16 MiB).
pub const MAX_FILE: u64 = 16 << 20;

/// A refusal of untrusted input, with the location that caused it.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    /// A spelling outside its grammar.
    #[error("invalid {kind}: {text:?}")]
    Spelling {
        /// What was being parsed.
        kind: &'static str,
        /// The refused text.
        text: String,
    },
    /// A document that does not parse.
    #[error("{document}: {message}")]
    Syntax {
        /// The document being parsed.
        document: &'static str,
        /// The parser's message.
        message: String,
    },
    /// An identifier declared twice.
    #[error("duplicate {kind} {id}")]
    Duplicate {
        /// The kind of declaration.
        kind: &'static str,
        /// The repeated identifier.
        id: String,
    },
    /// A reference to an undeclared item.
    #[error("{at}: unknown {kind} {id}")]
    Unknown {
        /// Where the reference appears.
        at: String,
        /// The kind of item referenced.
        kind: &'static str,
        /// The missing identifier.
        id: String,
    },
    /// A declaration that breaks a structural rule.
    #[error("{at}: {rule}")]
    Rule {
        /// Where the violation appears.
        at: String,
        /// The rule that was broken.
        rule: String,
    },
}

impl Refusal {
    /// Construct a structural rule refusal at `at`.
    pub fn rule(at: impl std::fmt::Display, rule: impl Into<String>) -> Self {
        Self::Rule {
            at: at.to_string(),
            rule: rule.into(),
        }
    }

    /// Construct an unknown-reference refusal at `at`.
    pub fn unknown(
        at: impl std::fmt::Display,
        kind: &'static str,
        id: impl std::fmt::Display,
    ) -> Self {
        Self::Unknown {
            at: at.to_string(),
            kind,
            id: id.to_string(),
        }
    }
}
