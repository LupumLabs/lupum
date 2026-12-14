//! Source-bound Petri direct-call and normal-return frame evidence.
//!
//! Admission checks a concrete pinned LLBC fragment. The normal-flow check and
//! the instruction projector are separate: Lean receives actual instructions,
//! never the Rust normalizer's expected paths. Opaque callees, drop glue,
//! translation adequacy, native events, and unwind semantics remain outside
//! this certificate.

use std::fmt;

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::LlbcDocument;

mod encoding;
mod frame;
mod input;
mod reflection;

#[cfg(test)]
mod unit_tests;

#[cfg(test)]
mod kernel_controls;
#[cfg(test)]
mod test_support;
#[cfg(test)]
mod tests;

const CLIENT: &str = "vave::petri::";
const FUSION: &str = "minerva::metis::petri::fusion::";
const EXECUTE: &str = "minerva::metis::petri::fusion::Execution::execute";
const RUN: &str = "vave::petri::Prepared::run";
const BODY: &str = "vave::petri::Prepared::run_state";
const SELECT: &str = "vave::petri::select";
const CHOOSE: &str = "vave::petri::Choice::select";
const RETIRED: &str = "minerva::metis::petri::fusion::Record::retired";
const INDEX: &str = "vave::petri::continuation_index";
const SELECTION: &str = "vave::petri::Selection::new";
const SOURCE_PATH: &str = "vave/src/petri.rs";
const MAX_STEPS: usize = 20_000;
const MAX_DEPTH: usize = 96;
const MAX_NODES: usize = 1_000_000;

/// Maximum serialized Petri LLBC input size, inclusive.
pub const MAX_LLBC_BYTES: usize = 16 * 1024 * 1024;

/// Maximum size of either emitted Petri evidence artifact, inclusive.
pub const MAX_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

/// A stable category of Petri admission refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Malformed or ambiguous serialization, nodes, or identifiers.
    Encoding,
    /// A declaration, extraction version, or signature identity differs.
    Declaration,
    /// A source file or primitive occurrence does not bind to the supplied source.
    Source,
    /// A type, signature, aggregate, or generic instantiation differs.
    Type,
    /// An undeclared place or projection disagrees with its declaration.
    Place,
    /// A callee, direct call count, or cleanup target is unsupported.
    Call,
    /// An instruction or expression is outside the supported fragment.
    Operation,
    /// Move, storage, retained-owner, or returned-owner flow differs.
    Ownership,
    /// A gate, flag, continuation, request, or complete return path differs.
    Control,
    /// An input, traversal, path, or output bound is exhausted.
    Limit,
}

/// A typed refusal, with function and statement identity when available.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    reason: Reason,
    detail: String,
    function: Option<String>,
    statement: Option<u64>,
}

impl Error {
    fn new(reason: Reason, detail: impl Into<String>) -> Self {
        Self {
            reason,
            detail: detail.into(),
            function: None,
            statement: None,
        }
    }

    fn at_function(mut self, function: &str) -> Self {
        if self.function.is_none() {
            self.function = Some(function.into());
        }
        self
    }

    fn at_statement(mut self, statement: Option<u64>) -> Self {
        if self.statement.is_none() {
            self.statement = statement;
        }
        self
    }

    /// Stable category of this refusal.
    pub const fn reason(&self) -> Reason {
        self.reason
    }

    /// Diagnostic naming the refused boundary without artifact payloads.
    pub fn detail(&self) -> &str {
        &self.detail
    }

    /// Name of the function containing the refused operation, when available.
    pub fn function(&self) -> Option<&str> {
        self.function.as_deref()
    }

    /// Original statement identifier of the refused operation, when available.
    pub const fn statement(&self) -> Option<u64> {
        self.statement
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Petri call frame: {:?}: {}", self.reason, self.detail)?;
        if let Some(function) = &self.function {
            write!(f, " in {function}")?;
        }
        if let Some(statement) = self.statement {
            write!(f, " at statement {statement}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Error>;

fn require(condition: bool, reason: Reason, detail: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(Error::new(reason, detail))
    }
}

fn source_hash(source: &str) -> String {
    format!("{:x}", Sha256::digest(source.as_bytes()))
}

/// Schema-1 direct-call and normal-return evidence, produced only by admission.
#[derive(Clone, Debug, Serialize)]
pub struct Report {
    schema: u32,
    charon_version: &'static str,
    source_sha256: String,
    root: &'static str,
    body: &'static str,
    primitive_sites: Vec<input::PrimitiveSite>,
    normal_paths: Vec<frame::PathSummary>,
    scope: &'static str,
}

/// A fully admitted source-bound frame and its actual instruction projection.
pub struct Context<'a> {
    input: LlbcDocument<'a>,
    source: &'a str,
    report: Report,
    programs: reflection::Programs,
}

impl fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PetriCallFrame")
            .field("input", &self.input)
            .field("source_bytes", &self.source.len())
            .field("profile", &"petri-call-frame-v1")
            .finish_non_exhaustive()
    }
}

impl<'a> Context<'a> {
    /// Exact unmodified LLBC input whose frame was admitted.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Exact production source whose bytes and occurrences were checked.
    pub const fn production_source(&self) -> &'a str {
        self.source
    }

    /// Stable schema-1 JSON evidence.
    pub const fn report(&self) -> &Report {
        &self.report
    }

    /// Render actual admitted instructions for Lean kernel normalization.
    ///
    /// Returns text without a terminal newline, matching Horatio's stdout
    /// command convention. No normalized or expected paths are interpolated.
    ///
    /// # Errors
    /// Refuses output beyond the Petri artifact bound.
    pub fn lean_profile(&self) -> Result<String> {
        self.programs.render(&self.report.source_sha256)
    }
}

/// Admit the pinned Petri fragment and check its complete normal-return flow.
///
/// The caller supplies production source bytes; this library performs no I/O.
/// Parsing alone never constructs a Context. Raw identities, nominal types,
/// source occurrences, exact Option variants and payloads, safe Rust signatures,
/// instantiated call types, cleanup shapes, moves and return paths must all pass,
/// followed by actual-instruction projection.
///
/// # Errors
/// Refuses every unsupported encoding, binding, operation, or resource excess.
pub fn inspect<'a>(input: LlbcDocument<'a>, production_source: &'a str) -> Result<Context<'a>> {
    require(
        production_source.len() <= MAX_LLBC_BYTES,
        Reason::Limit,
        "production source exceeds input bound",
    )?;
    let document = encoding::parse(input.as_str())?;
    let mut krate = input::Crate::new(&document, production_source)?;
    let primitive_sites = krate.census_all()?;
    let paths = frame::check(&mut krate)?;
    // Projection traverses the source instructions, independently of paths.
    let programs = reflection::project(&mut krate)?;
    let report = Report {
        schema: 1,
        charon_version: "0.1.232",
        source_sha256: source_hash(production_source),
        root: RUN,
        body: BODY,
        primitive_sites,
        normal_paths: paths
            .iter()
            .map(frame::PathSummary::new)
            .collect::<Result<_>>()?,
        scope: "Direct LLBC calls and normal-return place flow. Opaque callees, drop glue, translation adequacy and native events remain outside this certificate.",
    };
    encoding::bounded_json(&report, true, MAX_OUTPUT_BYTES)?;
    Ok(Context {
        input,
        source: production_source,
        report,
        programs,
    })
}
