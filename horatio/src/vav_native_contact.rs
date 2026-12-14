//! Source-bound native Vav instruction projection for one selected iteration.
//!
//! Admission binds complete normalized LLBC content and explicit source bytes.
//! Emitted data supports syntactic def-use/control checks, not native execution,
//! callee adequacy, borrow authority, destructor effects or a whole interpreter.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

use crate::LlbcDocument;

mod admission;
mod bindings;
mod encoding;
mod projector;

#[cfg(test)]
mod tests;

/// Maximum serialized native-contact LLBC size, inclusive.
pub const MAX_LLBC_BYTES: usize = 16 * 1024 * 1024;
/// Maximum size of one prepared evidence artifact, inclusive.
pub const MAX_OUTPUT_BYTES: usize = 24 * 1024 * 1024;
/// Maximum total size of one complete prepared collection, inclusive.
pub const MAX_TOTAL_OUTPUT_BYTES: usize = 64 * 1024 * 1024;
const MAX_OUTPUT: usize = MAX_OUTPUT_BYTES;
const MAX_NODES: usize = 1_000_000;
const MAX_DEPTH: usize = 128;
const MAX_STMTS: usize = 20_000;
const MAX_PATHS: usize = 64;
const FUNCTIONS: &[u64] = &[0, 9, 10, 11, 12, 13, 18, 125, 126, 127, 159, 160];
const TYPES: &[u64] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51,
    53,
];
const FORMAT: &str = "vav-native-contact-structural/v2";
const SCOPE: &str = "Source-derived typed normal-edge structural data; no value/native execution claim. Complete Drop/unwind source nodes retained.";

/// Exact source files bound by this profile.
pub const SOURCE_PATHS: &[&str] = &[
    "vav/src/quiver.rs",
    "vav/src/lib.rs",
    "vav/src/telescope.rs",
    "vav/src/telescope/substitution.rs",
    "vav/src/quiver/error.rs",
    "vav/src/quiver/composition.rs",
    "vav/src/quiver/charging.rs",
    "vav/src/quiver/iteration.rs",
];

/// A complete source file supplied explicitly; this library performs no I/O.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SourceBinding<'a> {
    /// Reviewed relative source path.
    pub path: &'a str,
    /// Complete unmodified UTF-8 source text.
    pub contents: &'a str,
}

impl fmt::Debug for SourceBinding<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SourceBinding")
            .field("path", &self.path)
            .field("contents_bytes", &self.contents.len())
            .finish()
    }
}

/// Stable native-contact refusal category.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Invalid, ambiguous or unsupported numeric JSON encoding.
    Encoding,
    /// Artifact, source, declaration or extraction binding differs.
    Provenance,
    /// Source instructions or declared roles exceed the supported fragment.
    Unsupported,
    /// An input, traversal, branch or output bound is exhausted.
    Limit,
}

/// A bounded diagnostic without artifact or source payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    category: Reason,
    context: String,
}

impl Error {
    /// Stable refusal category.
    pub const fn reason(&self) -> Reason {
        self.category
    }
    /// Bounded diagnostic naming the refused boundary.
    pub fn detail(&self) -> &str {
        &self.context
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Vav native contact: {:?}: {}",
            self.category, self.context
        )
    }
}
impl std::error::Error for Error {}
type Result<T> = std::result::Result<T, Error>;
type Category = Reason;

fn error(category: Reason, context: impl Into<String>) -> Error {
    let mut context = context.into();
    if let Some((end, _)) = context.char_indices().nth(240) {
        context.truncate(end);
    }
    Error { category, context }
}
fn need(condition: bool, category: Reason, context: impl Into<String>) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(error(category, context))
    }
}
fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn json(value: &Value) -> Result<String> {
    encoding::canonical(value, MAX_OUTPUT_BYTES)
}
fn fingerprint(value: &Value) -> Result<String> {
    Ok(sha(json(value)?.as_bytes()))
}

fn object(value: &Value) -> Result<&Map<String, Value>> {
    value
        .as_object()
        .ok_or_else(|| error(Category::Unsupported, "expected object"))
}
fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| error(Category::Unsupported, "expected array"))
}
fn natural(value: &Value) -> Result<u64> {
    value
        .as_u64()
        .filter(|n| *n < 1_000_000)
        .ok_or_else(|| error(Category::Unsupported, "invalid ID"))
}
fn member<'a>(value: &'a Value, key: &str) -> Result<&'a Value> {
    object(value)?
        .get(key)
        .ok_or_else(|| error(Category::Unsupported, format!("missing {key}")))
}
fn only(value: &Value) -> Result<(&str, &Value)> {
    let map = object(value)?;
    need(
        map.len() == 1,
        Category::Unsupported,
        "expected single constructor",
    )?;
    map.iter()
        .next()
        .map(|(k, v)| (k.as_str(), v))
        .ok_or_else(|| error(Category::Unsupported, "empty constructor"))
}
fn pair(value: &Value) -> Result<(&Value, &Value)> {
    let values = array(value)?;
    need(values.len() == 2, Category::Unsupported, "expected pair")?;
    Ok((&values[0], &values[1]))
}
fn option_nat(value: &Value) -> Result<Option<u64>> {
    if value.is_null() {
        Ok(None)
    } else {
        natural(value).map(Some)
    }
}
fn quote(value: &str) -> String {
    serde_json::to_string(value).expect("string encoding cannot fail")
}
fn option_lean(value: Option<u64>) -> String {
    value.map_or_else(|| "none".to_owned(), |n| format!("(some {n})"))
}
fn list(values: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", values.into_iter().collect::<Vec<_>>().join(", "))
}

/// Metadata from complete source admission, not an execution receipt.
#[derive(Clone, Debug, Serialize)]
pub struct Report {
    schema: u32,
    format: &'static str,
    charon_version: &'static str,
    input_sha256: String,
    normalized_document_sha256: &'static str,
    frozen_input_sha256: &'static str,
    source_sha256: BTreeMap<String, String>,
    selected_function_count: usize,
    selected_type_count: usize,
    parent_loop: u64,
    cut_path: &'static str,
    scope: &'static str,
}

/// An admitted document and its actual, privately projected instruction context.
pub struct Context<'a> {
    input: LlbcDocument<'a>,
    report: Report,
    functions: BTreeMap<u64, Value>,
    sources: Value,
    positive: projector::Projected,
}
impl fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VavNativeContactContext")
            .field("input_bytes", &self.input.as_str().len())
            .field("selected_functions", &self.functions.len())
            .finish_non_exhaustive()
    }
}

/// Select the actual artifact alone or its independently redecoded controls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// One actual source-derived Slice definition and its complete evidence.
    Production,
    /// Production plus all independently redecoded structural controls.
    Controls,
}

/// A complete bounded artifact collection, prepared before any publication.
pub struct PreparedArtifacts {
    files: Vec<(String, String)>,
    total_bytes: usize,
}
impl fmt::Debug for PreparedArtifacts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparedVavNativeContactArtifacts")
            .field("files", &self.files.len())
            .field("total_bytes", &self.total_bytes)
            .finish()
    }
}
impl PreparedArtifacts {
    /// Complete immutable filenames and UTF-8 contents; no I/O is performed.
    pub fn files(&self) -> impl ExactSizeIterator<Item = (&str, &str)> {
        self.files
            .iter()
            .map(|(name, text)| (name.as_str(), text.as_str()))
    }
    /// Total serialized UTF-8 bytes across the complete collection.
    pub const fn total_bytes(&self) -> usize {
        self.total_bytes
    }
    fn new(files: Vec<(String, String)>) -> Result<Self> {
        let mut total_bytes = 0usize;
        let mut names = BTreeSet::new();
        for (name, text) in &files {
            need(
                names.insert(name),
                Reason::Unsupported,
                "duplicate output name",
            )?;
            need(
                text.len() <= MAX_OUTPUT_BYTES,
                Reason::Limit,
                "output byte bound",
            )?;
            total_bytes = total_bytes
                .checked_add(text.len())
                .ok_or_else(|| error(Reason::Limit, "total output overflow"))?;
            need(
                total_bytes <= MAX_TOTAL_OUTPUT_BYTES,
                Reason::Limit,
                "total output exceeds 64 MiB",
            )?;
        }
        Ok(Self { files, total_bytes })
    }
}

fn data_guard(name: &str) -> String {
    format!(
        "/-- info: 'Vav.NativeContact.{name}' does not depend on any axioms -/\n#guard_msgs in\n#print axioms Vav.NativeContact.{name}\n\n"
    )
}

impl<'a> Context<'a> {
    /// Exact unmodified input admitted by this context.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }
    /// Source/admission metadata; it is not a successful-call receipt.
    pub const fn report(&self) -> &Report {
        &self.report
    }
    /// Deterministic bounded JSON admission report.
    ///
    /// # Errors
    /// Refuses encoding or output beyond the artifact bound.
    pub fn report_json(&self) -> Result<String> {
        let value = serde_json::to_value(&self.report)
            .map_err(|_| error(Reason::Encoding, "report encoding"))?;
        json(&value)
    }
    /// Prepare all artifacts without filesystem access or partial publication.
    ///
    /// # Errors
    /// Refuses unsupported control projection or any output resource excess.
    pub fn prepare(&self, mode: Mode) -> Result<PreparedArtifacts> {
        let mut files = vec![(
            "production-source.json".into(),
            json(&self.positive.evidence)?,
        )];
        let mut lean = format!(
            "import Vav.NativeContact.Core\n\nnamespace Vav.NativeContact\n\n{}\n",
            self.positive.lean
        );
        let mut names = vec!["production"];
        let mut records = vec![
            serde_json::json!({"name":"production","classification":"provenance-admitted/projected; kernel check pending"}),
        ];
        if mode == Mode::Controls {
            for name in projector::MUTANTS {
                let mutant = projector::mutate(&self.functions, name)?;
                let rendered = projector::project(&mutant, &self.sources, name)?;
                need(
                    rendered.lean != self.positive.lean.replace("production", name),
                    Reason::Unsupported,
                    "mutation did not change IR",
                )?;
                files.push((format!("{name}-source.json"), json(&rendered.evidence)?));
                let emitted = rendered.compact_against(&self.positive, name)?;
                records.push(serde_json::json!({"name":name,"classification":"independently redecoded structural typed-place mutant; kernel contact check pending","complete_slice_render_sha256":sha(rendered.lean.as_bytes()),"emitted_slice_render_sha256":sha(emitted.as_bytes())}));
                lean.push_str(&emitted);
                lean.push('\n');
                names.push(name);
                need(
                    lean.len() <= MAX_OUTPUT_BYTES,
                    Reason::Limit,
                    "artifact byte bound",
                )?;
            }
        }
        for name in names {
            lean.push_str(&data_guard(name));
        }
        lean.push_str("end Vav.NativeContact\n");
        let artifact_sha256 = sha(lean.as_bytes());
        files.push(("Artifact.lean".into(), lean));
        files.push((
            "projection-record.json".into(),
            json(&serde_json::json!({
                "input_sha256":self.report.input_sha256,
                "pins_sha256":bindings::PINS_SHA256,
                "artifact_sha256":artifact_sha256,
                "format":FORMAT,"scope":SCOPE,"records":records,
            }))?,
        ));
        PreparedArtifacts::new(files)
    }
}

/// Admit complete normalized source-bound content and project actual instructions.
///
/// Only checked declared-destination changes and duplicate-free typed short-name
/// ordering may vary. Caller-supplied pins are never accepted. This library does
/// no I/O and supplies no native execution, callee or ownership theorem.
///
/// # Errors
/// Refuses encoding, provenance, unsupported source roles or resource excess.
pub fn inspect<'a>(
    input: LlbcDocument<'a>,
    sources: &[SourceBinding<'a>],
    declared_destination: &str,
) -> Result<Context<'a>> {
    let raw = encoding::parse(input.as_str())?;
    let document = projector::Document::new(&raw)?;
    let pins = encoding::parse(bindings::PINS)?;
    admission::check(&document, &pins, sources, declared_destination)?;
    let functions = FUNCTIONS
        .iter()
        .map(|id| Ok((*id, document.function(*id)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let source_pins = pins["sources"].clone();
    let positive = projector::project(&functions, &source_pins, "production")?;
    let report = Report {
        schema: 2,
        format: FORMAT,
        charon_version: "0.1.232",
        input_sha256: sha(input.as_str().as_bytes()),
        normalized_document_sha256: bindings::NORMALIZED_SHA256,
        frozen_input_sha256: "0fd5a217a489a872258b1962d915af1ae1638423390fd7fdcc85e45375c63a2c",
        source_sha256: SOURCE_PATHS
            .iter()
            .map(|path| {
                Ok((
                    (*path).into(),
                    member(&source_pins, path)?
                        .as_str()
                        .ok_or_else(|| error(Reason::Provenance, "source pin"))?
                        .into(),
                ))
            })
            .collect::<Result<_>>()?,
        selected_function_count: FUNCTIONS.len(),
        selected_type_count: TYPES.len(),
        parent_loop: 840,
        cut_path: "body.statements[49].kind.Loop",
        scope: SCOPE,
    };
    let context = Context {
        input,
        report,
        functions,
        sources: source_pins,
        positive,
    };
    context.report_json()?;
    Ok(context)
}
