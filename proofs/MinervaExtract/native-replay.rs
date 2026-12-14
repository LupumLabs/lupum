//! The pinned writer replay's deterministic adaptations and their native controls.
#![forbid(unsafe_code)]

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[path = "native-replay-controls.rs"]
mod controls;
#[path = "native-writer-controls.rs"]
mod writer_controls;

const MAX_INPUT: u64 = 16 * 1024 * 1024;
const AENEAS_IMPORT: &str = "import Aeneas\n";
const SUPPORT_IMPORT: &str = "import Desc.Discriminant\n";
const TEMPLATES: [&str; 2] = ["TypesExternal_Template.lean", "FunsExternal_Template.lean"];

#[derive(Debug, PartialEq, Eq)]
enum TransformError {
    QualifierImports,
    Discriminants,
    DeclarationCount {
        name: &'static str,
        count: usize,
    },
    ModuleBoundary(&'static str),
    Provenance(&'static str),
    Attributes(&'static str),
    DeclarationHeader(&'static str),
    RustSpan(&'static str),
    RustItem(&'static str),
    BodyMismatch(&'static str),
    OverlappingDeclarations,
    DefinitionCount {
        name: &'static str,
        count: usize,
    },
    CallContact {
        name: &'static str,
        callee: &'static str,
    },
    MaybeUninit,
}

impl fmt::Display for TransformError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::QualifierImports => {
                write!(f, "unexpected imports or already qualified discriminants")
            }
            Self::Discriminants => write!(f, "missing or unsupported discriminant attributes"),
            Self::DeclarationCount { name, count } => {
                write!(f, "expected exactly one declaration: {name}, found {count}")
            }
            Self::ModuleBoundary(name) => {
                write!(f, "declaration has no closing module boundary: {name}")
            }
            Self::Provenance(name) => {
                write!(f, "unexpected source provenance or visibility: {name}")
            }
            Self::Attributes(name) => write!(f, "unexpected declaration attributes: {name}"),
            Self::DeclarationHeader(name) => {
                write!(f, "unexpected declaration kind or header: {name}")
            }
            Self::RustSpan(name) => write!(f, "Rust provenance span is out of range: {name}"),
            Self::RustItem(name) => {
                write!(f, "Rust declaration no longer matches provenance: {name}")
            }
            Self::BodyMismatch(name) => {
                write!(f, "body tokens differ from canonical declaration: {name}")
            }
            Self::OverlappingDeclarations => write!(f, "overlapping shared declaration blocks"),
            Self::DefinitionCount { name, count } => write!(
                f,
                "expected exactly one extracted definition {name}, found {count}"
            ),
            Self::CallContact { name, callee } => write!(
                f,
                "extracted definition {name} lost required call to {callee}"
            ),
            Self::MaybeUninit => write!(
                f,
                "Issy now reaches MaybeUninit; review the primitive boundary"
            ),
        }
    }
}

#[derive(Debug)]
enum Error {
    Transform(TransformError),
    Io {
        action: &'static str,
        path: PathBuf,
        cause: io::Error,
    },
    InputTooLarge(PathBuf),
    Utf8(PathBuf),
    EvidenceCollision(PathBuf),
    Usage,
    Infrastructure(String),
    Control(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transform(error) => error.fmt(f),
            Self::Io {
                action,
                path,
                cause,
            } => write!(f, "{action} {}: {cause}", path.display()),
            Self::InputTooLarge(path) => {
                write!(f, "input exceeds {MAX_INPUT} bytes: {}", path.display())
            }
            Self::Utf8(path) => write!(f, "input is not UTF-8: {}", path.display()),
            Self::EvidenceCollision(path) => write!(
                f,
                "retained LLBC destination already exists: {}",
                path.display()
            ),
            Self::Usage => write!(
                f,
                "usage: native-replay.sh {{test | test-qualify | qualify TYPES.lean | qualify-stdin | test-share-writer TYPES.lean | share-writer TYPES.lean | test-share-public-writer TYPES.lean | share-public-writer TYPES.lean | test-writer-types | check-writer-funs FUNS.lean | check-public-writer-funs FUNS.lean | normalize-templates DIRECTORY | prepare-issy DIRECTORY | retain-llbc STAGE INPUT}}"
            ),
            Self::Infrastructure(message) => write!(f, "infrastructure: {message}"),
            Self::Control(message) => write!(f, "control: {message}"),
        }
    }
}

impl From<TransformError> for Error {
    fn from(value: TransformError) -> Self {
        Self::Transform(value)
    }
}

fn io_error(action: &'static str, path: &Path, cause: io::Error) -> Error {
    Error::Io {
        action,
        path: path.to_owned(),
        cause,
    }
}

fn read_text_from(reader: impl Read, path: &Path) -> Result<String, Error> {
    let mut bytes = Vec::new();
    reader
        .take(MAX_INPUT + 1)
        .read_to_end(&mut bytes)
        .map_err(|cause| io_error("read", path, cause))?;
    if bytes.len() as u64 > MAX_INPUT {
        return Err(Error::InputTooLarge(path.to_owned()));
    }
    String::from_utf8(bytes).map_err(|_| Error::Utf8(path.to_owned()))
}

fn read_text(path: &Path) -> Result<String, Error> {
    let file = File::open(path).map_err(|cause| io_error("open", path, cause))?;
    read_text_from(file, path)
}

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

/// Stage beside the destination: validation and complete writes precede publication.
struct StagedFile {
    temporary: PathBuf,
    destination: PathBuf,
}

impl StagedFile {
    fn new(destination: &Path, source: &str) -> Result<Self, Error> {
        let parent = destination.parent().unwrap_or_else(|| Path::new("."));
        let permissions = fs::metadata(destination)
            .map_err(|cause| io_error("stat", destination, cause))?
            .permissions();
        for _ in 0..100 {
            let temporary = parent.join(format!(
                ".minerva-replay-{}-{}",
                std::process::id(),
                NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
            ));
            let mut file = match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&temporary)
            {
                Ok(file) => file,
                Err(cause) if cause.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(cause) => return Err(io_error("create staged file", &temporary, cause)),
            };
            let staged = Self {
                temporary,
                destination: destination.to_owned(),
            };
            file.set_permissions(permissions)
                .map_err(|cause| io_error("set permissions", &staged.temporary, cause))?;
            file.write_all(source.as_bytes())
                .map_err(|cause| io_error("write staged file", &staged.temporary, cause))?;
            file.sync_all()
                .map_err(|cause| io_error("sync staged file", &staged.temporary, cause))?;
            return Ok(staged);
        }
        Err(Error::Infrastructure(
            "could not allocate a unique staged file".into(),
        ))
    }

    fn publish(self) -> Result<(), Error> {
        fs::rename(&self.temporary, &self.destination)
            .map_err(|cause| io_error("publish staged file", &self.destination, cause))
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.temporary);
    }
}

fn scalar_attribute(line: &str) -> bool {
    let Some(rest) = line
        .strip_prefix("@[discriminant ")
        .and_then(|s| s.strip_suffix(']'))
    else {
        return false;
    };
    let (scalar, values) = rest
        .split_once(' ')
        .map_or((rest, None), |(s, v)| (s, Some(v)));
    if ![
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
    ]
    .contains(&scalar)
    {
        return false;
    }
    values.is_none_or(|values| {
        values
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .is_some_and(|s| {
                s.split(", ")
                    .all(|number| !number.is_empty() && number.bytes().all(|c| c.is_ascii_digit()))
            })
    })
}

fn qualify(source: &str) -> Result<String, TransformError> {
    if source.matches(AENEAS_IMPORT).count() != 1
        || source.contains("desc_discriminant")
        || source.contains(SUPPORT_IMPORT)
    {
        return Err(TransformError::QualifierImports);
    }
    let mut attributes = Vec::new();
    let mut offset = 0;
    let mut lines = source.split_inclusive('\n').peekable();
    while let Some(line) = lines.next() {
        if line.ends_with('\n')
            && scalar_attribute(&line[..line.len() - 1])
            && lines
                .peek()
                .is_some_and(|next| next.starts_with("inductive "))
        {
            attributes.push(offset);
        }
        offset += line.len();
    }
    if attributes.is_empty() || attributes.len() != source.matches("@[discriminant").count() {
        return Err(TransformError::Discriminants);
    }
    let mut result = source.to_owned();
    for offset in attributes.into_iter().rev() {
        result.insert_str(offset + 2, "desc_");
    }
    let import_end = result.find(AENEAS_IMPORT).expect("validated import") + AENEAS_IMPORT.len();
    result.insert_str(import_end, SUPPORT_IMPORT);
    Ok(result)
}

#[derive(Clone, Copy)]
struct SourceSpan {
    start: usize,
    end: usize,
}

impl fmt::Display for SourceSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:0-{}:1", self.start, self.end)
    }
}

#[derive(Clone, Copy)]
enum CanonicalOwner {
    DependentPayload,
    IssyLifecycle,
    IssyLifecycleRuntime,
}
#[derive(Clone, Copy)]
enum Side {
    Local,
    Canonical,
}

struct Carrier {
    local_rust: &'static str,
    canonical_rust: &'static str,
    lean_header: &'static str,
    local_source: &'static str,
    canonical_source: &'static str,
    span: SourceSpan,
    attribute: Option<&'static str>,
    canonical_attribute: Option<&'static str>,
    trait_header: bool,
    canonical_owner: CanonicalOwner,
    rust_file: &'static str,
    rust_header: &'static str,
    member_line: &'static str,
    extra_member: &'static str,
}

const CARRIERS: [Carrier; 9] = [
    Carrier {
        local_rust: "dependent_writer::collection::Trit",
        canonical_rust: "dependent_payload::collection::Trit",
        lean_header: "inductive collection.Trit where",
        local_source: "DependentPayload/collection.rs",
        canonical_source: "DependentPayload/collection.rs",
        span: SourceSpan { start: 11, end: 15 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::DependentPayload,
        rust_file: "proofs/MinervaExtract/DependentPayload/collection.rs",
        rust_header: "pub enum Trit {",
        member_line: "| Zero : collection.Trit",
        extra_member: "| Extra : collection.Trit",
    },
    Carrier {
        local_rust: "dependent_writer::continuation::Quart",
        canonical_rust: "dependent_payload::continuation::Quart",
        lean_header: "inductive continuation.Quart where",
        local_source: "DependentPayload/continuation.rs",
        canonical_source: "DependentPayload/continuation.rs",
        span: SourceSpan { start: 6, end: 11 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::DependentPayload,
        rust_file: "proofs/MinervaExtract/DependentPayload/continuation.rs",
        rust_header: "pub enum Quart {",
        member_line: "| Zero : continuation.Quart",
        extra_member: "| Extra : continuation.Quart",
    },
    Carrier {
        local_rust: "dependent_writer::continuation::Advanced",
        canonical_rust: "dependent_payload::continuation::Advanced",
        lean_header: "inductive continuation.Advanced where",
        local_source: "DependentPayload/continuation.rs",
        canonical_source: "DependentPayload/continuation.rs",
        span: SourceSpan { start: 14, end: 18 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::DependentPayload,
        rust_file: "proofs/MinervaExtract/DependentPayload/continuation.rs",
        rust_header: "pub enum Advanced {",
        member_line: "| Zero : Bool → continuation.Advanced",
        extra_member: "| Extra : continuation.Advanced",
    },
    Carrier {
        local_rust: "dependent_writer::continuation::Completion",
        canonical_rust: "dependent_payload::continuation::Completion",
        lean_header: "structure continuation.Completion where",
        local_source: "DependentPayload/continuation.rs",
        canonical_source: "DependentPayload/continuation.rs",
        span: SourceSpan { start: 28, end: 32 },
        attribute: None,
        canonical_attribute: None,
        trait_header: false,
        canonical_owner: CanonicalOwner::DependentPayload,
        rust_file: "proofs/MinervaExtract/DependentPayload/continuation.rs",
        rust_header: "pub struct Completion {",
        member_line: "collected : collection.Collection",
        extra_member: "  extra : Bool",
    },
    Carrier {
        local_rust: "dependent_writer::continuation::Error",
        canonical_rust: "dependent_payload::continuation::Error",
        lean_header: "inductive continuation.Error where",
        local_source: "DependentPayload/continuation.rs",
        canonical_source: "DependentPayload/continuation.rs",
        span: SourceSpan { start: 35, end: 45 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::DependentPayload,
        rust_file: "proofs/MinervaExtract/DependentPayload/continuation.rs",
        rust_header: "pub enum Error {",
        member_line: "| Collection : collection.Refusal → continuation.Error",
        extra_member: "| Extra : continuation.Error",
    },
    Carrier {
        local_rust: "dependent_writer::release::borrowed::field::WriteOnce",
        canonical_rust: "issy_lifecycle::release::borrowed::field::WriteOnce",
        lean_header: "inductive release.borrowed.field.WriteOnce where",
        local_source: "DependentPayload/../../Issy/lifecycle/release/borrowed/field.rs",
        canonical_source: "proofs/Issy/lifecycle/release/borrowed/field.rs",
        span: SourceSpan { start: 10, end: 13 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("desc_discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::IssyLifecycle,
        rust_file: "proofs/Issy/lifecycle/release/borrowed/field.rs",
        rust_header: "pub enum WriteOnce {",
        member_line: "| Pending : Std.U32 → release.borrowed.field.WriteOnce",
        extra_member: "| Extra : release.borrowed.field.WriteOnce",
    },
    Carrier {
        local_rust: "dependent_writer::release::Attempt",
        canonical_rust: "issy_lifecycle::release::Attempt",
        lean_header: "inductive release.Attempt (X : Type) where",
        local_source: "DependentPayload/../../Issy/lifecycle/release.rs",
        canonical_source: "proofs/Issy/lifecycle/release.rs",
        span: SourceSpan { start: 12, end: 16 },
        attribute: Some("discriminant isize"),
        canonical_attribute: Some("desc_discriminant isize"),
        trait_header: false,
        canonical_owner: CanonicalOwner::IssyLifecycle,
        rust_file: "proofs/Issy/lifecycle/release.rs",
        rust_header: "pub enum Attempt<X> {",
        member_line: "| Released : release.Attempt X",
        extra_member: "| Extra : release.Attempt X",
    },
    Carrier {
        local_rust: "dependent_writer::release::borrowed::ReleaseResource",
        canonical_rust: "issy_lifecycle::release::borrowed::ReleaseResource",
        lean_header: "structure release.borrowed.ReleaseResource (Self : Type) (R : Type) where",
        local_source: "DependentPayload/../../Issy/lifecycle/release/borrowed.rs",
        canonical_source: "proofs/Issy/lifecycle/release/borrowed.rs",
        span: SourceSpan { start: 12, end: 14 },
        attribute: None,
        canonical_attribute: None,
        trait_header: true,
        canonical_owner: CanonicalOwner::IssyLifecycle,
        rust_file: "proofs/Issy/lifecycle/release/borrowed.rs",
        rust_header: "pub trait ReleaseResource<R>: Sized {",
        member_line: "try_release : Self → R → Result ((release.Attempt Self) × R)",
        extra_member: "  extra : Bool",
    },
    Carrier {
        local_rust: "dependent_writer::runtime::Retiring",
        canonical_rust: "issy_lifecycle::runtime::Retiring",
        lean_header: "structure runtime.Retiring (S : Type) (X : Type) where",
        local_source: "DependentPayload/../../Issy/lifecycle/runtime.rs",
        canonical_source: "proofs/Issy/lifecycle/runtime.rs",
        span: SourceSpan { start: 41, end: 46 },
        attribute: None,
        canonical_attribute: None,
        trait_header: false,
        canonical_owner: CanonicalOwner::IssyLifecycleRuntime,
        rust_file: "proofs/Issy/lifecycle/runtime.rs",
        rust_header: "pub struct Retiring<'id, S, X> {",
        member_line: "incarnation : Std.U32",
        extra_member: "  extra : Bool",
    },
];

// The marker preparer separately validates the pinned native PhantomData shape.
const PHANTOM_DECLARATION: &str = "/-- [core::marker::PhantomData]\n    Source: '/rustc/library/core/src/marker.rs', lines 811:0-811:39\n    Name pattern: [core::marker::PhantomData]\n    Visibility: public -/\n@[reducible, rust_type \"core::marker::PhantomData\"]\ndef core.marker.PhantomData (T : Type) := Unit\n\n";

fn phantom_declaration(source: &str) -> Result<(usize, usize), TransformError> {
    let marker = "/-- [core::marker::PhantomData]\n";
    let starts: Vec<_> = source
        .match_indices(marker)
        .filter(|(start, _)| *start == 0 || source.as_bytes()[start - 1] == b'\n')
        .map(|(start, _)| start)
        .collect();
    if starts.len() != 1 {
        return Err(TransformError::DeclarationCount {
            name: "core::marker::PhantomData",
            count: starts.len(),
        });
    }
    let start = starts[0];
    if !source[start..].starts_with(PHANTOM_DECLARATION) {
        return Err(TransformError::Provenance("core::marker::PhantomData"));
    }
    let end = start + PHANTOM_DECLARATION.len();
    if !source[end..].starts_with("/-- ") && !source[end..].lines().next().is_some_and(module_end) {
        return Err(TransformError::ModuleBoundary("core::marker::PhantomData"));
    }
    Ok((start, end))
}

fn validate_rust_source(carrier: &Carrier, source: &str) -> Result<(), TransformError> {
    let lines: Vec<_> = source.lines().collect();
    let SourceSpan { start, end } = carrier.span;
    if start == 0 || end < start || end > lines.len() {
        return Err(TransformError::RustSpan(carrier.local_rust));
    }
    if lines[start - 1].trim() != carrier.rust_header || lines[end - 1].trim() != "}" {
        return Err(TransformError::RustItem(carrier.local_rust));
    }
    Ok(())
}

/// Sharing is available only after all nine current public Rust spans validate.
struct Provenance(());

fn load_provenance(root: &Path) -> Result<Provenance, Error> {
    for carrier in &CARRIERS {
        validate_rust_source(carrier, &read_text(&root.join(carrier.rust_file))?)?;
    }
    Ok(Provenance(()))
}

fn module_end(line: &str) -> bool {
    let Some(name) = line.strip_prefix("end ") else {
        return false;
    };
    let mut bytes = name.trim_end().bytes();
    bytes
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'.')
}

struct Declaration<'a> {
    start: usize,
    end: usize,
    block: &'a str,
    tokens: Vec<&'a str>,
}

fn marker(carrier: &Carrier, side: Side) -> String {
    let name = match side {
        Side::Local => carrier.local_rust,
        Side::Canonical => carrier.canonical_rust,
    };
    let label = if carrier.trait_header {
        "Trait declaration: "
    } else {
        ""
    };
    format!("/-- {label}[{name}]\n")
}

fn declaration<'a>(
    source: &'a str,
    carrier: &Carrier,
    side: Side,
) -> Result<Declaration<'a>, TransformError> {
    let (name, path, attribute) = match side {
        Side::Local => (carrier.local_rust, carrier.local_source, carrier.attribute),
        Side::Canonical => (
            carrier.canonical_rust,
            carrier.canonical_source,
            carrier.canonical_attribute,
        ),
    };
    let marker = marker(carrier, side);
    let matches: Vec<_> = source
        .match_indices(&marker)
        .filter(|(start, _)| *start == 0 || source.as_bytes()[start - 1] == b'\n')
        .map(|(start, _)| start)
        .collect();
    if matches.len() != 1 {
        return Err(TransformError::DeclarationCount {
            name,
            count: matches.len(),
        });
    }
    let start = matches[0];
    let mut end = start + marker.len();
    let mut boundary = None;
    for line in source[end..].split_inclusive('\n') {
        if line.starts_with("/-- ") || module_end(line) {
            boundary = Some(end);
            break;
        }
        end += line.len();
    }
    let end = boundary.ok_or(TransformError::ModuleBoundary(name))?;
    let block = &source[start..end];
    let expected = format!(
        "{marker}    Source: '{path}', lines {}\n    Visibility: public -/\n",
        carrier.span
    );
    let Some(mut body) = block.strip_prefix(&expected) else {
        return Err(TransformError::Provenance(name));
    };
    let mut attributes = Vec::new();
    while body.starts_with("@[") {
        let (line, rest) = body.split_once('\n').unwrap_or((body, ""));
        attributes.push(line.to_owned());
        body = rest;
    }
    let expected_attributes: Vec<_> = attribute.into_iter().map(|a| format!("@[{a}]")).collect();
    if attributes != expected_attributes {
        return Err(TransformError::Attributes(name));
    }
    body = body.trim();
    if !body.starts_with(&format!("{}\n", carrier.lean_header)) {
        return Err(TransformError::DeclarationHeader(name));
    }
    Ok(Declaration {
        start,
        end,
        block,
        tokens: body.split_whitespace().collect(),
    })
}

struct WriterInputs<'a> {
    local: &'a str,
    dependent: &'a str,
    issy: &'a str,
    runtime: &'a str,
}

impl WriterInputs<'_> {
    fn canonical(&self, carrier: &Carrier) -> &str {
        match carrier.canonical_owner {
            CanonicalOwner::DependentPayload => self.dependent,
            CanonicalOwner::IssyLifecycle => self.issy,
            CanonicalOwner::IssyLifecycleRuntime => self.runtime,
        }
    }
}

fn share_writer(
    inputs: &WriterInputs<'_>,
    _provenance: &Provenance,
) -> Result<String, TransformError> {
    let mut removals = Vec::new();
    for carrier in &CARRIERS {
        let local = declaration(inputs.local, carrier, Side::Local)?;
        let canonical = declaration(inputs.canonical(carrier), carrier, Side::Canonical)?;
        if local.tokens != canonical.tokens {
            return Err(TransformError::BodyMismatch(carrier.local_rust));
        }
        removals.push((local.start, local.end));
    }
    let marker = phantom_declaration(inputs.local)?;
    phantom_declaration(inputs.runtime)?;
    removals.push(marker);
    removals.sort_unstable();
    if removals.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err(TransformError::OverlappingDeclarations);
    }
    let mut result = inputs.local.to_owned();
    for (start, end) in removals.into_iter().rev() {
        result.replace_range(start..end, "");
    }
    Ok(result)
}

fn check_writer_funs(source: &str) -> Result<(), TransformError> {
    for name in [
        "value",
        "produce",
        "Produced.write",
        "Written.release",
        "write_from_retiring",
    ] {
        let prefix = format!("def {name}");
        let count = source
            .split('\n')
            .filter(|line| {
                line.strip_prefix(&prefix)
                    .is_some_and(|tail| tail.is_empty() || tail.starts_with(char::is_whitespace))
            })
            .count();
        if count != 1 {
            return Err(TransformError::DefinitionCount { name, count });
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum PublicProvider {
    Writer,
    Lifecycle,
    Controller,
}

struct PublicCarrier {
    local_rust: &'static str,
    canonical_rust: &'static str,
    local_header: &'static str,
    canonical_header: &'static str,
    local_source: &'static str,
    canonical_source: &'static str,
    rust_file: &'static str,
    rust_header: &'static str,
    span: SourceSpan,
    discriminant: bool,
    provider: PublicProvider,
    member_line: &'static str,
}

// These nineteen declarations are re-exports of canonical source definitions.
// Consumer declarations and every function body remain byte-for-byte generated.
const PUBLIC_CARRIERS: [PublicCarrier; 19] = [
    PublicCarrier {
        local_rust: "dependent_writer::Packet",
        canonical_rust: "dependent_writer::Packet",
        local_header: "structure Packet where",
        canonical_header: "structure Packet where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub struct Packet {",
        span: SourceSpan { start: 23, end: 26 },
        discriminant: false,
        provider: PublicProvider::Writer,
        member_line: "index : Std.Usize",
    },
    PublicCarrier {
        local_rust: "dependent_writer::Produced",
        canonical_rust: "dependent_writer::Produced",
        local_header: "structure Produced where",
        canonical_header: "structure Produced where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub struct Produced<'a> {",
        span: SourceSpan { start: 40, end: 43 },
        discriminant: false,
        provider: PublicProvider::Writer,
        member_line: "packet : Packet",
    },
    PublicCarrier {
        local_rust: "dependent_writer::Written",
        canonical_rust: "dependent_writer::Written",
        local_header: "structure Written where",
        canonical_header: "structure Written where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub struct Written<'a> {",
        span: SourceSpan { start: 47, end: 50 },
        discriminant: false,
        provider: PublicProvider::Writer,
        member_line: "packet : Packet",
    },
    PublicCarrier {
        local_rust: "dependent_writer::Uncertain",
        canonical_rust: "dependent_writer::Uncertain",
        local_header: "structure Uncertain where",
        canonical_header: "structure Uncertain where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub struct Uncertain<'a> {",
        span: SourceSpan { start: 54, end: 57 },
        discriminant: false,
        provider: PublicProvider::Writer,
        member_line: "packet : Packet",
    },
    PublicCarrier {
        local_rust: "dependent_writer::WriteOutcome",
        canonical_rust: "dependent_writer::WriteOutcome",
        local_header: "inductive WriteOutcome where",
        canonical_header: "inductive WriteOutcome where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub enum WriteOutcome<'a> {",
        span: SourceSpan { start: 60, end: 64 },
        discriminant: true,
        provider: PublicProvider::Writer,
        member_line: "| Written : Written → WriteOutcome",
    },
    PublicCarrier {
        local_rust: "dependent_writer::ReleaseOutcome",
        canonical_rust: "dependent_writer::ReleaseOutcome",
        local_header: "inductive ReleaseOutcome where",
        canonical_header: "inductive ReleaseOutcome where",
        local_source: "DependentPayload/writer.rs",
        canonical_source: "DependentPayload/writer.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/writer.rs",
        rust_header: "pub enum ReleaseOutcome<'a> {",
        span: SourceSpan { start: 67, end: 71 },
        discriminant: true,
        provider: PublicProvider::Writer,
        member_line: "| Released : Packet → ReleaseOutcome",
    },
    PublicCarrier {
        local_rust: "dependent_writer::protocol::Slot",
        canonical_rust: "issy_lifecycle::protocol::Slot",
        local_header: "inductive protocol.Slot where",
        canonical_header: "inductive protocol.Slot where",
        local_source: "DependentPayload/../../Issy/lifecycle/protocol.rs",
        canonical_source: "proofs/Issy/lifecycle/protocol.rs",
        rust_file: "proofs/Issy/lifecycle/protocol.rs",
        rust_header: "pub enum Slot {",
        span: SourceSpan { start: 4, end: 9 },
        discriminant: true,
        provider: PublicProvider::Lifecycle,
        member_line: "| Free : Std.U32 → protocol.Slot",
    },
    PublicCarrier {
        local_rust: "dependent_writer::protocol::Decision",
        canonical_rust: "issy_lifecycle::protocol::Decision",
        local_header: "inductive protocol.Decision where",
        canonical_header: "inductive protocol.Decision where",
        local_source: "DependentPayload/../../Issy/lifecycle/protocol.rs",
        canonical_source: "proofs/Issy/lifecycle/protocol.rs",
        rust_file: "proofs/Issy/lifecycle/protocol.rs",
        rust_header: "pub enum Decision {",
        span: SourceSpan { start: 12, end: 16 },
        discriminant: true,
        provider: PublicProvider::Lifecycle,
        member_line: "| Stale : protocol.Decision",
    },
    PublicCarrier {
        local_rust: "dependent_writer::protocol::Event",
        canonical_rust: "issy_lifecycle::protocol::Event",
        local_header: "structure protocol.Event where",
        canonical_header: "structure protocol.Event where",
        local_source: "DependentPayload/../../Issy/lifecycle/protocol.rs",
        canonical_source: "proofs/Issy/lifecycle/protocol.rs",
        rust_file: "proofs/Issy/lifecycle/protocol.rs",
        rust_header: "pub struct Event {",
        span: SourceSpan { start: 53, end: 56 },
        discriminant: false,
        provider: PublicProvider::Lifecycle,
        member_line: "incarnation : Std.U32",
    },
    PublicCarrier {
        local_rust: "dependent_writer::protocol::Pending",
        canonical_rust: "issy_lifecycle::protocol::Pending",
        local_header: "inductive protocol.Pending where",
        canonical_header: "inductive protocol.Pending where",
        local_source: "DependentPayload/../../Issy/lifecycle/protocol.rs",
        canonical_source: "proofs/Issy/lifecycle/protocol.rs",
        rust_file: "proofs/Issy/lifecycle/protocol.rs",
        rust_header: "pub enum Pending {",
        span: SourceSpan { start: 65, end: 69 },
        discriminant: true,
        provider: PublicProvider::Lifecycle,
        member_line: "| Empty : protocol.Pending",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::Control",
        canonical_rust: "public_controller::Control",
        local_header: "inductive public_controller.Control where",
        canonical_header: "inductive Control where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum Control {",
        span: SourceSpan { start: 13, end: 19 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Empty : public_controller.Control",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::Store",
        canonical_rust: "public_controller::Store",
        local_header: "inductive public_controller.Store where",
        canonical_header: "inductive Store where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum Store {",
        span: SourceSpan { start: 24, end: 30 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Empty : public_controller.Store",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::Request",
        canonical_rust: "public_controller::Request",
        local_header: "inductive public_controller.Request where",
        canonical_header: "inductive Request where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum Request {",
        span: SourceSpan { start: 35, end: 40 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Return : public_controller.Request",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::ReturnView",
        canonical_rust: "public_controller::ReturnView",
        local_header: "inductive public_controller.ReturnView where",
        canonical_header: "inductive ReturnView where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum ReturnView {",
        span: SourceSpan { start: 43, end: 47 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Empty : public_controller.ReturnView",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::RetireView",
        canonical_rust: "public_controller::RetireView",
        local_header: "inductive public_controller.RetireView where",
        canonical_header: "inductive RetireView where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum RetireView {",
        span: SourceSpan { start: 50, end: 55 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Only0 : public_controller.RetireView",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::Query",
        canonical_rust: "public_controller::Query",
        local_header: "inductive public_controller.Query where",
        canonical_header: "inductive Query where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum Query {",
        span: SourceSpan { start: 58, end: 62 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Miss : public_controller.Query",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::UseView",
        canonical_rust: "public_controller::UseView",
        local_header: "inductive public_controller.UseView where",
        canonical_header: "inductive UseView where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum UseView {",
        span: SourceSpan { start: 66, end: 86 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Empty : public_controller.UseView",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::Boundary",
        canonical_rust: "public_controller::Boundary",
        local_header: "inductive public_controller.Boundary where",
        canonical_header: "inductive Boundary where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum Boundary {",
        span: SourceSpan { start: 90, end: 95 },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Returning : public_controller.ReturnView → public_controller.Boundary",
    },
    PublicCarrier {
        local_rust: "dependent_writer::public_controller::ReplyCode",
        canonical_rust: "public_controller::ReplyCode",
        local_header: "inductive public_controller.ReplyCode where",
        canonical_header: "inductive ReplyCode where",
        local_source: "DependentPayload/public_controller.rs",
        canonical_source: "DependentPayload/public_controller.rs",
        rust_file: "proofs/MinervaExtract/DependentPayload/public_controller.rs",
        rust_header: "pub enum ReplyCode {",
        span: SourceSpan {
            start: 98,
            end: 107,
        },
        discriminant: true,
        provider: PublicProvider::Controller,
        member_line: "| Keep0 : public_controller.ReplyCode",
    },
];

struct PublicWriterInputs<'a> {
    local: &'a str,
    writer: &'a str,
    lifecycle: &'a str,
    controller: &'a str,
}

impl PublicWriterInputs<'_> {
    fn canonical(&self, carrier: &PublicCarrier) -> &str {
        match carrier.provider {
            PublicProvider::Writer => self.writer,
            PublicProvider::Lifecycle => self.lifecycle,
            PublicProvider::Controller => self.controller,
        }
    }
}

fn public_declaration<'a>(
    source: &'a str,
    carrier: &PublicCarrier,
    side: Side,
) -> Result<Declaration<'a>, TransformError> {
    let (name, path, header) = match side {
        Side::Local => (
            carrier.local_rust,
            carrier.local_source,
            carrier.local_header,
        ),
        Side::Canonical => (
            carrier.canonical_rust,
            carrier.canonical_source,
            carrier.canonical_header,
        ),
    };
    let marker = format!("/-- [{name}]\n");
    let starts: Vec<_> = source
        .match_indices(&marker)
        .filter(|(start, _)| *start == 0 || source.as_bytes()[start - 1] == b'\n')
        .map(|(start, _)| start)
        .collect();
    if starts.len() != 1 {
        return Err(TransformError::DeclarationCount {
            name,
            count: starts.len(),
        });
    }
    let start = starts[0];
    let mut end = start + marker.len();
    let mut boundary = None;
    for line in source[end..].split_inclusive('\n') {
        if line.starts_with("/-- ") || module_end(line) {
            boundary = Some(end);
            break;
        }
        end += line.len();
    }
    let end = boundary.ok_or(TransformError::ModuleBoundary(name))?;
    let block = &source[start..end];
    let expected = format!(
        "{marker}    Source: '{path}', lines {}\n    Visibility: public -/\n",
        carrier.span
    );
    let mut body = block
        .strip_prefix(&expected)
        .ok_or(TransformError::Provenance(name))?;
    if carrier.discriminant {
        let attribute = if matches!(
            (carrier.provider, side),
            (PublicProvider::Lifecycle, Side::Canonical)
        ) {
            "@[desc_discriminant isize]\n"
        } else {
            "@[discriminant isize]\n"
        };
        body = body
            .strip_prefix(attribute)
            .ok_or(TransformError::Attributes(name))?;
    }
    if !body.starts_with(&format!("{header}\n")) {
        return Err(TransformError::DeclarationHeader(name));
    }
    Ok(Declaration {
        start,
        end,
        block,
        tokens: body.split_whitespace().collect(),
    })
}

fn validate_public_rust(carrier: &PublicCarrier, rust: &str) -> Result<(), TransformError> {
    let lines: Vec<_> = rust.lines().collect();
    if carrier.span.start == 0
        || carrier.span.end > lines.len()
        || lines[carrier.span.start - 1].trim() != carrier.rust_header
        || lines[carrier.span.end - 1].trim() != "}"
    {
        return Err(TransformError::RustItem(carrier.local_rust));
    }
    Ok(())
}

fn check_public_provenance(root: &Path) -> Result<(), Error> {
    for carrier in &PUBLIC_CARRIERS {
        validate_public_rust(carrier, &read_text(&root.join(carrier.rust_file))?)?;
    }
    Ok(())
}

fn share_public_writer(inputs: &PublicWriterInputs<'_>) -> Result<String, TransformError> {
    let mut removals = Vec::new();
    for carrier in &PUBLIC_CARRIERS {
        let local = public_declaration(inputs.local, carrier, Side::Local)?;
        let canonical = public_declaration(inputs.canonical(carrier), carrier, Side::Canonical)?;
        let local_tokens: Vec<_> = local
            .tokens
            .iter()
            .map(|token| {
                if matches!(carrier.provider, PublicProvider::Controller) {
                    token.strip_prefix("public_controller.").unwrap_or(token)
                } else {
                    token
                }
            })
            .collect();
        if local_tokens != canonical.tokens {
            return Err(TransformError::BodyMismatch(carrier.local_rust));
        }
        removals.push((local.start, local.end));
    }
    removals.sort_unstable();
    if removals.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err(TransformError::OverlappingDeclarations);
    }
    let mut result = inputs.local.to_owned();
    for (start, end) in removals.into_iter().rev() {
        result.replace_range(start..end, "");
    }
    Ok(result)
}

const PUBLIC_FUNCTIONS: [&str; 27] = [
    "public_writer.key",
    "public_writer.cell",
    "public_writer.vacant",
    "public_writer.available",
    "public_writer.snapshot",
    "public_writer.equal_key",
    "public_writer.observe_use",
    "public_writer.acquire",
    "public_writer.consume",
    "public_writer.replace_cell",
    "public_writer.check_grant",
    "public_writer.complete",
    "public_writer.finish",
    "public_writer.enter",
    "public_writer.Store.new",
    "public_writer.Store.impl.control",
    "public_writer.Store.impl.next_occurrence",
    "public_writer.Store.packet",
    "public_writer.Store.use_query",
    "public_writer.preparation",
    "public_writer.Store.install",
    "public_writer.produce_install",
    "public_writer.revoke_cell",
    "public_writer.Store.maintain",
    "public_writer.remove",
    "public_writer.Store.retire_oldest",
    "public_writer.HeldGrant.return_owner",
];

const PUBLIC_CONTACTS: [(&str, &str); 32] = [
    ("public_writer.available", "protocol.dispatch"),
    ("public_writer.observe_use", "public_writer.snapshot"),
    ("public_writer.observe_use", "public_writer.equal_key"),
    ("public_writer.observe_use", "public_controller.observe"),
    ("public_writer.acquire", "protocol.take"),
    ("public_writer.consume", "Produced.write"),
    ("public_writer.consume", "Written.release"),
    ("public_writer.finish", "public_writer.check_grant"),
    ("public_writer.finish", "public_writer.consume"),
    ("public_writer.finish", "public_writer.complete"),
    ("public_writer.complete", "public_writer.replace_cell"),
    ("public_writer.enter", "public_writer.acquire"),
    ("public_writer.enter", "public_writer.finish"),
    ("public_writer.Store.use_query", "public_writer.observe_use"),
    ("public_writer.Store.use_query", "public_controller.choose"),
    ("public_writer.Store.use_query", "public_writer.enter"),
    ("public_writer.Store.install", "public_writer.preparation"),
    ("public_writer.Store.install", "public_controller.observe"),
    ("public_writer.Store.install", "public_controller.choose"),
    (
        "public_writer.Store.install",
        "public_controller.next_control",
    ),
    ("public_writer.Store.install", "public_writer.replace_cell"),
    ("public_writer.produce_install", "public_writer.preparation"),
    ("public_writer.produce_install", "produce"),
    (
        "public_writer.produce_install",
        "public_writer.Store.install",
    ),
    ("public_writer.revoke_cell", "protocol.retire"),
    ("public_writer.Store.maintain", "public_writer.revoke_cell"),
    ("public_writer.Store.maintain", "public_controller.choose"),
    (
        "public_writer.Store.maintain",
        "public_controller.next_control",
    ),
    ("public_writer.remove", "protocol.retire"),
    (
        "public_writer.Store.retire_oldest",
        "public_controller.observe",
    ),
    (
        "public_writer.Store.retire_oldest",
        "public_controller.choose",
    ),
    (
        "public_writer.Store.retire_oldest",
        "public_controller.next_control",
    ),
];

fn check_public_writer_funs(source: &str) -> Result<(), TransformError> {
    for name in PUBLIC_FUNCTIONS {
        let prefix = format!("def {name}");
        let count = source
            .lines()
            .filter(|line| {
                line.strip_prefix(&prefix)
                    .is_some_and(|tail| tail.is_empty() || tail.starts_with(char::is_whitespace))
            })
            .count();
        if count != 1 {
            return Err(TransformError::DefinitionCount { name, count });
        }
    }
    for (name, callee) in PUBLIC_CONTACTS {
        let prefix = format!("def {name}");
        let start = source
            .match_indices(&prefix)
            .find(|(start, _)| {
                (*start == 0 || source.as_bytes()[start - 1] == b'\n')
                    && (source[start + prefix.len()..].is_empty()
                        || source[start + prefix.len()..].starts_with(char::is_whitespace))
            })
            .expect("definition count already checked")
            .0;
        let rest = &source[start..];
        let end = rest.find("\n/-- ").unwrap_or(rest.len());
        if !rest[..end].split_whitespace().any(|token| token == callee) {
            return Err(TransformError::CallContact { name, callee });
        }
    }
    Ok(())
}

fn normalize_template(source: &str) -> String {
    format!("{}\n", source.trim_end_matches('\n'))
}

fn prepare_templates(directory: &Path, check_issy: bool) -> Result<(), Error> {
    if check_issy {
        for name in ["Types.lean", "Funs.lean"] {
            if read_text(&directory.join(name))?.contains("MaybeUninit") {
                return Err(TransformError::MaybeUninit.into());
            }
        }
    }
    let mut staged = Vec::new();
    // Read both templates before staging either, including UTF-8 and size checks.
    let inputs: Vec<_> = TEMPLATES
        .iter()
        .map(|name| {
            let path = directory.join(name);
            read_text(&path).map(|text| (path, text))
        })
        .collect::<Result<_, _>>()?;
    for (path, input) in inputs {
        staged.push(StagedFile::new(&path, &normalize_template(&input))?);
    }
    for file in staged {
        file.publish()?;
    }
    Ok(())
}

fn retain_llbc(directory: Option<&Path>, stage: &str, input: &Path) -> Result<(), Error> {
    let name = match stage {
        "dependent-payload" => "dependent-payload.llbc",
        "public-controller" => "public-controller.llbc",
        "public-writer" => "public-writer.llbc",
        "issy" => "issy.llbc",
        "issy-lifecycle" => "issy-lifecycle.llbc",
        "dependent-writer" => "dependent-writer.llbc",
        "dependent-writer-prepared" => "dependent-writer-prepared.llbc",
        _ => return Err(Error::Usage),
    };
    let Some(directory) = directory else {
        return Ok(());
    };
    if !directory.is_absolute() || !directory.is_dir() {
        return Err(Error::Infrastructure(format!(
            "LLBC evidence directory must be an existing absolute directory: {}",
            directory.display()
        )));
    }
    let destination = directory.join(name);
    // LLBC is retained as bytes, never parsed or relabeled as generated source.
    let mut bytes = Vec::new();
    File::open(input)
        .map_err(|cause| io_error("open LLBC", input, cause))?
        .take(64 * 1024 * 1024 + 1)
        .read_to_end(&mut bytes)
        .map_err(|cause| io_error("read LLBC", input, cause))?;
    if bytes.len() > 64 * 1024 * 1024 {
        return Err(Error::Infrastructure(format!(
            "LLBC exceeds 64 MiB retention limit: {}",
            input.display()
        )));
    }
    let mut file = match OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&destination)
    {
        Ok(file) => file,
        Err(cause) if cause.kind() == io::ErrorKind::AlreadyExists => {
            return Err(Error::EvidenceCollision(destination));
        }
        Err(cause) => return Err(io_error("create retained LLBC", &destination, cause)),
    };
    if let Err(cause) = file.write_all(&bytes).and_then(|()| file.sync_all()) {
        drop(file);
        let _ = fs::remove_file(&destination);
        return Err(io_error("retain LLBC", &destination, cause));
    }
    Ok(())
}

fn run(root: &Path, command: &str, arguments: &[std::ffi::OsString]) -> Result<(), Error> {
    let path = || {
        if arguments.len() == 1 {
            Ok(Path::new(&arguments[0]))
        } else {
            Err(Error::Usage)
        }
    };
    let no_args = || {
        if arguments.is_empty() {
            Ok(())
        } else {
            Err(Error::Usage)
        }
    };
    match command {
        "qualify" => {
            let path = path()?;
            let result = qualify(&read_text(path)?)?;
            StagedFile::new(path, &result)?.publish()
        }
        "qualify-stdin" => {
            no_args()?;
            let result = qualify(&read_text_from(io::stdin().lock(), Path::new("<stdin>"))?)?;
            io::stdout()
                .lock()
                .write_all(result.as_bytes())
                .map_err(|cause| io_error("write", Path::new("<stdout>"), cause))
        }
        "test-qualify" => {
            no_args()?;
            controls::qualifier_controls()?;
            println!("PASS discriminant qualification controls");
            Ok(())
        }
        "share-writer" | "test-share-writer" => {
            let path = path()?;
            let local = read_text(path)?;
            let dependent =
                read_text(&root.join("proofs/MinervaExtract/DependentPayload/Types.lean"))?;
            let issy = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Types.lean"))?;
            let runtime = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Runtime.lean"))?;
            let provenance = load_provenance(root)?;
            let inputs = WriterInputs {
                local: &local,
                dependent: &dependent,
                issy: &issy,
                runtime: &runtime,
            };
            if command == "share-writer" {
                StagedFile::new(path, &share_writer(&inputs, &provenance)?)?.publish()
            } else {
                controls::sharing_controls(&inputs, &provenance, root)?;
                println!("PASS nine writer carrier sharing and standard marker controls");
                Ok(())
            }
        }
        "test-writer-types" => {
            no_args()?;
            writer_controls::check(root)
        }
        "share-public-writer" | "test-share-public-writer" => {
            let path = path()?;
            let local = read_text(path)?;
            let writer =
                read_text(&root.join("proofs/MinervaExtract/DependentPayload/Writer/Types.lean"))?;
            let lifecycle = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Types.lean"))?;
            let controller = read_text(
                &root.join("proofs/MinervaExtract/DependentPayload/PublicController/Types.lean"),
            )?;
            check_public_provenance(root)?;
            let inputs = PublicWriterInputs {
                local: &local,
                writer: &writer,
                lifecycle: &lifecycle,
                controller: &controller,
            };
            if command == "share-public-writer" {
                StagedFile::new(path, &share_public_writer(&inputs)?)?.publish()
            } else {
                controls::public_sharing_controls(&inputs)?;
                println!("PASS nineteen public writer canonical carrier sharing controls");
                Ok(())
            }
        }
        "check-writer-funs" => {
            check_writer_funs(&read_text(path()?)?)?;
            Ok(())
        }
        "check-public-writer-funs" => {
            check_public_writer_funs(&read_text(path()?)?)?;
            Ok(())
        }
        "normalize-templates" => prepare_templates(path()?, false),
        "prepare-issy" => prepare_templates(path()?, true),
        "retain-llbc" => {
            if arguments.len() != 2 {
                return Err(Error::Usage);
            }
            let stage = arguments[0].to_str().ok_or(Error::Usage)?;
            let directory = std::env::var_os("MINERVA_REPLAY_EVIDENCE_DIRECTORY");
            retain_llbc(
                directory.as_deref().map(Path::new),
                stage,
                Path::new(&arguments[1]),
            )
        }
        _ => Err(Error::Usage),
    }
}

fn main() {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let result = if arguments.len() >= 3 && arguments[0] == "--repo-root" {
        arguments[2]
            .to_str()
            .ok_or(Error::Usage)
            .and_then(|command| run(Path::new(&arguments[1]), command, &arguments[3..]))
    } else {
        Err(Error::Usage)
    };
    if let Err(error) = result {
        let code = match error {
            Error::Control(_) => 1,
            Error::Usage | Error::Infrastructure(_) => 2,
            _ => 1,
        };
        eprintln!("error: {error}");
        std::process::exit(code);
    }
}
