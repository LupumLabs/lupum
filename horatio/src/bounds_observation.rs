//! Pure, bounded checks for the protected Bounds source-to-kernel lane.
//!
//! Reconciliation preserves the emitted bodies and reuses the canonical shared
//! carriers. These checks do not establish compiler or native ownership adequacy.

use serde::Serialize;
use std::{collections::BTreeMap, fmt};

pub mod observer;
pub mod shared_observer;
pub mod shared_policy;
#[cfg(test)]
mod shared_policy_tests;

/// Maximum UTF-8 bytes in one Lean source, lock file, or diagnostic.
pub const MAX_TEXT_BYTES: usize = 8 * 1024 * 1024;
const MAX_DECLARATIONS: usize = 4096;
const MAX_IMPORTS: usize = 256;
const MAX_PACKAGES: usize = 4096;

/// The five additive generated type declarations, in the admitted inventory.
pub const NEW_TYPES: &[&str] = &[
    "bounds.Bounds",
    "bounds.UnorderedBounds",
    "bounds.BoundsRefusal",
    "bounds.BoundsSnapshot",
    "bounds.BoundsRenewal",
];
/// The additive generated function declarations.
pub const NEW_FUNCTIONS: &[&str] = &[
    "bounds_contract.try_bounds",
    "bounds.Bounds.new",
    "bounds.Bounds.try_update",
    "bounds.Bounds.lower",
    "bounds.Bounds.upper",
    "bounds.Bounds.contains_index",
    "bounds.update",
    "bounds.observe",
    "bounds.observe_update_observe",
    "bounds.expand_observe",
    "bounds.member_index",
];
/// Existing type bodies which must agree exactly with the canonical model.
pub const SHARED_TYPES: &[&str] = &["release.borrowed.field.Pair", "release.borrowed.Borrowed"];
/// Existing function bodies which must agree exactly with the canonical model.
pub const SHARED_FUNCTIONS: &[&str] = &["release.borrowed.Borrowed.resource_mut"];

/// Direct dependencies of the maintained native observation consumer.
pub const CONSUMER_DEPENDENCIES: &[&str] = &["intuit", "issy"];

/// The stage at which pure validation refused an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// An input or traversal exceeds its finite ceiling.
    Limit,
    /// A source, generated block, or diagnostic has an unsupported shape.
    Shape,
    /// The exact generated declaration inventory differs.
    Inventory,
    /// A canonical shared body differs from its newly generated counterpart.
    SharedBody,
    /// A source mutation is absent, ambiguous, or a no-op.
    Mutation,
    /// A Cargo lock or a resolved dependency differs from the original pins.
    Lock,
}

/// A bounded diagnostic carrying a typed refusal stage.
#[derive(Debug, PartialEq, Eq)]
pub struct Error {
    /// The validation stage.
    pub reason: Reason,
    detail: String,
}

impl Error {
    fn new(reason: Reason, detail: impl Into<String>) -> Self {
        let mut detail = detail.into();
        if detail.len() > 256 {
            let mut end = 256;
            while !detail.is_char_boundary(end) {
                end -= 1;
            }
            detail.truncate(end);
        }
        Self { reason, detail }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.reason, self.detail)
    }
}
impl std::error::Error for Error {}

/// The result of one pure validation operation.
pub type Result<T> = std::result::Result<T, Error>;

fn bounded(text: &str) -> Result<()> {
    if text.len() > MAX_TEXT_BYTES {
        return Err(Error::new(
            Reason::Limit,
            "text exceeds the eight MiB limit",
        ));
    }
    Ok(())
}

fn name_valid(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 256
        && name.split('.').all(|part| {
            !part.is_empty()
                && part.bytes().enumerate().all(|(i, b)| {
                    b.is_ascii_alphabetic() || b == b'_' || (i > 0 && b.is_ascii_digit())
                })
        })
}

struct Declarations<'a> {
    header: &'a str,
    blocks: Vec<(&'a str, &'a str)>,
}

fn source_comment_body(block: &str) -> Result<&str> {
    if !block.starts_with("/--") {
        return Err(Error::new(
            Reason::Shape,
            "declaration lacks its source comment",
        ));
    }
    let bytes = block.as_bytes();
    let mut depth = 1_usize;
    let mut index = 2;
    while index < bytes.len() {
        match bytes.get(index..index + 2) {
            Some(b"/-") => {
                depth += 1;
                if depth > 256 {
                    return Err(Error::new(
                        Reason::Limit,
                        "comment nesting exceeds its limit",
                    ));
                }
                index += 2;
            }
            Some(b"-/") => {
                depth -= 1;
                index += 2;
                if depth == 0 {
                    return block[index..].strip_prefix('\n').ok_or_else(|| {
                        Error::new(Reason::Shape, "code after source comment close")
                    });
                }
            }
            _ => index += 1,
        }
    }
    Err(Error::new(
        Reason::Shape,
        "unclosed declaration source comment",
    ))
}

fn command_text(code: &str) -> Result<String> {
    let mut bytes = code.as_bytes().to_vec();
    let mut index = 0;
    let mut comments = 0_usize;
    while index < bytes.len() {
        let next = code.as_bytes().get(index..index + 2);
        if comments > 0 {
            if next == Some(b"/-") {
                comments += 1;
                if comments > 256 {
                    return Err(Error::new(
                        Reason::Limit,
                        "comment nesting exceeds its limit",
                    ));
                }
            } else if next == Some(b"-/") {
                comments -= 1;
            } else {
                if bytes[index] != b'\n' {
                    bytes[index] = b' ';
                }
                index += 1;
                continue;
            }
            bytes[index..index + 2].fill(b' ');
            index += 2;
        } else if next == Some(b"/-") {
            if code
                .as_bytes()
                .get(index + 2)
                .is_some_and(|byte| matches!(byte, b'-' | b'!'))
            {
                return Err(Error::new(
                    Reason::Shape,
                    "additional generated documentation command",
                ));
            }
            comments = 1;
            bytes[index..index + 2].fill(b' ');
            index += 2;
        } else if next == Some(b"--") {
            while index < bytes.len() && bytes[index] != b'\n' {
                bytes[index] = b' ';
                index += 1;
            }
        } else {
            if bytes[index] == b'"'
                || (bytes[index] == b'\''
                    && (index == 0
                        || !(bytes[index - 1].is_ascii_alphanumeric()
                            || matches!(bytes[index - 1], b'_' | b'\''))))
            {
                return Err(Error::new(
                    Reason::Shape,
                    "generated lane has no string or character literals",
                ));
            }
            index += 1;
        }
    }
    if comments != 0 {
        return Err(Error::new(Reason::Shape, "unclosed generated comment"));
    }
    String::from_utf8(bytes)
        .map_err(|_| Error::new(Reason::Shape, "invalid generated command text"))
}

fn generated_variable(word: &str) -> bool {
    // The fixed source lane and its canonical shared model use these stems;
    // Aeneas freshens local bindings with decimal suffixes.
    const STEMS: &[&str] = &[
        "A",
        "B",
        "F",
        "R",
        "S",
        "Self",
        "X",
        "CallbackInst",
        "ReleaseInst",
        "ReleaseResourceInst",
        "_",
        "a",
        "after",
        "allowed",
        "b",
        "back",
        "back'a",
        "back'resource",
        "before",
        "br",
        "callback",
        "capability",
        "cf",
        "cl",
        "current",
        "d",
        "event",
        "expands",
        "f",
        "field",
        "finish_back",
        "first",
        "i",
        "incarnation",
        "index",
        "invoke",
        "later",
        "latest",
        "left",
        "lift",
        "lower",
        "new_back",
        "next",
        "none",
        "notification",
        "o",
        "observe_back",
        "observe_update_observe_back",
        "other",
        "outcome",
        "owner",
        "pair",
        "policy",
        "present",
        "previous",
        "previous_lower",
        "q",
        "queued",
        "r",
        "read_discriminant",
        "ready",
        "recorder",
        "remaining",
        "replacement",
        "requested_lower",
        "requested_upper",
        "residual",
        "resource",
        "resource_mut_back",
        "right",
        "second",
        "self",
        "sibling",
        "slot",
        "stage",
        "state",
        "t",
        "target",
        "try_release",
        "try_release_back",
        "update_back",
        "upper",
        "val",
        "value",
        "view",
    ];
    STEMS.iter().any(|stem| {
        word.strip_prefix(stem)
            .is_some_and(|suffix| suffix.bytes().all(|byte| byte.is_ascii_digit()))
    })
}

fn generated_word(word: &str, name: &str, kind: &str, extra: &[&str]) -> bool {
    if word.is_empty() || word == name || word.bytes().all(|byte| byte.is_ascii_digit()) {
        return true;
    }
    if word == "where" {
        return kind != "def";
    }
    const TERMS: &[&str] = &[
        "Bool",
        "Option",
        "Result",
        "Type",
        "Unit",
        "Active",
        "DiscardedStale",
        "Empty",
        "Exhausted",
        "First",
        "Free",
        "Full",
        "NeedsOwner",
        "Pending",
        "Ready",
        "Released",
        "ReservationMismatch",
        "Retiring",
        "Retryable",
        "Second",
        "Stale",
        "Uncertain",
        "do",
        "else",
        "false",
        "fun",
        "if",
        "let",
        "match",
        "ok",
        "some",
        "then",
        "true",
        "with",
        "u32",
    ];
    let extra_variable = |word: &str| {
        extra.iter().any(|stem| {
            word.strip_prefix(stem)
                .is_some_and(|suffix| suffix.bytes().all(|byte| byte.is_ascii_digit()))
        })
    };
    if TERMS.contains(&word) || generated_variable(word) || extra_variable(word) {
        return true;
    }
    if matches!(word, ".resource" | ".target") {
        return true;
    }
    let Some((root, _)) = word.split_once('.') else {
        return false;
    };
    const ROOTS: &[&str] = &[
        "Aeneas",
        "Std",
        "U32",
        "Option",
        "Result",
        "bounds",
        "bounds_contract",
        "core",
        "delivery",
        "lease",
        "protocol",
        "recording",
        "release",
    ];
    (ROOTS.contains(&root) || generated_variable(root) || extra_variable(root))
        && word.split('.').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'\''))
        })
}

fn generated_declaration(code: &str) -> Result<&str> {
    generated_declaration_with_vocabulary(code, &[], &[])
}

fn generated_declaration_with_vocabulary<'a>(
    code: &'a str,
    extra: &[&str],
    extra_symbols: &[char],
) -> Result<&'a str> {
    let text = command_text(code)?;
    let mut offset = 0;
    let mut header = None;
    let mut kind = "";
    let mut depth = 0_usize;
    let mut body = false;
    let mut field_indent = None;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            if header.is_none() {
                if matches!(trimmed, "@[reducible]" | "@[desc_discriminant isize]") {
                    offset += line.len();
                    continue;
                }
                if line.starts_with(char::is_whitespace) {
                    return Err(Error::new(Reason::Shape, "indented declaration header"));
                }
                let mut words = line.split_whitespace();
                kind = words.next().unwrap_or("");
                if kind == "noncomputable" {
                    kind = words.next().unwrap_or("");
                    if kind != "def" {
                        return Err(Error::new(Reason::Shape, "unexpected declaration modifier"));
                    }
                }
                if !matches!(kind, "def" | "structure" | "inductive") {
                    return Err(Error::new(Reason::Shape, "unexpected generated command"));
                }
                header = Some(offset);
            } else if !line.starts_with("  ")
                && !(kind == "inductive" && line.starts_with('|'))
                && !trimmed.bytes().all(|byte| b"}])".contains(&byte))
            {
                return Err(Error::new(
                    Reason::Shape,
                    "additional top-level generated command",
                ));
            } else if depth == 0 {
                let head = trimmed
                    .split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '\'')))
                    .next()
                    .unwrap_or("");
                let permitted = match kind {
                    "structure" => {
                        if name_valid(head) && trimmed[head.len()..].trim_start().starts_with(':') {
                            field_indent = Some(line.len() - line.trim_start().len());
                            true
                        } else {
                            !extra.is_empty()
                                && field_indent.is_some_and(|indent| {
                                    line.len() - line.trim_start().len() > indent
                                })
                                && generated_word(head, "", kind, extra)
                        }
                    }
                    "inductive" => trimmed.starts_with('|'),
                    _ => generated_word(head, "", kind, extra),
                };
                if !permitted {
                    return Err(Error::new(
                        Reason::Shape,
                        "unsupported generated continuation",
                    ));
                }
            }
        }
        if kind == "def" && line.contains(":=") {
            body = true;
        }
        for byte in line.bytes() {
            match byte {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => {
                    depth = depth.checked_sub(1).ok_or_else(|| {
                        Error::new(Reason::Shape, "unbalanced generated delimiters")
                    })?;
                }
                _ => {}
            }
        }
        offset += line.len();
    }
    let header = header.ok_or_else(|| Error::new(Reason::Shape, "missing declaration"))?;
    if kind == "def" && !body {
        return Err(Error::new(
            Reason::Shape,
            "missing generated definition body",
        ));
    }
    let mut words = code[header..].split_whitespace();
    if words.next() == Some("noncomputable") {
        words.next();
    }
    let name = words.next().unwrap_or("");
    if !name_valid(name) {
        return Err(Error::new(Reason::Shape, "unexpected declaration name"));
    }

    // A closed generated vocabulary prevents unknown command heads from being
    // admitted inline or through an indented continuation.
    let declaration = &text[header..];
    if declaration.chars().any(|character| {
        !character.is_ascii()
            && !['→', '←', '×'].contains(&character)
            && !extra_symbols.contains(&character)
    }) {
        return Err(Error::new(Reason::Shape, "unsupported generated token"));
    }
    let mut words =
        declaration.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '\'')));
    words.next();
    if declaration.starts_with("noncomputable ") {
        words.next();
    }
    if let Some(word) = words.find(|word| !generated_word(word, name, kind, extra)) {
        return Err(Error::new(
            Reason::Shape,
            format!("unsupported generated word or command: {word}"),
        ));
    }
    let mut delimiters = Vec::new();
    for (index, byte) in text.bytes().enumerate() {
        match byte {
            b';' | b'`' => {
                return Err(Error::new(
                    Reason::Shape,
                    "unsupported generated command separator",
                ));
            }
            b'#' => {
                let bytes = text.as_bytes();
                let suffix = if text[index..].starts_with("#u32") {
                    "#u32"
                } else if extra.contains(&"usize") && text[index..].starts_with("#usize") {
                    "#usize"
                } else {
                    return Err(Error::new(
                        Reason::Shape,
                        "unsupported generated scalar literal or directive",
                    ));
                };
                let mut begin = index;
                while begin > 0 && bytes[begin - 1].is_ascii_digit() {
                    begin -= 1;
                }
                if begin == index
                    || (begin > 0
                        && (bytes[begin - 1].is_ascii_alphanumeric()
                            || b"_.'".contains(&bytes[begin - 1])))
                    || bytes
                        .get(index + suffix.len())
                        .is_some_and(|byte| byte.is_ascii_alphanumeric() || b"_.'".contains(byte))
                {
                    return Err(Error::new(
                        Reason::Shape,
                        "unsupported generated scalar literal or directive",
                    ));
                }
            }
            b'(' | b'[' | b'{' => {
                if delimiters.len() == 256 {
                    return Err(Error::new(
                        Reason::Limit,
                        "delimiter nesting exceeds its limit",
                    ));
                }
                delimiters.push(byte);
            }
            b')' | b']' | b'}' => {
                let expected = match byte {
                    b')' => b'(',
                    b']' => b'[',
                    _ => b'{',
                };
                if delimiters.pop() != Some(expected) {
                    return Err(Error::new(Reason::Shape, "unbalanced generated delimiters"));
                }
            }
            _ => {}
        }
    }
    if !delimiters.is_empty() {
        return Err(Error::new(Reason::Shape, "unclosed generated delimiter"));
    }
    Ok(name)
}

fn declarations(source: &str) -> Result<Declarations<'_>> {
    bounded(source)?;
    const START: &str = "namespace issy_lifecycle\n";
    const END: &str = "\nend issy_lifecycle\n";
    let (header, body) = source
        .split_once(START)
        .ok_or_else(|| Error::new(Reason::Shape, "missing lifecycle namespace"))?;
    if body.contains(START) {
        return Err(Error::new(Reason::Shape, "duplicate lifecycle namespace"));
    }
    let body = body
        .strip_suffix(END)
        .ok_or_else(|| Error::new(Reason::Shape, "unexpected lifecycle namespace end"))?
        .trim();
    let mut blocks = Vec::new();
    let mut names = BTreeMap::new();
    // Aeneas starts each declaration with one source-documentation block.
    let mut begin = 0;
    for (end, _) in body
        .match_indices("\n\n/--")
        .chain(std::iter::once((body.len(), "")))
    {
        let block = &body[begin..end];
        let code = source_comment_body(block)?;
        let name = generated_declaration(code)?;
        if names.insert(name, ()).is_some() {
            return Err(Error::new(Reason::Inventory, "duplicate declaration name"));
        }
        if blocks.len() >= MAX_DECLARATIONS {
            return Err(Error::new(
                Reason::Limit,
                "declaration count exceeds its limit",
            ));
        }
        blocks.push((name, block));
        begin = end + 2;
    }
    Ok(Declarations { header, blocks })
}

/// One exact additive declaration inventory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DeclarationInventory {
    /// Newly retained declaration names.
    pub new: Vec<String>,
    /// Canonical declarations checked and then reused by import.
    pub shared: Vec<String>,
}

/// The complete admitted type and function inventory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModelInventory {
    /// The generated types.
    #[serde(rename = "Types")]
    pub types: DeclarationInventory,
    /// The generated functions.
    #[serde(rename = "Funs")]
    pub functions: DeclarationInventory,
}

/// Prepared additive source coupled with the exact reconciliation inventory.
pub struct PreparedModel {
    source: String,
    inventory: ModelInventory,
}

impl PreparedModel {
    /// The actual retained declaration bodies in emitted order.
    pub fn source(&self) -> &str {
        &self.source
    }
    /// The new and reused declaration inventory.
    pub fn inventory(&self) -> &ModelInventory {
        &self.inventory
    }
    /// Separates the validated source from its reconciliation inventory.
    pub fn into_parts(self) -> (String, ModelInventory) {
        (self.source, self.inventory)
    }
}

impl fmt::Debug for PreparedModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparedModel")
            .field("bytes", &self.source.len())
            .field("inventory", &self.inventory)
            .finish()
    }
}

fn contains_forbidden(source: &str) -> bool {
    source.lines().any(|line| {
        let line = line.trim_start();
        ["axiom", "opaque", "constant"].iter().any(|word| {
            line.strip_prefix(word)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
        })
    }) || source
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|word| word == "sorry")
}

fn declaration_body(block: Option<&str>) -> Option<&str> {
    block.and_then(|block| source_comment_body(block).ok())
}

/// Reconciles actual Aeneas files with the canonical shared carrier bodies.
///
/// Source locators may differ, but every byte after each shared source comment
/// must agree. No callback or supplied expected return substitutes for a body.
pub fn prepare(
    types: &str,
    funs: &str,
    shared_types: &str,
    shared_funs: &str,
) -> Result<PreparedModel> {
    for source in [types, funs, shared_types, shared_funs] {
        bounded(source)?;
    }
    if contains_forbidden(types) || contains_forbidden(funs) {
        return Err(Error::new(
            Reason::Shape,
            "unexpected generated axiom or proof hole",
        ));
    }
    if types.contains("@[discriminant") {
        return Err(Error::new(
            Reason::Shape,
            "Bounds inventory has no discriminant declaration",
        ));
    }
    let mut retained = Vec::new();
    for (kind, source, shared_source, new, shared) in [
        ("Types", types, shared_types, NEW_TYPES, SHARED_TYPES),
        ("Funs", funs, shared_funs, NEW_FUNCTIONS, SHARED_FUNCTIONS),
    ] {
        let actual = declarations(source)?;
        let base = declarations(shared_source)?;
        let expected_header = if kind == "Types" && !types.contains("@[desc_discriminant") {
            base.header.replacen("import Desc.Discriminant\n", "", 1)
        } else {
            base.header.to_owned()
        };
        if actual.header != expected_header
            || actual.blocks.len() != new.len() + shared.len()
            || actual
                .blocks
                .iter()
                .any(|(name, _)| !new.contains(name) && !shared.contains(name))
        {
            return Err(Error::new(
                Reason::Inventory,
                format!("unexpected Bounds {kind} inventory"),
            ));
        }
        for name in shared {
            let actual = actual
                .blocks
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, block)| *block);
            let base = base
                .blocks
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, block)| *block);
            if declaration_body(actual).is_none()
                || declaration_body(actual) != declaration_body(base)
            {
                return Err(Error::new(
                    Reason::SharedBody,
                    format!("changes shared declaration: {name}"),
                ));
            }
        }
        retained.extend(
            actual
                .blocks
                .iter()
                .filter(|(name, _)| new.contains(name))
                .map(|(_, block)| *block),
        );
    }
    let source = format!(
        "-- Generated by Aeneas; shared declarations checked by issy-bounds.\n\
         import Issy.Lifecycle.Funs\n\
         open Aeneas Aeneas.Std Result ControlFlow Error\n\
         set_option linter.dupNamespace false\n\
         set_option linter.unusedVariables false\n\
         set_option maxHeartbeats 1000000\n\
         set_option maxRecDepth 2048\n\n\
         namespace issy_lifecycle\n\n{}\n\nend issy_lifecycle\n",
        retained.join("\n\n")
    );
    bounded(&source)?;
    let owned = |names: &[&str]| names.iter().map(|s| (*s).to_owned()).collect();
    Ok(PreparedModel {
        source,
        inventory: ModelInventory {
            types: DeclarationInventory {
                new: owned(NEW_TYPES),
                shared: owned(SHARED_TYPES),
            },
            functions: DeclarationInventory {
                new: owned(NEW_FUNCTIONS),
                shared: owned(SHARED_FUNCTIONS),
            },
        },
    })
}

/// Parses the supported one-module-per-line Lean import form.
pub fn imports(source: &str) -> Result<Vec<String>> {
    bounded(source)?;
    let mut result = Vec::new();
    for line in source.lines() {
        if let Some(tail) = line.strip_prefix("import ") {
            let module = tail.trim();
            if !name_valid(module) {
                return Err(Error::new(Reason::Shape, "unsupported Lean import"));
            }
            if result.len() >= MAX_IMPORTS {
                return Err(Error::new(Reason::Limit, "import count exceeds its limit"));
            }
            result.push(module.to_owned());
        } else if line.trim_start().starts_with("import") && line.trim_start() != "import" {
            return Err(Error::new(
                Reason::Shape,
                "unsupported Lean import spelling",
            ));
        }
    }
    Ok(result)
}

/// The unchanged declaration in which a source mutant must fail semantically.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DeclarationRange {
    /// The theorem name.
    pub declaration: String,
    /// First one-based source line, inclusive.
    pub start_line: usize,
    /// Last one-based source line, inclusive.
    pub end_line: usize,
}

/// Finds exactly one named top-level theorem and its next declaration boundary.
pub fn declaration_range(source: &str, name: &str) -> Result<DeclarationRange> {
    bounded(source)?;
    if !name_valid(name) {
        return Err(Error::new(Reason::Shape, "invalid theorem name"));
    }
    let mut start = None;
    let mut end = None;
    let mut count = 0;
    for (i, line) in source.lines().enumerate() {
        count = i + 1;
        if line
            .strip_prefix("theorem ")
            .is_some_and(|tail| tail.split_whitespace().next() == Some(name))
        {
            if start.replace(i + 1).is_some() {
                return Err(Error::new(Reason::Shape, "duplicate expected theorem"));
            }
        } else if start.is_some()
            && end.is_none()
            && ["theorem ", "lemma ", "def ", "abbrev ", "#guard", "/--"]
                .iter()
                .any(|s| line.starts_with(s))
        {
            end = Some(i);
        }
    }
    let start_line = start.ok_or_else(|| Error::new(Reason::Shape, "missing expected theorem"))?;
    Ok(DeclarationRange {
        declaration: name.to_owned(),
        start_line,
        end_line: end.unwrap_or(count),
    })
}

/// One error location inside the unchanged contract declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Location {
    /// One-based source line.
    pub line: usize,
    /// One-based source column.
    pub column: usize,
}

fn semantic(message: &str) -> bool {
    [
        "unsolved goals",
        "Type mismatch",
        "type mismatch",
        "Not a definitional equality",
        "is not definitionally equal",
        "could not unify",
        "failed to unify",
    ]
    .iter()
    .any(|marker| message.contains(marker))
}

fn infrastructure(message: &str) -> bool {
    let lower = message.to_ascii_lowercase();
    [
        "unknown module",
        "unknown package",
        "unknown identifier",
        "unknown constant",
        "unknown namespace",
        "unknown option",
        "invalid module",
        "invalid import",
        "no such file",
        "missing module",
        "missing import",
        "failed to synthesize",
        "process timeout",
        "permission denied",
        "killed by signal",
        "unsupported option",
        "unsupported operation",
    ]
    .iter()
    .any(|marker| lower.contains(marker))
        || (lower.contains("object file") && lower.contains("does not exist"))
}

fn diagnostic_header(line: &str) -> Option<(&str, usize, usize, &str, &str)> {
    for kind in ["error", "warning", "info"] {
        let marker = format!(": {kind}:");
        if let Some((path, message)) = line.split_once(&marker) {
            let mut parts = path.rsplitn(3, ':');
            let column = parts.next()?.parse().ok()?;
            let row = parts.next()?.parse().ok()?;
            let filename = parts.next()?.rsplit(['/', '\\']).next()?;
            return Some((filename, row, column, kind, message));
        }
    }
    None
}

/// Finds semantic errors at the specified declaration, excluding guard cascades.
pub fn semantic_locations(
    log: &[u8],
    filename: &str,
    expected: &DeclarationRange,
) -> Result<Vec<Location>> {
    if log.len() > MAX_TEXT_BYTES {
        return Err(Error::new(
            Reason::Limit,
            "diagnostic exceeds its byte limit",
        ));
    }
    if filename.is_empty() || filename.contains(['/', '\\', ':']) || filename.len() > 256 {
        return Err(Error::new(Reason::Shape, "invalid diagnostic filename"));
    }
    let text = String::from_utf8_lossy(log);
    let mut result = Vec::new();
    let mut pending = None;
    let mut has_semantic = false;
    let flush =
        |pending: &mut Option<Location>, has_semantic: &mut bool, result: &mut Vec<Location>| {
            if *has_semantic && let Some(location) = pending.take() {
                result.push(location);
            }
            *pending = None;
            *has_semantic = false;
        };
    for line in text.lines() {
        if let Some((file, row, column, kind, message)) = diagnostic_header(line) {
            flush(&mut pending, &mut has_semantic, &mut result);
            if file == filename
                && kind == "error"
                && (expected.start_line..=expected.end_line).contains(&row)
            {
                pending = Some(Location { line: row, column });
                has_semantic = semantic(message);
            }
        } else if pending.is_some() {
            has_semantic |= semantic(line);
        }
    }
    flush(&mut pending, &mut has_semantic, &mut result);
    Ok(result)
}

/// Distinguishes a located semantic kernel refusal from infrastructure or success.
pub fn semantic_refusal(
    status: i32,
    log: &[u8],
    artifact_exists: bool,
    filename: &str,
    expected: &DeclarationRange,
) -> Result<bool> {
    if log.len() > MAX_TEXT_BYTES {
        return Err(Error::new(
            Reason::Limit,
            "diagnostic exceeds its byte limit",
        ));
    }
    let text = String::from_utf8_lossy(log);
    Ok(status == 1
        && !artifact_exists
        && semantic(&text)
        && !infrastructure(&text)
        && !semantic_locations(log, filename, expected)?.is_empty())
}

/// Changes one exact source occurrence, refusing absence, ambiguity, and no-op.
pub fn replace_once(source: &str, before: &str, after: &str) -> Result<String> {
    for text in [source, before, after] {
        bounded(text)?;
    }
    if before.is_empty() || before == after || source.match_indices(before).take(2).count() != 1 {
        return Err(Error::new(
            Reason::Mutation,
            "source control must change exactly one occurrence",
        ));
    }
    let size = source
        .len()
        .checked_sub(before.len())
        .and_then(|n| n.checked_add(after.len()))
        .ok_or_else(|| Error::new(Reason::Limit, "mutation output size overflow"))?;
    if size > MAX_TEXT_BYTES {
        return Err(Error::new(
            Reason::Limit,
            "mutation output exceeds its limit",
        ));
    }
    Ok(source.replacen(before, after, 1))
}

/// One actual source mutation used by the protected Bounds integration controls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mutation {
    /// Read the actual lower field where the API promises the upper field.
    WrongUpperProjection,
    /// Write the upper cell in the actual maintained leaf's refusal branch.
    RefusalPartialWrite,
    /// Return before-values as after-values following an actual update.
    StaleReadAfterUpdate,
    /// Admit shrinking requests instead of expansions of the protected range.
    ReverseExpansionGuard,
    /// Ignore the preservation guard when forwarding the actual update policy.
    BypassExpansionPolicy,
    /// Misclassify the actual protected membership read.
    ReverseMembershipGuard,
    /// Select the other query world after the actual protected read.
    WrongObserverWorld,
    /// Negate membership when constructing the retained observation answer.
    StaleObserverBit,
    /// Relabel an evaluator refusal as a constructor failure.
    WrongObserverRefusalStage,
    /// Reverse the actual scoped worker's admission decision.
    ReverseMemberAdmission,
    /// Return a different scalar from the actual scoped admission worker.
    WrongMemberPayload,
}
impl Mutation {
    /// The independent actual-source controls.
    pub const ALL: [Self; 11] = [
        Self::WrongUpperProjection,
        Self::RefusalPartialWrite,
        Self::StaleReadAfterUpdate,
        Self::ReverseExpansionGuard,
        Self::BypassExpansionPolicy,
        Self::ReverseMembershipGuard,
        Self::WrongObserverWorld,
        Self::StaleObserverBit,
        Self::WrongObserverRefusalStage,
        Self::ReverseMemberAdmission,
        Self::WrongMemberPayload,
    ];
    /// The stable evidence directory name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::WrongUpperProjection => "wrong_upper_projection",
            Self::RefusalPartialWrite => "refusal_partial_write",
            Self::StaleReadAfterUpdate => "stale_read_after_update",
            Self::ReverseExpansionGuard => "reverse_expansion_guard",
            Self::BypassExpansionPolicy => "bypass_expansion_policy",
            Self::ReverseMembershipGuard => "reverse_membership_guard",
            Self::WrongObserverWorld => "wrong_observer_world",
            Self::StaleObserverBit => "stale_observer_bit",
            Self::WrongObserverRefusalStage => "wrong_observer_refusal_stage",
            Self::ReverseMemberAdmission => "reverse_member_admission",
            Self::WrongMemberPayload => "wrong_member_payload",
        }
    }
    /// The path relative to `proofs/Issy` in the copied Cargo package.
    pub const fn path(self) -> &'static str {
        match self {
            Self::RefusalPartialWrite => "contract/try_bounds_u32.rs",
            Self::WrongObserverWorld | Self::StaleObserverBit | Self::WrongObserverRefusalStage => {
                "lifecycle/bounds_intuit.rs"
            }
            _ => "lifecycle/bounds.rs",
        }
    }
    /// The owner of the unchanged theorem that must reject the regenerated model.
    pub const fn expected_module(self) -> &'static str {
        match self {
            Self::ReverseExpansionGuard | Self::BypassExpansionPolicy => {
                "Minerva.Verification.Issy.BoundsExpansion"
            }
            Self::ReverseMembershipGuard => "Minerva.Verification.Issy.BoundsFiniteObserver",
            Self::WrongObserverWorld | Self::StaleObserverBit | Self::WrongObserverRefusalStage => {
                "Minerva.Verification.Issy.BoundsObserverCaller"
            }
            Self::ReverseMemberAdmission | Self::WrongMemberPayload => {
                "Minerva.Verification.Issy.BoundsScopeAdmission"
            }
            _ => "Minerva.Verification.Issy.BoundsObservation",
        }
    }
    /// The unchanged theorem at which the actual regenerated model must fail.
    pub const fn expected_declaration(self) -> &'static str {
        match self {
            Self::WrongUpperProjection => "upper_exact",
            Self::RefusalPartialWrite => "try_update_exact",
            Self::StaleReadAfterUpdate => "caller_exact",
            Self::ReverseExpansionGuard | Self::BypassExpansionPolicy => "caller_exact",
            Self::ReverseMembershipGuard => "contains_index_exact",
            Self::WrongObserverWorld | Self::WrongObserverRefusalStage => "evaluate_bit_complete",
            Self::StaleObserverBit => "evaluate_observed_complete",
            Self::ReverseMemberAdmission | Self::WrongMemberPayload => "member_index_complete",
        }
    }
    /// Applies the exact named mutation to copied actual source.
    pub fn apply(self, source: &str) -> Result<String> {
        let (before, after) = match self {
            Self::WrongUpperProjection => (
                "    pub fn upper(&self) -> u32 {\n        self.pair.right\n    }",
                "    pub fn upper(&self) -> u32 {\n        self.pair.left\n    }",
            ),
            Self::RefusalPartialWrite => (
                "    } else {\n        Err(previous)\n    }",
                "    } else {\n        *upper = requested_upper;\n        Err(previous)\n    }",
            ),
            Self::StaleReadAfterUpdate => (
                "    let after = {\n        let view = observe(owner);\n        let lower = view.lower();\n        let upper = view.upper();\n        BoundsSnapshot { lower, upper }\n    };",
                "    let after = {\n        let view = observe(owner);\n        let lower = view.lower();\n        let upper = view.upper();\n        let _ = (lower, upper);\n        BoundsSnapshot { lower: before.lower, upper: before.upper }\n    };",
            ),
            Self::ReverseExpansionGuard => (
                "lower <= view.lower() && view.upper() <= upper",
                "lower >= view.lower() && view.upper() >= upper",
            ),
            Self::BypassExpansionPolicy => (
                "observe_update_observe(owner, lower, upper, policy && expands)",
                "observe_update_observe(owner, lower, upper, { let _ = expands; policy })",
            ),
            Self::ReverseMembershipGuard => (
                "self.lower() <= index && index <= self.upper()",
                "self.lower() > index && index <= self.upper()",
            ),
            Self::WrongObserverWorld => (
                "let world = if bit { 1 } else { 0 };",
                "let world = if bit { 0 } else { 1 };",
            ),
            Self::StaleObserverBit => (
                "let bit = view.contains_index(index);",
                "let bit = !view.contains_index(index);",
            ),
            Self::WrongObserverRefusalStage => (
                "Err(refusal) => Err(ObserverError::Evaluation(refusal)),",
                "Err(refusal) => Err(ObserverError::Frame(refusal.into())),",
            ),
            Self::ReverseMemberAdmission => (
                "if view.contains_index(index) {",
                "if !view.contains_index(index) {",
            ),
            Self::WrongMemberPayload => ("Some(index)", "Some(0)"),
        };
        replace_once(source, before, after)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct PackagePin {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
}
fn lock_packages(source: &str) -> Result<Vec<toml::Table>> {
    bounded(source)?;
    let value: toml::Table =
        toml::from_str(source).map_err(|_| Error::new(Reason::Lock, "invalid Cargo.lock TOML"))?;
    let packages = value
        .get("package")
        .and_then(toml::Value::as_array)
        .ok_or_else(|| Error::new(Reason::Lock, "Cargo.lock lacks its package array"))?;
    if packages.len() > MAX_PACKAGES {
        return Err(Error::new(
            Reason::Limit,
            "lock package count exceeds its limit",
        ));
    }
    packages
        .iter()
        .map(|p| {
            p.as_table()
                .cloned()
                .ok_or_else(|| Error::new(Reason::Lock, "non-table lock package"))
        })
        .collect()
}
fn package_pin(package: &toml::Table) -> Result<PackagePin> {
    let required = |key| {
        package
            .get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_owned)
            .ok_or_else(|| Error::new(Reason::Lock, "lock package lacks name or version"))
    };
    let optional = |key| match package.get(key) {
        None => Ok(None),
        Some(v) => v
            .as_str()
            .map(|s| Some(s.to_owned()))
            .ok_or_else(|| Error::new(Reason::Lock, "invalid optional package pin")),
    };
    Ok(PackagePin {
        name: required("name")?,
        version: required("version")?,
        source: optional("source")?,
        checksum: optional("checksum")?,
    })
}

/// Requires the consumer's complete resolved package pins to come from the root lock.
pub fn check_lock(original: &str, resolved: &str) -> Result<()> {
    let mut pins = BTreeMap::new();
    for package in lock_packages(original)? {
        if pins.insert(package_pin(&package)?, ()).is_some() {
            return Err(Error::new(Reason::Lock, "duplicate original package pin"));
        }
    }
    let mut seen = BTreeMap::new();
    let mut consumer = false;
    for package in lock_packages(resolved)? {
        let pin = package_pin(&package)?;
        if seen.insert(pin.clone(), ()).is_some() {
            return Err(Error::new(Reason::Lock, "duplicate resolved package pin"));
        }
        if pin.name == "issy-lifecycle" {
            if consumer
                || package.len() != 3
                || pin.version != "0.0.0"
                || package.get("dependencies")
                    != Some(&toml::Value::Array(
                        CONSUMER_DEPENDENCIES
                            .iter()
                            .map(|name| toml::Value::String((*name).into()))
                            .collect(),
                    ))
            {
                return Err(Error::new(
                    Reason::Lock,
                    "unexpected lifecycle consumer dependencies",
                ));
            }
            consumer = true;
        } else if !pins.contains_key(&pin) {
            return Err(Error::new(
                Reason::Lock,
                "consumer dependency is not pinned",
            ));
        }
    }
    if !consumer {
        return Err(Error::new(Reason::Lock, "missing lifecycle consumer"));
    }
    if CONSUMER_DEPENDENCIES.iter().any(|name| {
        seen.keys()
            .filter(|pin| pin.name == *name && pin.source.is_none())
            .count()
            != 1
    }) {
        return Err(Error::new(
            Reason::Lock,
            "missing or ambiguous local observation dependency",
        ));
    }
    Ok(())
}

/// A root-lock-admitted registry package used by the concrete Issy consumer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegistryPackage {
    /// Cargo package name.
    pub name: String,
    /// Exact lock-admitted version.
    pub version: String,
    /// Exact registry source URL.
    pub source: String,
    /// Exact `.crate` checksum recorded by Cargo.
    pub checksum: String,
}

/// Derives the registry closure of the maintained consumer's path packages.
pub fn registry_packages(lock: &str) -> Result<Vec<RegistryPackage>> {
    let packages = lock_packages(lock)?;
    let pins: Vec<_> = packages.iter().map(package_pin).collect::<Result<_>>()?;
    let root: Vec<_> = pins
        .iter()
        .enumerate()
        .filter(|(_, p)| CONSUMER_DEPENDENCIES.contains(&p.name.as_str()) && p.source.is_none())
        .map(|(i, _)| i)
        .collect();
    if root.len() != CONSUMER_DEPENDENCIES.len()
        || CONSUMER_DEPENDENCIES
            .iter()
            .any(|name| root.iter().filter(|&&i| pins[i].name == *name).count() != 1)
    {
        return Err(Error::new(
            Reason::Lock,
            "expected exactly the local observation dependencies",
        ));
    }
    let mut pending = root;
    let mut seen = BTreeMap::new();
    let mut result = Vec::new();
    while let Some(i) = pending.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        let pin = &pins[i];
        if let Some(source) = &pin.source {
            let checksum = pin
                .checksum
                .as_ref()
                .filter(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
                .ok_or_else(|| Error::new(Reason::Lock, "registry package lacks its checksum"))?;
            if !source.starts_with("registry+") {
                return Err(Error::new(
                    Reason::Lock,
                    "unsupported consumer registry source",
                ));
            }
            result.push(RegistryPackage {
                name: pin.name.clone(),
                version: pin.version.clone(),
                source: source.clone(),
                checksum: checksum.clone(),
            });
        }
        if let Some(dependencies) = packages[i].get("dependencies") {
            for value in dependencies
                .as_array()
                .ok_or_else(|| Error::new(Reason::Lock, "invalid dependency array"))?
            {
                let dependency = value
                    .as_str()
                    .ok_or_else(|| Error::new(Reason::Lock, "invalid dependency pin"))?;
                let words: Vec<_> = dependency.split_whitespace().collect();
                if words.is_empty() || words.len() > 3 {
                    return Err(Error::new(
                        Reason::Lock,
                        "unsupported dependency pin spelling",
                    ));
                }
                let matches: Vec<_> = pins
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| {
                        p.name == words[0]
                            && (words.len() < 2 || p.version == words[1])
                            && (words.len() < 3
                                || p.source.as_deref() == Some(words[2].trim_matches(['(', ')'])))
                    })
                    .map(|(i, _)| i)
                    .collect();
                if matches.len() != 1 {
                    return Err(Error::new(
                        Reason::Lock,
                        "ambiguous or missing dependency pin",
                    ));
                }
                pending.push(matches[0]);
            }
        }
    }
    result.sort_by(|a, b| (&a.name, &a.version).cmp(&(&b.name, &b.version)));
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    // Uncompiled text fixtures exercise the parser; repository tests retain the
    // actual generated bodies and source attachments.
    fn fixture_block(kind: &str, name: &str) -> String {
        let body = if kind == "structure" {
            "where\n  field : Unit"
        } else {
            "(value : Unit) : Unit := value"
        };
        format!("/-- Text fixture: {name} -/\n{kind} {name} {body}")
    }
    fn fixture_file(header: &str, kind: &str, names: &[&str]) -> String {
        let blocks: Vec<_> = names.iter().map(|name| fixture_block(kind, name)).collect();
        format!(
            "{header}namespace issy_lifecycle\n\n{}\n\nend issy_lifecycle\n",
            blocks.join("\n\n")
        )
    }
    fn generated() -> (String, String, String, String) {
        let types: Vec<_> = SHARED_TYPES.iter().chain(NEW_TYPES).copied().collect();
        let funs: Vec<_> = SHARED_FUNCTIONS
            .iter()
            .chain(NEW_FUNCTIONS)
            .copied()
            .collect();
        let type_header = "import Aeneas\n\n";
        let fun_header = "import Aeneas\nimport Issy.Lifecycle.Types\n\n";
        (
            fixture_file(type_header, "structure", &types),
            fixture_file(fun_header, "def", &funs),
            fixture_file(type_header, "structure", SHARED_TYPES),
            fixture_file(fun_header, "def", SHARED_FUNCTIONS),
        )
    }
    #[test]
    fn reconciliation_retains_fixture_bodies_and_complete_inventory() {
        let (types, funs, shared_types, shared_funs) = generated();
        let prepared = prepare(&types, &funs, &shared_types, &shared_funs).unwrap();
        for (kind, names) in [("structure", NEW_TYPES), ("def", NEW_FUNCTIONS)] {
            for name in names {
                assert!(prepared.source().contains(&fixture_block(kind, name)));
            }
        }
        assert_eq!(prepared.inventory().types.new.len(), 5);
        assert_eq!(prepared.inventory().functions.new.len(), 11);
        for name in SHARED_TYPES.iter().chain(SHARED_FUNCTIONS) {
            assert!(!prepared.source().contains(&format!("Text fixture: {name}")));
        }
    }
    #[test]
    fn shared_fixture_body_drift_is_refused() {
        let (types, funs, shared_types, shared_funs) = generated();
        let changed = replace_once(
            &funs,
            "def release.borrowed.Borrowed.resource_mut (value : Unit) : Unit := value",
            "def release.borrowed.Borrowed.resource_mut (value : Unit) : Unit := ()",
        )
        .unwrap();
        assert_eq!(
            prepare(&types, &changed, &shared_types, &shared_funs)
                .unwrap_err()
                .reason,
            Reason::SharedBody
        );
    }
    #[test]
    fn extra_duplicate_and_forbidden_declarations_are_refused() {
        let (types, funs, shared_types, shared_funs) = generated();
        for changed in [
            types.replacen(
                "structure bounds.Bounds where",
                "structure bounds.Foreign where",
                1,
            ),
            types.replacen(
                "structure bounds.BoundsRefusal where",
                "structure bounds.Bounds where",
                1,
            ),
            types.replacen(
                "structure bounds.Bounds where",
                "axiom bad : True\nstructure bounds.Bounds where",
                1,
            ),
        ] {
            assert!(prepare(&changed, &funs, &shared_types, &shared_funs).is_err());
        }
    }
    #[test]
    fn extra_abbrev_in_an_admitted_block_is_refused() {
        let (types, funs, shared_types, shared_funs) = generated();
        let changed = replace_once(
            &types,
            &fixture_block("structure", NEW_TYPES[0]),
            &format!(
                "{}\nabbrev bounds.Foreign := Unit",
                fixture_block("structure", NEW_TYPES[0])
            ),
        )
        .unwrap();
        assert_eq!(
            prepare(&changed, &funs, &shared_types, &shared_funs)
                .unwrap_err()
                .reason,
            Reason::Shape
        );
    }
    #[test]
    fn extra_theorem_in_an_admitted_block_is_refused() {
        let (types, funs, shared_types, shared_funs) = generated();
        let changed = replace_once(
            &funs,
            &fixture_block("def", NEW_FUNCTIONS[0]),
            &format!(
                "{}\n  theorem bounds.Foreign : True := by trivial",
                fixture_block("def", NEW_FUNCTIONS[0])
            ),
        )
        .unwrap();
        assert_eq!(
            prepare(&types, &changed, &shared_types, &shared_funs)
                .unwrap_err()
                .reason,
            Reason::Shape
        );
    }
    #[test]
    fn inline_commands_directives_and_separators_are_refused() {
        for suffix in [
            " abbrev foreign := Unit",
            "; abbrev foreign := Unit",
            "\n  set_option maxRecDepth 1",
            "\n  #check Unit",
            "\n  namespace Foreign",
            "\n\tabbrev foreign := Unit",
            "\n  @[simp] theorem foreign : True := by trivial",
            "\n  def foreign := Unit",
        ] {
            assert_eq!(
                generated_declaration(&format!("def admitted : Unit := (){suffix}"))
                    .unwrap_err()
                    .reason,
                Reason::Shape,
                "{suffix}"
            );
        }
    }
    #[test]
    fn pinned_and_unknown_command_heads_are_refused() {
        for command in [
            "assert_not_exists bounds.Unreviewed",
            "assert_not_imported Unreviewed.Module",
            "with_weak_namespace Unreviewed def foreign := Unit",
            "deprecated_syntax Unreviewed",
            "init_quot",
            "docs_to_verso admitted",
            "deprecated_module",
            "unlock_limits",
            "register_tactic_tag Unreviewed \"tag\"",
            "tactic_extension admitted",
            "recommended_spelling \"a\" for \"b\" in [admitted]",
            "gen_injective_theorems% admitted",
            "register_error_explanation Unreviewed \"reason\"",
            "impl_def foreign : Unit := ()",
            "uscalar def foreign := Unit",
            "step_array_spec (name := foreign) admitted[admitted]! { value => value } by trivial",
            "unknown_command admitted",
        ] {
            for separator in [" ", "\n  "] {
                assert_eq!(
                    generated_declaration(&format!(
                        "def admitted : Unit := (){separator}{command}"
                    ))
                    .unwrap_err()
                    .reason,
                    Reason::Shape,
                    "{command}"
                );
            }
        }
    }
    #[test]
    fn leading_source_comment_cannot_hide_code_between_closes() {
        let (types, funs, shared_types, shared_funs) = generated();
        for extra in [
            "abbrev bounds.Foreign := Unit",
            "theorem bounds.Foreign : True := by trivial",
            "assert_not_exists bounds.Unreviewed",
        ] {
            let original = format!("Text fixture: {} -/\nstructure", NEW_TYPES[0]);
            let changed = replace_once(
                &types,
                &original,
                &format!(
                    "Text fixture: {} -/ {extra} /-\n-/\nstructure",
                    NEW_TYPES[0]
                ),
            )
            .unwrap();
            assert_eq!(
                prepare(&changed, &funs, &shared_types, &shared_funs)
                    .unwrap_err()
                    .reason,
                Reason::Shape
            );
        }
        assert_eq!(
            source_comment_body("/-- outer /- nested -/ source -/\ndef admitted := ()").unwrap(),
            "def admitted := ()"
        );
        assert!(source_comment_body("/-- unclosed /- source -/").is_err());
    }
    #[test]
    fn outer_documentation_commands_are_refused() {
        for command in [
            "/-! module documentation -/",
            "/-- declaration documentation -/",
        ] {
            assert_eq!(
                generated_declaration(&format!("def admitted := ()\n  {command}"))
                    .unwrap_err()
                    .reason,
                Reason::Shape
            );
        }
        assert_eq!(
            generated_declaration("def admitted := () /- ordinary /-! nested -/ comment -/")
                .unwrap(),
            "admitted"
        );
        assert_eq!(
            generated_declaration("def admitted := () /- ordinary /-- nested -/ comment -/")
                .unwrap(),
            "admitted"
        );
    }
    #[test]
    fn scalar_suffixes_have_exact_numeric_boundaries() {
        for literal in ["0#u32", "1#u32", "4294967295#u32"] {
            assert_eq!(
                generated_declaration(&format!("def admitted := {literal}")).unwrap(),
                "admitted"
            );
        }
        for literal in [
            "0#check",
            "0#u320",
            "0#u32_",
            "0#u32'",
            "0#u32.field",
            "x0#u32",
            "0 #u32",
            "0#u32#check",
            "0#usize",
        ] {
            assert_eq!(
                generated_declaration(&format!("def admitted := {literal}"))
                    .unwrap_err()
                    .reason,
                Reason::Shape,
                "{literal}"
            );
        }
    }
    #[test]
    fn ordinary_comments_and_generated_continuations_are_distinguished() {
        for code in [
            "def admitted : Unit := () -- abbrev ignored\n",
            "def admitted : Unit := () /- outer /- theorem -/ #check -/",
            "@[reducible]\ndef admitted\n  : Unit := { field := ()\n}",
            "@[desc_discriminant isize]\ninductive admitted where\n| First : admitted",
            "noncomputable def admitted : Unit := ()",
        ] {
            assert_eq!(generated_declaration(code).unwrap(), "admitted");
        }
        for code in [
            "def admitted := () /- unclosed",
            "def admitted := \"unclosed",
            "def admitted := ()\n  (",
            "def admitted := ()\n  }",
        ] {
            assert_eq!(
                generated_declaration(code).unwrap_err().reason,
                Reason::Shape
            );
        }
    }
    #[test]
    fn string_and_character_literal_forms_are_refused() {
        for code in [
            "def admitted := \"ordinary\"",
            "def admitted := r\"\\\"; ok self.pair.left\n  assert_not_exists bounds.Unreviewed -- \"",
            "def admitted := r#\"raw\"#",
            "def admitted := s!\"{r}\"",
            "def admitted := 'a'",
            "def admitted := '\\n'",
        ] {
            assert_eq!(command_text(code).unwrap_err().reason, Reason::Shape);
        }
        assert_eq!(
            source_comment_body("/-- Source: 'raw.rs', \"quoted\" -/\ndef admitted := ()").unwrap(),
            "def admitted := ()"
        );
        let masked = command_text("let back'a := r -- r\"raw\" and 'a'\n").unwrap();
        assert!(masked.starts_with("let back'a := r "));
        assert!(masked.ends_with('\n'));
        assert!(!masked.contains('"'));
        assert!(!masked.contains("'a'"));
    }
    #[test]
    fn semantic_refusals_are_located_and_infrastructure_is_excluded() {
        let source =
            "theorem target : True := by\n  trivial\n\ntheorem other : True := by\n  trivial\n";
        let range = declaration_range(source, "target").unwrap();
        let good = b"/external/Contract.lean:2:2: error: unsolved goals\n";
        assert!(semantic_refusal(1, good, false, "Contract.lean", &range).unwrap());
        assert!(!semantic_refusal(0, good, false, "Contract.lean", &range).unwrap());
        assert!(!semantic_refusal(124, good, false, "Contract.lean", &range).unwrap());
        assert!(!semantic_refusal(-15, good, false, "Contract.lean", &range).unwrap());
        assert!(!semantic_refusal(1, good, true, "Contract.lean", &range).unwrap());
        for log in [
            "/external/Contract.lean:5:2: error: unsolved goals\n",
            "/external/Other.lean:2:2: error: Type mismatch\n",
            "/external/Contract.lean:2:2: error: #guard_msgs mismatch\n/external/Contract.lean:5:2: error: Type mismatch\n",
            "/external/Contract.lean:2:2: error: unsolved goals\nUnknown module prefix",
            "/external/Contract.lean:2:2: error: Type mismatch\nfailed to synthesize an instance",
            "process timeout",
        ] {
            assert!(!semantic_refusal(1, log.as_bytes(), false, "Contract.lean", &range).unwrap());
        }
    }
    #[test]
    fn exact_source_mutations_are_nonvacuous() {
        let bounds = concat!(
            "    pub fn upper(&self) -> u32 {\n        self.pair.right\n    }\n",
            "self.lower() <= index && index <= self.upper()\n",
            "    let after = {\n        let view = observe(owner);\n        let lower = view.lower();\n        let upper = view.upper();\n        BoundsSnapshot { lower, upper }\n    };\n",
            "lower <= view.lower() && view.upper() <= upper\n",
            "observe_update_observe(owner, lower, upper, policy && expands)\n",
            "if view.contains_index(index) {\n        Some(index)\n    } else {\n        None\n    }"
        );
        let leaf = "    } else {\n        Err(previous)\n    }";
        let observer = concat!(
            "let world = if bit { 1 } else { 0 };\n",
            "let bit = view.contains_index(index);\n",
            "Err(refusal) => Err(ObserverError::Evaluation(refusal)),\n"
        );
        for mutation in Mutation::ALL {
            let source = match mutation.path() {
                "contract/try_bounds_u32.rs" => leaf,
                "lifecycle/bounds_intuit.rs" => observer,
                _ => bounds,
            };
            assert_ne!(mutation.apply(source).unwrap(), source);
            assert!(mutation.apply("").is_err());
            assert!(mutation.apply(&format!("{source}\n{source}")).is_err());
        }
        assert!(replace_once("abc", "abc", "abc").is_err());
    }
    #[test]
    fn imports_ranges_and_resource_limits_fail_closed() {
        assert_eq!(
            imports("import Issy.Lifecycle.Funs\n").unwrap(),
            ["Issy.Lifecycle.Funs"]
        );
        assert!(imports("import A B\n").is_err());
        assert!(declaration_range("theorem a : True := by trivial\n", "missing").is_err());
        assert!(imports(&" ".repeat(MAX_TEXT_BYTES + 1)).is_err());
    }
    #[test]
    fn consumer_lock_pins_and_duplicate_keys_are_checked() {
        let original = "version = 4\n[[package]]\nname = \"issy\"\nversion = \"0.0.1\"\n\
            [[package]]\nname = \"intuit\"\nversion = \"0.0.1\"\n";
        let resolved = format!(
            "{original}\n[[package]]\nname = \"issy-lifecycle\"\nversion = \"0.0.0\"\ndependencies = [\"intuit\", \"issy\"]\n"
        );
        check_lock(original, &resolved).unwrap();
        assert!(check_lock(original, &resolved.replace("0.0.1", "0.0.2")).is_err());
        assert!(
            check_lock(
                original,
                &resolved.replace(
                    "dependencies = [\"intuit\", \"issy\"]",
                    "dependencies = [\"intuit\", \"issy\", \"extra\"]"
                )
            )
            .is_err()
        );
        assert!(check_lock(original, &format!("{resolved}name = \"duplicate\"\n")).is_err());
        assert!(
            check_lock(
                original,
                &resolved.replace("[[package]]\nname = \"intuit\"\nversion = \"0.0.1\"\n", "")
            )
            .is_err()
        );
    }
    #[test]
    fn registry_fixture_closure_is_finite_and_pinned() {
        let lock = format!(
            "version = 4\n[[package]]\nname = \"issy\"\nversion = \"0.0.1\"\ndependencies = [\"syn\"]\n\
             [[package]]\nname = \"intuit\"\nversion = \"0.0.1\"\ndependencies = [\"thiserror\"]\n\
             [[package]]\nname = \"syn\"\nversion = \"2.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{}\"\n\
             [[package]]\nname = \"thiserror\"\nversion = \"2.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{}\"\n",
            "a".repeat(64),
            "b".repeat(64)
        );
        let packages = registry_packages(&lock).unwrap();
        assert_eq!(packages.len(), 2);
        assert_eq!(packages[0].name, "syn");
        assert_eq!(packages[0].checksum, "a".repeat(64));
        assert_eq!(packages[1].name, "thiserror");
        assert_eq!(packages[1].checksum, "b".repeat(64));
        assert!(
            registry_packages(&lock.replace("name = \"intuit\"", "name = \"foreign\"")).is_err()
        );
        assert!(
            registry_packages(&format!(
                "{lock}[[package]]\nname = \"intuit\"\nversion = \"0.0.2\"\n"
            ))
            .is_err()
        );
    }
}
