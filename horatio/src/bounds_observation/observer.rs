//! Concrete caller reconciliation and kernel obligations for its shared callees.

use super::{
    Error, PreparedModel, Reason, Result, bounded, command_text, contains_forbidden,
    source_comment_body,
};
use serde::Serialize;
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

/// Application-specific generated carriers.
pub const NEW_TYPES: &[&str] = &["bounds_intuit.ObserverError", "bounds_intuit.BoundsAnswer"];
/// Called helpers and borrowing accessors retained from the joined capture.
pub const NEW_FUNCTIONS: &[&str] = &[
    "bounds_intuit.BoundsAnswer.impl.view",
    "bounds_intuit.BoundsAnswer.impl.index",
    "bounds_intuit.BoundsAnswer.impl.outcome",
    "bounds_intuit.evaluate_bit",
    "bounds_intuit.evaluate_observed",
    "bounds_intuit.observe_evaluate",
];

/// Canonical Intuit carriers reached by this caller.
pub const INTUIT_TYPES: &[&str] = &[
    "error.Limits",
    "error.LimitKind",
    "error.Matrix",
    "error.Rejection",
    "error.Refusal",
    "error.Error",
    "error.Budget",
    "evaluate.Truth",
    "frame.Frame",
    "model.Model",
    "formula.Node",
    "formula.Formula",
    "query.Query",
    "evaluate.Judgement",
];

/// Reached canonical functions, loop auxiliaries and conversion instances.
pub const INTUIT_FUNCTIONS: &[&str] = &[
    "error.Error.Insts.CoreConvertFromRefusal.from",
    "error.Error.Insts.CoreConvertFromRefusal",
    "error.Error.Insts.CoreConvertFromRejection.from",
    "error.Error.Insts.CoreConvertFromRejection",
    "error.bound",
    "error.product",
    "error.shape",
    "error.Budget.spend",
    "frame.Frame.relates",
    "evaluate.implication_loop.body",
    "evaluate.implication_loop",
    "evaluate.implication",
    "model.Model.value",
    "evaluate.row_loop.body",
    "evaluate.row_loop",
    "evaluate.row",
    "evaluate.classify_loop.body",
    "evaluate.classify_loop",
    "evaluate.classify",
    "evaluate.table_loop.body",
    "evaluate.table_loop",
    "evaluate.table",
    "evaluate.Query.evaluate",
    "formula.Formula.operand",
    "formula.Formula.check_node",
    "formula.Formula.check_loop.body",
    "formula.Formula.check_loop",
    "formula.Formula.check",
    "formula.Formula.new",
    "frame.Frame.check_targets_loop.body",
    "frame.Frame.check_targets_loop",
    "frame.Frame.check_targets",
    "frame.Frame.check_source_loop.body",
    "frame.Frame.check_source_loop",
    "frame.Frame.check_source",
    "frame.Frame.check_loop.body",
    "frame.Frame.check_loop",
    "frame.Frame.check",
    "frame.Frame.new",
    "model.Model.check_atoms_loop.body",
    "model.Model.check_atoms_loop",
    "model.Model.check_atoms",
    "model.Model.check_source_loop.body",
    "model.Model.check_source_loop",
    "model.Model.check_source",
    "model.Model.check_loop.body",
    "model.Model.check_loop",
    "model.Model.check",
    "model.Model.new",
    "query.Model.query",
];

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
/// Checked Rust identity metadata from one shared declaration.
pub struct RustIdentity {
    /// Fully qualified captured Lean name.
    pub declaration: String,
    /// Identity attribute kind.
    pub attribute: String,
    /// Rust name matching both source contacts.
    pub rust_name: String,
}

/// Publication still requires compiling every generated equality obligation.
pub struct PreparedCaller {
    /// Existing ownership model, unchanged by caller integration.
    pub bounds: PreparedModel,
    /// Additive application model using canonical carriers and callees.
    pub caller: String,
    /// Captured shared functions with mandatory kernel equality obligations.
    pub correspondence: String,
    /// Validated identity attributes retained for the evidence record.
    pub identities: Vec<RustIdentity>,
}

pub(super) struct Block<'a> {
    name: &'a str,
    pub(super) original: &'a str,
    pub(super) definition: &'a str,
    pub(super) attributes: Vec<&'a str>,
    pub(super) position: usize,
}

fn invalid(reason: Reason, message: impl Into<String>) -> Error {
    Error::new(reason, message)
}

fn identifier(name: &str) -> bool {
    !name.is_empty()
        && name.split('.').all(|part| {
            !part.is_empty()
                && part.bytes().enumerate().all(|(index, byte)| {
                    byte.is_ascii_alphabetic()
                        || byte == b'_'
                        || (index > 0 && byte.is_ascii_digit())
                })
        })
}

fn attribute_end(source: &str) -> Result<usize> {
    let mut quoted = false;
    for (index, byte) in source.bytes().enumerate().skip(2) {
        match byte {
            b'"' => quoted = !quoted,
            b'\\' => return Err(invalid(Reason::Shape, "escaped generated attribute")),
            b']' if !quoted => return Ok(index),
            b'[' if !quoted => return Err(invalid(Reason::Shape, "nested generated attribute")),
            _ => {}
        }
    }
    Err(invalid(Reason::Shape, "unterminated generated attribute"))
}

fn attributes(mut code: &str) -> Result<(Vec<&str>, &str)> {
    let mut result = Vec::new();
    loop {
        code = code.trim_start();
        if !code.starts_with("@[") {
            return Ok((result, code));
        }
        let end = attribute_end(code)?;
        let mut begin = 2;
        let mut quoted = false;
        for (index, byte) in code.bytes().enumerate().take(end).skip(2) {
            match byte {
                b'"' => quoted = !quoted,
                b',' if !quoted => {
                    result.push(code[begin..index].trim());
                    begin = index + 1;
                }
                _ => {}
            }
        }
        result.push(code[begin..end].trim());
        if result.len() > 8 {
            return Err(invalid(Reason::Limit, "generated attribute limit"));
        }
        code = &code[end + 1..];
    }
}

pub(super) fn blocks<'a>(
    source: &'a str,
    namespace: &str,
    selected: Option<&[&str]>,
) -> Result<BTreeMap<&'a str, Block<'a>>> {
    bounded(source)?;
    if contains_forbidden(source) {
        return Err(invalid(Reason::Shape, "generated proof hole or primitive"));
    }
    let start = format!("namespace {namespace}\n");
    let end = format!("\nend {namespace}\n");
    let (_, body) = source
        .split_once(&start)
        .ok_or_else(|| invalid(Reason::Shape, "generated namespace is absent"))?;
    if body.contains(&start) {
        return Err(invalid(Reason::Shape, "duplicate generated namespace"));
    }
    let body = body
        .strip_suffix(&end)
        .ok_or_else(|| invalid(Reason::Shape, "generated namespace suffix differs"))?
        .trim();
    let mut result = BTreeMap::new();
    let mut begin = 0;
    for (end, _) in body
        .match_indices("\n\n/--")
        .chain(std::iter::once((body.len(), "")))
    {
        let original = &body[begin..end];
        let (attributes, definition) = attributes(source_comment_body(original)?)?;
        let mut words = definition.split_whitespace();
        let mut kind = words.next().unwrap_or("");
        if kind == "noncomputable" {
            kind = words.next().unwrap_or("");
        }
        let name = words.next().unwrap_or("");
        if selected.is_some_and(|selected| !selected.contains(&name)) {
            begin = end + 2;
            continue;
        }
        if !matches!(kind, "def" | "impl_def" | "structure" | "inductive") {
            return Err(invalid(
                Reason::Shape,
                format!("unexpected {namespace} declaration kind: {kind}"),
            ));
        }
        if !identifier(name) {
            return Err(invalid(Reason::Shape, "unsupported generated name"));
        }
        // Indentation must not admit another command outside the inventory.
        for line in command_text(definition)?.lines().skip(1) {
            let trimmed = line.trim_start();
            if [
                "def",
                "impl_def",
                "abbrev",
                "theorem",
                "lemma",
                "instance",
                "opaque",
                "axiom",
                "structure",
                "inductive",
                "namespace",
                "end",
                "open",
                "import",
                "set_option",
                "attribute",
                "mutual",
                "macro",
                "elab",
                "syntax",
                "noncomputable",
                "private",
            ]
            .iter()
            .any(|command| {
                trimmed
                    .strip_prefix(command)
                    .is_some_and(|tail| tail.is_empty() || tail.starts_with(char::is_whitespace))
            }) || trimmed.starts_with(['#', '@'])
                || (!line.is_empty()
                    && !line.starts_with(char::is_whitespace)
                    && !(kind == "inductive" && line.starts_with('|'))
                    && !line.bytes().all(|byte| b"}])".contains(&byte)))
            {
                return Err(invalid(Reason::Shape, "additional generated command"));
            }
        }
        if result.len() == super::MAX_DECLARATIONS
            || result
                .insert(
                    name,
                    Block {
                        name,
                        original,
                        definition,
                        attributes,
                        position: begin,
                    },
                )
                .is_some()
        {
            return Err(invalid(
                Reason::Inventory,
                "duplicate or excessive generated declarations",
            ));
        }
        begin = end + 2;
    }
    Ok(result)
}

fn rust_origin<'a>(block: &Block<'a>) -> Result<&'a str> {
    let origin = block
        .original
        .strip_prefix("/-- [")
        .or_else(|| block.original.strip_prefix("/-- Trait implementation: ["))
        .ok_or_else(|| invalid(Reason::Shape, "Rust source identity is absent"))?;
    let (origin, _) = origin
        .split_once(']')
        .ok_or_else(|| invalid(Reason::Shape, "Rust source identity is unterminated"))?;
    Ok(origin)
}

fn rust_pattern<'a>(block: &Block<'a>) -> Result<&'a str> {
    let body = source_comment_body(block.original)?;
    let comment = &block.original[..block.original.len() - body.len()];
    let comment = comment
        .trim_end()
        .strip_suffix("-/")
        .ok_or_else(|| invalid(Reason::Shape, "captured source comment is unterminated"))?;
    let mut patterns = comment
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name pattern: ["));
    let pattern = patterns
        .next()
        .and_then(|pattern| pattern.strip_suffix(']'))
        .ok_or_else(|| {
            invalid(
                Reason::Shape,
                "captured Rust name pattern is absent or unterminated",
            )
        })?;
    if patterns.next().is_some() {
        return Err(invalid(
            Reason::Shape,
            "duplicate captured Rust name pattern",
        ));
    }
    Ok(pattern)
}

fn plain_attribute(attribute: &str) -> bool {
    matches!(
        attribute,
        "reducible" | "rust_loop" | "rust_loop_body" | "discriminant isize"
    )
}

fn expected_identity<'a>(
    canonical: &Block<'a>,
    functions: bool,
) -> Result<(&'static str, &'a str)> {
    let origin = rust_origin(canonical)?;
    let (kind, payload, expected_origin) = match canonical.name {
        "error.Error.Insts.CoreConvertFromRefusal.from" => (
            "rust_fun",
            "intuit::error::{core::convert::From<intuit::error::Error, intuit::error::Refusal>}::from",
            "intuit::error::{impl core::convert::From<intuit::error::Refusal> for intuit::error::Error}::from",
        ),
        "error.Error.Insts.CoreConvertFromRefusal" => (
            "rust_trait_impl",
            "core::convert::From<intuit::error::Error, intuit::error::Refusal>",
            "intuit::error::{impl core::convert::From<intuit::error::Refusal> for intuit::error::Error}",
        ),
        "error.Error.Insts.CoreConvertFromRejection.from" => (
            "rust_fun",
            "intuit::error::{core::convert::From<intuit::error::Error, intuit::error::Rejection>}::from",
            "intuit::error::{impl core::convert::From<intuit::error::Rejection> for intuit::error::Error}::from",
        ),
        "error.Error.Insts.CoreConvertFromRejection" => (
            "rust_trait_impl",
            "core::convert::From<intuit::error::Error, intuit::error::Rejection>",
            "intuit::error::{impl core::convert::From<intuit::error::Rejection> for intuit::error::Error}",
        ),
        _ => return Ok((if functions { "rust_fun" } else { "rust_type" }, origin)),
    };
    if origin != expected_origin {
        return Err(invalid(
            Reason::SharedBody,
            "canonical conversion source identity differs",
        ));
    }
    Ok((kind, payload))
}

fn checked_attributes(
    raw: &Block<'_>,
    canonical: &Block<'_>,
    functions: bool,
) -> Result<RustIdentity> {
    let (expected_kind, expected_name) = expected_identity(canonical, functions)?;
    let mut ordinary = Vec::new();
    let mut identity = None;
    for attribute in &raw.attributes {
        if plain_attribute(attribute) {
            ordinary.push(*attribute);
            continue;
        }
        let (kind, rest) = attribute
            .split_once(char::is_whitespace)
            .ok_or_else(|| invalid(Reason::Shape, "unknown generated attribute"))?;
        if kind != expected_kind || identity.is_some() {
            return Err(invalid(Reason::Shape, "unexpected Rust identity attribute"));
        }
        let rust_name = rest
            .trim()
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .filter(|name| !name.contains(['"', '\\']))
            .ok_or_else(|| invalid(Reason::Shape, "unsupported Rust identity payload"))?;
        if rust_origin(raw)? != rust_origin(canonical)?
            || rust_name != rust_pattern(raw)?
            || rust_name != expected_name
        {
            return Err(invalid(Reason::SharedBody, "Rust identities differ"));
        }
        identity = Some(RustIdentity {
            declaration: raw.name.to_owned(),
            attribute: kind.to_owned(),
            rust_name: rust_name.to_owned(),
        });
    }
    if ordinary != canonical.attributes
        || canonical
            .attributes
            .iter()
            .any(|attribute| !plain_attribute(attribute))
    {
        return Err(invalid(Reason::SharedBody, "nonidentity attributes differ"));
    }
    identity.ok_or_else(|| invalid(Reason::Shape, "missing explicit Rust identity attribute"))
}

/// This is a precheck, not a proof of Lean layout equivalence. Functions also
/// receive mandatory kernel definition-equality obligations below.
fn comparison_tokens(code: &str, strip_intuit: bool) -> Result<Vec<String>> {
    if code.contains(['"', '\\']) || code.contains("--") || code.contains("/-") {
        return Err(invalid(Reason::Shape, "unsupported shared definition text"));
    }
    let mut tokens = Vec::new();
    let mut word = String::new();
    let flush = |word: &mut String, tokens: &mut Vec<String>| {
        if !word.is_empty() {
            let current = std::mem::take(word);
            tokens.push(if strip_intuit {
                current
                    .strip_prefix("intuit.")
                    .unwrap_or(&current)
                    .to_owned()
            } else {
                current
            });
        }
    };
    for ch in code.chars() {
        if ch.is_alphanumeric() || matches!(ch, '_' | '.' | '\'' | '«' | '»') {
            word.push(ch);
        } else {
            flush(&mut word, &mut tokens);
            if !ch.is_whitespace() {
                tokens.push(ch.to_string());
            }
        }
    }
    flush(&mut word, &mut tokens);
    Ok(tokens)
}

fn carrier_skeleton(definition: &str, strip_intuit: bool) -> Result<Vec<Vec<String>>> {
    let mut lines = definition.lines();
    let header = comparison_tokens(lines.next().unwrap_or(""), strip_intuit)?;
    if header.len() != 3
        || !matches!(header[0].as_str(), "structure" | "inductive")
        || header[2] != "where"
    {
        return Err(invalid(Reason::Shape, "unsupported shared carrier header"));
    }
    let structure = header[0] == "structure";
    let mut entries = vec![header];
    let mut current = String::new();
    for line in lines.filter(|line| !line.trim().is_empty()) {
        let entry = if structure {
            line.strip_prefix("  ")
                .filter(|tail| !tail.starts_with(char::is_whitespace))
        } else {
            line.strip_prefix("| ")
        };
        if let Some(entry) = entry {
            if !current.is_empty() {
                entries.push(comparison_tokens(&current, strip_intuit)?);
            }
            let (name, _) = entry
                .split_once(" :")
                .filter(|(name, _)| identifier(name))
                .ok_or_else(|| invalid(Reason::Shape, "unsupported shared carrier member"))?;
            if name.is_empty() || entry.matches(':').count() != 1 {
                return Err(invalid(Reason::Shape, "merged shared carrier members"));
            }
            current = entry.to_owned();
        } else {
            let indentation = line.bytes().take_while(|byte| *byte == b' ').count();
            if current.is_empty()
                || indentation < if structure { 3 } else { 2 }
                || line.contains(':')
                || line.trim_start().starts_with('|')
            {
                return Err(invalid(
                    Reason::Shape,
                    "shared carrier continuation changes layout",
                ));
            }
            current.push(' ');
            current.push_str(line.trim());
        }
    }
    if !current.is_empty() {
        entries.push(comparison_tokens(&current, strip_intuit)?);
    }
    Ok(entries)
}

pub(super) fn filtered(
    source: &str,
    blocks: &BTreeMap<&str, Block<'_>>,
    names: &[&str],
) -> Result<String> {
    let (header, _) = source.split_once("namespace issy_lifecycle\n").unwrap();
    let mut selected = Vec::new();
    for name in names {
        selected.push(
            blocks
                .get(name)
                .ok_or_else(|| {
                    invalid(
                        Reason::Inventory,
                        format!("missing shared Bounds declaration: {name}"),
                    )
                })?
                .original,
        );
    }
    Ok(format!(
        "{header}namespace issy_lifecycle\n\n{}\n\nend issy_lifecycle\n",
        selected.join("\n\n")
    ))
}

fn exact_inventory(
    blocks: &BTreeMap<&str, Block<'_>>,
    local: &[&str],
    shared: &[&str],
    intuit: &[&str],
) -> Result<()> {
    let expected = local.len() + shared.len() + intuit.len();
    if blocks.len() != expected
        || blocks.keys().any(|name| {
            !local.contains(name)
                && !shared.contains(name)
                && !name
                    .strip_prefix("intuit.")
                    .is_some_and(|name| intuit.contains(&name))
        })
    {
        return Err(invalid(
            Reason::Inventory,
            "joined caller declaration inventory differs",
        ));
    }
    Ok(())
}

fn shared_guard(namespace: &str, index: usize) -> String {
    let name = format!("{namespace}.agreement_{index}");
    let dependence = match index {
        0..=4 | 6 | 23 | 24 => "does not depend on any axioms",
        5 | 8 | 12 => "depends on axioms: [propext]",
        _ => "depends on axioms: [propext, Classical.choice, Quot.sound]",
    };
    format!("/-- info: '{name}' {dependence} -/\n#guard_msgs in\n#print axioms {name}\n\n")
}

pub(super) struct QualifiedIntuit {
    pub(super) correspondence: String,
    pub(super) identities: Vec<RustIdentity>,
}

// Both concrete observation profiles reach the same fixed Intuit fragment.
pub(super) fn qualify_intuit(
    types: &BTreeMap<&str, Block<'_>>,
    funs: &BTreeMap<&str, Block<'_>>,
    intuit_types: &str,
    intuit_funs: &str,
    namespace: &str,
) -> Result<QualifiedIntuit> {
    let canonical_types = blocks(intuit_types, "intuit", Some(INTUIT_TYPES))?;
    let canonical_funs = blocks(intuit_funs, "intuit", Some(INTUIT_FUNCTIONS))?;
    let mut identities = Vec::new();
    let mut correspondence = format!(
        "-- Generated shared-callee kernel correspondence; Rust identities checked by issy-bounds.\nimport Intuit.Funs\nopen Aeneas Aeneas.Std Result ControlFlow Error\nset_option linter.dupNamespace false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\n\nnamespace {namespace}\n\n"
    );
    for (raw, canonical, names, functions) in [
        (types, &canonical_types, INTUIT_TYPES, false),
        (funs, &canonical_funs, INTUIT_FUNCTIONS, true),
    ] {
        for (index, name) in names.iter().enumerate() {
            let qualified = format!("intuit.{name}");
            let actual = raw
                .get(qualified.as_str())
                .ok_or_else(|| invalid(Reason::Inventory, "missing captured Intuit declaration"))?;
            let base = canonical.get(name).ok_or_else(|| {
                invalid(Reason::Inventory, "missing canonical Intuit declaration")
            })?;
            identities.push(checked_attributes(actual, base, functions)?);
            if comparison_tokens(actual.definition, true)?
                != comparison_tokens(base.definition, false)?
            {
                return Err(invalid(
                    Reason::SharedBody,
                    format!("changed shared Intuit body: {name}"),
                ));
            }
            if !functions
                && carrier_skeleton(actual.definition, true)?
                    != carrier_skeleton(base.definition, false)?
            {
                return Err(invalid(
                    Reason::SharedBody,
                    format!("changed shared carrier layout: {name}"),
                ));
            }
            if functions {
                let renamed =
                    actual
                        .definition
                        .replacen(&qualified, &format!("captured_{index}"), 1);
                correspondence.push_str(&format!("{renamed}\n\ntheorem agreement_{index} : captured_{index} = _root_.intuit.{name} := by rfl\n\n"));
                correspondence.push_str(&shared_guard(namespace, index));
            }
        }
    }
    correspondence.push_str(&format!("end {namespace}\n"));
    bounded(&correspondence)?;
    Ok(QualifiedIntuit {
        correspondence,
        identities,
    })
}

/// Separates the ownership model from the application-specific caller.
/// Shared Intuit metadata is checked; every captured function also gets a
/// generated kernel equality against its canonical implementation.
pub fn prepare(
    types: &str,
    funs: &str,
    shared_types: &str,
    shared_funs: &str,
    intuit_types: &str,
    intuit_funs: &str,
) -> Result<PreparedCaller> {
    let types_parsed = blocks(types, "issy_lifecycle", None)?;
    let funs_parsed = blocks(funs, "issy_lifecycle", None)?;
    let bounds_types: Vec<_> = super::NEW_TYPES
        .iter()
        .chain(super::SHARED_TYPES)
        .copied()
        .collect();
    let bounds_funs: Vec<_> = super::NEW_FUNCTIONS
        .iter()
        .chain(super::SHARED_FUNCTIONS)
        .copied()
        .collect();
    exact_inventory(&types_parsed, NEW_TYPES, &bounds_types, INTUIT_TYPES)?;
    exact_inventory(&funs_parsed, NEW_FUNCTIONS, &bounds_funs, INTUIT_FUNCTIONS)?;
    let bounds = super::prepare(
        &filtered(types, &types_parsed, &bounds_types)?,
        &filtered(funs, &funs_parsed, &bounds_funs)?,
        shared_types,
        shared_funs,
    )?;

    let QualifiedIntuit {
        correspondence,
        identities,
    } = qualify_intuit(
        &types_parsed,
        &funs_parsed,
        intuit_types,
        intuit_funs,
        "issy_lifecycle.bounds_intuit_capture",
    )?;
    let mut caller = "-- Generated by Aeneas; shared declarations checked by issy-bounds.\nimport Issy.Lifecycle.Bounds\nimport Issy.Lifecycle.BoundsIntuitShared\nopen Aeneas Aeneas.Std Result ControlFlow Error\nset_option linter.dupNamespace false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\n\nnamespace issy_lifecycle\n\n".to_owned();
    for (source, names) in [(&types_parsed, NEW_TYPES), (&funs_parsed, NEW_FUNCTIONS)] {
        for name in names {
            let block = &source[name];
            // Local bodies have no canonical duplicate to reject hidden commands.
            super::generated_declaration_with_vocabulary(
                block.definition,
                &[
                    "Array",
                    "Slice",
                    "Frame",
                    "Model",
                    "Formula",
                    "Query",
                    "Evaluation",
                    "intuit",
                    "bounds_intuit",
                    "usize",
                    "access",
                    "values",
                    "nodes",
                    "scratch",
                    "construction_limits",
                    "evaluation_limits",
                    "bit",
                    "world",
                    "m",
                    "j",
                    "error",
                    "e",
                    "refusal",
                    "ba",
                    "p",
                    "s",
                ],
                &['¬'],
            )
            .map_err(|error| invalid(error.reason, format!("caller {name}: {}", error.detail)))?;
            if block
                .attributes
                .iter()
                .any(|attribute| !plain_attribute(attribute))
            {
                return Err(invalid(Reason::Shape, "unexpected local caller attribute"));
            }
            caller.push_str(block.original);
            caller.push_str("\n\n");
        }
    }
    caller.push_str("end issy_lifecycle\n");
    bounded(&caller)?;
    bounded(&correspondence)?;
    Ok(PreparedCaller {
        bounds,
        caller,
        correspondence,
        identities,
    })
}
