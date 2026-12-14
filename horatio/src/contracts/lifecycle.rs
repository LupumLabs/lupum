//! Lifecycle outcome contexts: one Isar statement about the returned `Decision`.
//!
//! The admitted document is one Charon extraction of the lifecycle `protocol`
//! module from one subject function. It holds that function, its linked
//! predicate, and exactly the declarations of `Slot`, `Decision` and
//! `core::option::Option`. Inspection does not establish the statement's truth.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use serde::Serialize;
use serde_json::{Value, json};

use super::{
    MAX_PARAMETERS, Nodes, Observation, SignatureRole, array, function_kind, isar,
    linked_predicate, refused,
};
use crate::{FunctionId, LlbcDocument, Refusal, parse_exact};

/// Checker profile of an admitted lifecycle outcome context.
pub const PROFILE: &str = "lifecycle-outcome-v1";
const CRATE: &str = "issy_lifecycle";

/// Kind of one entry observation, in source parameter order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Entry {
    /// A Boolean value.
    Bool,
    /// An unsigned 32-bit value.
    U32,
    /// A value of `issy_lifecycle::protocol::Slot`.
    Slot,
    /// A value of `core::option::Option<u32>`.
    Option,
}

/// A linked predicate over entry values and the returned `Decision`.
///
/// IDs are local to `document()`. No execution, refinement or ownership theorem
/// follows from this context.
pub struct OutcomeContract<'a> {
    input: LlbcDocument<'a>,
    subject: FunctionId,
    predicate: FunctionId,
    entries: Vec<Entry>,
    statement: isar::Annotation,
}

impl std::fmt::Debug for OutcomeContract<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OutcomeContract")
            .field("input", &self.input)
            .field("subject", &self.subject)
            .field("predicate", &self.predicate)
            .field("entries", &self.entries)
            .field("isar_statement_bytes", &self.statement.text.len())
            .finish()
    }
}

impl<'a> OutcomeContract<'a> {
    /// Exact, unmodified input defining both declaration IDs.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Source function selected by its resolved path.
    pub const fn subject(&self) -> FunctionId {
        self.subject
    }

    /// Predicate linked by Charon's reciprocal specification metadata.
    pub const fn predicate(&self) -> FunctionId {
        self.predicate
    }

    /// Kinds of the entry observations, in source parameter order.
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Predicate arguments: every entry value, then the returned `Decision`.
    pub fn observations(&self) -> Vec<Observation> {
        (0..self.entries.len())
            .map(Observation::Entry)
            .chain([Observation::Returned])
            .collect()
    }

    /// Isar source carried by the linked predicate, not a proven proposition.
    pub fn isar_statement(&self) -> &str {
        &self.statement.text
    }

    /// Literal byte range in the compiler-normalized source file, when available.
    pub fn isar_source_range(&self) -> Option<Range<usize>> {
        self.statement.source_range.clone()
    }
}

/// Resolved declaration slots of the three admitted types.
struct Declarations {
    slot: u64,
    option: u64,
    decision: u64,
}

/// Admits one lifecycle outcome contract.
///
/// The subject is a local, safe, transparent, monomorphic function without
/// references. It has one to eight inputs of kind [`Entry`] and returns
/// `issy_lifecycle::protocol::Decision`. The predicate takes the entries and the
/// returned value, returns Bool, and carries exactly one Isar statement. The
/// document holds no other function, global, trait or implementation.
///
/// # Errors
/// Refuses other schemas, inventories, declarations, signatures, links and
/// metadata, and exhausted traversal bounds.
pub fn outcome_contract<'a>(
    input: LlbcDocument<'a>,
    path: &[&str],
) -> Result<OutcomeContract<'a>, Refusal> {
    if path.is_empty()
        || path.len() > 128
        || path.iter().any(|part| part.is_empty() || part.len() > 1024)
    {
        return Err(refused("invalid source path"));
    }
    let document = parse_exact(input.as_str())?;
    if document.get("charon_version") != Some(&json!("0.1.232"))
        || document.get("has_errors") != Some(&json!(false))
        || document.pointer("/translated/options/preset") != Some(&json!("Aeneas"))
        || document.pointer("/translated/crate_name") != Some(&json!(CRATE))
    {
        return Err(refused(
            "unsupported compiler schema, preset, crate, or extraction errors",
        ));
    }
    for key in ["global_decls", "trait_decls", "trait_impls"] {
        if !array(&document, &format!("/translated/{key}"))?.is_empty() {
            return Err(refused(
                "lifecycle outcome documents hold no globals, traits or implementations",
            ));
        }
    }
    let functions = array(&document, "/translated/fun_decls")?;
    let mut declarations = BTreeMap::new();
    for (index, function) in functions.iter().enumerate() {
        if function.get("def_id").and_then(Value::as_u64) != Some(index as u64) {
            return Err(refused(
                "function identifier differs from its declaration slot",
            ));
        }
        let _ = declarations.insert(index as u64, function);
    }
    if declarations.len() != 2 {
        return Err(refused(
            "a lifecycle outcome document holds exactly the subject and its predicate",
        ));
    }
    let expected_name = json!(
        path.iter()
            .map(|part| json!({"Ident":[part,0]}))
            .collect::<Vec<_>>()
    );
    let selected: Vec<_> = declarations
        .iter()
        .filter(|(_, function)| function.pointer("/item_meta/name") == Some(&expected_name))
        .collect();
    let [(subject_id, subject)] = selected.as_slice() else {
        return Err(refused("source path is missing or ambiguous"));
    };
    let (subject_id, subject) = (**subject_id, **subject);
    let predicate_id = linked_predicate(&declarations, subject_id, subject)?;
    let predicate = declarations[&predicate_id];
    let nodes = Nodes::new(&document)?;
    let types = resolve(&nodes)?;
    let (inputs, returned) = signature(subject, SignatureRole::Subject, &nodes, &types)?;
    if returned != Kind::Decision {
        return Err(refused("the subject must return the lifecycle Decision"));
    }
    let entries = inputs
        .iter()
        .map(|kind| match kind {
            Kind::Entry(entry) => Ok(*entry),
            Kind::Decision => Err(refused("a Decision is not an entry observation")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if entries.is_empty() || entries.len() > MAX_PARAMETERS {
        return Err(refused("source parameter bound exceeded"));
    }
    let (arguments, verdict) = signature(predicate, SignatureRole::Predicate, &nodes, &types)?;
    let mut expected = inputs;
    expected.push(Kind::Decision);
    if verdict != Kind::Entry(Entry::Bool) || arguments != expected {
        return Err(refused(
            "predicate does not match the entry and returned observations",
        ));
    }
    let statement = isar::statement(&declarations, predicate_id, &BTreeSet::new())?
        .ok_or_else(|| refused("a lifecycle outcome contract requires an Isar statement"))?;
    Ok(OutcomeContract {
        input,
        subject: FunctionId(subject_id),
        predicate: FunctionId(predicate_id),
        entries,
        statement,
    })
}

/// Observation kinds of this profile, after declaration resolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Entry(Entry),
    Decision,
}

/// Parameter and return kinds, checked against the body's argument locals.
fn signature(
    function: &Value,
    role: SignatureRole,
    nodes: &Nodes<'_>,
    types: &Declarations,
) -> Result<(Vec<Kind>, Kind), Refusal> {
    function_kind(function, role)?;
    if !array(function, "/generics/regions")?.is_empty() {
        return Err(refused("lifecycle outcome signatures have no lifetimes"));
    }
    let inputs = array(function, "/signature/inputs")?
        .iter()
        .map(|ty| kind(nodes, types, ty))
        .collect::<Result<Vec<_>, _>>()?;
    let returned = kind(
        nodes,
        types,
        function
            .pointer("/signature/output")
            .ok_or_else(|| refused("missing return type"))?,
    )?;
    let body = function
        .pointer("/body/Structured")
        .ok_or_else(|| refused("missing structured body"))?;
    if body.pointer("/locals/arg_count").and_then(Value::as_u64) != Some(inputs.len() as u64) {
        return Err(refused("body parameter count differs from signature"));
    }
    let locals = array(body, "/locals/locals")?;
    if locals.len() <= inputs.len() {
        return Err(refused("missing body parameter locals"));
    }
    for (index, local) in locals.iter().take(inputs.len() + 1).enumerate() {
        let expected = if index == 0 {
            returned
        } else {
            inputs[index - 1]
        };
        let ty = local
            .get("ty")
            .ok_or_else(|| refused("missing local type"))?;
        if local.get("index").and_then(Value::as_u64) != Some(index as u64)
            || kind(nodes, types, ty)? != expected
        {
            return Err(refused(
                "body parameter identity or type differs from signature",
            ));
        }
    }
    Ok((inputs, returned))
}

fn kind(nodes: &Nodes<'_>, types: &Declarations, value: &Value) -> Result<Kind, Refusal> {
    let value = nodes.resolve(value)?;
    if let Ok(scalar) = Nodes::scalar(value) {
        return Ok(Kind::Entry(match scalar {
            super::Scalar::Bool => Entry::Bool,
            super::Scalar::U32 => Entry::U32,
        }));
    }
    let adt = value
        .get("Adt")
        .filter(|_| value.as_object().is_some_and(|map| map.len() == 1))
        .ok_or_else(|| refused("unsupported lifecycle observation type"))?;
    let id = adt
        .pointer("/id/Adt")
        .and_then(Value::as_u64)
        .ok_or_else(|| refused("unsupported lifecycle observation type"))?;
    let generics = &adt["generics"];
    let arguments = array(generics, "/types")?;
    if adt.as_object().is_none_or(|map| map.len() != 2)
        || adt["id"] != json!({"Adt": id})
        || generics.as_object().is_none_or(|map| map.len() != 4)
        || ["regions", "const_generics", "trait_refs"]
            .iter()
            .any(|key| generics[*key] != json!([]))
    {
        return Err(refused("unsupported lifecycle type application"));
    }
    match arguments.as_slice() {
        [] if id == types.slot => Ok(Kind::Entry(Entry::Slot)),
        [] if id == types.decision => Ok(Kind::Decision),
        [payload]
            if id == types.option
                && Nodes::scalar(nodes.resolve(payload)?).ok() == Some(super::Scalar::U32) =>
        {
            Ok(Kind::Entry(Entry::Option))
        }
        _ => Err(refused("unsupported lifecycle type application")),
    }
}

/// Resolves exactly three type declarations; any other declaration is refused.
fn resolve(nodes: &Nodes<'_>) -> Result<Declarations, Refusal> {
    let declarations = array(nodes.document, "/translated/type_decls")?;
    let mut slot = None;
    let mut option = None;
    let mut decision = None;
    for (index, declaration) in declarations.iter().enumerate() {
        let id = index as u64;
        if declaration["def_id"] != json!(id) {
            return Err(refused("type identifier differs from its declaration slot"));
        }
        let name = declaration
            .pointer("/item_meta/name")
            .ok_or_else(|| refused("missing type name"))?;
        let local = |item: &str| json!([{"Ident": [CRATE, 0]}, {"Ident": ["protocol", 0]}, {"Ident": [item, 0]}]);
        let target = if *name == local("Slot") {
            enumeration(nodes, declaration, &SLOT)?;
            &mut slot
        } else if *name == local("Decision") {
            enumeration(nodes, declaration, &DECISION)?;
            &mut decision
        } else if *name
            == json!([{"Ident": ["core", 0]}, {"Ident": ["option", 0]}, {"Ident": ["Option", 0]}])
        {
            standard_option(nodes, declaration)?;
            &mut option
        } else {
            return Err(refused("unexpected type declaration"));
        };
        if target.replace(id).is_some() {
            return Err(refused("duplicate type declaration"));
        }
    }
    match (slot, option, decision) {
        (Some(slot), Some(option), Some(decision)) => Ok(Declarations {
            slot,
            option,
            decision,
        }),
        _ => Err(refused("missing Slot, Decision or Option declaration")),
    }
}

/// Variant names and whether each carries one `u32` payload, in declaration order.
const SLOT: [(&str, bool); 4] = [
    ("Free", true),
    ("Active", true),
    ("Retiring", true),
    ("Exhausted", false),
];
const DECISION: [(&str, bool); 3] = [("Stale", false), ("NeedsOwner", false), ("Ready", false)];

fn enumeration(
    nodes: &Nodes<'_>,
    declaration: &Value,
    expected: &[(&str, bool)],
) -> Result<(), Refusal> {
    if declaration.pointer("/item_meta/is_local") != Some(&json!(true))
        || declaration.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
        || declaration["src"] != "TopLevel"
        || declaration["generics"] != empty_generics()
        || declaration["kind"]
            .as_object()
            .is_none_or(|map| map.len() != 1)
    {
        return Err(refused("lifecycle type is not a local monomorphic enum"));
    }
    let variants = array(declaration, "/kind/Enum")?;
    if variants.len() != expected.len() {
        return Err(refused("unexpected lifecycle variants"));
    }
    for (index, (variant, (name, payload))) in variants.iter().zip(expected).enumerate() {
        let fields = array(variant, "/fields")?;
        let fields_match = match fields.as_slice() {
            [] => !payload,
            [field] => {
                *payload
                    && field["name"] == Value::Null
                    && Nodes::scalar(nodes.resolve(&field["ty"])?).ok() == Some(super::Scalar::U32)
            }
            _ => false,
        };
        if variant["id"] != json!(index)
            || variant["name"] != *name
            || variant["discriminant"]
                != json!({"Scalar": {"Signed": ["Isize", index.to_string()]}})
            || !fields_match
        {
            return Err(refused(
                "unexpected lifecycle variant, payload or discriminant",
            ));
        }
    }
    Ok(())
}

fn standard_option(nodes: &Nodes<'_>, declaration: &Value) -> Result<(), Refusal> {
    if declaration.pointer("/item_meta/is_local") != Some(&json!(false))
        || declaration.pointer("/item_meta/opacity") != Some(&json!("Foreign"))
        || declaration.pointer("/item_meta/diagnostic_item") != Some(&json!("Option"))
        || declaration.pointer("/item_meta/lang_item") != Some(&json!("Option"))
        || declaration["src"] != "TopLevel"
        || declaration["generics"]
            != json!({
            "regions": [], "types": [{"index": 0, "name": "T", "variance": "Covariant"}],
            "const_generics": [], "trait_clauses": [], "regions_outlive": [],
            "types_outlive": [], "trait_type_constraints": []})
        || declaration["kind"]
            .as_object()
            .is_none_or(|map| map.len() != 1)
    {
        return Err(refused(
            "entry option is not the standard Option declaration",
        ));
    }
    let variants = array(declaration, "/kind/Enum")?;
    let [none, some] = variants.as_slice() else {
        return Err(refused("unexpected Option variants"));
    };
    let payload = array(some, "/fields")?;
    if none["id"] != json!(0)
        || none["name"] != "None"
        || none["discriminant"] != json!({"Scalar": {"Signed": ["Isize", "0"]}})
        || !array(none, "/fields")?.is_empty()
        || some["id"] != json!(1)
        || some["name"] != "Some"
        || some["discriminant"] != json!({"Scalar": {"Signed": ["Isize", "1"]}})
        || payload.len() != 1
        || payload[0]["name"] != Value::Null
        || nodes.resolve(&payload[0]["ty"])? != &json!({"TypeVar": {"Free": 0}})
    {
        return Err(refused("unexpected Option payload or discriminant"));
    }
    Ok(())
}

fn empty_generics() -> Value {
    json!({"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
        "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []})
}
