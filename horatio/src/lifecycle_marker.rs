//! Value-model preparation for the experimental lifecycle's invariant marker.
//!
//! Only phantom arguments change. Rust retains its lifetime brand; the resulting
//! region-erased Lean values carry no native construction or ownership authority.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use crate::{LlbcDocument, Refusal, graph::has_name, parse_exact};

const MAX_NODES: usize = 16_384;
const MAX_VISITS: usize = 1_000_000;
const MAX_ARROWS: usize = 64;

/// LLBC admitted by the lifecycle marker profile, with its transformation census.
pub struct Prepared {
    llbc: String,
    arrows: usize,
}

impl std::fmt::Debug for Prepared {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Prepared")
            .field("bytes", &self.llbc.len())
            .field("arrows", &self.arrows)
            .finish()
    }
}

impl Prepared {
    /// Serialized output. This is not a native correspondence certificate.
    pub fn as_str(&self) -> &str {
        &self.llbc
    }

    /// Number of distinct erased phantom function types.
    pub const fn arrows(&self) -> usize {
        self.arrows
    }
}

fn refused(detail: &'static str) -> Refusal {
    Refusal::LifecycleMarker(detail)
}

#[derive(Default)]
struct Census<'a> {
    definitions: BTreeMap<u64, &'a Value>,
    references: BTreeSet<u64>,
    visits: usize,
}

impl<'a> Census<'a> {
    fn collect(&mut self, value: &'a Value) -> Result<(), Refusal> {
        self.visits += 1;
        if self.visits > MAX_VISITS {
            return Err(refused("graph visit bound exceeded"));
        }
        match value {
            Value::Object(map) => {
                if map.contains_key("HashConsedValue") {
                    let parts = array(&map["HashConsedValue"])?;
                    if map.len() != 1 || parts.len() != 2 {
                        return Err(refused("invalid hash-cons definition"));
                    }
                    let id = number(&parts[0])?;
                    if self.definitions.insert(id, &parts[1]).is_some()
                        || self.definitions.len() > MAX_NODES
                    {
                        return Err(refused("duplicate or excessive hash-cons definitions"));
                    }
                } else if let Some(id) = map.get("Deduplicated") {
                    if map.len() != 1 {
                        return Err(refused("invalid hash-cons reference"));
                    }
                    self.references.insert(number(id)?);
                }
                for child in map.values() {
                    self.collect(child)?;
                }
            }
            Value::Array(items) => {
                for child in items {
                    self.collect(child)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn closed(&self) -> Result<(), Refusal> {
        if self
            .references
            .iter()
            .any(|id| !self.definitions.contains_key(id))
        {
            return Err(refused("dangling hash-cons reference"));
        }
        Ok(())
    }

    fn resolve(&self, node: &Value) -> Result<&'a Value, Refusal> {
        self.definitions
            .get(&node_id(node)?)
            .copied()
            .ok_or_else(|| refused("missing type definition"))
    }
}

fn number(value: &Value) -> Result<u64, Refusal> {
    value
        .as_u64()
        .ok_or_else(|| refused("expected numeric identifier"))
}

fn array(value: &Value) -> Result<&[Value], Refusal> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| refused("expected array"))
}

fn node_id(node: &Value) -> Result<u64, Refusal> {
    node.pointer("/HashConsedValue/0")
        .or_else(|| node.get("Deduplicated"))
        .ok_or_else(|| refused("expected hash-cons node"))
        .and_then(number)
}

fn unit() -> Value {
    json!({"Adt": {"id": "Tuple", "generics": {
        "regions": [], "types": [], "const_generics": [], "trait_refs": []
    }}})
}

fn marker_argument(value: &Value, marker: u64) -> Option<&Value> {
    let adt = value.get("Adt")?;
    let types = adt.pointer("/generics/types")?.as_array()?;
    (adt == &json!({"id": {"Adt": marker}, "generics": {
        "regions": [], "types": types, "const_generics": [], "trait_refs": []
    }}) && value.as_object()?.len() == 1
        && types.len() == 1)
        .then(|| &types[0])
}

fn shared_unit_region<'a>(node: &Value, census: &'a Census<'a>) -> Result<&'a Value, Refusal> {
    let value = census.resolve(node)?;
    let fields = array(&value["Ref"])?;
    if fields.len() != 3
        || value.as_object().is_none_or(|map| map.len() != 1)
        || fields[2] != "Shared"
        || census.resolve(&fields[1])? != &unit()
    {
        return Err(refused("expected shared unit reference"));
    }
    Ok(&fields[0])
}

fn arrow(value: &Value, census: &Census<'_>) -> Result<(), Refusal> {
    let signature = &value["FnPtr"]["skip_binder"];
    let inputs = array(&signature["inputs"])?;
    if inputs.len() != 1
        || value
            != &json!({"FnPtr": {"regions": [], "skip_binder": {
                "is_unsafe": false, "abi": "Rust", "is_variadic": false,
                "inputs": inputs, "output": signature["output"]
            }}})
    {
        return Err(refused("expected safe nonvariadic Rust unary marker"));
    }
    let input = shared_unit_region(&inputs[0], census)?;
    let output = shared_unit_region(&signature["output"], census)?;
    // Body regions are inference identities, not the declaration's binder.
    if !((input == &json!({"Var": {"Free": 0}}) && input == output)
        || (input.as_object().is_some_and(|map| map.len() == 1)
            && output.as_object().is_some_and(|map| map.len() == 1)
            && input["Body"].is_u64()
            && output["Body"].is_u64()))
    {
        return Err(refused("unexpected marker region shape"));
    }
    Ok(())
}

fn guard_uses(value: &Value, marker: u64, arrows: &BTreeSet<u64>) -> Result<(), Refusal> {
    if node_id(value).is_ok_and(|id| arrows.contains(&id)) {
        return Err(refused("arrow used outside a phantom argument"));
    }
    if let Some(argument) = marker_argument(value, marker) {
        if !node_id(argument).is_ok_and(|id| arrows.contains(&id)) {
            return Err(refused("unexpected phantom argument"));
        }
        return Ok(());
    }
    match value {
        Value::Object(map) => {
            for child in map.values() {
                guard_uses(child, marker, arrows)?;
            }
        }
        Value::Array(items) => {
            for child in items {
                guard_uses(child, marker, arrows)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn declaration<'a>(declarations: &'a [Value], path: &[&str]) -> Result<&'a Value, Refusal> {
    let mut matches = declarations.iter().filter(|item| has_name(item, path));
    let item = matches
        .next()
        .ok_or_else(|| refused("missing nominal declaration"))?;
    if matches.next().is_some() {
        return Err(refused("duplicate nominal declaration"));
    }
    Ok(item)
}

fn check_wrapper(
    value: &Value,
    fields: &[&str],
    marker: u64,
    census: &Census<'_>,
) -> Result<(), Refusal> {
    if value.pointer("/item_meta/is_local") != Some(&json!(true))
        || value.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
        || value.pointer("/generics/regions")
            != Some(&json!([
                {"index": 0, "name": "'id", "variance": "Invariant", "mutability": "Shared"}
            ]))
    {
        return Err(refused("wrapper must retain its native invariant region"));
    }
    let actual = array(&value["kind"]["Struct"])?;
    if actual.len() != fields.len()
        || actual.iter().zip(fields).any(|(field, expected)| {
            field["name"] != *expected || field.pointer("/attr_info/public") != Some(&json!(false))
        })
    {
        return Err(refused("unexpected private wrapper fields"));
    }
    let brand = census.resolve(&actual.last().ok_or_else(|| refused("missing brand"))?["ty"])?;
    let argument =
        marker_argument(brand, marker).ok_or_else(|| refused("missing marker application"))?;
    let signature = census.resolve(argument)?;
    arrow(signature, census)?;
    if shared_unit_region(&signature["FnPtr"]["skip_binder"]["inputs"][0], census)?
        != &json!({"Var": {"Free": 0}})
    {
        return Err(refused("wrapper marker must use its invariant region"));
    }
    Ok(())
}

fn replace(value: &mut Value, arrows: &BTreeSet<u64>, unit_id: u64, install: &mut bool) {
    if node_id(value).is_ok_and(|id| arrows.contains(&id)) {
        *value = if *install {
            *install = false;
            json!({"HashConsedValue": [unit_id, unit()]})
        } else {
            json!({"Deduplicated": unit_id})
        };
        return;
    }
    match value {
        Value::Object(map) => {
            for child in map.values_mut() {
                replace(child, arrows, unit_id, install);
            }
        }
        Value::Array(items) => {
            for child in items {
                replace(child, arrows, unit_id, install);
            }
        }
        _ => {}
    }
}

enum Profile {
    Lifecycle,
    DependentWriter,
}

fn check_dependent_writer(
    document: &Value,
    declarations: &[Value],
    marker: u64,
    census: &Census<'_>,
) -> Result<(), Refusal> {
    if document.pointer("/translated/crate_name") != Some(&json!("dependent_writer")) {
        return Err(refused("expected dependent writer crate"));
    }
    for declaration in declarations {
        if declaration.pointer("/item_meta/name/0/Ident/0") == Some(&json!("dependent_writer"))
            && declaration.pointer("/item_meta/name/1/Ident/0") == Some(&json!("runtime"))
            && !has_name(declaration, &["dependent_writer", "runtime", "Retiring"])
        {
            return Err(refused("unexpected dependent writer runtime wrapper"));
        }
    }
    let retiring = declaration(declarations, &["dependent_writer", "runtime", "Retiring"])?;
    check_wrapper(
        retiring,
        &["incarnation", "state", "release", "brand"],
        marker,
        census,
    )?;
    if retiring["generics"]
        != json!({
            "regions": [{"index": 0, "name": "'id", "variance": "Invariant", "mutability": "Shared"}],
            "types": [{"index": 0, "name": "S", "variance": "Covariant"},
                {"index": 1, "name": "X", "variance": "Covariant"}],
            "const_generics": [], "trait_clauses": [], "regions_outlive": [],
            "types_outlive": [], "trait_type_constraints": []
        })
    {
        return Err(refused("unexpected dependent writer Retiring parameters"));
    }
    let fields = array(&retiring["kind"]["Struct"])?;
    for (field, expected) in fields.iter().zip([
        json!({"Literal": {"UInt": "U32"}}),
        json!({"TypeVar": {"Free": 0}}),
        json!({"TypeVar": {"Free": 1}}),
    ]) {
        if census.resolve(&field["ty"])? != &expected {
            return Err(refused("unexpected dependent writer Retiring field type"));
        }
    }
    Ok(())
}

fn prepare_profile(input: LlbcDocument<'_>, profile: Profile) -> Result<Prepared, Refusal> {
    let mut document = parse_exact(input.as_str())?;
    let mut census = Census::default();
    census.collect(&document)?;
    census.closed()?;
    if document["has_errors"] != false
        || document.pointer("/translated/options/preset") != Some(&json!("Aeneas"))
        || document.pointer("/translated/options/monomorphize_mut") != Some(&json!("ExceptTypes"))
    {
        return Err(refused("expected specialized Aeneas lifecycle profile"));
    }
    let declarations = array(&document["translated"]["type_decls"])?;
    for (index, declaration) in declarations.iter().enumerate() {
        if !declaration.is_null() && declaration["def_id"].as_u64() != Some(index as u64) {
            return Err(refused(
                "declaration identifier differs from its table slot",
            ));
        }
    }
    let phantom = declaration(declarations, &["core", "marker", "PhantomData"])?;
    if phantom["kind"] != json!({"Struct": []})
        || phantom.pointer("/item_meta/is_local") != Some(&json!(false))
        || phantom.pointer("/item_meta/lang_item") != Some(&json!("PhantomData"))
        || phantom["generics"]
            != json!({"regions": [],
            "types": [{"index": 0, "name": "T", "variance": "Covariant"}],
            "const_generics": [], "trait_clauses": [], "regions_outlive": [],
            "types_outlive": [], "trait_type_constraints": []})
    {
        return Err(refused("unexpected core PhantomData declaration"));
    }
    let marker = number(&phantom["def_id"])?;
    match profile {
        Profile::Lifecycle => {
            for (name, fields) in [
                ("Runtime", &["slot", "queued", "brand"][..]),
                (
                    "Retiring",
                    &["incarnation", "state", "release", "brand"][..],
                ),
            ] {
                check_wrapper(
                    declaration(declarations, &["issy_lifecycle", "runtime", name])?,
                    fields,
                    marker,
                    &census,
                )?;
            }
        }
        Profile::DependentWriter => {
            check_dependent_writer(&document, declarations, marker, &census)?
        }
    }
    let mut arrows = BTreeSet::new();
    let mut unit_id = None;
    for (&id, value) in &census.definitions {
        if value.get("FnPtr").is_some() {
            arrow(value, &census)?;
            arrows.insert(id);
        }
        if *value == &unit() && unit_id.replace(id).is_some() {
            return Err(refused("multiple unit definitions"));
        }
    }
    if arrows.is_empty() || arrows.len() > MAX_ARROWS {
        return Err(refused("arrow census out of bounds"));
    }
    let unit_id = unit_id.ok_or_else(|| refused("missing unit definition"))?;
    guard_uses(&document, marker, &arrows)?;
    // All definitions nested in an erased arrow must disappear without escaping.
    let mut removed = BTreeSet::new();
    for id in &arrows {
        let mut nested = Census::default();
        nested.collect(census.definitions[id])?;
        removed.extend(nested.definitions.keys().copied());
    }
    let mut install = removed.contains(&unit_id);
    drop(census);
    replace(&mut document, &arrows, unit_id, &mut install);
    let mut after = Census::default();
    after.collect(&document)?;
    after.closed()?;
    if install
        || after
            .definitions
            .values()
            .any(|value| value.get("FnPtr").is_some())
    {
        return Err(refused("marker erasure postcondition failed"));
    }
    let llbc = serde_json::to_string(&document).map_err(|e| Refusal::Document(e.to_string()))?;
    Ok(Prepared {
        llbc,
        arrows: arrows.len(),
    })
}

/// Erases only admitted phantom function arguments to unit in the LLBC copy.
///
/// Requires the specialized lifecycle profile and a closed, uniquely defined
/// hash-cons graph. Region metadata and native source text remain unchanged.
///
/// # Errors
/// Refuses unknown marker shapes, escaped arrow uses and dangling graph nodes.
pub fn prepare(input: LlbcDocument<'_>) -> Result<Prepared, Refusal> {
    prepare_profile(input, Profile::Lifecycle)
}

/// Prepares the canonical Retiring marker in a dependent-writer LLBC copy.
///
/// This sealed profile admits only the writer crate's exact Retiring fields and
/// parameters. The same phantom-only erasure preserves native source and regions;
/// it supplies no native ownership or source-to-LLBC correspondence certificate.
///
/// # Errors
/// Refuses another crate or runtime wrapper, altered Retiring shape, non-marker
/// or escaping arrows, and every graph or marker refusal of the lifecycle profile.
pub fn prepare_dependent_writer(input: LlbcDocument<'_>) -> Result<Prepared, Refusal> {
    prepare_profile(input, Profile::DependentWriter)
}
