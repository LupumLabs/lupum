//! Closed source-route evidence for `dependent_writer::write_from_retiring`.
//!
//! The complete caller is matched, including every cleanup arm. Coordinates are
//! normalized injectively; original types, regions and syntax remain in the
//! context. This is a syntactic contact, not a native execution or custody proof.

use std::collections::BTreeMap;
use std::fmt;

use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{
    Error, MAX_DEPTH, MAX_ITEMS, MAX_LOCALS, MAX_VISITS, Nodes, Reason, Result, array, fields,
    index, select, tag,
};
use crate::{LlbcDocument, parse_exact};

const PROFILE: &str = include_str!("writer_route_profile.json");
const PROFILE_SHA256: &str = "6d66ae2d9563682ed3dba3845bd163616c68a8745c3faa01532b4087876932ef";

/// Current source buffers required by the nominal accessor and writer contact.
pub const SOURCE_PATHS: [&str; 4] = [
    "proofs/MinervaExtract/DependentPayload/writer.rs",
    "proofs/Issy/lifecycle/runtime.rs",
    "proofs/Issy/lifecycle/release/borrowed.rs",
    "proofs/Issy/lifecycle/release/borrowed/field.rs",
];

const FILE_NAMES: [&str; 4] = [
    "DependentPayload/writer.rs",
    "DependentPayload/../../Issy/lifecycle/runtime.rs",
    "DependentPayload/../../Issy/lifecycle/release/borrowed.rs",
    "DependentPayload/../../Issy/lifecycle/release/borrowed/field.rs",
];

// Role ordinals are profile coordinates, never compiler declaration IDs.
const TYPE_PATHS: [&[&str]; 9] = [
    &["dependent_writer", "Produced"],
    &["dependent_writer", "collection", "Input"],
    &["core", "result", "Result"],
    &["dependent_writer", "continuation", "Error"],
    &["dependent_writer", "release", "borrowed", "Borrowed"],
    &[
        "dependent_writer",
        "release",
        "borrowed",
        "field",
        "WriteOnce",
    ],
    &["dependent_writer", "runtime", "Retiring"],
    &["dependent_writer", "WriteOutcome"],
    &["dependent_writer", "Packet"],
];

/// An exact current UTF-8 source buffer; no filesystem access occurs here.
#[derive(Clone, Copy)]
pub struct SourceBinding<'a> {
    /// One of [`SOURCE_PATHS`].
    pub path: &'a str,
    /// Bytes which must equal the compiler artifact's embedded source.
    pub contents: &'a str,
}

/// Private-constructor evidence coupled to the exact unmodified input.
///
/// The retained accessor remains an explicitly named opaque summary. The
/// context neither solves regions nor interprets conditional drops or unwinding.
#[derive(Serialize)]
pub struct WriterRouteContext<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    profile: &'static str,
    document_sha256: String,
    source_contacts: Vec<Value>,
    opaque_accessor_summary: Value,
    declarations: Vec<Value>,
    functions: Vec<Value>,
    destructor_implementations: Vec<Value>,
    destructor_traits: Vec<Value>,
    caller: Value,
    route: Value,
    renaming: Value,
    #[serde(skip)]
    lean: String,
}

impl fmt::Debug for WriterRouteContext<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WriterRouteContext")
            .field("profile", &self.profile)
            .field("caller", &self.caller["def_id"])
            .finish_non_exhaustive()
    }
}

impl<'a> WriterRouteContext<'a> {
    /// Exact original input whose complete reviewed caller was checked.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Source-coordinate route. Complete typed operands and cleanup trees remain
    /// in this context's serialized caller and function declarations.
    pub const fn evidence(&self) -> &Value {
        &self.route
    }

    /// A closed Lean certificate over the observed source coordinates.
    ///
    /// Only checked natural numbers and the sealed profile digest enter code.
    /// Decoding, source contact and digest computation remain trust boundaries.
    pub fn lean_certificate(&self) -> String {
        self.lean.clone()
    }
}

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn canonical(value: &Value) -> Result<Vec<u8>> {
    fn sorted(value: &Value) -> Value {
        match value {
            Value::Object(map) => {
                let mut map: serde_json::Map<String, Value> =
                    map.iter().map(|(k, v)| (k.clone(), sorted(v))).collect();
                serde_json::Map::sort_keys(&mut map);
                Value::Object(map)
            }
            Value::Array(xs) => Value::Array(xs.iter().map(sorted).collect()),
            value => value.clone(),
        }
    }
    serde_json::to_vec(&sorted(value)).map_err(|_| Reason::Encoding)
}

fn table<'a>(translated: &'a Value, name: &str) -> Result<&'a [Value]> {
    let values = array(&translated[name])?;
    if values.len() > MAX_ITEMS {
        return Err(Reason::Limit);
    }
    for (slot, value) in values.iter().enumerate() {
        if !value.is_null() && index(&value["def_id"])? != slot {
            return Err(Reason::Declaration);
        }
    }
    Ok(values)
}

fn method<'a>(table: &'a [Value], module: &[&str], name: &str, owner: usize) -> Result<&'a Value> {
    let mut found = None;
    for declaration in table.iter().filter(|d| !d.is_null()) {
        let actual = array(&declaration["item_meta"]["name"])?;
        if actual.len() != module.len() + 2
            || !actual
                .iter()
                .zip(module)
                .all(|(a, b)| a == &json!({"Ident":[b,0]}))
            || actual.last() != Some(&json!({"Ident":[name,0]}))
            || actual[module.len()]["Impl"]["Ty"]["skip_binder"]["Adt"]["id"]
                != json!({"Adt":owner})
        {
            continue;
        }
        if found.replace(declaration).is_some() {
            return Err(Reason::Declaration);
        }
    }
    found.ok_or(Reason::Declaration)
}

fn drop_method<'a>(table: &'a [Value], path: &[&str]) -> Result<&'a Value> {
    let mut found = None;
    for declaration in table.iter().filter(|d| !d.is_null()) {
        let name = array(&declaration["item_meta"]["name"])?;
        if name.len() == path.len() + 2
            && name
                .iter()
                .zip(path)
                .all(|(a, b)| a == &json!({"Ident":[b,0]}))
            && name.last() == Some(&json!({"Ident":["drop_glue",0]}))
            && name[path.len()]["Impl"]["Trait"].is_u64()
            && found.replace(declaration).is_some()
        {
            return Err(Reason::Declaration);
        }
    }
    found.ok_or(Reason::Declaration)
}

fn specialized_drop<'a>(functions: &'a [Value], base: &Value) -> Result<&'a Value> {
    let name = array(&base["item_meta"]["name"])?;
    let mut found = None;
    for function in functions.iter().filter(|f| !f.is_null()) {
        let candidate = array(&function["item_meta"]["name"])?;
        if candidate.len() == name.len() + 1
            && candidate[..name.len()] == *name
            && candidate
                .last()
                .is_some_and(|n| n.get("Instantiated").is_some())
            && found.replace(function).is_some()
        {
            return Err(Reason::Declaration);
        }
    }
    found.ok_or(Reason::Declaration)
}

// Collect the exact generic and specialized destructor linkage. Full source,
// binder and instantiation syntax is subsequently compared to the sealed graph;
// this is deliberately not a general trait-substitution implementation.
fn destructor_closure(functions: &[Value], translated: &Value) -> Result<(Vec<Value>, Vec<Value>)> {
    let implementations = table(translated, "trait_impls")?;
    let traits = table(translated, "trait_decls")?;
    let mut impls = Vec::new();
    let mut declarations = Vec::new();
    for function in functions {
        let ("TraitImpl", source) = tag(&function["src"])? else {
            return Err(Reason::Declaration);
        };
        fields(
            source,
            &["impl_ref", "trait_ref", "item_id", "reuses_default"],
        )?;
        fields(&source["impl_ref"], &["id", "generics"])?;
        fields(&source["trait_ref"], &["id", "generics"])?;
        let implementation = index(&source["impl_ref"]["id"])?;
        let declaration = implementations
            .get(implementation)
            .filter(|v| !v.is_null())
            .ok_or(Reason::Declaration)?;
        let trait_id = index(&source["trait_ref"]["id"])?;
        let trait_decl = traits
            .get(trait_id)
            .filter(|v| !v.is_null())
            .ok_or(Reason::Declaration)?;
        let trait_name = array(&trait_decl["item_meta"]["name"])?;
        let prefix = [
            json!({"Ident":["core",0]}),
            json!({"Ident":["marker",0]}),
            json!({"Ident":["Destruct",0]}),
        ];
        if !(trait_name == prefix
            || (trait_name.len() == 4
                && trait_name[..3] == prefix
                && trait_name[3].get("Instantiated").is_some()))
            || declaration["impl_trait"]["id"] != json!(trait_id)
            || source["item_id"] != json!({"Method":0})
            || source["reuses_default"] != false
        {
            return Err(Reason::Declaration);
        }
        let [method] = array(&declaration["methods"])? else {
            return Err(Reason::Declaration);
        };
        if method["skip_binder"]["id"] != function["def_id"]
            || impls
                .iter()
                .any(|v: &Value| v["def_id"] == json!(implementation))
        {
            return Err(Reason::Declaration);
        }
        impls.push(declaration.clone());
        if !declarations
            .iter()
            .any(|v: &Value| v["def_id"] == json!(trait_id))
        {
            declarations.push(trait_decl.clone());
        }
    }
    Ok((impls, declarations))
}

fn source_name<'a>(item: &Value, files: &'a [Value]) -> Result<&'a Value> {
    let file = index(&item["item_meta"]["span"]["data"]["file_id"])?;
    let found = files.get(file).ok_or(Reason::Declaration)?;
    if index(&found["id"])? != file {
        return Err(Reason::Declaration);
    }
    Ok(&found["name"])
}

fn contacts(files: &[Value], sources: &[SourceBinding<'_>]) -> Result<Vec<Value>> {
    if sources.len() != SOURCE_PATHS.len() {
        return Err(Reason::Declaration);
    }
    let mut result = Vec::new();
    for (path, name) in SOURCE_PATHS.iter().zip(FILE_NAMES) {
        let mut supplied = sources.iter().filter(|s| s.path == *path);
        let supplied = supplied
            .next()
            .filter(|_| supplied.next().is_none())
            .ok_or(Reason::Declaration)?;
        let mut embedded = files.iter().filter(|f| f["name"] == json!({"Local":name}));
        let embedded = embedded
            .next()
            .filter(|_| embedded.next().is_none())
            .ok_or(Reason::Declaration)?;
        if embedded["contents"].as_str() != Some(supplied.contents) {
            return Err(Reason::Declaration);
        }
        result.push(
            json!({"path":path,"file":embedded["id"],"sha256":hash(supplied.contents.as_bytes())}),
        );
    }
    Ok(result)
}

struct Normalize {
    types: BTreeMap<usize, usize>,
    functions: BTreeMap<usize, usize>,
    trait_impls: BTreeMap<usize, usize>,
    trait_declarations: BTreeMap<usize, usize>,
    locals: BTreeMap<usize, usize>,
    statements: BTreeMap<usize, usize>,
    blocks: BTreeMap<usize, usize>,
    regions: BTreeMap<usize, usize>,
    body_regions: usize,
    local_count: usize,
    remaining: usize,
}

impl Normalize {
    fn visit(&mut self, depth: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Reason::Limit)?;
        if depth > MAX_DEPTH {
            return Err(Reason::Limit);
        }
        Ok(())
    }

    // Register scope-local coordinates in semantic statement order. Repeated
    // statement/block identities are invalid; repeated local references are not.
    fn register(&mut self, value: &Value, depth: usize) -> Result<()> {
        self.visit(depth)?;
        match value {
            Value::Object(map) if map.contains_key("statements") => {
                fields(value, &["span", "id", "statements"])?;
                let id = index(&value["id"])?;
                if self.blocks.insert(id, self.blocks.len()).is_some() {
                    return Err(Reason::Encoding);
                }
                for statement in array(&value["statements"])? {
                    fields(statement, &["span", "id", "kind", "comments_before"])?;
                    let id = index(&statement["id"])?;
                    if self.statements.len() >= MAX_ITEMS {
                        return Err(Reason::Limit);
                    }
                    if self.statements.insert(id, self.statements.len()).is_some() {
                        return Err(Reason::Encoding);
                    }
                    if let Some(live) = statement["kind"].get("StorageLive") {
                        let local = index(live)?;
                        if local >= self.local_count {
                            return Err(Reason::Place);
                        }
                        let next = self.locals.len();
                        self.locals.entry(local).or_insert(next);
                    }
                    self.register(&statement["kind"], depth + 1)?;
                }
            }
            Value::Object(map) => {
                let mut keys: Vec<_> = map.keys().collect();
                keys.sort();
                for key in keys {
                    if !["span", "comments", "comments_before"].contains(&key.as_str()) {
                        self.register(&map[key], depth + 1)?;
                    }
                }
            }
            Value::Array(values) => {
                for value in values {
                    self.register(value, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn normalize(&mut self, value: &Value, depth: usize) -> Result<Value> {
        self.visit(depth)?;
        Ok(match value {
            Value::Object(map) => {
                let mut result = serde_json::Map::new();
                let mut keys: Vec<_> = map.keys().collect();
                keys.sort();
                for key in keys {
                    if ["span", "comments", "comments_before"].contains(&key.as_str())
                        || (key == "name" && map.contains_key("index") && map.contains_key("ty"))
                    {
                        continue;
                    }
                    let v = &map[key];
                    let normalized = match key.as_str() {
                        "id" if map.contains_key("statements") => {
                            json!(self.blocks.get(&index(v)?).ok_or(Reason::Encoding)?)
                        }
                        "id" if map.contains_key("comments_before") && map.contains_key("kind") => {
                            json!(self.statements.get(&index(v)?).ok_or(Reason::Encoding)?)
                        }
                        "index" if map.contains_key("ty") && map.contains_key("name") => {
                            json!(self.locals.get(&index(v)?).ok_or(Reason::Place)?)
                        }
                        "Local" | "StorageLive" | "StorageDead" => {
                            json!(self.locals.get(&index(v)?).ok_or(Reason::Place)?)
                        }
                        "Regular" if v.is_u64() => {
                            json!(self.functions.get(&index(v)?).ok_or(Reason::Call)?)
                        }
                        "Body" => {
                            let actual = index(v)?;
                            if actual >= self.body_regions {
                                return Err(Reason::Type);
                            }
                            let next = self.regions.len();
                            json!(*self.regions.entry(actual).or_insert(next))
                        }
                        "Adt" if v.is_u64() => {
                            json!(self.types.get(&index(v)?).ok_or(Reason::Type)?)
                        }
                        "Adt" if v.as_array().is_some_and(|a| a.len() == 2 && a[0].is_u64()) => {
                            let a = array(v)?;
                            json!([
                                self.types.get(&index(&a[0])?).ok_or(Reason::Type)?,
                                self.normalize(&a[1], depth + 1)?
                            ])
                        }
                        "Trait" if v.is_u64() => json!(
                            self.trait_impls
                                .get(&index(v)?)
                                .ok_or(Reason::Declaration)?
                        ),
                        "TraitMethod" => {
                            let [declaration, method] = array(v)? else {
                                return Err(Reason::Declaration);
                            };
                            json!([
                                self.trait_declarations
                                    .get(&index(declaration)?)
                                    .ok_or(Reason::Declaration)?,
                                index(method)?
                            ])
                        }
                        _ => self.normalize(v, depth + 1)?,
                    };
                    result.insert(key.clone(), normalized);
                }
                Value::Object(result)
            }
            Value::Array(xs) => Value::Array(
                xs.iter()
                    .map(|x| self.normalize(x, depth + 1))
                    .collect::<Result<_>>()?,
            ),
            value => value.clone(),
        })
    }

    fn originals(map: &BTreeMap<usize, usize>) -> Vec<usize> {
        let mut pairs: Vec<_> = map.iter().collect();
        pairs.sort_by_key(|(_, role)| **role);
        pairs.into_iter().map(|(actual, _)| *actual).collect()
    }

    fn function_source(&mut self, source: &Value) -> Result<Value> {
        if source == "TopLevel" {
            return Ok(source.clone());
        }
        let mut source = source.clone();
        let implementation = index(&source["TraitImpl"]["impl_ref"]["id"])?;
        let declaration = index(&source["TraitImpl"]["trait_ref"]["id"])?;
        source["TraitImpl"]["impl_ref"]["id"] = json!(
            self.trait_impls
                .get(&implementation)
                .ok_or(Reason::Declaration)?
        );
        source["TraitImpl"]["trait_ref"]["id"] = json!(
            self.trait_declarations
                .get(&declaration)
                .ok_or(Reason::Declaration)?
        );
        self.normalize(&source, 0)
    }

    fn implementation(&mut self, declaration: &Value) -> Result<Value> {
        let mut declaration = declaration.clone();
        declaration["def_id"] = json!(
            self.trait_impls
                .get(&index(&declaration["def_id"])?)
                .ok_or(Reason::Declaration)?
        );
        declaration["impl_trait"]["id"] = json!(
            self.trait_declarations
                .get(&index(&declaration["impl_trait"]["id"])?)
                .ok_or(Reason::Declaration)?
        );
        for method in declaration["methods"]
            .as_array_mut()
            .ok_or(Reason::Encoding)?
        {
            method["skip_binder"]["id"] = json!(
                self.functions
                    .get(&index(&method["skip_binder"]["id"])?)
                    .ok_or(Reason::Declaration)?
            );
        }
        self.normalize(&declaration, 0)
    }

    fn trait_declaration(&mut self, declaration: &Value) -> Result<Value> {
        let mut declaration = declaration.clone();
        declaration["def_id"] = json!(
            self.trait_declarations
                .get(&index(&declaration["def_id"])?)
                .ok_or(Reason::Declaration)?
        );
        self.normalize(&declaration, 0)
    }
}

fn local(place: &Value) -> Result<usize> {
    let ("Local", id) = tag(&place["kind"])? else {
        return Err(Reason::Place);
    };
    index(id)
}

fn moved(operand: &Value) -> Result<usize> {
    let ("Move", place) = tag(operand)? else {
        return Err(Reason::Operation);
    };
    local(place)
}

fn source(place: &Value) -> Result<Value> {
    if let Some(id) = place["kind"].get("Local") {
        return Ok(json!({"local":index(id)?}));
    }
    let [base, step] = array(&place["kind"]["Projection"])? else {
        return Err(Reason::Place);
    };
    if step == "Deref" {
        return Ok(json!({"dereference":local(base)?}));
    }
    let [selector, field] = array(&step["Field"])? else {
        return Err(Reason::Place);
    };
    let [declaration, variant] = array(&selector["Adt"])? else {
        return Err(Reason::Place);
    };
    Ok(json!({"payload":[local(base)?,index(declaration)?,index(variant)?,index(field)?]}))
}

fn collect_route(
    value: &Value,
    calls: &mut BTreeMap<usize, Value>,
    links: &mut Vec<Value>,
    aggregates: &mut Vec<Value>,
    result_match: &mut Option<Value>,
) -> Result<()> {
    match value {
        Value::Object(map) if map.contains_key("statements") => {
            for statement in array(&value["statements"])? {
                let id = index(&statement["id"])?;
                if let Some(call) = statement["kind"].get("Call") {
                    let actual = &call["call"];
                    let function = index(&actual["func"]["Regular"]["kind"]["Fun"]["Regular"])?;
                    let generics = &actual["func"]["Regular"]["generics"];
                    let regions = array(&generics["regions"])?
                        .iter()
                        .map(|r| index(&r["Body"]))
                        .collect::<Result<Vec<_>>>()?;
                    let arguments = array(&actual["args"])?
                        .iter()
                        .map(moved)
                        .collect::<Result<Vec<_>>>()?;
                    let types = array(&generics["types"])?;
                    let type_roles = types
                        .iter()
                        .map(|t| match t {
                            t if t == &json!({"TypeVar":{"Free":0}}) => Ok(0),
                            t if t == &json!({"Literal":{"UInt":"U32"}}) => Ok(1),
                            t if t == &json!({"TypeVar":{"Free":1}}) => Ok(2),
                            _ => Err(Reason::Type),
                        })
                        .collect::<Result<Vec<_>>>()?;
                    if calls.insert(function,json!({"statement":id,"callee":function,"arguments":arguments,"destination":local(&actual["dest"])?,"regions":regions,"typeArguments":type_roles})).is_some() { return Err(Reason::Call); }
                } else if let Some(assign) = statement["kind"].get("Assign") {
                    let [destination, rvalue] = array(assign)? else {
                        return Err(Reason::Operation);
                    };
                    let destination = local(destination)?;
                    if let Some(aggregate) = rvalue.get("Aggregate") {
                        let [kind, operands] = array(aggregate)? else {
                            return Err(Reason::Operation);
                        };
                        let [adt, variant, _] = array(&kind["Adt"])? else {
                            return Err(Reason::Operation);
                        };
                        aggregates.push(json!({"statement":id,"destination":destination,"declaration":index(&adt["id"]["Adt"])?,"variant":index(variant)?,"moved":array(operands)?.iter().map(moved).collect::<Result<Vec<_>>>()?}));
                    } else {
                        let (mode, from) = if let Some(reference) = rvalue.get("Ref") {
                            ("reserved", source(&reference["place"])?)
                        } else {
                            let [operand, _] = array(&rvalue["Use"])? else {
                                return Err(Reason::Operation);
                            };
                            let (mode, place) = tag(operand)?;
                            (
                                match mode {
                                    "Move" => "move",
                                    "Copy" => "copy",
                                    _ => return Err(Reason::Operation),
                                },
                                source(place)?,
                            )
                        };
                        links.push(json!({"statement":id,"mode":mode,"source":from,"destination":destination}));
                    }
                } else if let Some(matched) = statement["kind"].get("Switch") {
                    let [scrutinee, branches, fallback] = array(&matched["Match"])? else {
                        return Err(Reason::Operation);
                    };
                    let variants = array(branches)?
                        .iter()
                        .map(|branch| {
                            let [variants, _] = array(branch)? else {
                                return Err(Reason::Operation);
                            };
                            let [variant] = array(variants)? else {
                                return Err(Reason::Operation);
                            };
                            index(variant)
                        })
                        .collect::<Result<Vec<_>>>()?;
                    if result_match.replace(json!({"statement":id,"scrutinee":local(scrutinee)?,"variants":variants,"hasFallback":!fallback.is_null()})).is_some() { return Err(Reason::Operation); }
                }
                collect_route(&statement["kind"], calls, links, aggregates, result_match)?;
            }
        }
        Value::Object(map) => {
            for (key, child) in map {
                if !["span", "comments", "comments_before"].contains(&key.as_str()) {
                    collect_route(child, calls, links, aggregates, result_match)?;
                }
            }
        }
        Value::Array(values) => {
            for child in values {
                collect_route(child, calls, links, aggregates, result_match)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn nat_list(value: &Value) -> Result<String> {
    let values = array(value)?
        .iter()
        .map(|v| index(v).map(|v| v.to_string()))
        .collect::<Result<Vec<_>>>()?;
    Ok(format!("[{}]", values.join(", ")))
}

fn lean_call(value: &Value) -> Result<String> {
    Ok(format!(
        "⟨{}, {}, {}, {}, {}, {}⟩",
        index(&value["statement"])?,
        index(&value["callee"])?,
        nat_list(&value["arguments"])?,
        index(&value["destination"])?,
        nat_list(&value["regions"])?,
        nat_list(&value["typeArguments"])?
    ))
}

fn render(route: &Value) -> Result<String> {
    let mut links = Vec::new();
    for link in array(&route["links"])? {
        let (kind, from) = tag(&link["source"])?;
        let from = if kind == "payload" {
            let values = array(from)?
                .iter()
                .map(|v| index(v).map(|n| n.to_string()))
                .collect::<Result<Vec<_>>>()?;
            format!(".payload {}", values.join(" "))
        } else {
            format!(".{kind} {}", index(from)?)
        };
        let mode = link["mode"].as_str().ok_or(Reason::Encoding)?;
        if !["reserved", "move", "copy"].contains(&mode) {
            return Err(Reason::Operation);
        }
        links.push(format!(
            "⟨{}, ⟨.{mode}, {from}, {}⟩⟩",
            index(&link["statement"])?,
            index(&link["destination"])?
        ));
    }
    let aggregates = array(&route["aggregates"])?
        .iter()
        .map(|a| {
            Ok(format!(
                "⟨{}, ⟨{}, {}, {}, {}⟩⟩",
                index(&a["statement"])?,
                index(&a["destination"])?,
                index(&a["declaration"])?,
                index(&a["variant"])?,
                nat_list(&a["moved"])?
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let matched = &route["resultMatch"];
    Ok(format!(
        "-- Generated from the complete admitted LLBC caller by Horatio.\n\
         -- Syntactic routing only; opaque summary and native adequacy remain explicit.\n\
         import Minerva.Verification.DependentPayload.WriterCallRoute\n\n\
         namespace Minerva.Verification.DependentPayload.WriterCallRoute.Retained\n\n\
         def evidence : Evidence where\n\
         \x20 caller := {}\n  accessorDeclaration := {}\n  producerDeclaration := {}\n  writerDeclaration := {}\n  resultDeclaration := {}\n\
         \x20 slots := {}\n  links := [{}]\n  accessor := {}\n  producer := {}\n  writer := {}\n\
         \x20 resultMatch := ⟨{}, {}, {}, false⟩\n  aggregates := [{}]\n\
         \x20 regionNames := {}\n  boundBodyRegions := {}\n  shapeSha256 := \"{PROFILE_SHA256}\"\n\n\
         theorem accepted : Accepted evidence := by decide\n\n\
         end Minerva.Verification.DependentPayload.WriterCallRoute.Retained\n\n\
         /-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Retained.accepted' depends on axioms: [propext] -/\n\
         #guard_msgs in\n\
         #print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Retained.accepted\n",
        index(&route["caller"])?,
        index(&route["accessorDeclaration"])?,
        index(&route["producerDeclaration"])?,
        index(&route["writerDeclaration"])?,
        index(&route["resultDeclaration"])?,
        nat_list(&route["slots"])?,
        links.join(",\n    "),
        lean_call(&route["accessor"])?,
        lean_call(&route["producer"])?,
        lean_call(&route["writer"])?,
        index(&matched["statement"])?,
        index(&matched["scrutinee"])?,
        nat_list(&matched["variants"])?,
        aggregates.join(",\n    "),
        nat_list(&route["regionNames"])?,
        index(&route["boundBodyRegions"])?
    ))
}

/// Checks one complete retained caller and emits its exact call route.
///
/// Nominal role selection and injective scope-local normalization admit coherent
/// coordinate renaming. The sealed profile checks every operation, branch,
/// generic instantiation, type occurrence and cleanup subtree; unsupported shapes
/// fail closed. Opaque/transparent `Retiring` declarations are both admitted: no
/// accessor body or marker-erasure claim is made here.
///
/// # Errors
/// Refuses source mismatch, ambiguous identities, malformed shared graphs,
/// unsupported structure, changed provenance or exhausted established bounds.
pub fn inspect<'a>(
    input: LlbcDocument<'a>,
    sources: &[SourceBinding<'_>],
) -> std::result::Result<WriterRouteContext<'a>, Error> {
    let raw = parse_exact(input.as_str())?;
    if raw["charon_version"] != "0.1.232"
        || raw["has_errors"] != false
        || raw["translated"]["crate_name"] != "dependent_writer"
        || raw["translated"]["options"]["preset"] != "Aeneas"
    {
        return Err(Reason::Declaration.into());
    }
    for option in [
        "ullbc",
        "precise_drops",
        "desugar_drops",
        "skip_borrowck",
        "no_typecheck",
        "no_normalize",
        "monomorphize",
    ] {
        if raw["translated"]["options"][option] != false {
            return Err(Reason::Declaration.into());
        }
    }
    let mut nodes = Nodes::new(&raw)?;
    let document = nodes.expand(&raw, 0)?;
    let translated = &document["translated"];
    let types = table(translated, "type_decls")?;
    let functions = table(translated, "fun_decls")?;
    let files = array(&translated["files"])?;
    if files.len() > MAX_ITEMS {
        return Err(Reason::Limit.into());
    }
    let caller = select(functions, &["dependent_writer", "write_from_retiring"])?;
    let caller_id = index(&caller["def_id"])?;
    let build = || -> Result<WriterRouteContext<'a>> {
        let source_contacts = contacts(files, sources)?;
        let declarations = TYPE_PATHS
            .iter()
            .map(|p| select(types, p).cloned())
            .collect::<Result<Vec<_>>>()?;
        let mut required = vec![
            select(functions, &["dependent_writer", "produce"])?.clone(),
            caller.clone(),
            method(
                functions,
                &["dependent_writer"],
                "write",
                index(&declarations[0]["def_id"])?,
            )?
            .clone(),
            method(
                functions,
                &["dependent_writer", "runtime"],
                "resource_mut",
                index(&declarations[6]["def_id"])?,
            )?
            .clone(),
            drop_method(functions, TYPE_PATHS[3])?.clone(),
            drop_method(functions, TYPE_PATHS[2])?.clone(),
            drop_method(functions, TYPE_PATHS[0])?.clone(),
            drop_method(functions, TYPE_PATHS[7])?.clone(),
        ];
        for f in &required[..4] {
            if f["src"] != "TopLevel" || !f["is_global_initializer"].is_null() {
                return Err(Reason::Declaration);
            }
        }
        required.push(specialized_drop(functions, &required[5])?.clone());
        let (destructor_impls, destructor_traits) = destructor_closure(&required[4..], translated)?;
        let ("Structured", body) = tag(&caller["body"])? else {
            return Err(Reason::Operation);
        };
        fields(
            body,
            &["span", "bound_body_regions", "locals", "body", "comments"],
        )?;
        fields(&body["locals"], &["arg_count", "locals"])?;
        let local_count = array(&body["locals"]["locals"])?.len();
        if !(6..=MAX_LOCALS).contains(&local_count) {
            return Err(Reason::Limit);
        }
        for (i, l) in array(&body["locals"]["locals"])?.iter().enumerate() {
            if index(&l["index"])? != i {
                return Err(Reason::Place);
            }
        }
        let body_regions = index(&body["bound_body_regions"])?;
        if body_regions == 0 || body_regions > 256 {
            return Err(Reason::Limit);
        }
        let mut normalizer = Normalize {
            types: declarations
                .iter()
                .enumerate()
                .map(|(i, d)| Ok((index(&d["def_id"])?, i)))
                .collect::<Result<_>>()?,
            functions: required
                .iter()
                .enumerate()
                .map(|(i, d)| Ok((index(&d["def_id"])?, i)))
                .collect::<Result<_>>()?,
            trait_impls: destructor_impls
                .iter()
                .enumerate()
                .map(|(i, d)| Ok((index(&d["def_id"])?, i)))
                .collect::<Result<_>>()?,
            trait_declarations: destructor_traits
                .iter()
                .enumerate()
                .map(|(i, d)| Ok((index(&d["def_id"])?, i)))
                .collect::<Result<_>>()?,
            locals: (0..6).map(|i| (i, i)).collect(),
            statements: BTreeMap::new(),
            blocks: BTreeMap::new(),
            regions: BTreeMap::new(),
            body_regions,
            local_count,
            remaining: MAX_VISITS,
        };
        normalizer.register(&body["body"], 0)?;
        let mut type_profiles = Vec::new();
        for (role, d) in declarations.iter().enumerate() {
            let mut p = json!({"role":role,"identity":normalizer.normalize(&d["item_meta"]["name"],0)?,"generics":normalizer.normalize(&d["generics"],0)?,"is_local":d["item_meta"]["is_local"],"source":source_name(d,files)?});
            if [0, 2].contains(&role) {
                p["kind"] = normalizer.normalize(&d["kind"], 0)?;
            }
            type_profiles.push(p);
        }
        let mut function_profiles = Vec::new();
        for (role, f) in required.iter().enumerate() {
            function_profiles.push(json!({"role":role,"identity":normalizer.normalize(&f["item_meta"]["name"],0)?,"generics":normalizer.normalize(&f["generics"],0)?,"signature":normalizer.normalize(&f["signature"],0)?,"is_local":f["item_meta"]["is_local"],"opacity":f["item_meta"]["opacity"],"source":source_name(f,files)?,"source_instantiation":normalizer.function_source(&f["src"])?}));
        }
        let impl_profiles = destructor_impls
            .iter()
            .map(|d| normalizer.implementation(d))
            .collect::<Result<Vec<_>>>()?;
        let trait_profiles = destructor_traits
            .iter()
            .map(|d| normalizer.trait_declaration(d))
            .collect::<Result<Vec<_>>>()?;
        // Allocate region occurrence roles in structural local order, before
        // normalization: coherent local renumbering reorders the raw table.
        let mut ordered_locals = array(&body["locals"]["locals"])?
            .iter()
            .map(|local| {
                Ok((
                    *normalizer
                        .locals
                        .get(&index(&local["index"])?)
                        .ok_or(Reason::Place)?,
                    local.clone(),
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        ordered_locals.sort_by_key(|(role, _)| *role);
        let locals = json!({"arg_count":body["locals"]["arg_count"],"locals":ordered_locals.into_iter().map(|(_, local)|local).collect::<Vec<_>>()});
        let locals = normalizer.normalize(&locals, 0)?;
        let normalized_body = normalizer.normalize(&body["body"], 0)?;
        let actual = json!({"types":type_profiles,"functions":function_profiles,"destructor_impls":impl_profiles,"destructor_traits":trait_profiles,"body":{"locals":locals,"body":normalized_body},"region_occurrences":normalizer.regions.len()});
        // The compiled-in profile is pretty JSON; its canonical digest pins the
        // complete decoded shape. The external LLBC still uses `parse_exact`.
        let expected: Value = serde_json::from_str(PROFILE).map_err(|_| Reason::Encoding)?;
        if hash(&canonical(&expected)?) != PROFILE_SHA256 {
            return Err(Reason::Encoding);
        }
        if actual["types"] != expected["types"] || actual["functions"] != expected["functions"] {
            return Err(Reason::Type);
        }
        if actual != expected {
            return Err(Reason::Operation);
        }
        let mut calls = BTreeMap::new();
        let mut links = Vec::new();
        let mut aggregates = Vec::new();
        let mut matched = None;
        collect_route(
            &body["body"],
            &mut calls,
            &mut links,
            &mut aggregates,
            &mut matched,
        )?;
        let route = json!({"caller":caller_id,"accessorDeclaration":required[3]["def_id"],"producerDeclaration":required[0]["def_id"],"writerDeclaration":required[2]["def_id"],"resultDeclaration":declarations[2]["def_id"],"slots":Normalize::originals(&normalizer.locals),"links":links,"accessor":calls.get(&index(&required[3]["def_id"])?).ok_or(Reason::Call)?,"producer":calls.get(&index(&required[0]["def_id"])?).ok_or(Reason::Call)?,"writer":calls.get(&index(&required[2]["def_id"])?).ok_or(Reason::Call)?,"resultMatch":matched.ok_or(Reason::Operation)?,"aggregates":aggregates,"regionNames":Normalize::originals(&normalizer.regions),"boundBodyRegions":body_regions,"shapeSha256":hash(&canonical(&actual)?)});
        let lean = render(&route)?;
        let renaming = json!({"types":Normalize::originals(&normalizer.types),"functions":Normalize::originals(&normalizer.functions),"trait_impls":Normalize::originals(&normalizer.trait_impls),"trait_declarations":Normalize::originals(&normalizer.trait_declarations),"locals":Normalize::originals(&normalizer.locals),"statements":Normalize::originals(&normalizer.statements),"blocks":Normalize::originals(&normalizer.blocks),"regions":Normalize::originals(&normalizer.regions)});
        Ok(WriterRouteContext {
            input,
            profile: "retiring-writer-route-v1",
            document_sha256: hash(input.as_str().as_bytes()),
            source_contacts,
            opaque_accessor_summary: json!({"declaration":required[3]["def_id"],"source_path":SOURCE_PATHS[1],"summary":"Minerva.Verification.Issy.LifecycleOrigins.retiring_origin","assumption":"exact nominal/source binding to the separately checked accessor; no native adequacy or unwind custody"}),
            declarations,
            functions: required,
            destructor_implementations: destructor_impls,
            destructor_traits,
            caller: caller.clone(),
            route,
            renaming,
            lean,
        })
    };
    build().map_err(|reason| Error {
        reason,
        function: Some(caller_id),
        statement: None,
        source: None,
    })
}
