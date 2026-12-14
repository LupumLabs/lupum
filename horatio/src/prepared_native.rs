//! Structural contact for the cumulative take and scalar fill before Aeneas erasure.

use std::collections::BTreeMap;

use serde_json::{Map, Value};

use crate::{FunctionId, LlbcDocument, Refusal, parse_exact};

pub mod commit;
mod control;
pub mod denial;
mod receiver;

pub use control::{ScalarControl, ScalarCut};
pub use receiver::{
    PreparedReceiverPrefix, ReceiverPrefixSource, retained_prepared_receiver_prefix,
};

const SNAPSHOT: &str = include_str!("../source-snapshots/desc-native.json");
const MAX_NODES: usize = 1_000_000;
const MAX_DEPTH: usize = 128;
const BANK_EVENTS: u64 = 77;
const CUMULATIVE: u64 = 112;
const RESERVATION_RESULT: u64 = 106;
const APPEND: u64 = 133;
const FUNCTIONS: [u64; 4] = [BANK_EVENTS, CUMULATIVE, RESERVATION_RESULT, APPEND];
const TABLES: [&str; 6] = [
    "type_decls",
    "fun_decls",
    "global_decls",
    "trait_decls",
    "trait_impls",
    "options",
];

/// The exact input whose prepared operation shapes passed the recorded audit.
///
/// This records source structure, including unwind edges and conditional drops.
/// It supplies no native ownership, primitive termination, or machine-cost proof.
#[derive(Debug)]
pub struct PreparedNativeAudit<'a> {
    input: LlbcDocument<'a>,
    scalar: ScalarControl,
    receiver: PreparedReceiverPrefix,
}

impl<'a> PreparedNativeAudit<'a> {
    /// Returns the same bytes that were inspected, without rewriting them.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// The checked bank event-reservation method in this exact document.
    pub const fn events(&self) -> FunctionId {
        FunctionId(BANK_EVENTS)
    }

    /// The checked cumulative helper in this exact document.
    pub const fn cumulative(&self) -> FunctionId {
        FunctionId(CUMULATIVE)
    }

    /// The checked scalar append helper in this exact document.
    pub const fn append(&self) -> FunctionId {
        FunctionId(APPEND)
    }

    /// Source paths between scalar cuts, with distinct normal and exceptional exits.
    pub const fn scalar_control(&self) -> &ScalarControl {
        &self.scalar
    }

    /// Stopped receiver syntax selected from this admitted input, before erasure.
    pub const fn receiver_prefix(&self) -> &PreparedReceiverPrefix {
        &self.receiver
    }
}

/// Checks the recorded prepared bodies and their declaration context before erasure.
///
/// The declaration projection omits source locations, statement/block identifiers,
/// and comment metadata. The four selected source-text strings remain exact.
/// Other function bodies and declaration source text are outside
/// this contact; their names, signatures, and type/trait context remain checked.
/// Hash-cons references are resolved uniquely and renumbered without unfolding sharing.
/// Options are checked except destination paths. Source-file tables, target metadata,
/// and compiler indexing caches are outside the projection. The extraction script
/// separately checks tool pins and the generated Lean bodies.
/// Definition uniqueness and the traversal budget cover the entire input.
///
/// # Errors
///
/// Refuses drift, malformed reachable hash-consing, or exhausted traversal bounds.
pub fn audit_prepared_native(input: LlbcDocument<'_>) -> Result<PreparedNativeAudit<'_>, Refusal> {
    let document = parse_exact(input.as_str())?;
    let actual = contact(&document)?;
    let expected: Value = serde_json::from_str(SNAPSHOT)
        .map_err(|_| refused("invalid embedded operation snapshot"))?;
    for section in ["charon_version", "crate_name", "has_errors"] {
        if actual.get(section) != expected.get(section) {
            return Err(refused("compiler version, crate, or error status differs"));
        }
    }
    for table in TABLES {
        if actual.get(table) != expected.get(table) {
            return Err(refused(match table {
                "fun_decls" => "function bodies, identities, or signatures differ",
                "type_decls" => "type identities or representations differ",
                "trait_decls" => "trait declarations differ",
                "trait_impls" => "trait implementations or method bindings differ",
                "global_decls" => "global declarations differ",
                _ => "extraction options differ",
            }));
        }
    }
    if actual.get("nodes") != expected.get("nodes") {
        return Err(refused("resolved types or shared AST nodes differ"));
    }
    let scalar = control::scalar_control(&actual)?;
    let receiver = receiver::project(
        &actual,
        ReceiverPrefixSource::AuditedInput,
        Some(input.as_str()),
    )?;
    Ok(PreparedNativeAudit {
        input,
        scalar,
        receiver,
    })
}

fn refused(reason: &'static str) -> Refusal {
    Refusal::PreparedNative(reason)
}

fn contact(document: &Value) -> Result<Value, Refusal> {
    let mut graph = Graph::new(document)?;
    let translated = document
        .get("translated")
        .and_then(Value::as_object)
        .ok_or_else(|| refused("missing translated crate"))?;
    let mut selected = Map::new();
    for key in ["charon_version", "has_errors"] {
        selected.insert(
            key.into(),
            document.get(key).cloned().unwrap_or(Value::Null),
        );
    }
    selected.insert(
        "crate_name".into(),
        translated.get("crate_name").cloned().unwrap_or(Value::Null),
    );
    for table in TABLES {
        let value = translated
            .get(table)
            .ok_or_else(|| refused("missing declaration table or options"))?;
        if table == "options" {
            let mut options = value
                .as_object()
                .cloned()
                .ok_or_else(|| refused("invalid extraction options"))?;
            options.remove("dest_file");
            options.remove("dest_dir");
            selected.insert(table.into(), Value::Object(options));
            continue;
        }
        let declarations = value
            .as_array()
            .ok_or_else(|| refused("invalid declaration table"))?;
        let mut entries = Vec::with_capacity(declarations.len());
        for (index, entry) in declarations.iter().enumerate() {
            if entry.is_null() {
                entries.push(Value::Null);
                continue;
            }
            let mut entry = entry
                .as_object()
                .cloned()
                .ok_or_else(|| refused("invalid declaration"))?;
            if entry.get("def_id").and_then(Value::as_u64) != Some(index as u64) {
                return Err(refused(
                    "declaration identity does not match its table position",
                ));
            }
            let body = table == "fun_decls" && FUNCTIONS.contains(&(index as u64));
            if table == "fun_decls" && !body {
                entry.remove("body");
            }
            if let Some(Value::Object(meta)) = entry.get_mut("item_meta")
                && !body
            {
                meta.remove("source_text");
            }
            entries.push(Value::Object(entry));
        }
        selected.insert(table.into(), Value::Array(entries));
    }
    let mut result = graph.normalize(&Value::Object(selected), 0)?;
    result
        .as_object_mut()
        .ok_or_else(|| refused("invalid contact projection"))?
        .insert("nodes".into(), Value::Array(graph.nodes));
    Ok(result)
}

struct Graph<'a> {
    definitions: BTreeMap<u64, &'a Value>,
    references: BTreeMap<u64, (usize, bool)>,
    nodes: Vec<Value>,
    remaining: usize,
}

impl<'a> Graph<'a> {
    fn new(document: &'a Value) -> Result<Self, Refusal> {
        let mut graph = Self {
            definitions: BTreeMap::new(),
            references: BTreeMap::new(),
            nodes: Vec::new(),
            remaining: MAX_NODES,
        };
        let mut pending = vec![document];
        while let Some(value) = pending.pop() {
            graph.spend()?;
            match value {
                Value::Object(map) => {
                    if let Some(parts) = map.get("HashConsedValue") {
                        let (id, payload) = definition(parts)?;
                        if map.len() != 1 || graph.definitions.insert(id, payload).is_some() {
                            return Err(refused("ambiguous hash-cons definition"));
                        }
                    }
                    pending.extend(map.values());
                }
                Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
        Ok(graph)
    }

    fn spend(&mut self) -> Result<(), Refusal> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| refused("operation audit traversal limit exceeded"))?;
        Ok(())
    }

    fn node(&mut self, id: u64, depth: usize) -> Result<Value, Refusal> {
        let index = if let Some(&(index, complete)) = self.references.get(&id) {
            if !complete {
                return Err(refused("cyclic reachable hash-cons graph"));
            }
            index
        } else {
            let payload = self
                .definitions
                .get(&id)
                .copied()
                .ok_or_else(|| refused("dangling reachable hash-cons reference"))?;
            let index = self.nodes.len();
            self.references.insert(id, (index, false));
            self.nodes.push(Value::Null);
            self.nodes[index] = self.normalize(payload, depth + 1)?;
            self.references.insert(id, (index, true));
            index
        };
        Ok(serde_json::json!({"Deduplicated": index}))
    }

    fn attribute(&mut self, value: &Value, depth: usize) -> Result<Value, Refusal> {
        let mut attribute = value.clone();
        if let Some(map) = attribute.as_object_mut()
            && map.len() == 1
            && let Some(Value::Object(builtin)) = map.get_mut("Builtin")
            && builtin.len() == 1
        {
            // These variants carry positional spans, outside the usual `span` field.
            if let Some(inline) = builtin.get_mut("Inline") {
                let parts = inline
                    .as_array_mut()
                    .filter(|parts| parts.len() == 2)
                    .ok_or_else(|| refused("invalid inline attribute"))?;
                parts[1] = Value::Null;
            } else if let Some(location) = builtin.get_mut("TrackCaller") {
                *location = Value::Null;
            }
        }
        self.normalize(&attribute, depth)
    }

    fn normalize(&mut self, value: &Value, depth: usize) -> Result<Value, Refusal> {
        self.spend()?;
        if depth > MAX_DEPTH {
            return Err(refused("operation audit depth limit exceeded"));
        }
        match value {
            Value::Object(map) => {
                if let Some(parts) = map.get("HashConsedValue") {
                    let (id, _) = definition(parts)?;
                    if map.len() != 1 {
                        return Err(refused("invalid hash-cons wrapper"));
                    }
                    return self.node(id, depth);
                }
                if let Some(reference) = map.get("Deduplicated") {
                    let id = reference
                        .as_u64()
                        .ok_or_else(|| refused("invalid hash-cons reference"))?;
                    if map.len() != 1 {
                        return Err(refused("invalid hash-cons reference wrapper"));
                    }
                    return self.node(id, depth);
                }
                let control = map.contains_key("statements") || map.contains_key("comments_before");
                let attributes = map.contains_key("inline")
                    && map.contains_key("public")
                    && map.contains_key("rename");
                let mut output = Map::new();
                for (key, value) in map.iter().collect::<BTreeMap<_, _>>() {
                    if matches!(key.as_str(), "span" | "comments" | "comments_before")
                        || (control && key == "id")
                    {
                        continue;
                    }
                    let normalized = if attributes && key == "attributes" {
                        let values = value
                            .as_array()
                            .ok_or_else(|| refused("invalid attribute list"))?;
                        Value::Array(
                            values
                                .iter()
                                .filter(|value| {
                                    !value.as_object().is_some_and(|attribute| {
                                        attribute.len() == 1 && attribute.contains_key("DocComment")
                                    })
                                })
                                .map(|value| self.attribute(value, depth + 1))
                                .collect::<Result<_, _>>()?,
                        )
                    } else {
                        self.normalize(value, depth + 1)?
                    };
                    output.insert(key.clone(), normalized);
                }
                Ok(Value::Object(output))
            }
            Value::Array(values) => values
                .iter()
                .map(|value| self.normalize(value, depth + 1))
                .collect::<Result<_, _>>()
                .map(Value::Array),
            _ => Ok(value.clone()),
        }
    }
}

fn definition(parts: &Value) -> Result<(u64, &Value), Refusal> {
    let parts = parts
        .as_array()
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| refused("invalid hash-cons definition"))?;
    let id = parts[0]
        .as_u64()
        .ok_or_else(|| refused("invalid hash-cons identity"))?;
    Ok((id, &parts[1]))
}

#[cfg(test)]
mod tests;
