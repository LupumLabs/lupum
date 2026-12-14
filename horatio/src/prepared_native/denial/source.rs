//! Bounded typed access to the one pinned preparation source profile.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{SOURCE_PATHS, need};
use crate::Refusal;
use crate::prepared_native::{Graph, refused};

pub(super) fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

pub(super) fn array(value: &Value) -> Result<&[Value], Refusal> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| refused("invalid denial source array"))
}

pub(super) fn nat(value: &Value) -> Result<usize, Refusal> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| refused("invalid denial source index"))
}

pub(super) fn pair(value: &Value) -> Result<(&Value, &Value), Refusal> {
    let parts = array(value)?;
    need(parts.len() == 2, "denial source pair differs")?;
    Ok((&parts[0], &parts[1]))
}

fn names(value: &Value) -> Result<String, Refusal> {
    Ok(array(value)?
        .iter()
        .filter_map(|part| part.pointer("/Ident/0").and_then(Value::as_str))
        .collect::<Vec<_>>()
        .join("::"))
}

pub(super) struct Document<'a> {
    pub raw: &'a Value,
    graph: Graph<'a>,
}

impl<'a> Document<'a> {
    pub fn new(raw: &'a Value) -> Result<Self, Refusal> {
        need(
            raw["charon_version"] == "0.1.232"
                && raw["has_errors"] == false
                && raw["translated"]["crate_name"] == "affectio",
            "denial compiler, crate or error status differs",
        )?;
        Ok(Self {
            raw,
            graph: Graph::new(raw)?,
        })
    }

    pub fn resolve<'b>(&'b self, mut value: &'b Value) -> Result<&'b Value, Refusal> {
        for _ in 0..128 {
            if let Some(parts) = value.get("HashConsedValue") {
                value = pair(parts)?.1;
            } else if let Some(id) = value.get("Deduplicated") {
                value = self
                    .graph
                    .definitions
                    .get(&(nat(id)? as u64))
                    .copied()
                    .ok_or_else(|| refused("dangling denial source type"))?;
            } else {
                return Ok(value);
            }
        }
        Err(refused("denial source type depth exceeded"))
    }

    pub fn declaration(&self, table: &str, id: usize) -> Result<&'a Value, Refusal> {
        let entry = array(&self.raw["translated"][table])?
            .get(id)
            .filter(|x| !x.is_null())
            .ok_or_else(|| refused("denial source declaration absent"))?;
        need(
            entry["def_id"].as_u64() == Some(id as u64),
            "denial declaration identity differs",
        )?;
        Ok(entry)
    }

    pub fn name(&self, table: &str, id: usize) -> Result<String, Refusal> {
        names(&self.declaration(table, id)?["item_meta"]["name"])
    }

    pub fn find(&self, name: &str) -> Result<usize, Refusal> {
        let mut found = None;
        for (id, entry) in array(&self.raw["translated"]["fun_decls"])?
            .iter()
            .enumerate()
        {
            if !entry.is_null() && names(&entry["item_meta"]["name"])? == name {
                need(
                    found.replace(id).is_none(),
                    "ambiguous denial source function",
                )?;
            }
        }
        found.ok_or_else(|| refused("denial source function absent"))
    }

    pub fn body(&self, id: usize) -> Result<&'a Value, Refusal> {
        self.declaration("fun_decls", id)?
            .pointer("/body/Structured/body")
            .ok_or_else(|| refused("denial structured body absent"))
    }

    pub fn type_name(&self, ty: &Value) -> Result<String, Refusal> {
        let ty = self.resolve(ty)?;
        if let Some(parts) = ty.get("Ref") {
            return self.type_name(&array(parts)?[1]);
        }
        if let Some(id) = ty.pointer("/Adt/id/Adt") {
            return self.name("type_decls", nat(id)?);
        }
        if ty.pointer("/Adt/id").and_then(Value::as_str) == Some("Tuple") {
            return Ok("Tuple".into());
        }
        if let Some(literal) = ty.get("Literal") {
            return Ok(literal.to_string());
        }
        if ty.get("Var").is_some() {
            return Ok("Generic".into());
        }
        Err(refused("unsupported denial source type"))
    }

    pub fn fields(&self, ty: &Value, variant: Option<usize>) -> Result<Vec<String>, Refusal> {
        let ty = self.resolve(ty)?;
        if ty.pointer("/Adt/id").and_then(Value::as_str) == Some("Tuple") {
            return Ok((0..array(&ty["Adt"]["generics"]["types"])?.len())
                .map(|i| i.to_string())
                .collect());
        }
        let decl = self.declaration("type_decls", nat(&ty["Adt"]["id"]["Adt"])?)?;
        let fields = if let Some(variant) = variant {
            &array(&decl["kind"]["Enum"])?
                .get(variant)
                .ok_or_else(|| refused("denial aggregate variant absent"))?["fields"]
        } else {
            &decl["kind"]["Struct"]
        };
        array(fields)?
            .iter()
            .enumerate()
            .map(|(i, f)| {
                Ok(f["name"]
                    .as_str()
                    .map_or_else(|| i.to_string(), str::to_owned))
            })
            .collect()
    }

    pub fn variant(&self, ty: &Value, variant: usize) -> Result<String, Refusal> {
        let ty = self.resolve(ty)?;
        let decl = self.declaration("type_decls", nat(&ty["Adt"]["id"]["Adt"])?)?;
        array(&decl["kind"]["Enum"])?
            .get(variant)
            .and_then(|v| v["name"].as_str())
            .map(str::to_owned)
            .ok_or_else(|| refused("denial variant absent"))
    }

    pub fn field(&self, projection: &Value) -> Result<(String, Option<String>, String), Refusal> {
        let (owner, index) = pair(&projection["Field"])?;
        if let Some(arity) = owner.get("Tuple") {
            let index = nat(index)?;
            need(index < nat(arity)?, "denial tuple field outside arity")?;
            return Ok(("Tuple".into(), None, index.to_string()));
        }
        let (id, variant) = pair(&owner["Adt"])?;
        let decl = self.declaration("type_decls", nat(id)?)?;
        let owner = names(&decl["item_meta"]["name"])?;
        let (variant, fields) = if variant.is_null() {
            (None, &decl["kind"]["Struct"])
        } else {
            let v = array(&decl["kind"]["Enum"])?
                .get(nat(variant)?)
                .ok_or_else(|| refused("denial field variant absent"))?;
            (
                Some(
                    v["name"]
                        .as_str()
                        .ok_or_else(|| refused("denial field variant unnamed"))?
                        .to_owned(),
                ),
                &v["fields"],
            )
        };
        let index = nat(index)?;
        let field = array(fields)?
            .get(index)
            .ok_or_else(|| refused("denial field absent"))?;
        Ok((
            owner,
            variant,
            field["name"]
                .as_str()
                .map_or_else(|| index.to_string(), str::to_owned),
        ))
    }

    pub fn callee(&self, call: &Value) -> Result<String, Refusal> {
        if let Some(id) = call.pointer("/func/Regular/kind/Fun/Regular") {
            return self.name("fun_decls", nat(id)?);
        }
        let parts = array(&call["func"]["Regular"]["kind"]["Trait"])?;
        need(parts.len() == 2, "denial reservation callee differs")?;
        let reference = self.resolve(&parts[0])?;
        need(
            reference["kind"] == json!({"Clause":{"Free":0}}),
            "denial callback does not use the current reservation parameter",
        )?;
        let id = nat(&reference["trait_decl_ref"]["skip_binder"]["id"])?;
        need(
            self.name("trait_decls", id)? == "affectio::desc::prepared::Reservation",
            "denial callback has another trait root",
        )?;
        let method = array(&self.declaration("trait_decls", id)?["methods"])?
            .get(nat(&parts[1])?)
            .ok_or_else(|| refused("denial reservation method absent"))?;
        Ok(format!(
            "reservation::{}",
            method["skip_binder"]["name"]
                .as_str()
                .ok_or_else(|| refused("denial reservation method unnamed"))?
        ))
    }
}

pub(super) fn normalized(raw: &Value) -> Result<Value, Refusal> {
    let mut raw = raw.clone();
    let options = raw["translated"]["options"]
        .as_object_mut()
        .ok_or_else(|| refused("denial options absent"))?;
    options.remove("dest_file");
    options.remove("dest_dir");
    let mut names = BTreeMap::new();
    for entry in array(&raw["translated"]["short_names"])? {
        need(
            entry
                .as_object()
                .is_some_and(|x| x.len() == 2 && x.contains_key("key") && x.contains_key("value")),
            "denial short-name fields differ",
        )?;
        need(
            names
                .insert(entry["key"].to_string(), entry.clone())
                .is_none(),
            "duplicate denial short name",
        )?;
    }
    raw["translated"]["short_names"] = Value::Array(names.into_values().collect());
    let mut graph = Graph::new(&raw)?;
    let document = graph.normalize(&raw, 0)?;
    Ok(json!({"document":document,"nodes":graph.nodes}))
}

pub(super) fn selected(raw: &Value) -> Result<Value, Refusal> {
    let doc = Document::new(raw)?;
    let selected = [
        doc.find("affectio::desc::prepared::materialize")?,
        doc.find("affectio::desc::prepared::copy_state")?,
    ];
    let mut translated = raw["translated"].clone();
    let object = translated
        .as_object_mut()
        .ok_or_else(|| refused("denial crate absent"))?;
    object.retain(|k, _| {
        matches!(
            k.as_str(),
            "crate_name"
                | "type_decls"
                | "fun_decls"
                | "global_decls"
                | "trait_decls"
                | "trait_impls"
        )
    });
    for (id, function) in object
        .get_mut("fun_decls")
        .and_then(Value::as_array_mut)
        .ok_or_else(|| refused("denial function table absent"))?
        .iter_mut()
        .enumerate()
    {
        if !function.is_null() && !selected.contains(&id) {
            function
                .as_object_mut()
                .ok_or_else(|| refused("invalid denial declaration"))?
                .remove("body");
            function["item_meta"]
                .as_object_mut()
                .ok_or_else(|| refused("invalid denial metadata"))?
                .remove("source_text");
        }
    }
    let selected = json!({"charon_version":raw["charon_version"],"has_errors":raw["has_errors"],"translated":translated});
    let mut graph = Graph::new(raw)?;
    let document = graph.normalize(&selected, 0)?;
    Ok(json!({"document":document,"nodes":graph.nodes}))
}

pub(super) fn check_sources(
    raw: &Value,
    pins: &Value,
    sources: &[(&str, &str)],
) -> Result<(), Refusal> {
    need(
        sources.len() == SOURCE_PATHS.len(),
        "denial source count differs",
    )?;
    let mut actual = BTreeMap::new();
    let mut bytes = 0usize;
    for (path, text) in sources {
        need(
            SOURCE_PATHS.contains(path) && actual.insert(*path, *text).is_none(),
            "unknown or duplicate denial source",
        )?;
        bytes = bytes
            .checked_add(text.len())
            .ok_or_else(|| refused("denial source bytes overflow"))?;
        need(
            bytes <= 1024 * 1024 && pins["sources"][*path] == sha(text.as_bytes()),
            "denial complete source differs",
        )?;
    }
    let mut embedded = BTreeSet::new();
    for file in array(&raw["translated"]["files"])? {
        if let Some(contents) = file["contents"].as_str() {
            let path = file
                .pointer("/name/Local")
                .and_then(Value::as_str)
                .ok_or_else(|| refused("denial embedded source is not local"))?;
            need(
                embedded.insert(path) && actual.get(path).copied() == Some(contents),
                "denial embedded source differs",
            )?;
        }
    }
    need(
        embedded.len() == SOURCE_PATHS.len(),
        "denial source closure differs",
    )
}
