//! Exact source-specific declaration validation.

use super::helpers::*;
use super::{CHARON_SCHEMA, DeclarationId, Error, Result, SERVICE_NAME};
use crate::proof_tooling::{ErrorCode as Code, resolve_sharing};
use serde_json::{Value, json};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Decoder {
    pub payload: ProjectionBudget,
    pub t: Value,
    pub tables: BTreeMap<&'static str, BTreeMap<DeclarationId, Value>>,
    nominals: RefCell<BTreeMap<DeclarationId, Value>>,
    pub instances: Vec<Value>,
    pub instance_keys: BTreeMap<String, usize>,
    pub pending: Vec<(usize, Value, Value)>,
    pub instance_identities: BTreeMap<String, usize>,
    pub contracts: Vec<Value>,
    pub contract_keys: BTreeSet<String>,
    pub statement_count: usize,
    pub operand_sites: Vec<Value>,
}

impl Decoder {
    pub fn new(raw: &Value) -> Result<Self> {
        Self::new_with_budget(raw, ProjectionBudget::new(PROJECTED_BYTES))
    }
    pub fn new_with_budget(raw: &Value, payload: ProjectionBudget) -> Result<Self> {
        let document = resolve_sharing(raw)?;
        schema_envelopes(&document)?;
        object(
            &document,
            &["charon_version", "translated", "has_errors"],
            "$",
        )?;
        need(
            document["charon_version"] == CHARON_SCHEMA && document["has_errors"] == false,
            Code::CaptureSchema,
            "$",
            format!("requires error-free Charon {CHARON_SCHEMA}"),
        )?;
        let t = payload.copy(&document["translated"])?;
        need(
            t["crate_name"] == "intuitif_capture",
            Code::Crate,
            "$.translated",
            "wrong selected crate",
        )?;
        for (key, value) in [
            ("preset", json!("Aeneas")),
            ("ullbc", json!(false)),
            ("precise_drops", json!(false)),
            ("mir", Value::Null),
            ("no_typecheck", json!(false)),
            ("no_normalize", json!(false)),
            ("skip_borrowck", json!(false)),
            ("ops_to_function_calls", json!(true)),
            ("index_to_function_calls", json!(true)),
        ] {
            need(
                t["options"][key] == value,
                Code::CaptureOptions,
                "$.translated.options",
                "requires ordinary typed Aeneas LLBC; RawMir and precise drops are excluded",
            )?;
        }
        let mut tables = BTreeMap::new();
        for table in [
            "files",
            "type_decls",
            "fun_decls",
            "global_decls",
            "trait_decls",
            "trait_impls",
        ] {
            let mut by_id = BTreeMap::new();
            for row in array(&t[table], None, &format!("$.translated.{table}"))?
                .iter()
                .filter(|r| !r.is_null())
            {
                let id = &row[if table == "files" { "id" } else { "def_id" }];
                let id = DeclarationId::parse(id, table)?;
                need(
                    by_id.insert(id.clone(), payload.copy(row)?).is_none(),
                    Code::DuplicateDeclarationId,
                    table,
                    id.to_string(),
                )?;
            }
            tables.insert(table, by_id);
        }
        let decoder = Self {
            payload,
            t,
            tables,
            nominals: RefCell::new(BTreeMap::new()),
            instances: Vec::new(),
            instance_keys: BTreeMap::new(),
            pending: Vec::new(),
            instance_identities: BTreeMap::new(),
            contracts: Vec::new(),
            contract_keys: BTreeSet::new(),
            statement_count: 0,
            operand_sites: Vec::new(),
        };
        for table in [
            "type_decls",
            "fun_decls",
            "global_decls",
            "trait_decls",
            "trait_impls",
        ] {
            for (id, row) in &decoder.tables[table] {
                let path = format!("{table}[{id}]");
                decoder.meta(&row["item_meta"], &path)?;
                decoder.params(&row["generics"], &format!("{path}.generics"))?;
                decoder.validate_variables(
                    &row["item_meta"]["name"],
                    &row["generics"],
                    &format!("{path}.name"),
                    None,
                    &[],
                )?;
                decoder.validate_variables(
                    &row["generics"],
                    &row["generics"],
                    &format!("{path}.generics"),
                    None,
                    &[],
                )?;
            }
        }
        for (id, row) in &decoder.tables["fun_decls"] {
            decoder.signature(&row["signature"], &format!("fun[{id}].signature"))?;
            decoder.validate_variables(
                &row["signature"],
                &row["generics"],
                &format!("fun[{id}].signature"),
                None,
                &[],
            )?;
        }
        let mut headers = BTreeMap::new();
        for row in decoder.rows("type_decls")? {
            let header = decoder
                .payload
                .canonical(&decoder.nominal_identity(&row["def_id"])?)?;
            let previous = headers.insert(header, decoder.payload.copy(&row["def_id"])?);
            need(
                previous.is_none(),
                Code::NominalIdentityCollision,
                "type declarations",
                format!(
                    "distinct declarations {} and {} have the same normalized nominal header",
                    previous.unwrap_or_default(),
                    row["def_id"]
                ),
            )?;
        }
        Ok(decoder)
    }
    pub fn rows(&self, table: &str) -> Result<Vec<Value>> {
        let rows = array(&self.t[table], None, table)?;
        self.payload.container()?;
        self.payload.charge(rows.len().saturating_sub(1))?;
        rows.iter()
            .filter(|v| !v.is_null())
            .map(|v| self.payload.copy(v))
            .collect()
    }
    pub fn lookup(&self, table: &str, id: &Value, path: &str) -> Result<Value> {
        self.payload.copy(self.lookup_ref(table, id, path)?)
    }
    pub fn lookup_ref(&self, table: &str, id: &Value, path: &str) -> Result<&Value> {
        let row = self
            .tables
            .get(table)
            .and_then(|m| m.get(&DeclarationId::parse(id, path).ok()?))
            .ok_or_else(|| {
                Error::new(
                    Code::MissingReference,
                    path,
                    canonical(id).unwrap_or_default(),
                )
            })?;
        Ok(row)
    }
    pub fn substitute(&self, value: &Value, args: &Value) -> Result<Value> {
        substitute_with_budget(value, args, &self.payload)
    }
    pub fn erased_args(&self, regions: usize) -> Result<Value> {
        // Region arity comes from source data; reserve its repeated elements
        // before empty_args allocates the erased argument vector.
        let empty = empty_args(0);
        self.payload.reserve(&empty)?;
        self.payload.nodes(regions)?;
        self.payload.charge(regions.checked_mul(9).ok_or_else(|| {
            Error::new(
                Code::ResourceLimit,
                "projection",
                "projected JSON construction exceeds byte bound",
            )
        })?)?;
        if regions == 0 {
            Ok(empty)
        } else {
            Ok(empty_args(regions))
        }
    }
    fn checked_name(&self, meta: &Value) -> Result<String> {
        // The original name envelope dominates the joined spelling, including
        // its separators. Charge before join allocates that spelling.
        self.payload.reserve(&meta["name"])?;
        Ok(name(meta))
    }
    pub fn without(&self, value: &Value, omitted: &[&str]) -> Result<Value> {
        self.payload.container()?;
        value
            .as_object()
            .into_iter()
            .flat_map(|m| m.iter())
            .filter(|(key, _)| !omitted.contains(&key.as_str()))
            .map(|(key, value)| {
                self.payload.reserve(key)?;
                self.payload.charge(2)?;
                Ok((key.clone(), self.payload.copy(value)?))
            })
            .collect::<Result<serde_json::Map<_, _>>>()
            .map(Value::Object)
    }
    fn meta(&self, meta: &Value, path: &str) -> Result<()> {
        object(
            meta,
            &[
                "name",
                "span",
                "source_text",
                "attr_info",
                "is_local",
                "opacity",
                "lang_item",
                "diagnostic_item",
            ],
            path,
        )?;
        for part in array(&meta["name"], None, &format!("{path}.name"))? {
            let (tag, value) = variant(part, path)?;
            need(["Ident", "Impl"].contains(&tag), Code::NameTag, path, tag)?;
            if tag == "Ident" {
                let parts = array(value, Some(2), path)?;
                need(
                    parts[0].is_string(),
                    Code::Name,
                    path,
                    "identifier must be text",
                )?;
                natural_value(&parts[1], path)?;
            } else {
                let (tag, value) = variant(value, path)?;
                need(["Ty", "Trait"].contains(&tag), Code::NameTag, path, tag)?;
                if tag == "Trait" {
                    DeclarationId::parse(value, path)?;
                    self.lookup_ref("trait_impls", value, path)?;
                } else {
                    object(value, &["params", "skip_binder", "kind"], path)?;
                    self.params(&value["params"], path)?;
                    self.ty(&value["skip_binder"], path)?;
                    need(
                        value["kind"] == "InherentImplBlock",
                        Code::NameTag,
                        path,
                        "unsupported receiver binder kind",
                    )?;
                }
            }
        }
        self.span(&meta["span"], path)
    }
    pub fn span(&self, span: &Value, path: &str) -> Result<()> {
        object(
            span,
            &["data", "generated_from_span"],
            &format!("{path}.span"),
        )?;
        let data = &span["data"];
        object(
            data,
            &["file_id", "beg", "end"],
            &format!("{path}.span.data"),
        )?;
        self.lookup_ref("files", &data["file_id"], &format!("{path}.span.file_id"))?;
        for key in ["beg", "end"] {
            for value in object(&data[key], &["line", "col"], path)?.values() {
                natural_value(value, path)?;
            }
        }
        Ok(())
    }
    fn params(&self, params: &Value, path: &str) -> Result<()> {
        object(
            params,
            &[
                "regions",
                "types",
                "const_generics",
                "trait_clauses",
                "regions_outlive",
                "types_outlive",
                "trait_type_constraints",
            ],
            path,
        )?;
        for category in ["regions", "types", "const_generics"] {
            for (index, value) in array(&params[category], None, &format!("{path}.{category}"))?
                .iter()
                .enumerate()
            {
                need(value["index"] == index, Code::GenericIndex, path, category)?;
            }
        }
        let clauses = array(&params["trait_clauses"], None, path)?;
        need(
            clauses.iter().enumerate().all(|(i, v)| v["clause_id"] == i),
            Code::GenericIndex,
            path,
            "trait clauses",
        )
    }
    fn signature(&self, sig: &Value, path: &str) -> Result<()> {
        object(
            sig,
            &["is_unsafe", "abi", "is_variadic", "inputs", "output"],
            path,
        )?;
        need(
            sig["is_unsafe"].is_boolean()
                && sig["abi"].is_string()
                && sig["is_variadic"].is_boolean(),
            Code::SignatureFields,
            path,
            "invalid signature effects",
        )?;
        for ty in array(&sig["inputs"], None, path)? {
            self.ty(ty, path)?;
        }
        self.ty(&sig["output"], path)
    }
    pub fn ty(&self, ty: &Value, path: &str) -> Result<()> {
        if ty == "Never" {
            return Ok(());
        }
        let (tag, value) = variant(ty, path)?;
        match tag {
            "Adt" => {
                object(value, &["id", "generics"], path)?;
                if value["id"] != "Tuple" {
                    let (tag, id) = variant(&value["id"], path)?;
                    need(tag == "Adt", Code::TypeTag, path, tag)?;
                    self.args(
                        &value["generics"],
                        Some(&self.lookup_ref("type_decls", id, path)?["generics"]),
                        path,
                        false,
                    )?;
                } else {
                    self.args(&value["generics"], None, path, false)?;
                }
            }
            "Literal" => need(
                if let Some(tag) = value.as_str() {
                    ["Bool", "Char"].contains(&tag)
                } else {
                    value.as_object().is_some_and(|m| {
                        m.keys()
                            .all(|k| ["Int", "UInt", "Float"].contains(&k.as_str()))
                    })
                },
                Code::LiteralType,
                path,
                canonical(value)?,
            )?,
            "TypeVar" => {
                let (tag, _) = variant(value, path)?;
                need(
                    ["Free", "Bound"].contains(&tag),
                    Code::TypeVariable,
                    path,
                    tag,
                )?;
                self.variable(value, path)?;
            }
            "Ref" => {
                let p = array(value, Some(3), path)?;
                self.region(&p[0], path, None)?;
                need(
                    ["Shared", "Mut"].contains(&p[2].as_str().unwrap_or_default()),
                    Code::Mutability,
                    path,
                    canonical(&p[2])?,
                )?;
                self.ty(&p[1], path)?;
            }
            "Slice" => self.ty(value, path)?,
            "Array" => {
                let p = array(value, Some(2), path)?;
                self.ty(&p[0], path)?;
                self.constant(&p[1], path)?;
            }
            "RawPtr" => {
                let p = array(value, Some(2), path)?;
                self.ty(&p[0], path)?;
            }
            "TraitType" => {
                array(value, None, path)?;
            }
            _ => return Err(Error::new(Code::TypeTag, path, tag)),
        }
        Ok(())
    }
    fn region(&self, value: &Value, path: &str, body_regions: Option<&Value>) -> Result<()> {
        if value == "Static" || value == "Erased" {
            return Ok(());
        }
        let (tag, id) = variant(value, path)?;
        need(["Var", "Body"].contains(&tag), Code::RegionTag, path, tag)?;
        if tag == "Body" {
            let number = natural_value(id, path)?;
            if let Some(count) = body_regions {
                need(
                    number < natural_value(count, path)?,
                    Code::RegionScope,
                    path,
                    number.to_string(),
                )?;
            }
        } else {
            self.variable(id, path)?;
        }
        Ok(())
    }
    fn variable(&self, value: &Value, path: &str) -> Result<()> {
        let (tag, id) = variant(value, path)?;
        if tag == "Free" {
            natural_value(id, path)?;
        } else if tag == "Bound" {
            let p = array(id, Some(2), path)?;
            natural_value(&p[0], path)?;
            natural_value(&p[1], path)?;
        } else {
            return Err(Error::new(Code::VariableScope, path, tag));
        }
        Ok(())
    }
    pub fn validate_variables(
        &self,
        value: &Value,
        scope: &Value,
        path: &str,
        body_regions: Option<&Value>,
        binders: &[BTreeMap<&str, usize>],
    ) -> Result<()> {
        let check = |variable: &Value, category: &str| -> Result<()> {
            self.variable(variable, path)?;
            let (tag, index) = variant(variable, path)?;
            if tag == "Free" {
                need(
                    membership_index(index, path)?.is_some_and(|i| {
                        i < scope[category].as_array().map(Vec::len).unwrap_or_default()
                    }),
                    Code::VariableScope,
                    path,
                    format!("{category} free index out of scope"),
                )?;
            } else {
                let p = array(index, Some(2), path)?;
                let d = membership_index(&p[0], path)?;
                let i = membership_index(&p[1], path)?;
                need(
                    d.and_then(|d| binders.get(d))
                        .and_then(|b| b.get(category))
                        .is_some_and(|n| i.is_some_and(|i| i < *n)),
                    Code::VariableScope,
                    path,
                    format!("{category} bound index out of scope"),
                )?;
            }
            Ok(())
        };
        if let Some(map) = value.as_object() {
            if exact(value, &["TypeVar"]) {
                return check(&value["TypeVar"], "types");
            }
            if exact(value, &["kind", "ty"]) && exact(&value["kind"], &["Var"]) {
                check(&value["kind"]["Var"], "const_generics")?;
                return self.validate_variables(&value["ty"], scope, path, body_regions, binders);
            }
            for (key, category) in [("Var", "regions"), ("Clause", "trait_clauses")] {
                if exact(value, &[key]) {
                    return check(&value[key], category);
                }
            }
            if exact(value, &["Body"]) {
                let id = natural_value(&value["Body"], path)?;
                let admitted = body_regions
                    .map(|n| natural_value(n, path).map(|n| id < n))
                    .transpose()?
                    .unwrap_or(false);
                return need(
                    admitted,
                    Code::RegionScope,
                    path,
                    "body region out of scope",
                );
            }
            if map.contains_key("params") && map.contains_key("skip_binder") {
                self.validate_variables(&value["params"], scope, path, body_regions, binders)?;
                let mut local = BTreeMap::new();
                for key in ["regions", "types", "const_generics", "trait_clauses"] {
                    local.insert(key, array(&value["params"][key], None, path)?.len());
                }
                let mut nested = vec![local];
                nested.extend_from_slice(binders);
                return self.validate_variables(
                    &value["skip_binder"],
                    scope,
                    path,
                    body_regions,
                    &nested,
                );
            }
            if exact(value, &["regions", "skip_binder"]) {
                let mut nested = vec![BTreeMap::from([(
                    "regions",
                    array(&value["regions"], None, path)?.len(),
                )])];
                nested.extend_from_slice(binders);
                return self.validate_variables(
                    &value["skip_binder"],
                    scope,
                    path,
                    body_regions,
                    &nested,
                );
            }
            for value in map.values() {
                self.validate_variables(value, scope, path, body_regions, binders)?;
            }
        } else if let Some(values) = value.as_array() {
            for value in values {
                self.validate_variables(value, scope, path, body_regions, binders)?;
            }
        }
        Ok(())
    }
    pub fn args(
        &self,
        args: &Value,
        params: Option<&Value>,
        path: &str,
        concrete: bool,
    ) -> Result<()> {
        let map = object(
            args,
            &["regions", "types", "const_generics", "trait_refs"],
            path,
        )?;
        for (key, value) in map {
            array(value, None, &format!("{path}.{key}"))?;
        }
        if let Some(params) = params {
            for (key, param) in [
                ("regions", "regions"),
                ("types", "types"),
                ("const_generics", "const_generics"),
                ("trait_refs", "trait_clauses"),
            ] {
                need(
                    array(&args[key], None, path)?.len()
                        == array(&params[param], None, path)?.len(),
                    Code::GenericArity,
                    path,
                    key,
                )?;
            }
        }
        for value in array(&args["regions"], None, path)? {
            self.region(value, path, None)?;
        }
        for value in array(&args["types"], None, path)? {
            self.ty(value, path)?;
            if concrete {
                self.canonical_type(value)?;
            }
        }
        for value in array(&args["const_generics"], None, path)? {
            self.constant(value, path)?;
            if concrete {
                need(
                    value["kind"].get("Literal").is_some(),
                    Code::UninstantiatedConst,
                    path,
                    canonical(value)?,
                )?;
            }
        }
        for value in array(&args["trait_refs"], None, path)? {
            self.trait_ref(value, path, concrete)?;
        }
        Ok(())
    }
    pub(super) fn trait_ref(&self, reference: &Value, path: &str, concrete: bool) -> Result<()> {
        object(reference, &["kind", "trait_decl_ref"], path)?;
        let bound = &reference["trait_decl_ref"];
        object(bound, &["regions", "skip_binder"], path)?;
        need(
            array(&bound["regions"], None, path)?.is_empty(),
            Code::HigherRankTrait,
            path,
            "bound trait regions unsupported",
        )?;
        let decl = &bound["skip_binder"];
        object(decl, &["id", "generics"], path)?;
        let trait_row = self.lookup_ref("trait_decls", &decl["id"], path)?;
        self.args(
            &decl["generics"],
            Some(&trait_row["generics"]),
            path,
            concrete,
        )?;
        let (tag, reference) = variant(&reference["kind"], path)?;
        if tag == "Clause" && !concrete {
            return self.variable(reference, path);
        }
        need(tag == "TraitImpl", Code::UninstantiatedTrait, path, tag)?;
        object(reference, &["id", "generics"], path)?;
        let impl_row = self.lookup_ref("trait_impls", &reference["id"], path)?;
        self.args(
            &reference["generics"],
            Some(&impl_row["generics"]),
            path,
            concrete,
        )?;
        let expected = self.substitute(&impl_row["impl_trait"], &reference["generics"])?;
        need(
            expected["id"] == decl["id"]
                && self.canonical_args(&expected["generics"])?
                    == self.canonical_args(&decl["generics"])?,
            Code::TraitInstanceBinding,
            path,
            "impl does not implement this exact instantiated trait",
        )
    }
    pub fn literal(&self, literal: &Value, path: &str) -> Result<Value> {
        let (tag, value) = variant(literal, path)?;
        if tag == "Bool" {
            need(value.is_boolean(), Code::Literal, path, "expected Bool")?;
            return Ok(bool_ty());
        }
        need(tag == "Scalar", Code::Literal, path, tag)?;
        let (sign, scalar) = variant(value, path)?;
        let scalar = array(scalar, Some(2), path)?;
        let ty = scalar[0].as_str().unwrap_or_default();
        let digits = scalar[1].as_str().unwrap_or_default();
        need(
            ["Unsigned", "Signed"].contains(&sign)
                && !digits.is_empty()
                && digits
                    .strip_prefix('-')
                    .unwrap_or(digits)
                    .bytes()
                    .all(|b| b.is_ascii_digit())
                && digits != "-",
            Code::Literal,
            path,
            canonical(literal)?,
        )?;
        let bits = match ty {
            "U8" | "I8" => 8,
            "U16" | "I16" => 16,
            "U32" | "I32" => 32,
            "U64" | "I64" | "Usize" | "Isize" => 64,
            "U128" | "I128" => 128,
            _ => 0,
        };
        need(
            bits != 0
                && ((sign == "Unsigned" && ty.starts_with('U'))
                    || (sign == "Signed" && ty.starts_with('I'))),
            Code::Literal,
            path,
            ty,
        )?;
        let zero = digits
            .strip_prefix('-')
            .unwrap_or(digits)
            .bytes()
            .all(|b| b == b'0');
        let fits = if sign == "Unsigned" {
            (if zero { Ok(0) } else { digits.parse::<u128>() })
                .is_ok_and(|n| bits == 128 || n < (1u128 << bits))
        } else {
            digits.parse::<i128>().is_ok_and(|n| {
                bits == 128 || (n >= -(1i128 << (bits - 1)) && n < (1i128 << (bits - 1)))
            })
        };
        need(fits, Code::LiteralRange, path, digits)?;
        Ok(if sign == "Unsigned" {
            projected!(self.payload, {"Literal":{"UInt":ty}})
        } else {
            projected!(self.payload, {"Literal":{"Int":ty}})
        })
    }
    pub fn constant(&self, value: &Value, path: &str) -> Result<()> {
        object(value, &["kind", "ty"], path)?;
        self.ty(&value["ty"], path)?;
        let (tag, data) = variant(&value["kind"], path)?;
        match tag {
            "Literal" => need(
                self.literal(data, path)? == value["ty"],
                Code::ConstantType,
                path,
                canonical(value)?,
            )?,
            "Adt" => {
                let data = array(data, Some(2), path)?;
                for field in array(&data[1], None, path)? {
                    self.constant(field, path)?;
                }
            }
            "Var" => self.variable(data, path)?,
            _ => {
                return Err(Error::new(
                    Code::ConstantEffects,
                    path,
                    format!("{tag} is outside the declared constant fragment"),
                ));
            }
        }
        Ok(())
    }
    pub fn canonical_type(&self, ty: &Value) -> Result<Value> {
        if ty == "Never" {
            return self.payload.copy(ty);
        }
        let (tag, value) = variant(ty, "type identity")?;
        need(
            !["TypeVar", "TraitType", "RawPtr"].contains(&tag),
            Code::UninstantiatedType,
            "type identity",
            tag,
        )?;
        Ok(match tag {
            "Adt" => {
                projected!(self.payload, {"Adt":{"id":if value["id"] == "Tuple" {projected!(self.payload, "Tuple")} else {self.nominal_identity(&value["id"]["Adt"])?},"generics":self.canonical_args(&value["generics"])?}})
            }
            "Ref" => {
                projected!(self.payload, {"Ref":["Erased",self.canonical_type(&value[1])?,value[2]]})
            }
            "Slice" => projected!(self.payload, {"Slice":self.canonical_type(value)?}),
            "Array" => {
                projected!(self.payload, {"Array":[self.canonical_type(&value[0])?,self.canonical_constant(&value[1])?]})
            }
            _ => self.payload.copy(ty)?,
        })
    }
    pub fn nominal_identity(&self, id: &Value) -> Result<Value> {
        let key = DeclarationId::parse(id, "nominal type identity")?;
        if let Some(value) = self.nominals.borrow().get(&key) {
            return self.payload.copy(value);
        }
        let row = self.lookup_ref("type_decls", id, "nominal type identity")?;
        let provenance = self.provenance(row)?;
        let mut parameters = serde_json::Map::new();
        for key in ["regions", "types", "const_generics", "trait_clauses"] {
            parameters.insert(
                key.to_owned(),
                projected!(
                    self.payload,
                    array(&row["generics"][key], None, "nominal type identity")?.len()
                ),
            );
        }
        let result = projected!(self.payload, {"name":self.checked_name(&row["item_meta"])?,"fullName":self.nominal_references(&row["item_meta"]["name"])?,"source":provenance["source"],"span":provenance["span"],"opacity":row["item_meta"]["opacity"],"parameters":parameters});
        self.nominals
            .borrow_mut()
            .insert(key, self.payload.copy(&result)?);
        Ok(result)
    }
    fn nominal_references(&self, value: &Value) -> Result<Value> {
        if let Some(map) = value.as_object() {
            if exact(value, &["id", "generics"]) && exact(&value["id"], &["Adt"]) {
                let target = self.lookup_ref(
                    "type_decls",
                    &value["id"]["Adt"],
                    "nominal receiver identity",
                )?;
                let provenance = self.provenance(target)?;
                let disambiguators = array(
                    &target["item_meta"]["name"],
                    None,
                    "nominal receiver identity",
                )?
                .iter()
                .filter_map(|v| v.get("Ident").map(|v| self.payload.copy(&v[1])))
                .collect::<Result<Vec<_>>>()?;
                return Ok(
                    projected!(self.payload, {"id":{"name":self.checked_name(&target["item_meta"])?,"disambiguators":disambiguators,"source":provenance["source"],"span":provenance["span"]},"generics":self.nominal_references(&value["generics"])?}),
                );
            }
            self.payload.container()?;
            return map
                .iter()
                .map(|(k, v)| {
                    self.payload.reserve(k)?;
                    self.payload.charge(2)?;
                    Ok((k.clone(), self.nominal_references(v)?))
                })
                .collect::<Result<serde_json::Map<_, _>>>()
                .map(Value::Object);
        }
        if let Some(values) = value.as_array() {
            self.payload.container()?;
            self.payload.charge(values.len().saturating_sub(1))?;
            return values
                .iter()
                .map(|v| self.nominal_references(v))
                .collect::<Result<Vec<_>>>()
                .map(Value::Array);
        }
        self.payload.copy(value)
    }
    pub fn named_nominal(&self, expected: &str) -> Result<Value> {
        let candidates = self
            .rows("type_decls")?
            .into_iter()
            .filter(|v| name(&v["item_meta"]) == expected)
            .collect::<Vec<_>>();
        need(
            candidates.len() == 1,
            Code::AmbiguousNominalIdentity,
            "primitive type identity",
            expected,
        )?;
        self.nominal_identity(&candidates[0]["def_id"])
    }
    pub fn type_name(ty: &Value) -> Option<&str> {
        let id = &ty["Adt"]["id"];
        if id.is_object() {
            id["name"].as_str()
        } else {
            id.as_str()
        }
    }
    fn canonical_constant(&self, value: &Value) -> Result<Value> {
        need(
            value["kind"].get("Literal").is_some(),
            Code::UninstantiatedConst,
            "const identity",
            canonical(value)?,
        )?;
        Ok(projected!(self.payload, {"kind":value["kind"],"ty":self.canonical_type(&value["ty"])?}))
    }
    pub fn canonical_args(&self, args: &Value) -> Result<Value> {
        let regions = array(&args["regions"], None, "generic identity")?.len();
        self.payload.nodes(regions)?;
        self.payload.charge(regions.checked_mul(9).ok_or_else(|| {
            Error::new(
                Code::ResourceLimit,
                "projection",
                "projected JSON construction exceeds byte bound",
            )
        })?)?;
        Ok(
            projected!(self.payload, {"regions":vec!["Erased";regions],"types":array(&args["types"],None,"generic identity")?.iter().map(|v|self.canonical_type(v)).collect::<Result<Vec<_>>>()?,"const_generics":array(&args["const_generics"],None,"generic identity")?.iter().map(|v|self.canonical_constant(v)).collect::<Result<Vec<_>>>()?,"trait_refs":array(&args["trait_refs"],None,"generic identity")?.iter().map(|v|self.canonical_trait(v)).collect::<Result<Vec<_>>>()?}),
        )
    }
    pub fn canonical_trait(&self, reference: &Value) -> Result<Value> {
        let (tag, value) = variant(&reference["kind"], "trait identity")?;
        need(
            tag == "TraitImpl",
            Code::UninstantiatedTrait,
            "trait identity",
            tag,
        )?;
        let impl_row = self.lookup_ref("trait_impls", &value["id"], "trait identity")?;
        let decl = &reference["trait_decl_ref"]["skip_binder"];
        Ok(
            projected!(self.payload, {"implementation":{"name":self.checked_name(&impl_row["item_meta"])?,"span":self.provenance(impl_row)?["span"],"arguments":self.canonical_args(&value["generics"])?},"trait":self.checked_name(&self.lookup_ref("trait_decls",&decl["id"],"trait identity")?["item_meta"])?,"arguments":self.canonical_args(&decl["generics"])?}),
        )
    }
    pub fn provenance(&self, row: &Value) -> Result<Value> {
        let meta = &row["item_meta"];
        let span = &meta["span"]["data"];
        let file = self.lookup_ref("files", &span["file_id"], "source identity")?;
        let (tag, file_name) = variant(&file["name"], "source identity")?;
        need(tag == "Local", Code::SourceIdentity, "source identity", tag)?;
        let file_name = file_name.as_str().ok_or_else(|| {
            Error::new(
                Code::SourceIdentity,
                "source identity",
                "expected path text",
            )
        })?;
        self.payload.reserve(file_name)?;
        let mut normalized = file_name.replace('\\', "/");
        for prefix in ["intuit/src/", "intuitif/src/", "intuitif/examples/support/"] {
            if let Some(offset) = normalized.find(prefix) {
                self.payload.reserve(&normalized[offset..])?;
                normalized = normalized[offset..].to_owned();
                break;
            }
        }
        if file_name == "root.rs" {
            normalized = "proofs/MinervaExtract/intuitif-capture/root.rs".to_owned();
        }
        Ok(
            projected!(self.payload, {"source":normalized,"span":{"beg":span["beg"],"end":span["end"]},"opacity":meta["opacity"],"langItem":meta["lang_item"],"diagnosticItem":meta["diagnostic_item"],"attributes":meta["attr_info"],"sourceText":meta["source_text"]}),
        )
    }
    pub fn identity(&self, decl: &Value, args: &Value) -> Result<Value> {
        let sig = self.substitute(&decl["signature"], args)?;
        let mut result = projected!(self.payload, {"name":self.checked_name(&decl["item_meta"])?,"provenance":self.provenance(decl)?,"signature":{"inputs":array(&sig["inputs"],None,"signature identity")?.iter().map(|v|self.canonical_type(v)).collect::<Result<Vec<_>>>()?,"output":self.canonical_type(&sig["output"])?},"genericArgs":self.canonical_args(args)?,"traitBindings":[]});
        if decl["src"].get("TraitImpl").is_some() {
            let src = self.substitute(&decl["src"]["TraitImpl"], args)?;
            let impl_row =
                self.lookup_ref("trait_impls", &src["impl_ref"]["id"], "function source")?;
            result["traitBindings"] = projected!(self.payload, {"impl":self.provenance(impl_row)?,"implementationArgs":self.canonical_args(&src["impl_ref"]["generics"])?,"trait":self.checked_name(&self.lookup_ref("trait_decls",&src["trait_ref"]["id"],"function source")?["item_meta"])?,"traitArgs":self.canonical_args(&src["trait_ref"]["generics"])?,"item":src["item_id"]});
        }
        let mut full_name = Vec::new();
        for part in array(&decl["item_meta"]["name"], None, "function source")? {
            full_name.push(if part.get("Ident").is_some() {self.payload.copy(part)?} else if part["Impl"].get("Ty").is_some() {
                let receiver=&part["Impl"]["Ty"];
                projected!(self.payload, {"Impl":{"receiver":self.canonical_type(&self.substitute(&unbind_with_budget(&receiver["skip_binder"], &self.payload)?,args)?)?,"kind":receiver["kind"],"params":receiver["params"]}})
            } else {projected!(self.payload, {"Impl":{"trait":result["traitBindings"]}})});
        }
        result["provenance"]["fullName"] = projected!(self.payload, full_name);
        Ok(result)
    }
    pub fn service(&self) -> Result<Value> {
        let rows = self
            .rows("fun_decls")?
            .into_iter()
            .filter(|r| name(&r["item_meta"]) == SERVICE_NAME)
            .collect::<Vec<_>>();
        need(
            rows.len() == 1,
            Code::ServiceIdentity,
            "service",
            "expected one concrete Query.evaluate; supply explicit service capture for an isolated baseline",
        )?;
        let row = &rows[0];
        need(
            ["types", "const_generics", "trait_clauses"]
                .iter()
                .all(|k| row["generics"][k].as_array().is_some_and(Vec::is_empty)),
            Code::ServiceIdentity,
            "service",
            "generic service unsupported",
        )?;
        let identity = self.identity(
            row,
            &self.erased_args(array(&row["generics"]["regions"], None, "service")?.len())?,
        )?;
        need(
            identity["signature"]["inputs"]
                .as_array()
                .is_some_and(|v| !v.is_empty())
                && Self::type_name(&identity["signature"]["inputs"][0])
                    == Some("intuit::query::Query")
                && identity["provenance"]["source"]
                    .as_str()
                    .is_some_and(|v| v.ends_with("intuit/src/evaluate.rs")),
            Code::ServiceIdentity,
            "service",
            "wrong Query receiver or source",
        )?;
        Ok(identity)
    }
}

enum SchemaFrame<'a> {
    Object(serde_json::map::Iter<'a>, usize),
    Array(std::iter::Enumerate<std::slice::Iter<'a, Value>>, usize),
}

#[cfg(test)]
#[derive(Default)]
pub(super) struct SchemaTraversalStats {
    pub max_frames: usize,
    pub max_path_bytes: usize,
    pub max_auxiliary_bytes: usize,
}

#[cfg(test)]
pub(super) fn schema_envelopes_workspace(document: &Value) -> Result<SchemaTraversalStats> {
    let mut stats = SchemaTraversalStats::default();
    schema_envelopes_observed(document, |path_bytes, frames, auxiliary_bytes| {
        stats.max_frames = stats.max_frames.max(frames);
        stats.max_path_bytes = stats.max_path_bytes.max(path_bytes);
        stats.max_auxiliary_bytes = stats.max_auxiliary_bytes.max(auxiliary_bytes);
    })?;
    Ok(stats)
}

pub(super) fn schema_envelopes(document: &Value) -> Result<()> {
    schema_envelopes_observed(document, |_, _, _| {})
}

fn schema_envelopes_observed(
    document: &Value,
    mut observe_workspace: impl FnMut(usize, usize, usize),
) -> Result<()> {
    use std::fmt::Write as _;

    let schema: Value = serde_json::from_str(include_str!("schema.json"))
        .map_err(|_| Error::new(Code::Internal, "schema", "invalid embedded schema"))?;
    let mut records = BTreeSet::new();
    for record in array(&schema["records"], None, "schema")?
        .iter()
        .chain(std::iter::once(&schema["options"]))
    {
        let mut fields = array(record, None, "schema")?
            .iter()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect::<Vec<_>>();
        fields.sort();
        records.insert(fields);
    }
    let tags = array(&schema["tags"], None, "schema")?
        .iter()
        .filter_map(Value::as_str)
        .collect::<BTreeSet<_>>();
    // Retain one cursor per active container and one diagnostic path. Queuing
    // every sibling with a copied ancestor path amplifies deep, wide inputs.
    let mut path = "$".to_owned();
    let mut frames = Vec::new();
    let mut current = Some(document);
    loop {
        observe_workspace(
            path.len(),
            frames.len(),
            path.capacity() + frames.capacity() * std::mem::size_of::<SchemaFrame<'_>>(),
        );
        if let Some(value) = current.take() {
            if let Some(map) = value.as_object() {
                let mut fields = map.keys().cloned().collect::<Vec<_>>();
                fields.sort();
                need(
                    fields.is_empty()
                        || records.contains(&fields)
                        || (fields.len() == 1 && tags.contains(fields[0].as_str())),
                    Code::UnknownSemanticFields,
                    &path,
                    fields.join(","),
                )?;
                frames.push(SchemaFrame::Object(map.iter(), path.len()));
            } else if let Some(values) = value.as_array() {
                frames.push(SchemaFrame::Array(values.iter().enumerate(), path.len()));
            }
            continue;
        }
        let Some(frame) = frames.last_mut() else {
            return Ok(());
        };
        // The previous LIFO worklist visited siblings in reverse insertion or
        // index order; keep that diagnostic precedence when advancing a cursor.
        current = match frame {
            SchemaFrame::Object(children, length) => {
                path.truncate(*length);
                children.next_back().map(|(key, value)| {
                    path.push('.');
                    path.push_str(key);
                    value
                })
            }
            SchemaFrame::Array(children, length) => {
                path.truncate(*length);
                children.next_back().map(|(index, value)| {
                    write!(path, "[{index}]").expect("writing to a String cannot fail");
                    value
                })
            }
        };
        if current.is_none() {
            frames.pop();
        }
    }
}
