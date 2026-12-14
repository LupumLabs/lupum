use super::decoder::Decoder;
use super::helpers::*;
use super::*;
use crate::proof_tooling::{ErrorCode as Code, JsonProfile, decode_json, sha256};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

mod primitives;
mod statements;

/// Projects the admitted finite structured fragment from the actual capture.
/// Owned JSON construction, including intermediate copies, has a separate
/// aggregate 256 MiB encoded-byte / 32 million token allowance checked before
/// payload materialization. These construction limits are independent of the
/// input and emitter limits and do not estimate allocator memory.
pub fn produce(
    raw: &[u8],
    root: Option<&str>,
    service_capture: Option<&[u8]>,
) -> Result<Projection> {
    produce_with_budget(
        raw,
        root,
        service_capture,
        &ProjectionBudget::new(PROJECTED_BYTES),
    )
}

pub(super) fn produce_with_budget(
    raw: &[u8],
    root: Option<&str>,
    service_capture: Option<&[u8]>,
    payload: &ProjectionBudget,
) -> Result<Projection> {
    let root = root.unwrap_or("settled_prepare_applicable");
    let mut decoder =
        Decoder::new_with_budget(&decode_json(raw, JsonProfile::Intuitif)?, payload.clone())?;
    let anchor = service_capture
        .map(|raw| {
            Decoder::new_with_budget(&decode_json(raw, JsonProfile::Intuitif)?, payload.clone())
                .and_then(|d| d.service())
        })
        .transpose()?;
    let mut value = decoder.project(root, anchor.as_ref())?;
    value["manifest"] = projected!(payload, {"schema":1,"charonSchema":CHARON_SCHEMA,"captureSha256":sha256(raw),"serviceCaptureSha256":service_capture.map(sha256),"rootName":root,"phase":value["scope"]["phase"],"pins":pins(),"callableInstances":value["callables"].as_array().map_or(0,Vec::len),"primitiveContracts":value["contracts"].as_array().map_or(0,Vec::len),"declaredFunctions":decoder.tables["fun_decls"].len(),"rootIdentity":value["scope"]["rootIdentity"],"serviceIdentity":value["scope"]["service"],"summaryRootMayEnter":value["summary"][value["scope"]["root"].as_u64().unwrap_or_default() as usize]["mayEnter"],"projection":"ordinary structured LLBC; complete selected control/operands; region values erased after scope/arity validation","trustPremises":["DecodeAdequate","PrefixEntryCoverage","PrimitiveAdequacy"],"preciseDrops":false});
    payload.reserve(&value)?;
    super::model::from_value(&value)
}

/// Computes conservative service-entry reachability over typed finite data.
pub fn compute_summary(
    callables: &[Callable],
    contracts: &[PrimitiveContract],
    scope: &Scope,
) -> Result<Vec<SummaryEntry>> {
    let payload = ProjectionBudget::new(PROJECTED_BYTES);
    let values = summary_values_with_budget(
        &payload.copy(callables)?,
        &payload.copy(contracts)?,
        &payload.copy(scope)?,
        &payload,
    )?;
    serde_json::from_value(values).map_err(model_error)
}

/// Diagnostic mirror only; emitted Lean Core.check remains the acceptance gate.
pub fn candidate_is_postfixed(projection: &Projection, certificate: &Value) -> bool {
    let Some(entries) = certificate["entries"].as_array() else {
        return false;
    };
    let payload = ProjectionBudget::new(PROJECTED_BYTES);
    if !exact(certificate, &["scope", "entries"])
        || payload.copy(&projection.scope).ok().as_ref() != Some(&certificate["scope"])
    {
        return false;
    }
    let Ok(expected) = compute_summary(
        &projection.callables,
        &projection.contracts,
        &projection.scope,
    ) else {
        return false;
    };
    entries.len() == expected.len()
        && entries.iter().zip(expected).all(|(a, b)| {
            a.is_object()
                && a["instance"] == b.instance.0
                && a["phase"] == b.phase.as_str()
                && a["mayEnter"].as_bool().is_some_and(|v| !b.may_enter || v)
        })
}

fn model_error(error: serde_json::Error) -> Error {
    Error::new(Code::MalformedSyntax, "$", error.to_string())
}

impl Decoder {
    pub(super) fn add_instance(&mut self, id: &Value, args: &Value, path: &str) -> Result<usize> {
        let row = self.lookup_ref("fun_decls", id, path)?;
        let signature = &row["signature"];
        need(
            signature["is_unsafe"] == false
                && signature["abi"] == "Rust"
                && signature["is_variadic"] == false,
            Code::SignatureEffects,
            path,
            "unsafe/foreign/variadic selected callable unsupported",
        )?;
        self.args(args, Some(&row["generics"]), path, true)?;
        let key = self
            .payload
            .canonical(&projected!(self.payload, [id, self.canonical_args(args)?]))?;
        if let Some(index) = self.instance_keys.get(&key) {
            return Ok(*index);
        }
        need(
            self.instances.len() < MAX_INSTANCES,
            Code::ResourceLimit,
            path,
            "concrete instance bound exceeded",
        )?;
        let row = self.payload.copy(row)?;
        let index = self.instances.len();
        self.instance_keys.insert(key, index);
        let identity = self.identity(&row, args)?;
        let normalized = self.payload.canonical(&identity)?;
        need(
            !self.instance_identities.contains_key(&normalized),
            Code::CallableIdentityCollision,
            path,
            "distinct concrete declarations normalize to one callable identity",
        )?;
        self.instance_identities.insert(normalized, index);
        self.instances
            .push(projected!(self.payload, {"instance":index,"declaration":id,"identity":@move identity,"body":null}));
        self.pending
            .push((index, row, erase_regions(args, &self.payload)?));
        Ok(index)
    }
    pub(super) fn add_contract(
        &mut self,
        key: &Value,
        callbacks: Vec<Value>,
        direct_entries: Vec<Value>,
    ) -> Result<()> {
        if self.contract_keys.insert(self.payload.canonical(key)?) {
            self.contracts
                .push(projected!(self.payload, {"key":key,"directEntries":@array direct_entries,"callbacks":@array callbacks}));
        }
        Ok(())
    }
    pub(super) fn typed(&self, ty: &Value, payload: &Value) -> Result<Value> {
        Ok(projected!(self.payload, {"ty":self.canonical_type(ty)?,"payload":payload}))
    }
    pub(super) fn same(&self, left: &Value, right: &Value, path: &str, detail: &str) -> Result<()> {
        need(
            self.canonical_type(left)? == self.canonical_type(right)?,
            Code::TypeBinding,
            path,
            detail,
        )
    }
    pub(super) fn fields(&self, ty: &Value, variant_id: &Value, path: &str) -> Result<Vec<Value>> {
        need(
            ty.get("Adt").is_some(),
            Code::FieldBinding,
            path,
            "field base is not an ADT",
        )?;
        let reference = &ty["Adt"];
        if reference["id"] == "Tuple" {
            return array(&reference["generics"]["types"], None, path)?
                .iter()
                .map(|v| self.payload.copy(v))
                .collect();
        }
        let row = self.lookup("type_decls", &reference["id"]["Adt"], path)?;
        let (tag, value) = variant(&row["kind"], path)?;
        let selected = if tag == "Struct" {
            need(
                variant_id.is_null(),
                Code::FieldBinding,
                path,
                "struct has a variant",
            )?;
            self.payload.copy(value)?
        } else if tag == "Enum" {
            let variants = array(value, None, path)?;
            let index = variant_id.as_u64().and_then(|n| usize::try_from(n).ok());
            need(
                index.is_some_and(|i| i < variants.len()),
                Code::FieldBinding,
                path,
                "enum variant missing/out of range",
            )?;
            self.payload
                .copy(&variants[index.unwrap_or_default()]["fields"])?
        } else {
            return Err(Error::new(
                Code::FieldBinding,
                path,
                format!("{tag} layout unsupported"),
            ));
        };
        array(&selected, None, path)?
            .iter()
            .map(|x| self.substitute(&x["ty"], &reference["generics"]))
            .collect()
    }
    fn body(&mut self, row: &Value, args: &Value, identity: &Value, path: &str) -> Result<Value> {
        let value = &row["body"];
        if value == "Opaque" {
            return self.opaque(row, args, identity, path);
        }
        let (tag, body) = variant(value, path)?;
        need(
            tag == "Structured",
            Code::BodyForm,
            path,
            "missing structured body; RawMir excluded",
        )?;
        let count = &body["bound_body_regions"];
        natural_value(count, path)?;
        self.validate_variables(body, &row["generics"], path, Some(count), &[])?;
        let body = self.substitute(body, args)?;
        object(
            &body,
            &["span", "bound_body_regions", "locals", "body", "comments"],
            path,
        )?;
        self.span(&body["span"], path)?;
        object(&body["locals"], &["arg_count", "locals"], path)?;
        let locals = array(&body["locals"]["locals"], None, path)?;
        need(
            !locals.is_empty() && locals.iter().enumerate().all(|(i, x)| x["index"] == i),
            Code::LocalBinding,
            path,
            "duplicate/missing local indices",
        )?;
        let inputs = array(&identity["signature"]["inputs"], None, path)?;
        need(
            body["locals"]["arg_count"] == inputs.len(),
            Code::SignatureBodyBinding,
            path,
            "argument count differs",
        )?;
        let actual = locals
            .iter()
            .skip(1)
            .take(inputs.len())
            .map(|l| self.canonical_type(&l["ty"]))
            .collect::<Result<Vec<_>>>()?;
        need(
            self.canonical_type(&locals[0]["ty"])? == identity["signature"]["output"]
                && actual == *inputs,
            Code::SignatureBodyBinding,
            path,
            "argument/return locals differ from signature",
        )?;
        ids(
            &body["body"],
            &mut BTreeSet::new(),
            &mut BTreeSet::new(),
            path,
            &self.payload,
        )?;
        Ok(
            projected!(self.payload, {"structured":@move self.block(&body["body"],locals,0,path)?,"retained":{"span":body["span"],"locals":body["locals"],"bound_body_regions":count,"comments":body["comments"]}}),
        )
    }
    fn project(&mut self, root_name: &str, service_anchor: Option<&Value>) -> Result<Value> {
        let phase = Phase::for_root(root_name)
            .ok_or_else(|| Error::new(Code::RootPhase, "root", root_name))?;
        let candidates = self
            .rows("fun_decls")?
            .into_iter()
            .filter(|f| name(&f["item_meta"]) == format!("intuitif_capture::{root_name}"))
            .collect::<Vec<_>>();
        need(
            candidates.len() == 1,
            Code::RootIdentity,
            "root",
            "expected one concrete exported wrapper",
        )?;
        let row = &candidates[0];
        need(
            row["item_meta"]["is_local"] == true
                && row["item_meta"]["opacity"] == "Transparent"
                && ["types", "const_generics", "trait_clauses"]
                    .iter()
                    .all(|k| row["generics"][k].as_array().is_some_and(Vec::is_empty)),
            Code::RootIdentity,
            "root",
            "root must be concrete transparent local wrapper",
        )?;
        let root = self.add_instance(
            &row["def_id"],
            &self.erased_args(array(&row["generics"]["regions"], None, "root")?.len())?,
            "root",
        )?;
        let service = service_anchor.map_or_else(|| self.service(), |v| self.payload.copy(v))?;
        if self
            .rows("fun_decls")?
            .iter()
            .any(|f| name(&f["item_meta"]) == SERVICE_NAME)
        {
            need(
                service == self.service()?,
                Code::ServiceIdentity,
                "service",
                "auxiliary anchor differs from captured service",
            )?;
        }
        need(
            service["name"] == SERVICE_NAME,
            Code::ServiceIdentity,
            "service",
            "wrong designated service",
        )?;
        let mut next = 0;
        while next < self.pending.len() {
            let (instance, declaration, args) =
                std::mem::replace(&mut self.pending[next], (0, Value::Null, Value::Null));
            next += 1;
            let identity = self.payload.copy(&self.instances[instance]["identity"])?;
            let body = self.body(
                &declaration,
                &args,
                &identity,
                &format!("fun[{}]/instance[{instance}]", declaration["def_id"]),
            )?;
            self.instances[instance]["body"] = body;
        }
        let scope = projected!(self.payload, {"root":root,"rootIdentity":self.instances[root]["identity"],"phase":phase.as_str(),"service":@move service});
        let mut selected = self
            .instances
            .iter()
            .map(|x| DeclarationId::parse(&x["declaration"], "declaration context"))
            .collect::<Result<Vec<_>>>()?;
        selected.sort_unstable();
        selected.dedup();
        let mut options = self.payload.copy(&self.t["options"])?;
        options["dest_file"] = Value::Null;
        options["dest_dir"] = Value::Null;
        let rustc_args = array(&options["rustc_args"], None, "options")?;
        need(
            rustc_args.iter().all(Value::is_string),
            Code::MalformedSyntax,
            "$",
            "rustc arguments must be strings",
        )?;
        options["rustc_args"] = projected!(
            self.payload,
            rustc_args
                .iter()
                .map(|v| Ok(
                    if v.as_str().is_some_and(|s| s.starts_with("-Zdump-mir-dir=")) {
                        projected!(self.payload, "-Zdump-mir-dir=<capture-output>")
                    } else {
                        self.payload.copy(v)?
                    }
                ))
                .collect::<Result<Vec<_>>>()?
        );
        let declarations = selected
            .iter()
            .map(|i| {
                self.without(
                    self.lookup_ref(
                        "fun_decls",
                        &projected!(self.payload, i),
                        "declaration context",
                    )?,
                    &["body"],
                )
            })
            .collect::<Result<Vec<_>>>()?;
        let bindings = self.instances.iter().map(|x| Ok(projected!(self.payload, {
            "instanceId":x["instance"],"retained":x["body"].get("retained").unwrap_or(&Value::Null)
        }))).collect::<Result<Vec<_>>>()?;
        let source = projected!(self.payload, {"charonSchema":CHARON_SCHEMA,"options":@move options,"targetInformation":self.t["target_information"],"declarationContext":@array declarations,"typeDeclarations":@array self.rows("type_decls")?,"traitDeclarations":@array self.rows("trait_decls")?,"traitImplementations":@array self.rows("trait_impls")?,"globalDeclarations":@array self.rows("global_decls")?,"bodyBindings":@array bindings});
        let instances = self.payload.array(std::mem::take(&mut self.instances))?;
        let contracts = self.payload.array(std::mem::take(&mut self.contracts))?;
        let summary = summary_values_with_budget(&instances, &contracts, &scope, &self.payload)?;
        Ok(
            projected!(self.payload, {"callables":@move instances,"contracts":@move contracts,"scope":@move scope,"summary":@move summary,"manifest":{},"source":@move source}),
        )
    }
}

fn ids(
    value: &Value,
    statements: &mut BTreeSet<String>,
    blocks: &mut BTreeSet<String>,
    path: &str,
    payload: &ProjectionBudget,
) -> Result<()> {
    if let Some(map) = value.as_object() {
        for (fields, seen, code) in [
            (
                &["span", "id", "kind", "comments_before"][..],
                &mut *statements,
                Code::DuplicateStatementId,
            ),
            (
                &["span", "id", "statements"][..],
                &mut *blocks,
                Code::DuplicateBlockId,
            ),
        ] {
            if exact(value, fields) {
                let id = payload.canonical(&value["id"])?;
                payload.reserve(&id)?;
                need(seen.insert(id.clone()), code, path, id)?;
            }
        }
        for value in map.values() {
            ids(value, statements, blocks, path, payload)?;
        }
    } else if let Some(values) = value.as_array() {
        for value in values {
            ids(value, statements, blocks, path, payload)?;
        }
    }
    Ok(())
}

fn dependencies(
    statement: &Value,
    contracts: &BTreeMap<String, &Value>,
    payload: &ProjectionBudget,
) -> Result<Vec<u64>> {
    let (tag, value) = variant(statement, "summary")?;
    match tag {
        "call" => {
            payload.charge(21)?;
            payload.nodes(1)?;
            let mut out = vec![u64_index(&value["site"]["target"], "summary")?];
            out.extend(dependencies(&value["onUnwind"], contracts, payload)?);
            Ok(out)
        }
        "block" | "switch" => {
            let mut out = Vec::new();
            for value in array(
                &value[if tag == "block" {
                    "statements"
                } else {
                    "branches"
                }],
                None,
                "summary",
            )? {
                out.extend(dependencies(value, contracts, payload)?);
            }
            Ok(out)
        }
        "loop" => dependencies(&value["body"], contracts, payload),
        "atom" => {
            let key = payload.canonical(&value["primitive"])?;
            let c = contracts.get(&key).ok_or_else(|| {
                Error::new(
                    Code::MissingPrimitiveContract,
                    "summary",
                    key.chars().take(120).collect::<String>(),
                )
            })?;
            array(&c["callbacks"], None, "summary")?
                .iter()
                .map(|c| {
                    payload.charge(21)?;
                    payload.nodes(1)?;
                    u64_index(&c["target"], "summary")
                })
                .collect()
        }
        _ => Ok(Vec::new()),
    }
}

#[cfg(test)]
pub(super) fn summary_values(callables: &Value, registry: &Value, scope: &Value) -> Result<Value> {
    summary_values_with_budget(
        callables,
        registry,
        scope,
        &ProjectionBudget::new(PROJECTED_BYTES),
    )
}
fn summary_values_with_budget(
    callables: &Value,
    registry: &Value,
    scope: &Value,
    payload: &ProjectionBudget,
) -> Result<Value> {
    let mut contracts = BTreeMap::new();
    for contract in array(registry, None, "summary")? {
        need(
            contracts
                .insert(payload.canonical(&contract["key"])?, contract)
                .is_none(),
            Code::DuplicatePrimitiveContract,
            "summary",
            "contract key conflict",
        )?;
    }
    let mut edges = BTreeMap::new();
    let mut values = BTreeMap::new();
    for callable in array(callables, None, "summary")? {
        let instance = u64_index(&callable["instance"], "summary/instance")?;
        need(
            !values.contains_key(&instance),
            Code::DuplicateInstance,
            "summary",
            instance.to_string(),
        )?;
        let mut hit = callable["identity"] == scope["service"];
        let body = &callable["body"];
        let targets = if body.get("structured").is_some() {
            let targets = dependencies(&body["structured"], &contracts, payload)?;
            let mut todo = vec![&body["structured"]];
            while let Some(statement) = todo.pop() {
                let (tag, value) = variant(statement, "summary")?;
                if tag == "atom" {
                    let key = payload.canonical(&value["primitive"])?;
                    let c = contracts.get(&key).ok_or_else(|| {
                        Error::new(Code::MissingPrimitiveContract, "summary", &key)
                    })?;
                    hit |= array(&c["directEntries"], None, "summary")?.contains(&scope["service"]);
                } else if ["block", "switch"].contains(&tag) {
                    todo.extend(array(
                        &value[if tag == "block" {
                            "statements"
                        } else {
                            "branches"
                        }],
                        None,
                        "summary",
                    )?);
                } else if tag == "loop" {
                    todo.push(&value["body"]);
                } else if tag == "call" {
                    todo.push(&value["onUnwind"]);
                }
            }
            targets
        } else {
            let key = payload.canonical(&body["opaque"])?;
            let c = contracts.get(&key).ok_or_else(|| {
                Error::new(
                    Code::MissingPrimitiveContract,
                    "summary",
                    key.chars().take(120).collect::<String>(),
                )
            })?;
            hit |= array(&c["directEntries"], None, "summary")?.contains(&scope["service"]);
            array(&c["callbacks"], None, "summary")?
                .iter()
                .map(|c| {
                    payload.charge(21)?;
                    payload.nodes(1)?;
                    u64_index(&c["target"], "summary")
                })
                .collect::<Result<Vec<_>>>()?
        };
        edges.insert(instance, targets);
        values.insert(instance, hit);
    }
    need(
        edges
            .values()
            .all(|es| es.iter().all(|id| values.contains_key(id))),
        Code::MissingReference,
        "summary",
        "callee/callback missing",
    )?;
    loop {
        let mut changed = false;
        for (id, targets) in &edges {
            if !values[id] && targets.iter().any(|id| values[id]) {
                values.insert(*id, true);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(projected!(
        payload,
        values
            .iter()
            .map(|(id, hit)| Ok(
                projected!(payload, {"instance":id,"phase":scope["phase"],"mayEnter":hit})
            ))
            .collect::<Result<Vec<_>>>()?
    ))
}
