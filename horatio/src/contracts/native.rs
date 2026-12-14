//! Comparison before the verification-only predicate reaches the value backend.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::{
    MAX_DEPTH, MAX_VISITS, Nodes, Returned, Scalar, ScalarContract, array, attributes, refused,
};
use crate::{LlbcDocument, Refusal, parse_exact};

pub(super) fn compare(
    context: &ScalarContract<'_>,
    native: LlbcDocument<'_>,
) -> Result<(), Refusal> {
    let native = parse_exact(native.as_str())?;
    let annotated = parse_exact(context.document().as_str())?;
    let left = projection(&native, context, false)?;
    let right = projection(&annotated, context, true)?;
    if left != right {
        return Err(refused("native and annotated function structure differs"));
    }
    Ok(())
}

fn projection(
    document: &Value,
    context: &ScalarContract<'_>,
    annotated: bool,
) -> Result<Value, Refusal> {
    if document.get("charon_version") != Some(&json!("0.1.232"))
        || document.get("has_errors") != Some(&json!(false))
    {
        return Err(refused(
            "unsupported native compiler schema or extraction errors",
        ));
    }
    let globals = array(document, "/translated/global_decls")?;
    if globals.len() > 64 || globals.iter().any(|decl| !decl.is_null()) {
        return Err(refused(
            "native comparison requires function-only extraction",
        ));
    }
    let types = array(document, "/translated/type_decls")?;
    if matches!(context.returned(), Returned::Result(_)) && types.first().is_none_or(Value::is_null)
    {
        return Err(refused(
            "native comparison has unexpected type declarations",
        ));
    }
    let functions = array(document, "/translated/fun_decls")?;
    if functions.len() < if annotated { 2 } else { 1 }
        || functions.len() > 65
        || context.subject().get() != 0
        || context.predicate().get() != 1
    {
        return Err(refused(
            "native comparison requires one subject and its predicate",
        ));
    }
    let source = Nodes::new(document)?;
    let records = super::records::inspect(&source, context.returned())?;
    let closures = super::closures::inspect(document, &source, context.returned(), &records)?;
    // Annotated slots absent from native extraction: the subject's predicate and inert
    // helper predicates. Linked helpers keep their slot and lose only the link.
    let linked: BTreeMap<usize, usize> = if annotated {
        context
            .helper_postconditions()
            .iter()
            .map(|(helper, predicate)| (helper.get() as usize, predicate.get() as usize))
            .collect()
    } else {
        BTreeMap::new()
    };
    let dropped: BTreeSet<usize> = if annotated {
        std::iter::once(1).chain(linked.values().copied()).collect()
    } else {
        BTreeSet::new()
    };
    let mut declarations = Vec::new();
    let mut present = BTreeSet::new();
    let mut regions = BTreeMap::new();
    for (index, function) in functions.iter().enumerate() {
        if function.is_null() {
            declarations.push(Value::Null);
            continue;
        }
        if function.get("def_id").and_then(Value::as_u64) != Some(index as u64) {
            return Err(refused(
                "function identifier differs from its declaration slot",
            ));
        }
        if dropped.contains(&index) {
            continue;
        }
        let mut function = function.clone();
        let mut attrs = attributes(&function)?.clone();
        let link = if annotated && index == 0 {
            Some(1)
        } else {
            linked.get(&index).copied()
        };
        if let Some(predicate) = link {
            // scalar_contract established the unique reciprocal specification link.
            attrs.retain(|attribute| attribute != &json!({"HasPostcondition": predicate}));
        }
        if attrs.iter().any(|attr| {
            [
                "HasPostcondition",
                "IsPostcondition",
                "HasPrecondition",
                "IsPrecondition",
            ]
            .iter()
            .any(|key| attr.get(*key).is_some())
        }) {
            return Err(refused(
                "unexpected specification on executable declaration",
            ));
        }
        present.insert(index);
        regions.insert(index, array(&function, "/generics/regions")?.len());
        if index != 0 && !closures.calls.contains(&index) && !closures.auxiliary.contains(&index) {
            let role = if link.is_some() {
                super::SignatureRole::AnnotatedHelper
            } else {
                super::SignatureRole::Helper
            };
            let (inputs, returned) = super::signature(&functions[index], role, &source)?;
            let kinds = inputs
                .iter()
                .map(|ty| source.kind(ty))
                .collect::<Result<Vec<_>, _>>()?;
            let scalar = |kind| match kind {
                super::Kind::Scalar(Scalar::Bool) => true,
                super::Kind::Scalar(Scalar::U32) => {
                    context.mutable.is_some() && context.returned == Returned::Result(Scalar::U32)
                }
                _ => false,
            };
            let pure = scalar(returned) && kinds.iter().copied().all(scalar);
            // A two-cell root calls no cell helper.
            let cell = match (context.mutable, context.returned, returned) {
                (Some(_), Returned::Result(root), super::Kind::Result(0, payload))
                    if root == payload && context.second.is_none() =>
                {
                    kinds
                        .iter()
                        .filter(|kind| matches!(kind, super::Kind::Mutable(_)))
                        .count()
                        == 1
                        && kinds.iter().all(|kind| match kind {
                            super::Kind::Scalar(scalar) => {
                                *scalar == Scalar::Bool || *scalar == payload
                            }
                            super::Kind::Mutable(scalar) => *scalar == payload,
                            _ => false,
                        })
                }
                _ => false,
            };
            if function.get("src") != Some(&json!("TopLevel"))
                || inputs.len() > super::MAX_PARAMETERS
                || !(pure || cell)
            {
                return Err(refused(
                    "helper requires a profile-compatible scalar or single-cell Result signature",
                ));
            }
        }
        if function.pointer("/item_meta/is_local") != Some(&json!(true))
            || function.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
            || function.pointer("/body/Structured").is_none()
            || function.get("is_global_initializer") != Some(&Value::Null)
        {
            return Err(refused("unsupported executable declaration"));
        }
        function["item_meta"]["attr_info"]["attributes"] = Value::Array(attrs);
        function["def_id"] = json!(declarations.len());
        declarations.push(function);
    }
    if declarations.len() > 64 {
        return Err(refused("native function inventory exceeds bound"));
    }
    let ids = FunctionIds {
        annotated,
        count: functions.len(),
        present,
        regions,
        dropped,
        linked,
    };
    let (order, auxiliary_order) = declaration_order(
        document,
        &source,
        context.returned(),
        &ids,
        &closures,
        &records,
    )?;
    let mut options = document
        .pointer("/translated/options")
        .and_then(Value::as_object)
        .cloned()
        .ok_or_else(|| refused("missing extraction options"))?;
    options.remove("dest_file");
    options.remove("dest_dir");
    let target = document
        .pointer("/translated/target_information")
        .ok_or_else(|| refused("missing target information"))?;
    let crate_name = document
        .pointer("/translated/crate_name")
        .and_then(Value::as_str)
        .ok_or_else(|| refused("missing extracted crate identity"))?;
    let mut implementations = array(document, "/translated/trait_impls")?.clone();
    for implementation in &mut implementations {
        for method in implementation["methods"]
            .as_array_mut()
            .ok_or_else(|| refused("missing implementation methods"))?
        {
            let function = method
                .pointer("/skip_binder/id")
                .and_then(Value::as_u64)
                .ok_or_else(|| refused("missing method identity"))?;
            method["skip_binder"]["id"] = json!(ids.executable(function)?);
        }
    }
    let mut graph = Canonical {
        source,
        functions: ids,
        references: BTreeMap::new(),
        nodes: Vec::new(),
        remaining: MAX_VISITS,
    };
    let declarations = graph.normalize(&Value::Array(declarations), 0)?;
    check_dependencies(&declarations, &graph.nodes, &order)?;
    let types = graph.normalize(&Value::Array(types.clone()), 0)?;
    let traits = graph.normalize(
        &Value::Array(array(document, "/translated/trait_decls")?.clone()),
        0,
    )?;
    let implementations = graph.normalize(&Value::Array(implementations), 0)?;
    Ok(
        json!({"functions": declarations, "order": order, "auxiliary_order": auxiliary_order, "types": types, "nodes": graph.nodes,
        "options": options, "target": target, "crate": crate_name, "traits": traits, "implementations": implementations, "globals": document["translated"]["global_decls"]}),
    )
}

struct FunctionIds {
    annotated: bool,
    count: usize,
    present: BTreeSet<usize>,
    regions: BTreeMap<usize, usize>,
    /// Annotated predicate slots with no native counterpart.
    dropped: BTreeSet<usize>,
    /// Inert helper postconditions, helper to predicate.
    linked: BTreeMap<usize, usize>,
}

impl FunctionIds {
    fn executable(&self, id: u64) -> Result<usize, Refusal> {
        let id = usize::try_from(id).map_err(|_| refused("invalid function reference"))?;
        if id >= self.count || !self.present.contains(&id) || self.dropped.contains(&id) {
            return Err(refused(
                "callee is missing or names the specification predicate",
            ));
        }
        Ok(id - self.dropped.range(..id).count())
    }

    /// The linked function that an annotated two-member group stands for.
    fn linked_group(&self, group: &Value) -> Option<usize> {
        if !self.annotated {
            return None;
        }
        std::iter::once((0, 1))
            .chain(
                self.linked
                    .iter()
                    .map(|(&helper, &predicate)| (helper, predicate)),
            )
            .find(|&(function, predicate)| {
                group == &json!({"Fun": {"Rec": [predicate, function]}})
                    || group == &json!({"Fun": {"Rec": [function, predicate]}})
            })
            .map(|(function, _)| function)
    }
}

fn declaration_order(
    document: &Value,
    source: &Nodes<'_>,
    returned: Returned,
    ids: &FunctionIds,
    closures: &super::closures::Closures,
    records: &BTreeSet<usize>,
) -> Result<(Vec<usize>, Vec<Value>), Refusal> {
    let groups = array(document, "/translated/ordered_decls")?;
    let has_result = matches!(returned, Returned::Result(_));
    if has_result {
        super::result::declaration(source, 0)?;
    }
    let mut seen_result = false;
    let mut order = Vec::new();
    let mut auxiliary_order = Vec::new();
    let mut seen_types = BTreeSet::new();
    for group in groups {
        if has_result && group == &json!({"Type":{"NonRec":0}}) {
            if seen_result
                || !order.is_empty()
                || !seen_types.is_empty()
                || auxiliary_order
                    .iter()
                    .any(|group: &Value| group.get("TraitDecl").is_none())
            {
                return Err(refused("unexpected return declaration grouping"));
            }
            seen_result = true;
            continue;
        }
        let auxiliary = [
            (
                "TraitDecl",
                array(document, "/translated/trait_decls")?.len(),
            ),
            (
                "TraitImpl",
                array(document, "/translated/trait_impls")?.len(),
            ),
        ]
        .into_iter()
        .find(|(kind, _)| group.get(*kind).is_some());
        if let Some((kind, count)) = auxiliary {
            let id = group
                .pointer(&format!("/{kind}/NonRec"))
                .and_then(Value::as_u64);
            if id.is_none_or(|id| id >= count as u64)
                || group != &json!({kind: {"NonRec": id}})
                || auxiliary_order.contains(group)
            {
                return Err(refused("unexpected closure trait group"));
            }
            auxiliary_order.push(group.clone());
            continue;
        }
        if let Some(id) = group.pointer("/Type/NonRec").and_then(Value::as_u64) {
            let index = usize::try_from(id).map_err(|_| refused("invalid local type group"))?;
            if group != &json!({"Type": {"NonRec": id}})
                || !(closures.types.contains(&index) || records.contains(&index))
                || !seen_types.insert(index)
            {
                return Err(refused("unexpected local type group"));
            }
            continue;
        }
        let id = if let Some(function) = ids.linked_group(group) {
            ids.executable(function as u64)?
        } else {
            let id = group
                .pointer("/Fun/NonRec")
                .and_then(Value::as_u64)
                .ok_or_else(|| refused("unsupported recursive declaration grouping"))?;
            if group != &json!({"Fun": {"NonRec": id}})
                || (ids.annotated && id == 0)
                || usize::try_from(id).is_ok_and(|id| ids.linked.contains_key(&id))
            {
                return Err(refused("unexpected postcondition declaration grouping"));
            }
            if closures.auxiliary.contains(&(id as usize)) {
                let normalized = json!({"Fun": {"NonRec": ids.executable(id)?}});
                if auxiliary_order.contains(&normalized) {
                    return Err(refused("duplicate auxiliary closure group"));
                }
                auxiliary_order.push(normalized);
                continue;
            }
            ids.executable(id)?
        };
        if order.contains(&id) {
            return Err(refused("duplicate executable declaration group"));
        }
        order.push(id);
    }
    if seen_result != has_result
        || order.len() != ids.present.len() - closures.auxiliary.len()
        || seen_types != closures.types.union(records).copied().collect()
    {
        return Err(refused("incomplete executable declaration grouping"));
    }
    Ok((order, auxiliary_order))
}

fn check_dependencies(functions: &Value, nodes: &[Value], order: &[usize]) -> Result<(), Refusal> {
    let mut remaining = MAX_VISITS;
    for (id, function) in functions
        .as_array()
        .expect("normalized declarations")
        .iter()
        .enumerate()
    {
        if function.is_null() {
            continue;
        }
        let rank = order.iter().position(|entry| *entry == id);
        let regions = CallRegions {
            free: array(function, "/generics/regions")?.len() as u64,
            body: function
                .pointer("/body/Structured/bound_body_regions")
                .and_then(Value::as_u64)
                .ok_or_else(|| refused("missing function body region bound"))?,
        };
        let mut pending = vec![function];
        let mut visited = BTreeSet::new();
        while let Some(value) = pending.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| refused("dependency traversal bound exceeded"))?;
            match value {
                Value::Object(map) => {
                    if let Some(call) = map.get("Call") {
                        let pointer = if let Some(parts) = call.as_array() {
                            &parts[0]
                        } else {
                            &call["call"]["func"]["Regular"]
                        };
                        if array(pointer, "/generics/regions")?
                            .iter()
                            .any(|region| !regions.admits(region))
                        {
                            return Err(refused("call region is outside its function scope"));
                        }
                    }
                    if let Some(reference) = map.get("Deduplicated") {
                        let index =
                            reference.as_u64().expect("normalized shared reference") as usize;
                        if visited.insert(index) {
                            pending.push(&nodes[index]);
                        }
                    } else if let Some(callee) =
                        value.pointer("/Fun/Regular").and_then(Value::as_u64)
                    {
                        if rank.is_some_and(|rank| !order[..rank].contains(&(callee as usize))) {
                            return Err(refused(
                                "executable dependencies must precede their callers",
                            ));
                        }
                    } else {
                        pending.extend(map.values());
                    }
                }
                Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
    }
    Ok(())
}

struct Canonical<'a> {
    source: Nodes<'a>,
    functions: FunctionIds,
    references: BTreeMap<u64, (usize, bool)>,
    nodes: Vec<Value>,
    remaining: usize,
}

struct CallRegions {
    free: u64,
    body: u64,
}

impl CallRegions {
    fn admits(&self, region: &Value) -> bool {
        if let Some(index) = region.get("Body").and_then(Value::as_u64) {
            index < self.body && region == &json!({"Body":index})
        } else if let Some(index) = region.pointer("/Var/Free").and_then(Value::as_u64) {
            index < self.free && region == &json!({"Var":{"Free":index}})
        } else {
            false
        }
    }
}

impl Canonical<'_> {
    fn node(&mut self, id: u64, depth: usize) -> Result<Value, Refusal> {
        let index = if let Some(&(index, complete)) = self.references.get(&id) {
            if !complete {
                return Err(refused("cyclic shared execution node"));
            }
            index
        } else {
            let value = self
                .source
                .definitions
                .get(&id)
                .copied()
                .ok_or_else(|| refused("dangling shared execution node"))?;
            let index = self.nodes.len();
            self.references.insert(id, (index, false));
            self.nodes.push(Value::Null);
            self.nodes[index] = self.normalize(value, depth + 1)?;
            self.references.insert(id, (index, true));
            index
        };
        Ok(json!({"Deduplicated": index}))
    }

    fn normalize(&mut self, value: &Value, depth: usize) -> Result<Value, Refusal> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| refused("native comparison traversal bound exceeded"))?;
        if depth > MAX_DEPTH {
            return Err(refused("native comparison depth exceeded"));
        }
        match value {
            Value::Object(map) => {
                if let Some(function) = map.get("Fun") {
                    let id = function
                        .get("Regular")
                        .and_then(Value::as_u64)
                        .ok_or_else(|| refused("unsupported function reference"))?;
                    if map.len() != 1 || function != &json!({"Regular": id}) {
                        return Err(refused("malformed direct function reference"));
                    }
                    return Ok(json!({"Fun": {"Regular": self.functions.executable(id)?}}));
                }
                if let Some(call) = map.get("Call") {
                    let pointer = if let Some(parts) = call.as_array() {
                        // ConstantExprKind::Call carries a pointer and constant arguments.
                        if parts.len() != 2 || !parts[1].is_array() {
                            return Err(refused("malformed constant helper call"));
                        }
                        &parts[0]
                    } else {
                        call.pointer("/call/func/Regular")
                            .ok_or_else(|| refused("only direct helper calls are supported"))?
                    };
                    let callee = pointer
                        .pointer("/kind/Fun/Regular")
                        .and_then(Value::as_u64)
                        .ok_or_else(|| {
                            refused("only monomorphic direct helper calls are supported")
                        })?;
                    self.functions.executable(callee)?;
                    let arguments = array(pointer, "/generics/regions")?;
                    if self.functions.regions.get(&(callee as usize)) != Some(&arguments.len())
                        || pointer.get("generics")
                            != Some(&json!({"regions": arguments, "types": [],
                            "const_generics": [], "trait_refs": []}))
                    {
                        return Err(refused(
                            "only monomorphic direct helper calls are supported",
                        ));
                    }
                }
                if let Some(parts) = map.get("HashConsedValue") {
                    // Nodes::new checked every definition's shape and uniqueness.
                    return self.node(parts[0].as_u64().expect("checked node identity"), depth);
                }
                if let Some(reference) = map.get("Deduplicated") {
                    if map.len() != 1 {
                        return Err(refused("invalid shared execution reference"));
                    }
                    return self.node(
                        reference
                            .as_u64()
                            .ok_or_else(|| refused("invalid shared execution identity"))?,
                        depth,
                    );
                }
                let mut keys: Vec<_> = map.keys().map(String::as_str).collect();
                keys.sort_unstable();
                let control = keys == ["comments_before", "id", "kind", "span"]
                    || keys == ["id", "span", "statements"];
                map.iter()
                    .collect::<BTreeMap<_, _>>()
                    .into_iter()
                    .filter(|(key, _)| {
                        !matches!(key.as_str(), "span" | "comments" | "comments_before")
                            && !(control && key.as_str() == "id")
                    })
                    .map(|(key, value)| Ok((key.clone(), self.normalize(value, depth + 1)?)))
                    .collect::<Result<_, Refusal>>()
                    .map(Value::Object)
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
