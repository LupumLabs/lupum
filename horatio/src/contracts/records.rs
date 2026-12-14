//! Bounded owned record graphs used only inside admitted function bodies.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::{MAX_PARAMETERS, MAX_VISITS, Nodes, Refusal, Returned, Scalar, array, refused};

const MAX_RECORD_DEPTH: usize = 8;

enum Argument {
    Scalar(Scalar),
    Parameter(usize),
}

struct Application {
    declaration: usize,
    arguments: Vec<Argument>,
}

enum Field {
    Scalar(Argument),
    Record(Application),
}

struct Declaration {
    fields: Vec<Field>,
}

struct Header<'a> {
    parameters: usize,
    fields: &'a [Value],
}

fn argument(ty: &Value, parameters: usize, returned: Returned) -> Result<Argument, Refusal> {
    if let Some(index) = ty.pointer("/TypeVar/Free").and_then(Value::as_u64)
        && index < parameters as u64
        && ty == &json!({"TypeVar":{"Free":index}})
    {
        return Ok(Argument::Parameter(index as usize));
    }
    let scalar = Nodes::scalar(ty)?;
    if scalar == Scalar::U32 && returned != Returned::Result(Scalar::U32) {
        return Err(refused("record field differs from the scalar profile"));
    }
    Ok(Argument::Scalar(scalar))
}

pub(super) fn inspect(nodes: &Nodes<'_>, returned: Returned) -> Result<BTreeSet<usize>, Refusal> {
    let document = nodes.document;
    let types = array(document, "/translated/type_decls")?;
    if types.len() > 64 {
        return Err(refused("native type inventory exceeds bound"));
    }
    let mut headers = BTreeMap::new();
    let result = matches!(returned, Returned::Result(_));
    for (index, declaration) in types.iter().enumerate().skip(usize::from(result)) {
        if declaration.is_null() || declaration.pointer("/src/Closure").is_some() {
            continue;
        }
        let fields = array(declaration, "/kind/Struct")?;
        let parameters = array(declaration, "/generics/types")?;
        if declaration.get("def_id") != Some(&json!(index))
            || declaration.get("src") != Some(&json!("TopLevel"))
            || declaration.pointer("/item_meta/is_local") != Some(&json!(true))
            || declaration.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
            || declaration.get("generics")
                != Some(
                    &json!({"regions": [], "types": parameters, "const_generics": [],
                "trait_clauses": [], "regions_outlive": [], "types_outlive": [],
                "trait_type_constraints": []}),
                )
            || declaration.get("kind") != Some(&json!({"Struct": fields}))
            || declaration.get("ptr_metadata") != Some(&json!("None"))
            || !(1..=MAX_PARAMETERS).contains(&fields.len())
            || parameters.len() > MAX_PARAMETERS
        {
            return Err(refused(
                "local records require one to eight owned fields and scalar parameters",
            ));
        }
        for (index, parameter) in parameters.iter().enumerate() {
            let name = parameter.get("name").and_then(Value::as_str);
            if name.is_none()
                || parameter != &json!({"index":index, "name":name, "variance":"Covariant"})
            {
                return Err(refused("unsupported record type parameters"));
            }
        }
        headers.insert(
            index,
            Header {
                parameters: parameters.len(),
                fields,
            },
        );
    }
    let mut records = BTreeMap::new();
    for (&index, header) in &headers {
        let fields = header
            .fields
            .iter()
            .map(|field| {
                let ty = nodes.resolve(&field["ty"])?;
                if let Some(reference) = ty.get("Adt") {
                    if ty != &json!({"Adt":reference}) {
                        return Err(refused("unsupported owned record field"));
                    }
                    application(nodes, reference, &headers, header.parameters, returned)
                        .map(Field::Record)
                } else {
                    argument(ty, header.parameters, returned).map(Field::Scalar)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        if (0..header.parameters).any(|index| {
            !fields.iter().any(|field| match field {
                Field::Scalar(argument) => {
                    matches!(argument, Argument::Parameter(id) if *id == index)
                }
                Field::Record(reference) => reference
                    .arguments
                    .iter()
                    .any(|argument| matches!(argument, Argument::Parameter(id) if *id == index)),
            })
        }) {
            return Err(refused("record type parameter has no owned field"));
        }
        records.insert(index, Declaration { fields });
    }
    if !records.is_empty() {
        check_graph(&records)?;
        check_applications(nodes, &headers, returned)?;
    }
    Ok(records.into_keys().collect())
}

fn application(
    nodes: &Nodes<'_>,
    value: &Value,
    headers: &BTreeMap<usize, Header<'_>>,
    parameters: usize,
    returned: Returned,
) -> Result<Application, Refusal> {
    let identity = value
        .pointer("/id/Adt")
        .and_then(Value::as_u64)
        .and_then(|id| usize::try_from(id).ok())
        .filter(|id| headers.contains_key(id))
        .ok_or_else(|| refused("unknown owned record declaration"))?;
    let arguments = value
        .pointer("/generics/types")
        .and_then(Value::as_array)
        .ok_or_else(|| refused("record application differs from its declaration"))?;
    if arguments.len() != headers[&identity].parameters
        || value
            != &json!({"id":{"Adt":identity}, "generics":{
            "regions":[], "types":arguments, "const_generics":[], "trait_refs":[]}})
    {
        return Err(refused("record application differs from its declaration"));
    }
    let arguments = arguments
        .iter()
        .map(|ty| argument(nodes.resolve(ty)?, parameters, returned))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Application {
        declaration: identity,
        arguments,
    })
}

fn check_graph(records: &BTreeMap<usize, Declaration>) -> Result<(), Refusal> {
    fn size(
        id: usize,
        records: &BTreeMap<usize, Declaration>,
        active: &mut BTreeSet<usize>,
        sizes: &mut BTreeMap<usize, (usize, usize)>,
    ) -> Result<(usize, usize), Refusal> {
        if let Some(size) = sizes.get(&id) {
            return Ok(*size);
        }
        if !active.insert(id) {
            return Err(refused("recursive owned record graph"));
        }
        let (mut depth, mut leaves) = (1, 0);
        for field in &records[&id].fields {
            let (child_depth, child_leaves) = match field {
                Field::Scalar(
                    Argument::Scalar(Scalar::Bool | Scalar::U32) | Argument::Parameter(_),
                ) => (0, 1),
                Field::Record(reference) => size(reference.declaration, records, active, sizes)?,
            };
            depth = depth.max(child_depth + 1);
            leaves += child_leaves;
            if depth > MAX_RECORD_DEPTH || leaves > MAX_PARAMETERS {
                return Err(refused(
                    "owned record graph exceeds nesting or scalar leaf bound",
                ));
            }
        }
        active.remove(&id);
        sizes.insert(id, (depth, leaves));
        Ok((depth, leaves))
    }
    let (mut active, mut sizes) = (BTreeSet::new(), BTreeMap::new());
    for &id in records.keys() {
        size(id, records, &mut active, &mut sizes)?;
    }
    Ok(())
}

fn check_applications(
    nodes: &Nodes<'_>,
    headers: &BTreeMap<usize, Header<'_>>,
    returned: Returned,
) -> Result<(), Refusal> {
    // Shared types are checked in each binder, including closed executable uses.
    let mut pending = Vec::new();
    for (key, value) in nodes.document.as_object().expect("validated document") {
        if key == "translated" {
            for (key, value) in value.as_object().expect("validated translation") {
                if key == "type_decls" {
                    for (id, declaration) in value
                        .as_array()
                        .expect("validated type inventory")
                        .iter()
                        .enumerate()
                    {
                        if let Some(header) = headers.get(&id) {
                            for (key, value) in
                                declaration.as_object().expect("validated record").iter()
                            {
                                pending.push((
                                    value,
                                    if key == "kind" { header.parameters } else { 0 },
                                ));
                            }
                        } else {
                            pending.push((declaration, 0));
                        }
                    }
                } else {
                    pending.push((value, 0));
                }
            }
        } else {
            pending.push((value, 0));
        }
    }
    let mut seen = BTreeSet::new();
    let mut remaining = MAX_VISITS;
    while let Some((value, parameters)) = pending.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| refused("record application traversal bound exceeded"))?;
        match value {
            Value::Object(map) => {
                if map.contains_key("HashConsedValue") || map.contains_key("Deduplicated") {
                    let resolved = nodes.resolve(value)?;
                    let id = map
                        .get("Deduplicated")
                        .and_then(Value::as_u64)
                        .or_else(|| value.pointer("/HashConsedValue/0").and_then(Value::as_u64))
                        .ok_or_else(|| refused("invalid shared type"))?;
                    if seen.insert((id, parameters)) {
                        pending.push((resolved, parameters));
                    }
                    continue;
                }
                if value
                    .pointer("/id/Adt")
                    .and_then(Value::as_u64)
                    .and_then(|id| usize::try_from(id).ok())
                    .is_some_and(|id| headers.contains_key(&id))
                {
                    application(nodes, value, headers, parameters, returned)?;
                }
                pending.extend(map.values().map(|value| (value, parameters)));
            }
            Value::Array(values) => pending.extend(values.iter().map(|value| (value, parameters))),
            _ => {}
        }
    }
    Ok(())
}
