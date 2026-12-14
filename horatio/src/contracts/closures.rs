//! Admission of compiler-generated Fn closures with shared scalar captures.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::{Kind, MAX_PARAMETERS, Nodes, Refusal, Returned, Scalar, array, refused};

#[derive(Default)]
pub(super) struct Closures {
    pub types: BTreeSet<usize>,
    pub calls: BTreeSet<usize>,
    pub auxiliary: BTreeSet<usize>,
}

fn empty_parameters() -> Value {
    json!({"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
        "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []})
}

fn empty_arguments() -> Value {
    json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []})
}

fn id(value: Option<&Value>) -> Result<usize, Refusal> {
    value
        .and_then(Value::as_u64)
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| refused("missing closure declaration identity"))
}

fn capture_parameters(count: usize) -> Value {
    let mut parameters = empty_parameters();
    parameters["regions"] = json!(
        (0..count)
            .map(|index| json!({"index":index,
        "name":null,"variance":"Unknown","mutability":"Unknown"}))
            .collect::<Vec<_>>()
    );
    parameters
}

fn capture_arguments(count: usize) -> Value {
    let mut arguments = empty_arguments();
    arguments["regions"] = json!(
        (0..count)
            .map(|index| json!({"Var":{"Free":index}}))
            .collect::<Vec<_>>()
    );
    arguments
}

fn closure_type(
    nodes: &Nodes<'_>,
    ty: &Value,
    captures: &BTreeMap<usize, usize>,
) -> Result<usize, Refusal> {
    let ty = nodes.resolve(ty)?;
    let index = id(ty.pointer("/Adt/id/Adt"))?;
    let count = *captures
        .get(&index)
        .ok_or_else(|| refused("unknown closure type"))?;
    if ty != &json!({"Adt": {"id": {"Adt": index}, "generics": capture_arguments(count)}}) {
        return Err(refused("closure type differs from its capture parameters"));
    }
    Ok(index)
}

fn scalar(nodes: &Nodes<'_>, ty: &Value, returned: Returned) -> bool {
    matches!(nodes.kind(ty), Ok(Kind::Scalar(Scalar::Bool)))
        || (returned == Returned::Result(Scalar::U32)
            && matches!(nodes.kind(ty), Ok(Kind::Scalar(Scalar::U32))))
}

fn tuple<'a>(
    nodes: &Nodes<'a>,
    ty: &'a Value,
    returned: Returned,
) -> Result<&'a Vec<Value>, Refusal> {
    let ty = nodes.resolve(ty)?;
    let args = array(ty, "/Adt/generics/types")?;
    if args.len() > MAX_PARAMETERS
        || args.iter().any(|ty| !scalar(nodes, ty, returned))
        || ty
            != &json!({"Adt": {"id": "Tuple", "generics": {
            "regions": [], "types": args, "const_generics": [], "trait_refs": []}}})
    {
        return Err(refused("closure arguments must be a bounded scalar tuple"));
    }
    Ok(args)
}

fn shape(nodes: &Nodes<'_>, value: &Value) -> Result<Value, Refusal> {
    fn expand(
        nodes: &Nodes<'_>,
        value: &Value,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<Value, Refusal> {
        *fuel = fuel
            .checked_sub(1)
            .ok_or_else(|| refused("closure type shape exceeds bound"))?;
        if depth > 32 {
            return Err(refused("closure type shape exceeds depth"));
        }
        match value {
            Value::Object(map)
                if map.contains_key("HashConsedValue") || map.contains_key("Deduplicated") =>
            {
                expand(nodes, nodes.resolve(value)?, fuel, depth + 1)
            }
            Value::Object(map) => map
                .iter()
                .map(|(k, v)| Ok((k.clone(), expand(nodes, v, fuel, depth + 1)?)))
                .collect::<Result<_, Refusal>>()
                .map(Value::Object),
            Value::Array(values) => values
                .iter()
                .map(|v| expand(nodes, v, fuel, depth + 1))
                .collect::<Result<_, Refusal>>()
                .map(Value::Array),
            _ => Ok(value.clone()),
        }
    }
    expand(nodes, value, &mut 4096, 0)
}

fn region_parameters() -> Value {
    json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown"}])
}

fn builtin(
    nodes: &Nodes<'_>,
    declaration: &Value,
    kind: &str,
    kinds: &BTreeMap<usize, &str>,
) -> Result<(), Refusal> {
    let mut parameters = empty_parameters();
    let output_name = match kind {
        "Fn" => "Self_Clause0_Clause0_Output",
        "FnMut" => "Self_Clause0_Output",
        _ => "Self_Output",
    };
    parameters["types"] = if kind == "Destruct" {
        json!([{"index":0,"name":"Self","variance":"Unknown"}])
    } else {
        json!([{"index":0,"name":"Self","variance":"Unknown"},
        {"index":1,"name":"Args","variance":"Unknown"}, {"index":2,"name":output_name,"variance":"Invariant"}])
    };
    if declaration.get("generics") != Some(&parameters)
        || declaration.pointer("/item_meta/lang_item") != Some(&json!(kind))
        || declaration.get("types")
            != Some(&if kind == "FnOnce" {
                json!([null])
            } else {
                json!([])
            })
    {
        return Err(refused("builtin closure trait shape differs"));
    }
    let methods = array(declaration, "/methods")?;
    let method = &methods[0];
    let mut method_parameters = empty_parameters();
    if kind != "FnOnce" {
        method_parameters["regions"] = region_parameters();
    }
    let this = json!({"TypeVar":{"Free":0}});
    let receiver = if kind == "FnOnce" {
        this
    } else {
        json!({"Ref":[{"Var":{"Bound":[0,0]}},this,if kind == "Fn" {"Shared"} else {"Mut"}]})
    };
    let inputs = if kind == "Destruct" {
        json!([receiver])
    } else {
        json!([receiver,{"TypeVar":{"Free":1}}])
    };
    let output = if kind == "Destruct" {
        json!({"Adt":{"id":"Tuple","generics":empty_arguments()}})
    } else {
        json!({"TypeVar":{"Free":2}})
    };
    let signature = json!({"inputs":inputs,"output":output,"is_unsafe":kind=="Destruct","is_variadic":false,
        "abi":if kind=="Destruct" {json!("Rust")} else {json!({"Other":"rust-call"})}});
    if method.get("params") != Some(&method_parameters)
        || shape(nodes, &method["skip_binder"]["signature"])? != signature
    {
        return Err(refused("builtin closure method signature differs"));
    }
    let clauses = array(declaration, "/implied_clauses")?;
    let parent = match kind {
        "Fn" => Some("FnMut"),
        "FnMut" => Some("FnOnce"),
        _ => None,
    };
    if let Some(parent) = parent {
        let parent_id = kinds
            .iter()
            .find(|(_, k)| **k == parent)
            .map(|(i, _)| *i)
            .expect("complete builtin traits");
        if clauses.len() != 1
            || clauses[0].get("clause_id") != Some(&json!(0))
            || clauses[0].get("origin") != Some(&json!("WhereClauseOnTrait"))
            || shape(nodes, &clauses[0]["trait_"])?
                != json!({"regions":[],"skip_binder":{"id":parent_id,
                "generics":{"regions":[],"types":[{"TypeVar":{"Free":0}},{"TypeVar":{"Free":1}},{"TypeVar":{"Free":2}}],"const_generics":[],"trait_refs":[]}}})
        {
            return Err(refused("builtin closure supertrait differs"));
        }
    } else if !clauses.is_empty() {
        return Err(refused("unexpected builtin closure supertrait"));
    }
    Ok(())
}

pub(super) fn inspect(
    document: &Value,
    nodes: &Nodes<'_>,
    returned: Returned,
    records: &BTreeSet<usize>,
) -> Result<Closures, Refusal> {
    let types = array(document, "/translated/type_decls")?;
    let traits = array(document, "/translated/trait_decls")?;
    let implementations = array(document, "/translated/trait_impls")?;
    let functions = array(document, "/translated/fun_decls")?;
    let mut admitted = Closures::default();
    let result = matches!(returned, Returned::Result(_));
    let mut captures = BTreeMap::new();
    for (index, ty) in types.iter().enumerate().skip(usize::from(result)) {
        if ty.is_null() || records.contains(&index) {
            continue;
        }
        if ty.get("def_id") != Some(&json!(index))
            || ty.pointer("/item_meta/is_local") != Some(&json!(true))
            || ty.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
            || ty.pointer("/src/Closure/info/kind") != Some(&json!("Fn"))
            || ty.pointer("/src/Closure/info/signature/regions") != Some(&json!([]))
        {
            return Err(refused("only shared scalar Fn closures are supported"));
        }
        let fields = array(ty, "/kind/Struct")?;
        if fields.len() > MAX_PARAMETERS
            || ty.get("kind") != Some(&json!({"Struct":fields}))
            || ty.get("generics") != Some(&capture_parameters(fields.len()))
        {
            return Err(refused("unsupported closure capture parameters"));
        }
        for (field, value) in fields.iter().enumerate() {
            let parts = array(nodes.resolve(&value["ty"])?, "/Ref")?;
            if parts.len() != 3
                || parts[0] != json!({"Var":{"Free":field}})
                || parts[2] != "Shared"
                || !scalar(nodes, &parts[1], returned)
            {
                return Err(refused(
                    "closure fields require distinct shared scalar lifetimes",
                ));
            }
        }
        let signature = ty
            .pointer("/src/Closure/info/signature/skip_binder")
            .ok_or_else(|| refused("missing closure signature"))?;
        let inputs = array(signature, "/inputs")?;
        if inputs.len() + fields.len() > MAX_PARAMETERS
            || inputs.iter().any(|t| !scalar(nodes, t, returned))
            || signature.get("is_unsafe") != Some(&json!(false))
            || signature.get("is_variadic") != Some(&json!(false))
            || signature.get("abi") != Some(&json!("Rust"))
            || signature
                .get("output")
                .is_none_or(|t| !scalar(nodes, t, returned))
        {
            return Err(refused("unsupported closure signature"));
        }
        admitted.types.insert(index);
        captures.insert(index, fields.len());
    }
    if admitted.types.is_empty() {
        if types.len() != usize::from(result) + records.len()
            || !traits.is_empty()
            || !implementations.is_empty()
        {
            return Err(refused(
                "native comparison has unexpected type or trait declarations",
            ));
        }
        return Ok(admitted);
    }
    if types.len() > 64 || traits.len() != 4 || implementations.len() != admitted.types.len() * 4 {
        return Err(refused("unexpected closure declaration inventory"));
    }
    let mut trait_kinds = BTreeMap::new();
    for (index, declaration) in traits.iter().enumerate() {
        let name = declaration.pointer("/item_meta/name");
        let kind = ["Fn", "FnMut", "FnOnce", "Destruct"]
            .into_iter()
            .find(|kind| {
                let parts = if *kind == "Destruct" {
                    vec!["core", "marker", kind]
                } else {
                    vec!["core", "ops", "function", kind]
                };
                name == Some(&json!(
                    parts
                        .into_iter()
                        .map(|p| json!({"Ident": [p, 0]}))
                        .collect::<Vec<_>>()
                ))
            })
            .ok_or_else(|| refused("unsupported closure trait"))?;
        if declaration.get("def_id") != Some(&json!(index))
            || declaration.pointer("/item_meta/is_local") != Some(&json!(false))
            || declaration.pointer("/item_meta/opacity") != Some(&json!("Foreign"))
            || trait_kinds.values().any(|previous| *previous == kind)
            || !array(declaration, "/consts")?.is_empty()
        {
            return Err(refused("invalid builtin closure trait"));
        }
        let methods = array(declaration, "/methods")?;
        let method = match kind {
            "Fn" => "call",
            "FnMut" => "call_mut",
            "FnOnce" => "call_once",
            _ => "drop_glue",
        };
        if methods.len() != 1
            || methods[0].pointer("/skip_binder/name") != Some(&json!(method))
            || methods[0].pointer("/skip_binder/default") != Some(&Value::Null)
            || methods[0].get("kind") != Some(&json!({"TraitMethod": [index, 0]}))
        {
            return Err(refused("unexpected builtin closure method"));
        }
        trait_kinds.insert(index, kind);
    }
    for (index, kind) in &trait_kinds {
        builtin(nodes, &traits[*index], kind, &trait_kinds)?;
    }
    let mut pairs = BTreeSet::new();
    for (index, implementation) in implementations.iter().enumerate() {
        let trait_id = id(implementation.pointer("/impl_trait/id"))?;
        let kind = trait_kinds
            .get(&trait_id)
            .ok_or_else(|| refused("unknown closure trait"))?;
        let parameters = array(implementation, "/impl_trait/generics/types")?;
        if parameters.len() != if *kind == "Destruct" { 1 } else { 3 } {
            return Err(refused("unexpected closure trait arguments"));
        }
        if implementation.pointer("/impl_trait/generics")
            != Some(&json!({"regions":[],"types":parameters,"const_generics":[],"trait_refs":[]}))
        {
            return Err(refused("unsupported closure implementation arguments"));
        }
        let closure = closure_type(nodes, &parameters[0], &captures)?;
        let count = captures[&closure];
        if !admitted.types.contains(&closure)
            || !pairs.insert((closure, *kind))
            || implementation.get("def_id") != Some(&json!(index))
            || implementation.pointer("/item_meta/is_local") != Some(&json!(true))
            || implementation.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
            || implementation.get("generics") != Some(&capture_parameters(count))
            || !array(implementation, "/consts")?.is_empty()
            || implementation.get("vtable") != Some(&Value::Null)
        {
            return Err(refused("unexpected closure implementation"));
        }
        let associated_types = if *kind == "FnOnce" {
            json!([null])
        } else {
            json!([])
        };
        if implementation.get("types") != Some(&associated_types) {
            return Err(refused("unexpected closure associated types"));
        }
        let parents = array(implementation, "/implied_trait_refs")?;
        let parent = match *kind {
            "Fn" => Some(("FnMut", "fn_mut_impl")),
            "FnMut" => Some(("FnOnce", "fn_once_impl")),
            _ => None,
        };
        if let Some((parent_kind, info_key)) = parent {
            let parent_id = trait_kinds
                .iter()
                .find(|(_, kind)| **kind == parent_kind)
                .map(|(id, _)| *id)
                .expect("complete builtin traits");
            let parent_impl = id(
                types[closure].pointer(&format!("/src/Closure/info/{info_key}/skip_binder/id"))
            )?;
            let expected = json!({"kind":{"TraitImpl":{"id":parent_impl,"generics":capture_arguments(count)}},
                "trait_decl_ref":{"regions":[],"skip_binder":{"id":parent_id,"generics":implementation["impl_trait"]["generics"]}}});
            if parents.len() != 1 || shape(nodes, &parents[0])? != shape(nodes, &expected)? {
                return Err(refused("closure supertrait implementation differs"));
            }
        } else if !parents.is_empty() {
            return Err(refused("unexpected closure supertrait implementation"));
        }
        if *kind != "Destruct" {
            let args = tuple(nodes, &parameters[1], returned)?;
            let signature = &types[closure]["src"]["Closure"]["info"]["signature"]["skip_binder"];
            if shape(nodes, &parameters[2])? != shape(nodes, &signature["output"])? {
                return Err(refused("invalid closure output"));
            }
            let info_key = match *kind {
                "Fn" => "fn_impl",
                "FnMut" => "fn_mut_impl",
                _ => "fn_once_impl",
            };
            if types[closure].pointer(&format!("/src/Closure/info/{info_key}"))
                != Some(
                    &json!({"regions": [], "skip_binder": {"id": index, "generics": capture_arguments(count)}}),
                )
                || shape(nodes, &signature["inputs"])? != shape(nodes, &json!(args))?
            {
                return Err(refused("closure implementation link differs from its type"));
            }
        }
        let methods = array(implementation, "/methods")?;
        if methods.len() != 1
            || methods[0].get("kind") != Some(&json!({"TraitMethod": [trait_id, 0]}))
        {
            return Err(refused("unexpected closure implementation methods"));
        }
        let mut method_parameters = empty_parameters();
        let mut method_arguments = capture_arguments(count);
        if *kind != "FnOnce" {
            method_parameters["regions"] = region_parameters();
            method_arguments["regions"]
                .as_array_mut()
                .expect("capture arguments")
                .push(json!({"Var":{"Bound":[0,0]}}));
        }
        if methods[0].get("params") != Some(&method_parameters)
            || methods[0].pointer("/skip_binder/generics") != Some(&method_arguments)
        {
            return Err(refused("unexpected closure method binder"));
        }
        let function_id = id(methods[0].pointer("/skip_binder/id"))?;
        let function = functions
            .get(function_id)
            .filter(|f| !f.is_null())
            .ok_or_else(|| refused("missing closure method body"))?;
        let expected_source = json!({"TraitImpl": {"impl_ref": {"id": index, "generics": capture_arguments(count)},
            "trait_ref": implementation["impl_trait"], "item_id": {"Method": 0}, "reuses_default": false}});
        if function.get("src") != Some(&expected_source) {
            return Err(refused("closure method implementation identity differs"));
        }
        if *kind == "Fn" {
            check_call(
                function,
                nodes,
                closure,
                &captures,
                &parameters[1],
                &parameters[2],
            )?;
            admitted.calls.insert(function_id);
        } else {
            admitted.auxiliary.insert(function_id);
        }
    }
    if admitted.calls.len() != admitted.types.len()
        || admitted.auxiliary.len() != admitted.types.len() * 3
    {
        return Err(refused("closure methods share an implementation"));
    }
    Ok(admitted)
}

fn check_call(
    function: &Value,
    nodes: &Nodes<'_>,
    closure: usize,
    captures: &BTreeMap<usize, usize>,
    arguments: &Value,
    output: &Value,
) -> Result<(), Refusal> {
    let parameters = function
        .get("generics")
        .ok_or_else(|| refused("missing closure parameters"))?;
    let count = captures[&closure];
    let mut expected = capture_parameters(count);
    expected["regions"]
        .as_array_mut()
        .expect("capture parameters")
        .push(json!({
        "index":count,"name":null,"variance":"Covariant","mutability":"Unknown"}));
    expected["regions_outlive"] = json!(
        (0..count)
            .map(|index| json!({"regions":[],
        "skip_binder":[{"Var":{"Free":index}},{"Var":{"Free":count}}]}))
            .collect::<Vec<_>>()
    );
    let inputs = array(function, "/signature/inputs")?;
    if parameters != &expected
        || function.pointer("/signature/is_unsafe") != Some(&json!(false))
        || function.pointer("/signature/is_variadic") != Some(&json!(false))
        || function.pointer("/signature/abi") != Some(&json!("Rust"))
        || inputs.len() != 2
        || shape(nodes, &function["signature"]["output"])? != shape(nodes, output)?
    {
        return Err(refused("unsupported live closure method"));
    }
    let receiver = nodes.resolve(&inputs[0])?;
    let parts = array(receiver, "/Ref")?;
    if parts.len() != 3
        || parts[0] != json!({"Var": {"Free": count}})
        || parts[2] != "Shared"
        || closure_type(nodes, &parts[1], captures)? != closure
        || shape(nodes, &inputs[1])? != shape(nodes, arguments)?
    {
        return Err(refused(
            "closure receiver or tuple differs from implementation",
        ));
    }
    if function.pointer("/body/Structured/locals/arg_count") != Some(&json!(2)) {
        return Err(refused("closure body differs from signature"));
    }
    let locals = array(function, "/body/Structured/locals/locals")?;
    if locals.len() < 3
        || locals
            .iter()
            .take(3)
            .enumerate()
            .any(|(index, local)| local["index"] != json!(index))
        || shape(nodes, &locals[0]["ty"])? != shape(nodes, output)?
        || shape(nodes, &locals[2]["ty"])? != shape(nodes, arguments)?
    {
        return Err(refused("closure parameter local differs from signature"));
    }
    let receiver = shape(nodes, &locals[1]["ty"])?;
    let parts = array(&receiver, "/Ref")?;
    if parts.len() != 3 || parts[2] != "Shared" {
        return Err(refused("closure body receiver must be shared"));
    }
    if parts[1] != json!({"Adt":{"id":{"Adt":closure},"generics":capture_arguments(count)}}) {
        return Err(refused("closure body capture parameters differ"));
    }
    let bound = id(function.pointer("/body/Structured/bound_body_regions"))?;
    let index = id(parts[0].get("Body"))?;
    if parts[0] != json!({"Body":index}) || index >= bound {
        return Err(refused("closure receiver must have a bound body lifetime"));
    }
    Ok(())
}
