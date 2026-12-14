use std::collections::BTreeMap;

use horatio::{
    LlbcDocument,
    lifecycle_borrows::writer_route::{self, SOURCE_PATHS, SourceBinding},
};
use serde_json::{Value, json};

const RAW: &str = include_str!("fixtures/retiring-writer-route.llbc");
const EXAMPLES: &str = include_str!(
    "../../proofs/Minerva/Minerva/Verification/DependentPayload/WriterCallRouteExamples.lean"
);

fn raw() -> Value {
    serde_json::from_str(RAW).unwrap()
}

// Mutations operate on an expanded fixture; production graph validation is
// independently exercised below against the untouched interning envelope.
fn fixture() -> Value {
    fn scan<'a>(v: &'a Value, nodes: &mut BTreeMap<u64, &'a Value>) {
        match v {
            Value::Object(map) => {
                if let Some(parts) = map.get("HashConsedValue") {
                    nodes.insert(parts[0].as_u64().unwrap(), &parts[1]);
                }
                for v in map.values() {
                    scan(v, nodes);
                }
            }
            Value::Array(xs) => {
                for v in xs {
                    scan(v, nodes);
                }
            }
            _ => {}
        }
    }
    fn expand(v: &Value, nodes: &BTreeMap<u64, &Value>) -> Value {
        match v {
            Value::Object(map) => {
                if let Some(parts) = map.get("HashConsedValue") {
                    return expand(&parts[1], nodes);
                }
                if let Some(id) = map.get("Deduplicated") {
                    return expand(nodes[&id.as_u64().unwrap()], nodes);
                }
                Value::Object(
                    map.iter()
                        .map(|(k, v)| (k.clone(), expand(v, nodes)))
                        .collect(),
                )
            }
            Value::Array(xs) => Value::Array(xs.iter().map(|v| expand(v, nodes)).collect()),
            v => v.clone(),
        }
    }
    let raw = raw();
    let mut nodes = BTreeMap::new();
    scan(&raw, &mut nodes);
    expand(&raw, &nodes)
}

fn bindings(value: &Value) -> Vec<SourceBinding<'_>> {
    let names = [
        "DependentPayload/writer.rs",
        "DependentPayload/../../Issy/lifecycle/runtime.rs",
        "DependentPayload/../../Issy/lifecycle/release/borrowed.rs",
        "DependentPayload/../../Issy/lifecycle/release/borrowed/field.rs",
    ];
    SOURCE_PATHS
        .iter()
        .zip(names)
        .map(|(path, name)| {
            let file = value["translated"]["files"]
                .as_array()
                .unwrap()
                .iter()
                .find(|f| f["name"] == json!({"Local":name}))
                .unwrap();
            SourceBinding {
                path,
                contents: file["contents"].as_str().unwrap(),
            }
        })
        .collect()
}

fn inspect(value: &Value) -> Result<Value, horatio::lifecycle_borrows::Error> {
    let text = serde_json::to_string(value).unwrap();
    let context = writer_route::inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &bindings(value),
    )?;
    assert_eq!(context.document().as_str(), text);
    Ok(serde_json::to_value(context).unwrap())
}

fn statement(value: &mut Value, wanted: u64) -> &mut Value {
    fn find(value: &mut Value, wanted: u64) -> Option<&mut Value> {
        if value.get("id").and_then(Value::as_u64) == Some(wanted) && value.get("kind").is_some() {
            return Some(value);
        }
        match value {
            Value::Object(map) => map.values_mut().find_map(|v| find(v, wanted)),
            Value::Array(xs) => xs.iter_mut().find_map(|v| find(v, wanted)),
            _ => None,
        }
    }
    find(value, wanted).unwrap()
}

#[test]
fn exact_raw_retains_typed_calls_cleanup_and_emits_the_checked_leaf() {
    let source = raw();
    let context =
        writer_route::inspect(LlbcDocument::try_from(RAW).unwrap(), &bindings(&source)).unwrap();
    assert_eq!(context.document().as_str(), RAW);
    let evidence = context.evidence();
    assert_eq!(
        evidence["producer"]["arguments"],
        json!([9, 10, 11, 12, 13])
    );
    assert_eq!(evidence["accessor"]["regions"], json!([29, 30, 32]));
    assert_eq!(evidence["producer"]["regions"], json!([35, 36]));
    assert_eq!(evidence["writer"]["regions"], json!([42]));
    assert_eq!(evidence["regionNames"].as_array().unwrap().len(), 41);
    let lean = context.lean_certificate();
    assert!(
        EXAMPLES.starts_with(&lean),
        "the retained Lean evidence must be exactly reproducible"
    );
    let report = serde_json::to_value(&context).unwrap();
    assert_eq!(
        report["renaming"]["statements"].as_array().unwrap().len(),
        166
    );
    assert_eq!(report["renaming"]["blocks"].as_array().unwrap().len(), 20);
    assert_eq!(report["functions"][3]["body"], "Opaque");
    assert_eq!(report["caller"]["generics"]["trait_clauses"], json!([]));
    assert!(format!("{context:?}").len() < 256);
    let raw_body = &fixture()["translated"]["fun_decls"][1]["body"];
    assert_eq!(&report["caller"]["body"], raw_body);
}

#[test]
fn signature_and_route_do_not_depend_on_retiring_type_visibility_or_specialization_option() {
    let mut source = fixture();
    let before = inspect(&source).unwrap();
    let retiring = &mut source["translated"]["type_decls"][9];
    retiring["kind"] = json!("Opaque");
    retiring["item_meta"]["opacity"] = json!("Opaque");
    source["translated"]["options"]["monomorphize_mut"] = Value::Null;
    let after = inspect(&source).unwrap();
    assert_eq!(before["route"], after["route"]);
}

#[test]
fn coherent_global_local_statement_block_and_region_renaming_preserves_the_route() {
    fn globals(v: &mut Value) {
        match v {
            Value::Object(map) => {
                for (key, v) in map.iter_mut() {
                    if (key == "Adt" || key == "Regular") && v.is_u64() {
                        *v = json!(v.as_u64().unwrap() + 100);
                    } else if key == "Adt"
                        && let Some(a) = v.as_array_mut()
                        && a.len() == 2
                        && a[0].is_u64()
                    {
                        a[0] = json!(a[0].as_u64().unwrap() + 100);
                    } else if key == "skip_binder" && v["id"].is_u64() {
                        v["id"] = json!(v["id"].as_u64().unwrap() + 100);
                    } else if key == "Trait" && v.is_u64() {
                        *v = json!(v.as_u64().unwrap() + 300);
                    } else if (key == "impl_ref" || key == "TraitImpl") && v["id"].is_u64() {
                        v["id"] = json!(v["id"].as_u64().unwrap() + 300);
                    } else if (key == "trait_ref" || key == "impl_trait") && v["id"].is_u64() {
                        v["id"] = json!(v["id"].as_u64().unwrap() + 200);
                    } else if key == "TraitMethod" && v[0].is_u64() {
                        v[0] = json!(v[0].as_u64().unwrap() + 200);
                    }
                    globals(v);
                }
            }
            Value::Array(xs) => {
                for v in xs {
                    globals(v);
                }
            }
            _ => {}
        }
    }
    fn coordinates(v: &mut Value) {
        match v {
            Value::Object(map) => {
                let local =
                    map.contains_key("index") && map.contains_key("name") && map.contains_key("ty");
                let node = map.contains_key("id")
                    && (map.contains_key("statements") || map.contains_key("comments_before"));
                for (key, v) in map.iter_mut() {
                    if ["Local", "StorageLive", "StorageDead"].contains(&key.as_str())
                        || (key == "index" && local)
                    {
                        let n = v.as_u64().unwrap();
                        if n >= 6 {
                            *v = json!(24 - n);
                        }
                    } else if key == "id" && node {
                        *v = json!(v.as_u64().unwrap() + 10000);
                    } else if key == "Body" {
                        *v = json!(v.as_u64().unwrap() + 100);
                    }
                    coordinates(v);
                }
            }
            Value::Array(xs) => {
                for v in xs {
                    coordinates(v);
                }
            }
            _ => {}
        }
    }
    let mut source = fixture();
    globals(&mut source);
    for (name, offset) in [
        ("type_decls", 100),
        ("fun_decls", 100),
        ("trait_impls", 300),
        ("trait_decls", 200),
    ] {
        let table = source["translated"][name].as_array_mut().unwrap();
        for d in table.iter_mut().filter(|d| !d.is_null()) {
            d["def_id"] = json!(d["def_id"].as_u64().unwrap() + offset);
        }
        table.splice(0..0, vec![Value::Null; offset as usize]);
    }
    let body = &mut source["translated"]["fun_decls"][101]["body"]["Structured"];
    coordinates(body);
    body["bound_body_regions"] = json!(200);
    body["locals"]["locals"]
        .as_array_mut()
        .unwrap()
        .sort_by_key(|v| v["index"].as_u64());
    let report = inspect(&source).unwrap();
    assert_eq!(report["route"]["accessorDeclaration"], 107);
    assert_eq!(report["route"]["slots"][6], 18);
    assert_eq!(
        report["route"]["producer"]["arguments"],
        json!([15, 14, 13, 12, 11])
    );
    assert_eq!(
        report["route"]["accessor"]["regions"],
        json!([129, 130, 132])
    );
    assert_eq!(report["route"]["writer"]["statement"], 10360);
}

#[test]
fn relevant_mutations_cannot_receive_a_certificate() {
    type Mutation = (&'static str, Box<dyn Fn(&mut Value)>);
    let mutations: Vec<Mutation> = vec![
        (
            "same-typed direct reference operand",
            Box::new(|v| {
                let replacement = statement(v, 296)["kind"]["Call"]["call"]["dest"].clone();
                statement(v, 317)["kind"]["Call"]["call"]["args"][4] = json!({"Move":replacement});
            }),
        ),
        (
            "equal-capacity-index argument permutation",
            Box::new(|v| {
                statement(v, 317)["kind"]["Call"]["call"]["args"]
                    .as_array_mut()
                    .unwrap()
                    .swap(1, 2)
            }),
        ),
        (
            "alternate write callee",
            Box::new(|v| {
                statement(v, 360)["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] =
                    json!(3)
            }),
        ),
        (
            "alternate Ok move source",
            Box::new(|v| {
                statement(v, 328)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] =
                    json!(16)
            }),
        ),
        (
            "different result scrutinee",
            Box::new(|v| {
                statement(v, 456)["kind"]["Switch"]["Match"][0]["kind"]["Local"] = json!(14)
            }),
        ),
        (
            "wrong payload variant",
            Box::new(|v| {
                statement(v, 325)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"][1]
                    ["Field"][0]["Adt"][1] = json!(1)
            }),
        ),
        (
            "owned payload copied",
            Box::new(|v| {
                let operand = &mut statement(v, 328)["kind"]["Assign"][1]["Use"][0];
                *operand = json!({"Copy":operand["Move"].clone()});
            }),
        ),
        (
            "Err continuation fabricated from another local",
            Box::new(|v| {
                statement(v, 409)["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] =
                    json!(18)
            }),
        ),
        (
            "Err result changed to Ok",
            Box::new(|v| {
                statement(v, 410)["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] = json!(0)
            }),
        ),
        (
            "region alias changed",
            Box::new(|v| {
                statement(v, 360)["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"]
                    [0]["Body"] = json!(35)
            }),
        ),
        (
            "region out of domain",
            Box::new(|v| {
                statement(v, 360)["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"]
                    [0]["Body"] = json!(999)
            }),
        ),
        (
            "Err cleanup made unconditional",
            Box::new(|v| statement(v, 434)["kind"]["Drop"]["kind"] = json!("Unconditional")),
        ),
        (
            "cleanup uses generic destructor instead of actual specialization",
            Box::new(|v| {
                let drop = &mut statement(v, 464)["kind"]["Drop"]["fn_ptr"];
                drop["kind"]["Fun"]["Regular"] = json!(11);
                drop["generics"]["regions"] = json!([{"Body":71}]);
                drop["generics"]["types"] = json!([
                    {"Adt":{"id":{"Adt":0},"generics":{"regions":[{"Body":70}],"types":[],"const_generics":[],"trait_refs":[]}}},
                    {"Adt":{"id":{"Adt":4},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}}
                ]);
            }),
        ),
        (
            "cleanup const arguments changed",
            Box::new(|v| {
                statement(v, 464)["kind"]["Drop"]["fn_ptr"]["generics"]["const_generics"] =
                    json!([0])
            }),
        ),
        (
            "cleanup region aliases changed",
            Box::new(|v| {
                statement(v, 464)["kind"]["Drop"]["fn_ptr"]["generics"]["regions"][1]["Body"] =
                    json!(71)
            }),
        ),
        (
            "cleanup trait arguments changed",
            Box::new(|v| {
                statement(v, 464)["kind"]["Drop"]["fn_ptr"]["generics"]["trait_refs"] = json!([0])
            }),
        ),
        (
            "destructor source impl linkage changed",
            Box::new(|v| {
                v["translated"]["fun_decls"][14]["src"]["TraitImpl"]["impl_ref"]["id"] = json!(0)
            }),
        ),
        (
            "destructor source trait linkage changed",
            Box::new(|v| {
                v["translated"]["fun_decls"][14]["src"]["TraitImpl"]["trait_ref"]["id"] = json!(3)
            }),
        ),
        (
            "destructor source const instantiation changed",
            Box::new(|v| {
                v["translated"]["fun_decls"][20]["src"]["TraitImpl"]["impl_ref"]["generics"]["const_generics"] =
                    json!([0])
            }),
        ),
        (
            "destructor source region instantiation changed",
            Box::new(|v| {
                v["translated"]["fun_decls"][20]["src"]["TraitImpl"]["trait_ref"]["generics"]["regions"]
                    [0]["Var"]["Free"] = json!(0)
            }),
        ),
        (
            "destructor method points at another function",
            Box::new(|v| {
                v["translated"]["trait_impls"][10]["methods"][0]["skip_binder"]["id"] = json!(11)
            }),
        ),
        (
            "cleanup terminator lost",
            Box::new(|v| {
                statement(v, 360)["kind"]["Call"]["on_unwind"]["statements"]
                    .as_array_mut()
                    .unwrap()
                    .pop();
            }),
        ),
        (
            "duplicate branch",
            Box::new(|v| statement(v, 456)["kind"]["Switch"]["Match"][1][1][0] = json!([0])),
        ),
        (
            "extra unsupported operation",
            Box::new(|v| {
                let body =
                    v["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"]
                        .as_array_mut()
                        .unwrap();
                body.insert(
                    1,
                    json!({"span":{},"id":99999,"kind":"Nop","comments_before":[]}),
                );
            }),
        ),
        (
            "duplicate statement identity",
            Box::new(|v| statement(v, 309)["id"] = json!(307)),
        ),
        (
            "different signature region binder",
            Box::new(|v| {
                v["translated"]["fun_decls"][1]["signature"]["output"]["Adt"]["generics"]["types"]
                    [0]["Adt"]["generics"]["regions"][0]["Var"]["Free"] = json!(1)
            }),
        ),
    ];
    for (name, mutate) in mutations {
        let mut source = fixture();
        mutate(&mut source);
        assert!(inspect(&source).is_err(), "accepted mutation: {name}");
    }
}

#[test]
fn stale_sources_and_ambiguous_or_malformed_graphs_are_refused() {
    let original = raw();
    let sources = bindings(&original);
    let pretty = serde_json::to_string_pretty(&original).unwrap();
    assert!(
        writer_route::inspect(LlbcDocument::try_from(pretty.as_str()).unwrap(), &sources).is_err()
    );
    let mut changed = original.clone();
    changed["translated"]["files"][0]["contents"] = json!("stale");
    let text = serde_json::to_string(&changed).unwrap();
    assert!(
        writer_route::inspect(LlbcDocument::try_from(text.as_str()).unwrap(), &sources).is_err()
    );
    for extra in [
        json!({"Deduplicated":999999}),
        json!([{"HashConsedValue":[999999,{}]},{"HashConsedValue":[999999,{}]}]),
        json!({"HashConsedValue":[999999,{"Deduplicated":999999}]}),
    ] {
        let mut source = raw();
        source["extra"] = extra;
        assert!(inspect(&source).is_err());
    }
    let mut source = fixture();
    let duplicate = source["translated"]["fun_decls"][1].clone();
    let functions = source["translated"]["fun_decls"].as_array_mut().unwrap();
    let mut duplicate = duplicate;
    duplicate["def_id"] = json!(functions.len());
    functions.push(duplicate);
    assert!(inspect(&source).is_err());
}
