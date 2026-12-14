//! Synthetic signature/link refusals; pinned extraction exercises real compiler output.

use horatio::{
    LlbcDocument, Refusal,
    contracts::{Observation, scalar_contract},
};
use proptest::prelude::*;
use serde_json::{Value, json};

fn function(
    id: usize,
    name: &[&str],
    inputs: Vec<Value>,
    local_types: Vec<Value>,
    regions: Value,
    attributes: Value,
    source: Value,
) -> Value {
    let mut locals = vec![json!({"index": 0, "name": null, "ty": {"Deduplicated": 0}})];
    locals.extend(
        local_types
            .into_iter()
            .enumerate()
            .map(|(index, ty)| json!({"index": index+1, "name": "same", "ty": ty})),
    );
    json!({
        "def_id": id,
        "item_meta": {"name": name.iter().map(|part| json!({"Ident":[part,0]})).collect::<Vec<_>>(),
            "is_local": true, "opacity": "Transparent", "attr_info": {"attributes": attributes}},
        "generics": {"regions": regions, "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []},
        "signature": {"is_unsafe": false, "abi": "Rust", "is_variadic": false, "inputs": inputs, "output": {"Deduplicated": 0}},
        "src": source, "is_global_initializer": null,
        "body": {"Structured": {"bound_body_regions": 3,
            "locals": {"arg_count": inputs.len(), "locals": locals}}}
    })
}

fn fixture(count: usize, mutable: usize) -> Value {
    let mut inputs = vec![json!({"Deduplicated": 0}); count];
    inputs[mutable] = json!({"HashConsedValue": [1, {"Ref": [{"Var":{"Free":0}}, {"HashConsedValue":[0,{"Literal":"Bool"}]}, "Mut"]}]});
    let mut local_types = vec![json!({"Deduplicated": 0}); count];
    local_types[mutable] =
        json!({"HashConsedValue": [2, {"Ref": [{"Body":1}, {"Deduplicated":0}, "Mut"]}]});
    let subject = function(
        0,
        &["example", "update"],
        inputs,
        local_types,
        json!([{"index":0}]),
        json!([{"HasPostcondition":1}]),
        json!("TopLevel"),
    );
    let post_inputs = vec![json!({"Deduplicated":0}); count + 2];
    let predicate = function(
        1,
        &["example", "update", "post"],
        post_inputs.clone(),
        post_inputs,
        json!([]),
        json!([{"IsPostcondition":{"Fun":0}}]),
        json!({"Spec":{"kind":"Postcondition","item":{"Fun":0}}}),
    );
    json!({"charon_version":"0.1.232", "has_errors":false,
        "translated":{"options":{"preset":"Aeneas"}, "fun_decls":[subject,predicate]}})
}

fn inspect(value: &Value) -> Result<(u64, u64, Vec<Observation>), Refusal> {
    let text = value.to_string();
    let input = LlbcDocument::try_from(text.as_str()).unwrap();
    let context = scalar_contract(input, &["example", "update"])?;
    assert_eq!(context.document().as_str(), text);
    Ok((
        context.subject().get(),
        context.predicate().get(),
        context.observations().to_vec(),
    ))
}

fn isar_attribute(text: &str) -> Value {
    let hex: String = text.bytes().map(|byte| format!("{byte:02x}")).collect();
    json!({"Unknown":{"path":"charon::issy::isar_v2","args":format!("\"7:19:{hex}\"")}})
}

#[test]
fn isar_source_belongs_only_to_the_linked_predicate() {
    let text = "lemma example: \"returned = entry_cell\" (* café *)";
    let mut model = fixture(2, 1);
    model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
        .as_array_mut()
        .unwrap()
        .push(isar_attribute(text));
    let serialized = model.to_string();
    let context = scalar_contract(
        LlbcDocument::try_from(serialized.as_str()).unwrap(),
        &["example", "update"],
    )
    .unwrap();
    assert_eq!(context.isar_statement(), Some(text));
    assert_eq!(context.isar_source_range(), Some(7..19));
    assert!(!format!("{context:?}").contains(text));
    let mut misplaced = fixture(2, 1);
    misplaced["translated"]["fun_decls"][0]["item_meta"]["attr_info"]["attributes"]
        .as_array_mut()
        .unwrap()
        .push(isar_attribute(text));
    assert!(inspect(&misplaced).is_err());
    model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
        .as_array_mut()
        .unwrap()
        .push(isar_attribute(text));
    assert!(inspect(&model).is_err());
}

#[test]
fn isar_source_ranges_are_canonical_and_optional() {
    for (range, expected) in [("0:0", None), ("0:1", Some(0..1)), ("7:19", Some(7..19))] {
        let mut model = fixture(1, 0);
        model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
            .as_array_mut()
            .unwrap()
            .push(json!({"Unknown": {
                "path": "charon::issy::isar_v2", "args": format!("\"{range}:61\"")
            }}));
        let serialized = model.to_string();
        let context = scalar_contract(
            LlbcDocument::try_from(serialized.as_str()).unwrap(),
            &["example", "update"],
        )
        .unwrap();
        assert_eq!(context.isar_source_range(), expected);
        assert_eq!(context.isar_statement(), Some("a"));
    }
    for range in [
        "1:1",
        "2:1",
        "-1:1",
        "+0:1",
        "00:1",
        "0:01",
        "0:",
        ":1",
        "1",
        "0:18446744073709551616",
    ] {
        let mut model = fixture(1, 0);
        model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
            .as_array_mut()
            .unwrap()
            .push(json!({"Unknown": {
                "path": "charon::issy::isar_v2", "args": format!("\"{range}:61\"")
            }}));
        assert!(inspect(&model).is_err(), "accepted range {range}");
    }
}

#[test]
fn rejects_malformed_or_unbounded_isar_payloads() {
    for attribute in [
        json!({"Unknown":{"path":"charon::issy::isar_v1","args":"\"61\""}}),
        json!({"Unknown":{"path":null,"args":"\"61\""}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":null}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":"61"}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":"\"7:19:6\""}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":"\"7:19:6A\""}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":"\"7:19:ff\""}}),
        json!({"Unknown":{"path":"charon::issy::isar_v2","args":"\"\""}}),
        isar_attribute(&"x".repeat(16_385)),
    ] {
        let mut model = fixture(2, 1);
        model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
            .as_array_mut()
            .unwrap()
            .push(attribute);
        assert!(inspect(&model).is_err());
    }
}

proptest! {
    #[test]
    fn isar_metadata_preserves_utf8_text(text in ".{1,100}") {
        let mut model = fixture(1, 0);
        model["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
            .as_array_mut().unwrap().push(isar_attribute(&text));
        let serialized = model.to_string();
        let context = scalar_contract(LlbcDocument::try_from(serialized.as_str()).unwrap(), &["example", "update"]).unwrap();
        prop_assert_eq!(context.isar_statement(), Some(text.as_str()));
    }
}

#[test]
fn derives_entry_return_and_final_positions_without_using_local_names() {
    assert_eq!(
        inspect(&fixture(3, 1)).unwrap(),
        (
            0,
            1,
            vec![
                Observation::Entry(0),
                Observation::Entry(1),
                Observation::Entry(2),
                Observation::Returned,
                Observation::Final(1)
            ]
        )
    );
}

#[test]
fn rejects_broken_or_ambiguous_specification_links() {
    for (path, replacement) in [
        (
            "/translated/fun_decls/0/item_meta/attr_info/attributes",
            json!([]),
        ),
        (
            "/translated/fun_decls/0/item_meta/attr_info/attributes",
            json!([{"HasPostcondition":1},{"HasPostcondition":1}]),
        ),
        (
            "/translated/fun_decls/0/item_meta/attr_info/attributes",
            json!([{"HasPostcondition":7}]),
        ),
        (
            "/translated/fun_decls/1/item_meta/attr_info/attributes",
            json!([{"IsPostcondition":{"Fun":1}}]),
        ),
        (
            "/translated/fun_decls/1/src",
            json!({"Spec":{"kind":"Precondition","item":{"Fun":0}}}),
        ),
        ("/translated/fun_decls/1/def_id", json!(0)),
    ] {
        let mut value = fixture(3, 2);
        *value.pointer_mut(path).unwrap() = replacement;
        assert!(inspect(&value).is_err(), "{path}");
    }
}

#[test]
fn rejects_unsupported_signatures_and_parameter_locals() {
    for (path, replacement) in [
        ("/charon_version", json!("another version")),
        ("/has_errors", json!(true)),
        ("/translated/fun_decls/0/signature/is_unsafe", json!(true)),
        (
            "/translated/fun_decls/0/signature/output",
            json!({"Deduplicated":1}),
        ),
        (
            "/translated/fun_decls/0/signature/inputs/0",
            json!({"Deduplicated":1}),
        ),
        (
            "/translated/fun_decls/0/generics/types",
            json!([{"index":0}]),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/arg_count",
            json!(2),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/locals/1/index",
            json!(3),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/locals/1/ty",
            json!({"Deduplicated":1}),
        ),
        ("/translated/fun_decls/1/signature/inputs", json!([])),
        ("/translated/fun_decls/1/body", json!("Opaque")),
    ] {
        let mut value = fixture(3, 2);
        *value.pointer_mut(path).unwrap() = replacement;
        assert!(inspect(&value).is_err(), "{path}");
    }
    assert!(inspect(&fixture(9, 4)).is_err());
}

#[test]
fn rejects_duplicate_and_dangling_shared_types() {
    let mut duplicate = fixture(3, 2);
    duplicate["unexpected"] = json!({"HashConsedValue":[0,{"Literal":"Bool"}]});
    assert!(inspect(&duplicate).is_err());
    let mut dangling = fixture(3, 2);
    dangling["translated"]["fun_decls"][1]["signature"]["inputs"][0] = json!({"Deduplicated":900});
    assert!(inspect(&dangling).is_err());
}

#[test]
fn refuses_conflicting_metadata_and_signature_body_region_confusion() {
    for (path, replacement) in [
        (
            "/translated/fun_decls/0/item_meta/attr_info/attributes",
            json!([{"HasPostcondition":1,"other":2}]),
        ),
        (
            "/translated/fun_decls/1/item_meta/attr_info/attributes",
            json!([{"IsPostcondition":{"Fun":0}},{"HasPostcondition":0}]),
        ),
        (
            "/translated/fun_decls/0/signature/inputs/2/HashConsedValue/1/Ref/0",
            json!({"Body":1}),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/locals/3/ty/HashConsedValue/1/Ref/0",
            json!({"Var":{"Free":0}}),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/locals/3/ty/HashConsedValue/1/Ref/0",
            json!({"Body":1,"extra":2}),
        ),
    ] {
        let mut value = fixture(3, 2);
        *value.pointer_mut(path).unwrap() = replacement;
        assert!(inspect(&value).is_err(), "{path}");
    }
}

#[test]
fn deeply_nested_input_is_refused_before_context_construction() {
    let text = format!("{}0{}", "[".repeat(256), "]".repeat(256));
    let input = LlbcDocument::try_from(text.as_str()).unwrap();
    assert!(scalar_contract(input, &["example", "update"]).is_err());
}

proptest! {
    #[test]
    fn administrative_function_positions_do_not_change_observation_roles(count in 1usize..=8, chosen in 0usize..8, offset in 0usize..12) {
        let mutable=chosen % count;
        let mut value=fixture(count,mutable);
        let functions=value["translated"]["fun_decls"].as_array_mut().unwrap();
        functions[0]["def_id"]=json!(offset);
        functions[0]["item_meta"]["attr_info"]["attributes"]=json!([{"HasPostcondition":offset+1}]);
        functions[1]["def_id"]=json!(offset+1);
        functions[1]["item_meta"]["attr_info"]["attributes"]=json!([{"IsPostcondition":{"Fun":offset}}]);
        functions[1]["src"]=json!({"Spec":{"kind":"Postcondition","item":{"Fun":offset}}});
        functions.splice(0..0, std::iter::repeat_n(Value::Null,offset));
        let (subject,predicate,observations)=inspect(&value).unwrap();
        prop_assert_eq!(subject,offset as u64);
        prop_assert_eq!(predicate,(offset+1) as u64);
        prop_assert_eq!(&observations[..count], &(0..count).map(Observation::Entry).collect::<Vec<_>>());
        prop_assert_eq!(&observations[count..], &[Observation::Returned,Observation::Final(mutable)]);
    }
}

fn comparison_pair() -> (Value, Value) {
    let mut annotated = fixture(3, 2);
    annotated["translated"]["crate_name"] = json!("example");
    annotated["translated"]["target_information"] = json!({"target_pointer_size": 64});
    for table in ["type_decls", "global_decls", "trait_decls", "trait_impls"] {
        annotated["translated"][table] = json!([]);
    }
    annotated["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = json!({
        "span": null, "id": 0, "statements": [{"span": null, "id": 1,
            "comments_before": [], "kind": {"Assign": [{"Local": 0}, true]}}]
    });
    annotated["translated"]["ordered_decls"] = json!([{"Fun": {"Rec": [1, 0]}}]);
    let mut native = annotated.clone();
    native["translated"]["ordered_decls"] = json!([{"Fun": {"NonRec": 0}}]);
    native["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .pop();
    native["translated"]["fun_decls"][0]["item_meta"]["attr_info"]["attributes"] = json!([]);
    (native, annotated)
}

fn compare(native: &Value, annotated: &Value) -> Result<(), Refusal> {
    let native = native.to_string();
    let annotated = annotated.to_string();
    scalar_contract(
        LlbcDocument::try_from(annotated.as_str()).unwrap(),
        &["example", "update"],
    )?
    .compare_native(LlbcDocument::try_from(native.as_str()).unwrap())
}

#[test]
fn native_comparison_retains_execution_and_declaration_context() {
    let (native, annotated) = comparison_pair();
    compare(&native, &annotated).unwrap();
    for (path, replacement) in [
        (
            "/translated/fun_decls/0/body/Structured/body/statements/0/kind/Assign/1",
            json!(false),
        ),
        (
            "/translated/fun_decls/0/body/Structured/body/statements/0/kind",
            json!("Abort"),
        ),
        (
            "/translated/fun_decls/0/body/Structured/locals/locals/1/index",
            json!(2),
        ),
        (
            "/translated/fun_decls/0/body/Structured/body/statements/0/kind/Assign/0/Local",
            json!(1),
        ),
        ("/translated/fun_decls/0/generics/regions/0/index", json!(7)),
        (
            "/translated/target_information/target_pointer_size",
            json!(32),
        ),
        ("/translated/options/preset", json!("Other")),
        ("/translated/crate_name", json!("other")),
        ("/translated/type_decls", json!([{}])),
        ("/has_errors", json!(true)),
    ] {
        let mut changed = native.clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        assert!(compare(&changed, &annotated).is_err(), "accepted {path}");
    }
}

#[test]
fn native_comparison_omits_only_administrative_control_identifiers() {
    let (mut native, annotated) = comparison_pair();
    native["translated"]["options"]["dest_file"] = json!("different.llbc");
    let body = &mut native["translated"]["fun_decls"][0]["body"]["Structured"]["body"];
    body["id"] = json!(42);
    body["statements"][0]["id"] = json!(99);
    body["statements"][0]["span"] = json!({"different": "location"});
    compare(&native, &annotated).unwrap();
    body_identity_mutation(&mut native);
    assert!(compare(&native, &annotated).is_err());
}

fn body_identity_mutation(document: &mut Value) {
    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]["kind"]
        ["Assign"][0] = json!({"id": 9, "kind": "Local"});
}

#[test]
fn native_comparison_rejects_malformed_shared_execution_nodes() {
    let (native, annotated) = comparison_pair();
    for replacement in [
        json!({"Deduplicated": 999}),
        json!({"Deduplicated": 0, "extra": true}),
        json!({"HashConsedValue": [42, {"Deduplicated": 42}]}),
        json!({"HashConsedValue": [0, {"Literal": "Bool"}]}),
    ] {
        let mut changed = native.clone();
        changed["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]["kind"] =
            replacement;
        assert!(compare(&changed, &annotated).is_err());
    }
}

proptest! {
    #[test]
    fn native_comparison_is_invariant_under_shared_node_renumbering(offset in 1_u64..10_000) {
        fn shift(value: &mut Value, offset: u64) {
            match value {
                Value::Object(map) => {
                    if let Some(parts) = map.get_mut("HashConsedValue") {
                        parts[0] = json!(parts[0].as_u64().unwrap() + offset);
                    }
                    if let Some(id) = map.get_mut("Deduplicated") {
                        *id = json!(id.as_u64().unwrap() + offset);
                    }
                    for child in map.values_mut() { shift(child, offset); }
                }
                Value::Array(values) => for child in values { shift(child, offset); },
                _ => {}
            }
        }
        let (mut native, annotated) = comparison_pair();
        shift(&mut native, offset);
        prop_assert!(compare(&native, &annotated).is_ok());
    }
}

fn result_pair() -> (Value, Value) {
    let (mut native, mut annotated) = comparison_pair();
    let standard = json!({
        "def_id": 0, "src": "TopLevel",
        "item_meta": {"name": [{"Ident":["core",0]},{"Ident":["result",0]},{"Ident":["Result",0]}],
            "is_local": false, "opacity": "Foreign", "diagnostic_item": "Result"},
        "generics": {"regions":[], "types":[{"index":0,"name":"T","variance":"Covariant"},
            {"index":1,"name":"E","variance":"Covariant"}], "const_generics":[], "trait_clauses":[],
            "regions_outlive":[], "types_outlive":[], "trait_type_constraints":[]},
        "kind": {"Enum": [
            {"id":0,"name":"Ok","discriminant":{"Scalar":{"Signed":["Isize","0"]}},
                "fields":[{"name":null,"ty":{"HashConsedValue":[4,{"TypeVar":{"Free":0}}]}}]},
            {"id":1,"name":"Err","discriminant":{"Scalar":{"Signed":["Isize","1"]}},
                "fields":[{"name":null,"ty":{"HashConsedValue":[5,{"TypeVar":{"Free":1}}]}}]}
        ]}
    });
    for (document, is_annotated) in [(&mut native, false), (&mut annotated, true)] {
        document["translated"]["type_decls"] = json!([standard]);
        document["translated"]["fun_decls"][0]["signature"]["output"] = json!({"HashConsedValue":[3,
            {"Adt":{"id":{"Adt":0},"generics":{"regions":[],"types":[{"Deduplicated":0},{"Deduplicated":0}],
                "const_generics":[],"trait_refs":[]}}}]});
        document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"][0]["ty"] =
            json!({"Deduplicated":3});
        document["translated"]["ordered_decls"] = if is_annotated {
            json!([{"Type":{"NonRec":0}},{"Fun":{"Rec":[0,1]}}])
        } else {
            json!([{"Type":{"NonRec":0}},{"Fun":{"NonRec":0}}])
        };
    }
    annotated["translated"]["fun_decls"][1]["signature"]["inputs"][3] = json!({"Deduplicated":3});
    annotated["translated"]["fun_decls"][1]["body"]["Structured"]["locals"]["locals"][4]["ty"] =
        json!({"Deduplicated":3});
    (native, annotated)
}

#[test]
fn result_context_preserves_the_complete_rust_return_carrier() {
    let (native, annotated) = result_pair();
    compare(&native, &annotated).unwrap();
    let text = annotated.to_string();
    let context = scalar_contract(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["example", "update"],
    )
    .unwrap();
    assert_eq!(context.profile(), "boolean-result-cell-v1");
    assert_eq!(
        context.returned(),
        horatio::contracts::Returned::Result(horatio::contracts::Scalar::Bool)
    );
    assert_eq!(
        context.observations(),
        &[
            Observation::Entry(0),
            Observation::Entry(1),
            Observation::Entry(2),
            Observation::Returned,
            Observation::Final(2)
        ]
    );
}

#[test]
fn refuses_result_identity_payload_and_observation_confusion() {
    let (native, annotated) = result_pair();
    for (path, value) in [
        (
            "/translated/type_decls/0/item_meta/name/0/Ident/0",
            json!("example"),
        ),
        ("/translated/type_decls/0/item_meta/is_local", json!(true)),
        (
            "/translated/type_decls/0/item_meta/diagnostic_item",
            json!(null),
        ),
        ("/translated/type_decls/0/kind/Enum/0/name", json!("Err")),
        (
            "/translated/type_decls/0/kind/Enum/1/fields/0/ty/HashConsedValue/1/TypeVar/Free",
            json!(0),
        ),
        (
            "/translated/type_decls/0/kind/Enum/1/discriminant/Scalar/Signed/1",
            json!("0"),
        ),
        ("/translated/type_decls/0/generics/types/1/index", json!(0)),
        ("/translated/type_decls/0/def_id", json!(1)),
        (
            "/translated/fun_decls/0/signature/output/HashConsedValue/1/Adt/generics/types/1",
            json!({"Deduplicated":1}),
        ),
        (
            "/translated/fun_decls/1/signature/inputs/3",
            json!({"Deduplicated":0}),
        ),
        (
            "/translated/fun_decls/1/body/Structured/locals/locals/4/ty",
            json!({"Deduplicated":0}),
        ),
    ] {
        let mut changed = annotated.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(compare(&native, &changed).is_err(), "accepted {path}");
    }
    let mut changed = native.clone();
    changed["translated"]["type_decls"][0]["layout"] = json!(["changed"]);
    assert!(compare(&changed, &annotated).is_err());
}

#[test]
fn broader_result_context_does_not_imply_standalone_execution_admission() {
    let (native, mut annotated) = result_pair();
    let mut ty = annotated["translated"]["type_decls"][0].clone();
    ty["def_id"] = json!(1);
    annotated["translated"]["type_decls"] = json!([null, ty]);
    annotated["translated"]["fun_decls"][0]["signature"]["output"]["HashConsedValue"][1]["Adt"]["id"] =
        json!({"Adt":1});
    annotated["translated"]["ordered_decls"][0] = json!({"Type":{"NonRec":1}});
    assert!(inspect(&annotated).is_ok());
    assert!(matches!(
        compare(&native, &annotated),
        Err(Refusal::Contract(
            "native comparison has unexpected type declarations"
        ))
    ));
}

fn direct_pair() -> (Value, Value) {
    let (mut native, mut annotated) = comparison_pair();
    for (document, annotated) in [(&mut native, false), (&mut annotated, true)] {
        let first = if annotated { 2 } else { 1 };
        for (id, name) in [(first, "first"), (first + 1, "second")] {
            let mut helper = function(
                id,
                &["example", name],
                vec![json!({"Deduplicated": 0})],
                vec![json!({"Deduplicated": 0})],
                json!([]),
                json!([]),
                json!("TopLevel"),
            );
            helper["body"]["Structured"]["body"] = json!({"Return": true});
            document["translated"]["fun_decls"]
                .as_array_mut()
                .unwrap()
                .push(helper);
        }
        document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = json!({"Call": {
            "call": {"func": {"Regular": {"kind": {"Fun": {"Regular": first}},
                "generics": {"regions": [], "types": [], "const_generics": [], "trait_refs": []}}},
                "args": [], "dest": null}, "on_unwind": "Abort"}});
        // Function-item constants also carry declaration identities.
        document["translated"]["fun_decls"][first]["body"]["Structured"]["body"] =
            json!({"FnPtr": {"kind": {"Fun": {"Regular": first + 1}}, "generics": {}}});
        document["translated"]["ordered_decls"] = if annotated {
            json!([{"Fun":{"NonRec":3}}, {"Fun":{"NonRec":2}}, {"Fun":{"Rec":[1,0]}}])
        } else {
            json!([{"Fun":{"NonRec":2}}, {"Fun":{"NonRec":1}}, {"Fun":{"NonRec":0}}])
        };
    }
    (native, annotated)
}

#[test]
fn direct_helpers_retain_bodies_callees_and_dependency_order() {
    let (native, annotated) = direct_pair();
    compare(&native, &annotated).unwrap();
    for (path, replacement) in [
        (
            "/translated/fun_decls/2/body/Structured/body/Return",
            json!(false),
        ),
        (
            "/translated/fun_decls/0/body/Structured/body/Call/call/func/Regular/kind/Fun/Regular",
            json!(2),
        ),
        (
            "/translated/fun_decls/1/body/Structured/body/FnPtr/kind/Fun/Regular",
            json!(0),
        ),
        (
            "/translated/fun_decls/0/body/Structured/body/Call/call/func",
            json!({"Dynamic": {}}),
        ),
        ("/translated/fun_decls/1/item_meta/opacity", json!("Opaque")),
        ("/translated/fun_decls/1/signature/is_unsafe", json!(true)),
        ("/translated/fun_decls/1/src", json!("Closure")),
        (
            "/translated/ordered_decls",
            json!([{"Fun":{"NonRec":0}}, {"Fun":{"NonRec":1}}, {"Fun":{"NonRec":2}}]),
        ),
        (
            "/translated/ordered_decls",
            json!([{"Fun":{"NonRec":2}}, {"Fun":{"NonRec":2}}, {"Fun":{"NonRec":0}}]),
        ),
    ] {
        let mut changed = native.clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        assert!(compare(&changed, &annotated).is_err(), "accepted {path}");
    }
    for target in [0, 1, 99] {
        let mut changed = annotated.clone();
        changed["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"]["call"]["func"]
            ["Regular"]["kind"]["Fun"]["Regular"] = json!(target);
        assert!(compare(&native, &changed).is_err());
    }
}

/// `direct_pair` with an inert postcondition on the annotated `first` helper. The
/// predicate slot precedes the helpers when `before` holds, so renumbering must
/// account for every dropped slot.
fn linked_pair(before: bool) -> (Value, Value) {
    let (native, mut annotated) = direct_pair();
    let functions = annotated["translated"]["fun_decls"].as_array_mut().unwrap();
    let (predicate, first, second) = if before { (2, 3, 4) } else { (4, 2, 3) };
    let mut post = function(
        predicate,
        &["example", "first", "post"],
        vec![json!({"Deduplicated": 0}); 2],
        vec![json!({"Deduplicated": 0}); 2],
        json!([]),
        json!([{"IsPostcondition": {"Fun": first}}]),
        json!({"Spec": {"kind": "Postcondition", "item": {"Fun": first}}}),
    );
    post["body"]["Structured"]["body"] = json!({"Return": true});
    if before {
        let helpers: Vec<_> = functions.drain(2..).collect();
        functions.push(post);
        functions.extend(helpers);
        for (slot, function) in functions.iter_mut().enumerate().skip(3) {
            function["def_id"] = json!(slot);
        }
        functions[0]["body"]["Structured"]["body"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
            ["Regular"] = json!(first);
        functions[first]["body"]["Structured"]["body"]["FnPtr"]["kind"]["Fun"]["Regular"] =
            json!(second);
    } else {
        functions.push(post);
    }
    functions[first]["item_meta"]["attr_info"]["attributes"] =
        json!([{"HasPostcondition": predicate}]);
    annotated["translated"]["ordered_decls"] = json!([{"Fun":{"NonRec":second}},
        {"Fun":{"Rec":[predicate, first]}}, {"Fun":{"Rec":[1,0]}}]);
    (native, annotated)
}

fn linked_context(annotated: &Value) -> Result<Vec<(u64, u64)>, Refusal> {
    let text = annotated.to_string();
    let context = scalar_contract(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["example", "update"],
    )?;
    Ok(context
        .helper_postconditions()
        .iter()
        .map(|(helper, predicate)| (helper.get(), predicate.get()))
        .collect())
}

#[test]
fn inert_helper_postconditions_leave_both_projections() {
    for before in [false, true] {
        let (native, annotated) = linked_pair(before);
        let expected = if before { (3, 2) } else { (2, 4) };
        assert_eq!(linked_context(&annotated), Ok(vec![expected]));
        compare(&native, &annotated).unwrap();
        let (_, plain) = direct_pair();
        assert_eq!(linked_context(&plain), Ok(vec![]));
    }
    // An exchanged callee still differs after renumbering.
    let (native, mut annotated) = linked_pair(true);
    annotated["translated"]["fun_decls"][3]["body"]["Structured"]["body"]["FnPtr"]["kind"]["Fun"]
        ["Regular"] = json!(3);
    assert!(compare(&native, &annotated).is_err());
}

#[test]
fn helper_postconditions_require_a_unique_two_way_link() {
    let cases: [(&str, Value, &str); 13] = [
        (
            "/translated/fun_decls/4/item_meta/attr_info/attributes",
            json!([]),
            "helper predicate parent and specification source disagree",
        ),
        (
            "/translated/fun_decls/4/src",
            json!({"Spec": {"kind": "Precondition", "item": {"Fun": 2}}}),
            "helper predicate parent and specification source disagree",
        ),
        (
            "/translated/fun_decls/2/src",
            json!({"Closure": {}}),
            "helper predicate parent and specification source disagree",
        ),
        (
            "/translated/fun_decls/2/item_meta/attr_info/attributes",
            json!([{"HasPostcondition": 2}]),
            "helper predicate parent and specification source disagree",
        ),
        (
            "/translated/fun_decls/2/item_meta/attr_info/attributes",
            json!([{"HasPostcondition": 9}]),
            "missing predicate declaration",
        ),
        (
            "/translated/fun_decls/2/item_meta/attr_info/attributes",
            json!([{"HasPostcondition": 4}, {"HasPostcondition": 4}]),
            "expected one helper postcondition link",
        ),
        (
            "/translated/fun_decls/2/item_meta/attr_info/attributes",
            json!([{"HasPostcondition": 4}, {"HasPrecondition": 3}]),
            "helper postcondition requires no precondition",
        ),
        (
            "/translated/fun_decls/3/item_meta/attr_info/attributes",
            json!([{"HasPostcondition": 4}]),
            "helper specification link is shared or ambiguous",
        ),
        (
            "/translated/fun_decls/3/item_meta/attr_info/attributes",
            json!([{"IsPrecondition": {"Fun": 2}}]),
            "helper specification link is shared or ambiguous",
        ),
        (
            "/translated/fun_decls/4/item_meta/attr_info/attributes",
            json!([{"IsPostcondition": {"Fun": 2}}, {"HasPrecondition": 3}]),
            "helper postcondition requires no precondition",
        ),
        (
            "/translated/fun_decls/4/item_meta/attr_info/attributes",
            json!([{"IsPostcondition": {"Fun": 2}}, {"IsPrecondition": {"Fun": 3}}]),
            "helper postcondition requires no precondition",
        ),
        (
            "/translated/fun_decls/3/item_meta/attr_info/attributes",
            json!([{"IsPrecondition": {"Fun": 4}}]),
            "helper specification link is shared or ambiguous",
        ),
        (
            "/translated/fun_decls/3/item_meta/attr_info/attributes",
            json!([{"HasPrecondition": 4}]),
            "helper specification link is shared or ambiguous",
        ),
    ];
    for (path, replacement, expected) in cases {
        let (_, mut annotated) = linked_pair(false);
        *annotated.pointer_mut(path).unwrap() = replacement;
        assert_eq!(
            linked_context(&annotated),
            Err(Refusal::Contract(expected)),
            "{path}"
        );
    }
    let (_, mut annotated) = linked_pair(false);
    annotated["translated"]["fun_decls"][2]["item_meta"]["attr_info"]["attributes"] =
        json!([{"HasPostcondition": 1}]);
    assert!(linked_context(&annotated).is_err());
}

#[test]
fn helper_postcondition_inventory_is_bounded_before_link_checks() {
    let (_, mut annotated) = linked_pair(false);
    let functions = annotated["translated"]["fun_decls"].as_array_mut().unwrap();
    for id in 5..37 {
        let mut helper = functions[3].clone();
        helper["def_id"] = json!(id);
        helper["item_meta"]["attr_info"]["attributes"] = json!([{"HasPostcondition": 9999}]);
        functions.push(helper);
    }
    assert_eq!(
        linked_context(&annotated),
        Err(Refusal::Contract(
            "helper postcondition inventory exceeds bound"
        ))
    );
    annotated["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert_eq!(
        linked_context(&annotated),
        Err(Refusal::Contract("missing predicate declaration"))
    );
}

#[test]
fn inert_helper_predicates_are_called_by_nothing() {
    for pointer in [
        "/translated/fun_decls/0/body/Structured/body/Call/call/func/Regular/kind/Fun/Regular",
        "/translated/fun_decls/2/body/Structured/body/FnPtr/kind/Fun/Regular",
    ] {
        let (_, mut annotated) = linked_pair(false);
        *annotated.pointer_mut(pointer).unwrap() = json!(4);
        assert_eq!(
            linked_context(&annotated),
            Err(Refusal::Contract(
                "an executable declaration refers to a helper predicate"
            )),
            "{pointer}"
        );
    }
    // A shared node defined inside the dropped predicate is still followed.
    let (_, mut annotated) = linked_pair(false);
    annotated["translated"]["fun_decls"][4]["body"]["Structured"]["body"] =
        json!({"HashConsedValue": [90, {"FnPtr": {"kind": {"Fun": {"Regular": 4}}}}]});
    annotated["translated"]["fun_decls"][3]["body"]["Structured"]["body"] =
        json!({"Deduplicated": 90});
    assert!(linked_context(&annotated).is_err());
}

#[test]
fn inert_helper_links_keep_their_declaration_group() {
    for ordered in [
        json!([{"Fun":{"NonRec":3}}, {"Fun":{"NonRec":2}}, {"Fun":{"NonRec":4}}, {"Fun":{"Rec":[1,0]}}]),
        json!([{"Fun":{"NonRec":2}}, {"Fun":{"Rec":[4,3]}}, {"Fun":{"Rec":[1,0]}}]),
        json!([{"Fun":{"NonRec":3}}, {"Fun":{"Rec":[4,2]}}, {"Fun":{"Rec":[4,2]}}, {"Fun":{"Rec":[1,0]}}]),
        json!([{"Fun":{"NonRec":3}}, {"Fun":{"Rec":[4,2,1]}}, {"Fun":{"Rec":[1,0]}}]),
    ] {
        let (native, mut annotated) = linked_pair(false);
        annotated["translated"]["ordered_decls"] = ordered.clone();
        assert!(compare(&native, &annotated).is_err(), "{ordered}");
    }
    // The same attribute on the native side is not an inert link.
    let (mut native, annotated) = linked_pair(false);
    native["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"] =
        json!([{"HasPostcondition": 4}]);
    assert!(compare(&native, &annotated).is_err());
}

#[test]
fn direct_helper_inventory_is_bounded_before_projection() {
    let (mut native, annotated) = direct_pair();
    native["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .resize(66, Value::Null);
    assert!(compare(&native, &annotated).is_err());
}

fn mutable_helper_pair() -> (Value, Value) {
    let (mut native, mut annotated) = result_pair();
    for (document, annotated) in [(&mut native, false), (&mut annotated, true)] {
        let id = if annotated { 2 } else { 1 };
        let mut helper = function(
            id,
            &["example", "replace"],
            vec![
                json!({"Deduplicated":0}),
                json!({"Deduplicated":0}),
                json!({"Deduplicated":1}),
            ],
            vec![
                json!({"Deduplicated":0}),
                json!({"Deduplicated":0}),
                json!({"Deduplicated":2}),
            ],
            json!([{"index":0}]),
            json!([]),
            json!("TopLevel"),
        );
        helper["signature"]["output"] = json!({"Deduplicated":3});
        helper["body"]["Structured"]["locals"]["locals"][0]["ty"] = json!({"Deduplicated":3});
        helper["body"]["Structured"]["body"] = json!({"Return":true});
        document["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .push(helper);
        document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = json!({"Call": {
            "call": {"func": {"Regular": {"kind": {"Fun": {"Regular": id}},
                "generics": {"regions": [{"Body":2}], "types": [], "const_generics": [], "trait_refs": []}}},
                "args": [], "dest": null}, "on_unwind": "Abort"}});
        document["translated"]["ordered_decls"] = if annotated {
            json!([{"Type":{"NonRec":0}}, {"Fun":{"NonRec":2}}, {"Fun":{"Rec":[1,0]}}])
        } else {
            json!([{"Type":{"NonRec":0}}, {"Fun":{"NonRec":1}}, {"Fun":{"NonRec":0}}])
        };
    }
    (native, annotated)
}

#[test]
fn mutable_helper_admission_requires_one_cell_and_the_result_carrier() {
    let (native, annotated) = mutable_helper_pair();
    compare(&native, &annotated).unwrap();
    for case in 0..5 {
        let (mut native, mut annotated) = mutable_helper_pair();
        for (document, id) in [(&mut native, 1), (&mut annotated, 2)] {
            let helper = &mut document["translated"]["fun_decls"][id];
            match case {
                0 => {
                    helper["signature"]["inputs"][0] = json!({"Deduplicated":1});
                    helper["body"]["Structured"]["locals"]["locals"][1]["ty"] =
                        json!({"Deduplicated":2});
                }
                1 => {
                    helper["signature"]["output"] = json!({"Deduplicated":0});
                    helper["body"]["Structured"]["locals"]["locals"][0]["ty"] =
                        json!({"Deduplicated":0});
                }
                2 => {
                    helper["signature"]["inputs"][2] = json!({"Deduplicated":0});
                    helper["body"]["Structured"]["locals"]["locals"][3]["ty"] =
                        json!({"Deduplicated":0});
                    helper["generics"]["regions"] = json!([]);
                }
                3 => helper["generics"]["regions"][0]["index"] = json!(1),
                4 => {
                    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"]["call"]
                        ["func"]["Regular"]["generics"]["regions"] = json!([])
                }
                _ => unreachable!(),
            }
        }
        assert!(
            compare(&native, &annotated).is_err(),
            "accepted matching mutation {case}"
        );
    }
}

#[test]
fn call_regions_belong_to_the_callers_signature_or_body() {
    for region in [
        json!({"Body":3}),
        json!({"Body":-1}),
        json!({"Var":{"Free":1}}),
        json!({"Var":{"Bound":[0,0]}}),
        json!({"Body":2,"extra":0}),
    ] {
        let (mut native, mut annotated) = mutable_helper_pair();
        for document in [&mut native, &mut annotated] {
            document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"]["call"]
                ["func"]["Regular"]["generics"]["regions"] = json!([region]);
        }
        assert!(compare(&native, &annotated).is_err(), "accepted {region}");
    }
}

#[test]
fn shared_calls_are_checked_in_every_callers_region_scope() {
    let (mut native, mut annotated) = mutable_helper_pair();
    for (document, first) in [(&mut native, 1), (&mut annotated, 2)] {
        let mut second = document["translated"]["fun_decls"][first].clone();
        second["def_id"] = json!(first + 1);
        second["item_meta"]["name"] = json!([{"Ident":["example",0]}, {"Ident":["second",0]}]);
        document["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .push(second);
        let mut call = document["translated"]["fun_decls"][0]["body"]["Structured"]["body"].clone();
        call["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] = json!(first + 1);
        document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] =
            json!({"HashConsedValue":[9999,call]});
        document["translated"]["fun_decls"][first]["body"]["Structured"]["body"] =
            json!({"Deduplicated":9999});
        document["translated"]["ordered_decls"]
            .as_array_mut()
            .unwrap()
            .insert(1, json!({"Fun":{"NonRec":first+1}}));
    }
    compare(&native, &annotated).unwrap();
    for (document, first) in [(&mut native, 1), (&mut annotated, 2)] {
        document["translated"]["fun_decls"][first]["body"]["Structured"]["bound_body_regions"] =
            json!(2);
    }
    assert_eq!(
        compare(&native, &annotated),
        Err(Refusal::Contract(
            "call region is outside its function scope"
        ))
    );
}

#[test]
fn constant_calls_preserve_direct_function_identity() {
    let (mut native, mut annotated) = direct_pair();
    for (document, callee) in [(&mut native, 1), (&mut annotated, 2)] {
        document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = json!({"Call": [
            {"kind": {"Fun": {"Regular": callee}}, "generics": {"regions": [], "types": [],
                "const_generics": [], "trait_refs": []}}, []]});
    }
    compare(&native, &annotated).unwrap();
    native["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"][0]["kind"]["Fun"]
        ["Regular"] = json!(2);
    assert!(compare(&native, &annotated).is_err());
    for malformed in [
        json!([]),
        json!([{}, null]),
        json!([{"kind": {"Trait": []}}, []]),
    ] {
        native["translated"]["fun_decls"][0]["body"]["Structured"]["body"] =
            json!({"Call": malformed});
        assert!(compare(&native, &annotated).is_err());
    }
}

#[test]
fn matching_documents_cannot_bypass_helper_admission() {
    for case in 0..6 {
        let (mut native, mut annotated) = direct_pair();
        for (document, first) in [(&mut native, 1), (&mut annotated, 2)] {
            let function = &mut document["translated"]["fun_decls"][first];
            match case {
                0 => function["signature"]["is_unsafe"] = json!(true),
                1 => function["generics"]["types"] = json!([{"index": 0, "name": "T"}]),
                2 => {
                    function["item_meta"]["attr_info"]["attributes"] =
                        json!([{"HasPrecondition": 42}])
                }
                3 => {
                    function["body"]["Structured"]["body"]["FnPtr"]["kind"]["Fun"]["Regular"] =
                        json!(0)
                }
                4 => {
                    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"]["call"]
                        ["func"] = json!({"Dynamic": {}})
                }
                5 => {
                    document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["Call"]["call"]
                        ["func"]["Regular"]["kind"] = json!({"Trait": []})
                }
                _ => unreachable!(),
            }
        }
        let expected = match case {
            0 => "unsupported function kind",
            1 => "unsupported generic parameters or constraints",
            2 => "unexpected specification on executable declaration",
            3 => "executable dependencies must precede their callers",
            4 => "only direct helper calls are supported",
            5 => "only monomorphic direct helper calls are supported",
            _ => unreachable!(),
        };
        assert_eq!(
            compare(&native, &annotated),
            Err(Refusal::Contract(expected))
        );
    }
}

#[test]
fn pure_contract_observes_only_entries_and_return() {
    for count in 1..=8 {
        let mut model = fixture(count, 0);
        let functions = model["translated"]["fun_decls"].as_array_mut().unwrap();
        functions[0]["signature"]["inputs"][0] = json!({"HashConsedValue":[0,{"Literal":"Bool"}]});
        functions[0]["body"]["Structured"]["locals"]["locals"][1]["ty"] = json!({"Deduplicated":0});
        functions[0]["generics"]["regions"] = json!([]);
        assert!(inspect(&model).is_err());
        let functions = model["translated"]["fun_decls"].as_array_mut().unwrap();
        functions[1]["signature"]["inputs"]
            .as_array_mut()
            .unwrap()
            .pop();
        functions[1]["body"]["Structured"]["locals"]["locals"]
            .as_array_mut()
            .unwrap()
            .pop();
        functions[1]["body"]["Structured"]["locals"]["arg_count"] = json!(count + 1);
        let serialized = model.to_string();
        let contract = scalar_contract(
            LlbcDocument::try_from(serialized.as_str()).unwrap(),
            &["example", "update"],
        )
        .unwrap();
        assert_eq!(contract.profile(), "boolean-pure-v1");
        let mut expected: Vec<_> = (0..count).map(Observation::Entry).collect();
        expected.push(Observation::Returned);
        assert_eq!(contract.observations(), expected);
    }
}

fn word_pair() -> (Value, Value) {
    let (mut native, mut annotated) = result_pair();
    for document in [&mut native, &mut annotated] {
        let subject = &mut document["translated"]["fun_decls"][0];
        subject["signature"]["inputs"][2]["HashConsedValue"][1]["Ref"][1]["HashConsedValue"][1] =
            json!({"Literal":{"UInt":"U32"}});
        subject["signature"]["inputs"][0] = json!({"HashConsedValue":[6,{"Literal":"Bool"}]});
        subject["body"]["Structured"]["locals"]["locals"][1]["ty"] = json!({"Deduplicated":6});
    }
    let predicate = &mut annotated["translated"]["fun_decls"][1];
    predicate["signature"]["inputs"][0] = json!({"Deduplicated":6});
    predicate["signature"]["output"] = json!({"Deduplicated":6});
    for index in [0, 1] {
        predicate["body"]["Structured"]["locals"]["locals"][index]["ty"] =
            json!({"Deduplicated":6});
    }
    predicate["item_meta"]["attr_info"]["attributes"]
        .as_array_mut()
        .unwrap()
        .push(isar_attribute("lemma replacement: \"True\""));
    (native, annotated)
}

/// `word_pair` with a second `&mut u32` cell: `(flag, left, right) -> Result<u32, u32>`.
///
/// Signature regions follow parameter order.
fn two_cell_pair() -> (Value, Value) {
    let (mut native, mut annotated) = word_pair();
    for document in [&mut native, &mut annotated] {
        let subject = &mut document["translated"]["fun_decls"][0];
        subject["signature"]["inputs"][1] =
            json!({"HashConsedValue":[20,{"Ref":[{"Var":{"Free":0}},{"Deduplicated":0},"Mut"]}]});
        subject["signature"]["inputs"][2]["HashConsedValue"][1]["Ref"][0] =
            json!({"Var":{"Free":1}});
        subject["body"]["Structured"]["locals"]["locals"][2]["ty"] =
            json!({"HashConsedValue":[21,{"Ref":[{"Body":2},{"Deduplicated":0},"Mut"]}]});
        subject["generics"]["regions"] = json!([{"index":0},{"index":1}]);
    }
    let predicate = &mut annotated["translated"]["fun_decls"][1];
    predicate["signature"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(json!({"Deduplicated":0}));
    let locals = predicate["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    locals.push(json!({"index": 6, "name": "same", "ty": {"Deduplicated":0}}));
    predicate["body"]["Structured"]["locals"]["arg_count"] = json!(6);
    (native, annotated)
}

/// Adds a helper called by the root. A cell helper takes one `&mut u32` and returns the Result.
fn with_helper(pair: (Value, Value), cell: bool) -> (Value, Value) {
    let (mut native, mut annotated) = pair;
    for (document, annotated) in [(&mut native, false), (&mut annotated, true)] {
        let id = if annotated { 2 } else { 1 };
        let (inputs, locals, regions, call) = if cell {
            (
                vec![
                    json!({"HashConsedValue":[30,{"Ref":[{"Var":{"Free":0}},{"Deduplicated":0},"Mut"]}]}),
                ],
                vec![json!({"HashConsedValue":[31,{"Ref":[{"Body":0},{"Deduplicated":0},"Mut"]}]})],
                json!([{"index":0}]),
                json!([{"Body":2}]),
            )
        } else {
            (
                vec![json!({"Deduplicated":6})],
                vec![json!({"Deduplicated":6})],
                json!([]),
                json!([]),
            )
        };
        let mut helper = function(
            id,
            &["example", "helper"],
            inputs,
            locals,
            regions,
            json!([]),
            json!("TopLevel"),
        );
        let output = if cell { 3 } else { 6 };
        helper["signature"]["output"] = json!({"Deduplicated": output});
        helper["body"]["Structured"]["locals"]["locals"][0]["ty"] = json!({"Deduplicated": output});
        helper["body"]["Structured"]["body"] = json!({"Return":true});
        document["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .push(helper);
        document["translated"]["fun_decls"][0]["body"]["Structured"]["body"] = json!({"Call": {
            "call": {"func": {"Regular": {"kind": {"Fun": {"Regular": id}},
                "generics": {"regions": call, "types": [], "const_generics": [], "trait_refs": []}}},
                "args": [], "dest": null}, "on_unwind": "Abort"}});
        document["translated"]["ordered_decls"] = if annotated {
            json!([{"Type":{"NonRec":0}}, {"Fun":{"NonRec":2}}, {"Fun":{"Rec":[1,0]}}])
        } else {
            json!([{"Type":{"NonRec":0}}, {"Fun":{"NonRec":1}}, {"Fun":{"NonRec":0}}])
        };
    }
    (native, annotated)
}

#[test]
fn two_cell_roots_compare_with_pure_helpers_and_refuse_cell_helpers() {
    let (native, annotated) = two_cell_pair();
    compare(&native, &annotated).unwrap();
    let text = annotated.to_string();
    let context = scalar_contract(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["example", "update"],
    )
    .unwrap();
    assert_eq!(context.profile(), "u32-result-two-cell-v1");
    assert_eq!(
        context.observations()[3..],
        [
            Observation::Returned,
            Observation::Final(1),
            Observation::Final(2)
        ]
    );
    let (native, annotated) = with_helper(two_cell_pair(), false);
    compare(&native, &annotated).unwrap();
    // The same cell helper is admitted beside a one-cell root.
    let (native, annotated) = with_helper(word_pair(), true);
    compare(&native, &annotated).unwrap();
    let (native, annotated) = with_helper(two_cell_pair(), true);
    assert_eq!(
        compare(&native, &annotated),
        Err(Refusal::Contract(
            "helper requires a profile-compatible scalar or single-cell Result signature"
        ))
    );
}

fn add_record(document: &mut Value, fields: &[u64]) -> usize {
    let types = document["translated"]["type_decls"].as_array_mut().unwrap();
    let id = types.len();
    types.push(json!({
        "def_id": id, "src": "TopLevel", "ptr_metadata": "None",
        "item_meta": {"name": [{"Ident":["example",0]},{"Ident":["Context",0]}],
            "is_local": true, "opacity": "Transparent"},
        "generics": {"regions":[], "types":[], "const_generics":[], "trait_clauses":[],
            "regions_outlive":[], "types_outlive":[], "trait_type_constraints":[]},
        "kind": {"Struct": fields.iter().enumerate().map(|(index, node)|
            json!({"name":format!("field{index}"), "ty":{"Deduplicated":node}})).collect::<Vec<_>>()},
        "layout": [{"key":"test-target", "value":{"size":8}}]
    }));
    document["translated"]["ordered_decls"]
        .as_array_mut()
        .unwrap()
        .insert(id, json!({"Type":{"NonRec":id}}));
    id
}

proptest! {
    #[test]
    fn local_records_preserve_bounded_mixed_scalar_fields(fields in prop::collection::vec(any::<bool>(), 1..=8)) {
        let (mut native, mut annotated) = word_pair();
        let nodes = fields.iter().map(|word| if *word {0} else {6}).collect::<Vec<_>>();
        for document in [&mut native, &mut annotated] {
            add_record(document, &nodes);
        }
        prop_assert!(compare(&native, &annotated).is_ok());
    }
}

#[test]
fn boolean_records_do_not_require_result_or_closure_declarations() {
    let (mut native, mut annotated) = comparison_pair();
    for document in [&mut native, &mut annotated] {
        add_record(document, &[0, 0]);
    }
    compare(&native, &annotated).unwrap();
}

#[test]
fn local_record_applications_match_their_nongeneric_declarations() {
    let (mut native, mut annotated) = result_pair();
    for document in [&mut native, &mut annotated] {
        let id = add_record(document, &[0]);
        let application = json!({"id":{"Adt":id}, "generics":{
            "regions":[], "types":[], "const_generics":[], "trait_refs":[]}});
        let body = &mut document["translated"]["fun_decls"][0]["body"]["Structured"];
        body["locals"]["locals"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "index":4, "name":null, "ty":{"HashConsedValue":[9,{"Adt":application}]}
            }));
        body["body"] = json!({"statements":[{"kind":{"Assign":[
            {"kind":{"Local":4}, "ty":{"Deduplicated":9}},
            {"Aggregate":[{"Adt":[application,null,null]},
                [{"Const":{"kind":{"Literal":{"Bool":false}},"ty":{"Deduplicated":0}}}]]}
        ]}}]});
    }
    compare(&native, &annotated).unwrap();
    for application in [
        "/locals/locals/4/ty/HashConsedValue/1/Adt",
        "/body/statements/0/kind/Assign/1/Aggregate/0/Adt/0",
    ] {
        for (field, replacement) in [
            ("types", json!([{"Deduplicated":0}])),
            ("regions", json!([{"Body":0}])),
            ("const_generics", json!([0])),
            ("trait_refs", json!([{}])),
            ("types", Value::Null),
            ("unexpected", json!([])),
        ] {
            let (mut left, mut right) = (native.clone(), annotated.clone());
            for document in [&mut left, &mut right] {
                document["translated"]["fun_decls"][0]["body"]["Structured"]
                    .pointer_mut(application)
                    .unwrap()["generics"][field] = replacement.clone();
            }
            let error = compare(&left, &right).unwrap_err().to_string();
            assert!(
                error.contains("record application differs from its declaration"),
                "{application}, {field}: {error}"
            );
        }
        for field in ["generics", "id"] {
            let (mut left, mut right) = (native.clone(), annotated.clone());
            for document in [&mut left, &mut right] {
                let reference = document["translated"]["fun_decls"][0]["body"]["Structured"]
                    .pointer_mut(application)
                    .unwrap();
                if field == "generics" {
                    reference.as_object_mut().unwrap().remove(field);
                } else {
                    reference[field]["unexpected"] = json!(true);
                }
            }
            assert!(compare(&left, &right).is_err(), "{application}, {field}");
        }
    }
}

fn generic_record_pair(arguments: &[bool]) -> (Value, Value) {
    let (mut native, mut annotated) = word_pair();
    for document in [&mut native, &mut annotated] {
        let id = add_record(document, &vec![0; arguments.len()]);
        let record = &mut document["translated"]["type_decls"][id];
        record["generics"]["types"] = json!(arguments.iter().enumerate().map(|(index, _)|
            json!({"index":index, "name":format!("T{index}"), "variance":"Covariant"}))
            .collect::<Vec<_>>());
        for index in 0..arguments.len() {
            record["kind"]["Struct"][index]["ty"] =
                json!({"HashConsedValue":[9 + index,{"TypeVar":{"Free":index}}]});
        }
        let locals =
            document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
                .as_array_mut()
                .unwrap();
        for inverted in [false, true] {
            let index = locals.len();
            let types = arguments
                .iter()
                .map(|word| json!({"Deduplicated":if *word ^ inverted {0} else {6}}))
                .collect::<Vec<_>>();
            locals.push(
                json!({"index":index,"name":null,"ty":{"HashConsedValue":[32 + index,{
                "Adt":{"id":{"Adt":id},"generics":{
                    "regions":[],"types":types,"const_generics":[],"trait_refs":[]}}}]}}),
            );
        }
    }
    (native, annotated)
}

fn record_reference(identity: usize, arguments: Value) -> Value {
    json!({"Adt":{"id":{"Adt":identity}, "generics":{
        "regions":[], "types":arguments, "const_generics":[], "trait_refs":[]}}})
}

fn nested_record_pair() -> (Value, Value) {
    let (mut native, mut annotated) = generic_record_pair(&[true, false]);
    for document in [&mut native, &mut annotated] {
        let outer = add_record(document, &[0]);
        let parameters = document["translated"]["type_decls"][1]["generics"]["types"].clone();
        let declaration = &mut document["translated"]["type_decls"][outer];
        declaration["generics"]["types"] = parameters;
        declaration["kind"]["Struct"][0]["ty"] = json!({"HashConsedValue":[64,
            record_reference(1, json!([{"Deduplicated":10},{"Deduplicated":9}]))]});
        let locals =
            document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
                .as_array_mut()
                .unwrap();
        locals.push(
            json!({"index":locals.len(),"name":null,"ty":{"HashConsedValue":[65,
            record_reference(outer, json!([{"Deduplicated":0},{"Deduplicated":6}]))]}}),
        );
    }
    (native, annotated)
}

#[test]
fn nested_record_templates_remain_scoped_at_every_shared_use() {
    let (native, annotated) = nested_record_pair();
    compare(&native, &annotated).unwrap();
    for malformed in [false, true] {
        let (mut left, mut right) = (native.clone(), annotated.clone());
        for document in [&mut left, &mut right] {
            let locals =
                document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
                    .as_array_mut()
                    .unwrap();
            locals.last_mut().unwrap()["ty"] = if malformed {
                json!({"Deduplicated":64,"unexpected":true})
            } else {
                json!({"Deduplicated":64})
            };
        }
        assert!(
            compare(&left, &right).is_err(),
            "accepted an open template as a closed local type"
        );
    }
    let mut changed = annotated.clone();
    changed["translated"]["type_decls"][2]["kind"]["Struct"][0]["ty"]["HashConsedValue"][1]["Adt"]
        ["generics"]["types"] = json!([{"Deduplicated":9},{"Deduplicated":10}]);
    assert!(
        compare(&native, &changed)
            .unwrap_err()
            .to_string()
            .contains("native and annotated function structure differs")
    );
}

#[test]
fn nested_record_cycles_and_invalid_substitutions_are_refused_independently() {
    let (native, annotated) = nested_record_pair();
    for reference in [
        record_reference(2, json!([{"Deduplicated":9},{"Deduplicated":10}])),
        record_reference(8, json!([])),
        record_reference(1, json!([])),
        record_reference(
            1,
            json!([{"Deduplicated":9},{"HashConsedValue":[66,{"TypeVar":{"Free":2}}]}]),
        ),
    ] {
        let (mut left, mut right) = (native.clone(), annotated.clone());
        for document in [&mut left, &mut right] {
            document["translated"]["type_decls"][2]["kind"]["Struct"][0]["ty"]["HashConsedValue"]
                [1] = reference.clone();
        }
        assert!(compare(&left, &right).is_err(), "accepted {reference}");
    }
    let (mut left, mut right) = (native.clone(), annotated.clone());
    for document in [&mut left, &mut right] {
        document["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] = json!({"HashConsedValue":[66,
            record_reference(2, json!([{"Deduplicated":9},{"Deduplicated":10}]))]});
    }
    assert!(compare(&left, &right).is_err(), "accepted mutual recursion");
}

#[test]
fn nested_record_arguments_respect_the_root_scalar_profile() {
    let (mut native, mut annotated) = nested_record_pair();
    for document in [&mut native, &mut annotated] {
        document["translated"]["fun_decls"][0]["signature"]["inputs"][2]["HashConsedValue"][1]["Ref"]
            [1]["HashConsedValue"][1] = json!({"Literal":"Bool"});
    }
    compare(&native, &annotated).unwrap();
    for document in [&mut native, &mut annotated] {
        document["translated"]["type_decls"][2]["kind"]["Struct"][0]["ty"]["HashConsedValue"][1]
            ["Adt"]["generics"]["types"][0] =
            json!({"HashConsedValue":[66,{"Literal":{"UInt":"U32"}}]});
        document["translated"]["type_decls"][2]["generics"]["types"]
            .as_array_mut()
            .unwrap()
            .pop();
        document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
            .as_array_mut()
            .unwrap()
            .last_mut()
            .unwrap()["ty"]["HashConsedValue"][1]["Adt"]["generics"]["types"]
            .as_array_mut()
            .unwrap()
            .pop();
    }
    assert_eq!(
        compare(&native, &annotated),
        Err(Refusal::Contract(
            "record field differs from the scalar profile"
        ))
    );
}

proptest! {
    #[test]
    fn shared_record_graphs_are_bounded_before_expansion(depth in 1usize..=9, fanout in any::<bool>()) {
        let (mut native, mut annotated) = result_pair();
        for document in [&mut native, &mut annotated] {
            let mut previous = add_record(document, &[0]);
            for index in 1..depth {
                let id = add_record(document, if fanout { &[0, 0] } else { &[0] });
                let fields = document["translated"]["type_decls"][id]["kind"]["Struct"].as_array_mut().unwrap();
                fields[0]["ty"] = json!({"HashConsedValue":[64 + index,record_reference(previous, json!([]))]});
                if fanout {
                    fields[1]["ty"] = json!({"Deduplicated":64 + index});
                }
                previous = id;
            }
        }
        prop_assert_eq!(compare(&native, &annotated).is_ok(), depth <= 8 && (!fanout || depth <= 4));
    }
}

proptest! {
    #[test]
    fn generic_records_admit_distinct_scalar_instances(arguments in prop::collection::vec(any::<bool>(), 1..=8)) {
        let (native, annotated) = generic_record_pair(&arguments);
        prop_assert!(compare(&native, &annotated).is_ok());
    }
}

#[test]
fn generic_record_parameters_and_applications_remain_closed() {
    let (native, annotated) = generic_record_pair(&[true, false]);
    for (path, replacement) in [
        ("/generics/types/0/index", json!(true)),
        ("/generics/types/1/index", json!(0)),
        ("/generics/types/0/variance", json!("Contravariant")),
        ("/generics/types/0/name", Value::Null),
        ("/generics/types/0/unexpected", json!(true)),
        (
            "/kind/Struct/0/ty/HashConsedValue/1",
            json!({"TypeVar":{"Free":2}}),
        ),
        (
            "/kind/Struct/0/ty/HashConsedValue/1",
            json!({"TypeVar":{"Free":false}}),
        ),
        (
            "/kind/Struct/0/ty/HashConsedValue/1",
            json!({"TypeVar":{"Bound":[0,0]}}),
        ),
        (
            "/kind/Struct/0/ty/HashConsedValue/1",
            json!({"Literal":"Bool"}),
        ),
        (
            "/kind/Struct/0/ty/HashConsedValue/1",
            json!({"Ref":[{"Erased":null},{"Deduplicated":0},"Shared"]}),
        ),
    ] {
        let (mut left, mut right) = (native.clone(), annotated.clone());
        for document in [&mut left, &mut right] {
            let (parent, key) = path.rsplit_once('/').unwrap();
            let parent = document["translated"]["type_decls"][1]
                .pointer_mut(parent)
                .unwrap();
            if let Some(array) = parent.as_array_mut() {
                array[key.parse::<usize>().unwrap()] = replacement.clone();
            } else {
                parent[key] = replacement.clone();
            }
        }
        assert!(compare(&left, &right).is_err(), "{path}: {replacement}");
    }
    for arguments in [
        json!([]),
        json!([{"Deduplicated":0}]),
        json!(vec![json!({"Deduplicated":0}); 3]),
        json!([{"Deduplicated":0},{"Deduplicated":1}]),
        json!([{"Deduplicated":0},{"TypeVar":{"Free":0}}]),
        json!([{"Deduplicated":0},{"Literal":{"UInt":"U64"}}]),
    ] {
        let (mut left, mut right) = (native.clone(), annotated.clone());
        for document in [&mut left, &mut right] {
            document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"][4]["ty"]
                ["HashConsedValue"][1]["Adt"]["generics"]["types"] = arguments.clone();
        }
        assert!(compare(&left, &right).is_err(), "{arguments}");
    }
    let mut changed = annotated.clone();
    changed["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"][4]
        ["ty"]["HashConsedValue"][1]["Adt"]["generics"]["types"].as_array_mut().unwrap().reverse();
    assert!(compare(&native, &changed).is_err());

    let (mut left, mut right) = (native.clone(), annotated.clone());
    for document in [&mut left, &mut right] {
        let subject = &mut document["translated"]["fun_decls"][0];
        subject["signature"]["inputs"][2]["HashConsedValue"][1]["Ref"][1]["HashConsedValue"][1] =
            json!({"Literal":"Bool"});
        subject["body"]["Structured"]["locals"]["locals"][4]["ty"]["HashConsedValue"][1]["Adt"]["generics"]
            ["types"][0] = json!({"HashConsedValue":[99,{"Literal":{"UInt":"U32"}}]});
    }
    assert_eq!(
        compare(&left, &right),
        Err(Refusal::Contract(
            "record field differs from the scalar profile"
        ))
    );
}

#[test]
fn local_record_admission_refuses_matching_unsupported_shapes() {
    for (path, replacement) in [
        ("/def_id", json!(true)),
        ("/src", json!("External")),
        ("/item_meta/is_local", json!(false)),
        ("/item_meta/opacity", json!("Opaque")),
        ("/generics/types", json!([{"index":0}])),
        ("/generics/regions", json!([{"index":0}])),
        ("/generics/const_generics", json!([{"index":0}])),
        ("/generics/trait_clauses", json!([{}])),
        ("/generics/regions_outlive", json!([{}])),
        ("/ptr_metadata", json!("Length")),
        ("/kind", json!({"Enum":[]})),
        ("/kind", json!({"Union":[]})),
        ("/kind/Struct", json!([])),
        (
            "/kind/Struct",
            json!(vec![json!({"ty":{"Deduplicated":0}}); 9]),
        ),
        ("/kind/Struct/0/ty", json!({"Deduplicated":1})),
        (
            "/kind/Struct/0/ty",
            json!({"HashConsedValue":[9,{"Adt":{"id":{"Adt":1}}}]}),
        ),
        (
            "/kind/Struct/0/ty",
            json!({"HashConsedValue":[9,{"Literal":{"UInt":"U64"}}]}),
        ),
        (
            "/kind/Struct/0/ty",
            json!({"HashConsedValue":[9,{"Literal":{"UInt":"U32"}}]}),
        ),
    ] {
        let (mut native, mut annotated) = result_pair();
        for document in [&mut native, &mut annotated] {
            let id = add_record(document, &[0, 0]);
            *document["translated"]["type_decls"][id]
                .pointer_mut(path)
                .unwrap() = replacement.clone();
        }
        assert!(
            compare(&native, &annotated).is_err(),
            "accepted {path}: {replacement}"
        );
    }
}

#[test]
fn local_record_comparison_retains_fields_layout_and_complete_inventory() {
    let (mut native, mut annotated) = result_pair();
    for document in [&mut native, &mut annotated] {
        add_record(document, &[0, 0]);
    }
    compare(&native, &annotated).unwrap();
    for (path, value) in [
        (
            "/translated/type_decls/1/kind/Struct/0/name",
            json!("changed"),
        ),
        ("/translated/type_decls/1/layout/0/value/size", json!(16)),
        (
            "/translated/type_decls/1/kind/Struct/0/ty",
            json!({"HashConsedValue":[9,{"Literal":{"UInt":"U32"}}]}),
        ),
        ("/translated/trait_impls", json!([{}])),
        ("/translated/trait_decls", json!([{}])),
        ("/translated/ordered_decls/1", json!({"Type":{"Rec":[1]}})),
        ("/translated/ordered_decls/1", json!({"Type":{"NonRec":0}})),
    ] {
        let mut changed = annotated.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(compare(&native, &changed).is_err(), "accepted {path}");
    }
    for document in [&mut native, &mut annotated] {
        document["translated"]["trait_impls"] = json!([{}]);
    }
    assert!(compare(&native, &annotated).is_err());
}

#[test]
fn records_remain_outside_root_and_helper_interfaces() {
    for (function, place) in [(0, "inputs"), (0, "output"), (2, "inputs"), (2, "output")] {
        let (mut native, mut annotated) = direct_pair();
        for (document, annotated) in [(&mut native, false), (&mut annotated, true)] {
            let id = add_record(document, &[0]);
            let function = function - usize::from(!annotated && function > 1);
            let signature = &mut document["translated"]["fun_decls"][function]["signature"];
            let ty = json!({"HashConsedValue":[9,{"Adt":{"id":{"Adt":id},"generics":{
                "regions":[],"types":[],"const_generics":[],"trait_refs":[]}}}]});
            if place == "inputs" {
                signature[place][0] = ty;
            } else {
                signature[place] = ty;
            }
        }
        assert!(
            compare(&native, &annotated).is_err(),
            "accepted {function} {place}"
        );
    }
}

#[test]
fn scalar_context_distinguishes_words_guards_and_result_payloads() {
    use horatio::contracts::{Returned, Scalar};
    let (native, annotated) = word_pair();
    compare(&native, &annotated).unwrap();
    let text = annotated.to_string();
    let context = scalar_contract(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["example", "update"],
    )
    .unwrap();
    assert_eq!(context.profile(), "u32-result-cell-v1");
    assert_eq!(context.entries(), &[Scalar::Bool, Scalar::U32, Scalar::U32]);
    assert_eq!(context.returned(), Returned::Result(Scalar::U32));
    for path in [
        "/translated/fun_decls/1/signature/inputs/1",
        "/translated/fun_decls/1/signature/inputs/4",
        "/translated/fun_decls/0/signature/output/HashConsedValue/1/Adt/generics/types/1",
    ] {
        let mut changed = annotated.clone();
        *changed.pointer_mut(path).unwrap() = json!({"Deduplicated":6});
        assert!(inspect(&changed).is_err(), "{path}");
    }
    let mut missing = annotated.clone();
    missing["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(inspect(&missing).is_err());
}

#[test]
fn scalar_helpers_follow_the_root_profile_and_preserve_types() {
    for output in [json!({"Deduplicated":6}), json!({"Deduplicated":0})] {
        let (mut native, mut annotated) = word_pair();
        for (document, id) in [(&mut native, 1), (&mut annotated, 2)] {
            let inputs = vec![json!({"Deduplicated":6}), json!({"Deduplicated":0})];
            let mut helper = function(
                id,
                &["example", "select"],
                inputs.clone(),
                inputs,
                json!([]),
                json!([]),
                json!("TopLevel"),
            );
            helper["signature"]["output"] = output.clone();
            helper["body"]["Structured"]["locals"]["locals"][0]["ty"] = output.clone();
            helper["body"]["Structured"]["body"] = json!({"Return":true});
            document["translated"]["fun_decls"]
                .as_array_mut()
                .unwrap()
                .push(helper);
            document["translated"]["ordered_decls"]
                .as_array_mut()
                .unwrap()
                .insert(1, json!({"Fun":{"NonRec":id}}));
        }
        compare(&native, &annotated).unwrap();
        for (input, replacement) in [
            (true, json!({"Deduplicated":6})),
            (
                false,
                json!({"HashConsedValue":[20,{"Literal":{"UInt":"U64"}}]}),
            ),
        ] {
            let mut changed = annotated.clone();
            let helper = &mut changed["translated"]["fun_decls"][2];
            if input {
                helper["signature"]["inputs"][1] = replacement.clone();
                helper["body"]["Structured"]["locals"]["locals"][2]["ty"] = replacement;
            } else {
                helper["signature"]["output"] = replacement.clone();
                helper["body"]["Structured"]["locals"]["locals"][0]["ty"] =
                    json!({"Deduplicated":20});
            }
            assert!(compare(&native, &changed).is_err());
        }
    }
    for change_input in [false, true] {
        let (mut native, mut annotated) = direct_pair();
        for (document, id) in [(&mut native, 1), (&mut annotated, 2)] {
            let helper = &mut document["translated"]["fun_decls"][id];
            let word = json!({"HashConsedValue":[20,{"Literal":{"UInt":"U32"}}]});
            if change_input {
                helper["signature"]["inputs"][0] = word.clone();
                helper["body"]["Structured"]["locals"]["locals"][1]["ty"] =
                    json!({"Deduplicated":20});
            } else {
                helper["signature"]["output"] = word.clone();
                helper["body"]["Structured"]["locals"]["locals"][0]["ty"] =
                    json!({"Deduplicated":20});
            }
        }
        assert!(matches!(
            compare(&native, &annotated),
            Err(Refusal::Contract(
                "helper requires a profile-compatible scalar or single-cell Result signature"
            ))
        ));
    }
}
