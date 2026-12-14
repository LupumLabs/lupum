use horatio::{LlbcDocument, lifecycle_marker};
use proptest::prelude::*;
use serde_json::{Value, json};

fn fixture(base: u64) -> Value {
    let unit = json!({"HashConsedValue": [base, {"Adt": {"id": "Tuple", "generics": {
        "regions": [], "types": [], "const_generics": [], "trait_refs": []
    }}}]});
    let reference = json!({"HashConsedValue": [base + 1, {"Ref": [
        {"Var": {"Free": 0}}, unit, "Shared"
    ]}]});
    let arrow = json!({"HashConsedValue": [base + 2, {"FnPtr": {
        "regions": [], "skip_binder": {"is_unsafe": false, "abi": "Rust", "is_variadic": false,
        "inputs": [reference], "output": {"Deduplicated": base + 1}}
    }}]});
    let marker = json!({"HashConsedValue": [base + 3, {"Adt": {
        "id": {"Adt": 2}, "generics": {"regions": [], "types": [arrow],
        "const_generics": [], "trait_refs": []}
    }}]});
    let wrapper = |name: &str, names: &[&str], ty: Value| {
        let fields: Vec<_> = names
            .iter()
            .map(|name| {
                json!({
                    "name": name, "attr_info": {"public": false},
                    "ty": if *name == "brand" {ty.clone()} else {json!({"Deduplicated": base})}
                })
            })
            .collect();
        json!({"def_id": if name == "Retiring" {0} else {1}, "item_meta": {"name": [{"Ident": ["issy_lifecycle", 0]},
            {"Ident": ["runtime", 0]}, {"Ident": [name, 0]}], "is_local": true,
            "opacity": "Transparent", "source_text": "unchanged native Rust"},
            "generics": {"regions": [{"index": 0, "name": "'id", "variance": "Invariant", "mutability": "Shared"}]},
            "kind": {"Struct": fields}})
    };
    json!({"has_errors": false, "translated": {
        "options": {"preset": "Aeneas", "monomorphize_mut": "ExceptTypes"},
        "type_decls": [
            wrapper("Retiring", &["incarnation", "state", "release", "brand"], marker),
            wrapper("Runtime", &["slot", "queued", "brand"], json!({"Deduplicated": base + 3})),
            {"def_id": 2, "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["marker", 0]},
                {"Ident": ["PhantomData", 0]}], "is_local": false, "lang_item": "PhantomData"},
                "kind": {"Struct": []}, "generics": {"regions": [],
                "types": [{"index": 0, "name": "T", "variance": "Covariant"}],
                "const_generics": [], "trait_clauses": [], "regions_outlive": [],
                "types_outlive": [], "trait_type_constraints": []}}
        ], "fun_decls": [{"body": {"effect": "release resource", "value": 19}}]
    }})
}

fn prepare(value: &Value) -> Result<Value, horatio::Refusal> {
    let text = serde_json::to_string(value).unwrap();
    let prepared = lifecycle_marker::prepare(LlbcDocument::try_from(text.as_str()).unwrap())?;
    assert_eq!(prepared.arrows(), 1);
    Ok(serde_json::from_str(prepared.as_str()).unwrap())
}

const MARKER: &str =
    "/translated/type_decls/0/kind/Struct/3/ty/HashConsedValue/1/Adt/generics/types/0";

proptest! {
    #[test]
    fn preserves_source_regions_and_operations_under_identifier_renumbering(base in 0u64..1_000_000) {
        let original = fixture(base);
        let output = prepare(&original).unwrap();
        prop_assert_eq!(&output["translated"]["fun_decls"], &original["translated"]["fun_decls"]);
        for index in [0, 1] {
            prop_assert_eq!(&output["translated"]["type_decls"][index]["item_meta"],
                &original["translated"]["type_decls"][index]["item_meta"]);
            prop_assert_eq!(&output["translated"]["type_decls"][index]["generics"],
                &original["translated"]["type_decls"][index]["generics"]);
        }
        prop_assert_eq!(output.pointer(&format!("{MARKER}/HashConsedValue/0")), Some(&json!(base)));
        prop_assert!(prepare(&output).is_err());
    }
}

#[test]
fn refuses_changes_to_admitted_marker_boundary() {
    let signature = format!("{MARKER}/HashConsedValue/1/FnPtr/skip_binder");
    let controls = [
        ("/has_errors".into(), json!(true)),
        ("/translated/options/monomorphize_mut".into(), json!("All")),
        (
            "/translated/type_decls/0/generics/regions/0/variance".into(),
            json!("Covariant"),
        ),
        (
            "/translated/type_decls/1/generics/regions/0/index".into(),
            json!(1),
        ),
        (
            "/translated/type_decls/0/kind/Struct/3/attr_info/public".into(),
            json!(true),
        ),
        (
            "/translated/type_decls/2/item_meta/is_local".into(),
            json!(true),
        ),
        (
            "/translated/type_decls/2/item_meta/lang_item".into(),
            json!(null),
        ),
        ("/translated/type_decls/2/kind/Struct".into(), json!([{}])),
        (format!("{signature}/is_unsafe"), json!(true)),
        (format!("{signature}/abi"), json!("C")),
        (format!("{signature}/is_variadic"), json!(true)),
        (
            format!("{signature}/inputs/0/HashConsedValue/1/Ref/2"),
            json!("Mut"),
        ),
        (format!("{signature}/output"), json!({"Deduplicated": 9000})),
    ];
    for (path, value) in controls {
        let mut changed = fixture(10);
        *changed.pointer_mut(&path).unwrap() = value;
        assert!(prepare(&changed).is_err(), "accepted {path}");
    }
}

#[test]
fn refuses_arrow_or_deleted_reference_escaping_the_phantom() {
    for escaped in [11, 12] {
        let mut changed = fixture(10);
        changed["translated"]["fun_decls"][0]["body"]["ty"] = json!({"Deduplicated": escaped});
        assert!(prepare(&changed).is_err());
    }
}

#[test]
fn refuses_duplicate_definitions_and_malformed_hash_nodes() {
    for extra in [
        json!({"HashConsedValue": [10, {}]}),
        json!({"Deduplicated": 10, "extra": true}),
        json!({"HashConsedValue": [42]}),
    ] {
        let mut changed = fixture(10);
        changed["translated"]["extra"] = extra;
        assert!(prepare(&changed).is_err());
    }
}

#[test]
fn handles_a_unit_definition_outside_the_erased_arrow() {
    let mut source = fixture(10);
    let path =
        format!("{MARKER}/HashConsedValue/1/FnPtr/skip_binder/inputs/0/HashConsedValue/1/Ref/1");
    let definition = source.pointer(&path).unwrap().clone();
    *source.pointer_mut(&path).unwrap() = json!({"Deduplicated": 10});
    source["translated"]["unit"] = definition;
    let output = prepare(&source).unwrap();
    assert_eq!(output["translated"]["unit"], source["translated"]["unit"]);
    assert_eq!(output.pointer(MARKER), Some(&json!({"Deduplicated": 10})));
}

fn writer_fixture(base: u64) -> Value {
    let mut source = fixture(base);
    source["translated"]["crate_name"] = json!("dependent_writer");
    source["translated"]["type_decls"][1] = Value::Null;
    let retiring = &mut source["translated"]["type_decls"][0];
    retiring["item_meta"]["name"][0] = json!({"Ident": ["dependent_writer", 0]});
    retiring["generics"] = json!({
        "regions": [{"index": 0, "name": "'id", "variance": "Invariant", "mutability": "Shared"}],
        "types": [{"index": 0, "name": "S", "variance": "Covariant"},
            {"index": 1, "name": "X", "variance": "Covariant"}],
        "const_generics": [], "trait_clauses": [], "regions_outlive": [],
        "types_outlive": [], "trait_type_constraints": []
    });
    for (index, ty) in [
        json!({"Literal": {"UInt": "U32"}}),
        json!({"TypeVar": {"Free": 0}}),
        json!({"TypeVar": {"Free": 1}}),
    ]
    .into_iter()
    .enumerate()
    {
        retiring["kind"]["Struct"][index]["ty"] =
            json!({"HashConsedValue": [base + 4 + index as u64, ty]});
    }
    source
}

fn prepare_writer(value: &Value) -> Result<Value, horatio::Refusal> {
    let text = serde_json::to_string(value).unwrap();
    let prepared =
        lifecycle_marker::prepare_dependent_writer(LlbcDocument::try_from(text.as_str()).unwrap())?;
    assert_eq!(prepared.arrows(), 1);
    Ok(serde_json::from_str(prepared.as_str()).unwrap())
}

proptest! {
    #[test]
    fn writer_preserves_source_regions_fields_and_operations(base in 0u64..1_000_000) {
        let original = writer_fixture(base);
        let output = prepare_writer(&original).unwrap();
        prop_assert_eq!(&output["translated"]["fun_decls"], &original["translated"]["fun_decls"]);
        for key in ["item_meta", "generics"] {
            prop_assert_eq!(&output["translated"]["type_decls"][0][key],
                &original["translated"]["type_decls"][0][key]);
        }
        for index in 0..3 {
            prop_assert_eq!(&output["translated"]["type_decls"][0]["kind"]["Struct"][index],
                &original["translated"]["type_decls"][0]["kind"]["Struct"][index]);
        }
        prop_assert_eq!(output.pointer(MARKER), Some(&json!({"HashConsedValue": [base,
            {"Adt": {"id": "Tuple", "generics": {
                "regions": [], "types": [], "const_generics": [], "trait_refs": []
            }}}]})));
        prop_assert!(prepare_writer(&output).is_err());
        prop_assert!(prepare(&original).is_err());
    }
}

#[test]
fn writer_rejects_wrong_profile_wrapper_and_field_types() {
    assert!(prepare_writer(&fixture(10)).is_err());
    let controls = [
        ("/translated/crate_name", json!("issy_lifecycle")),
        ("/translated/options/preset", json!("Default")),
        ("/translated/options/monomorphize_mut", json!("All")),
        (
            "/translated/type_decls/0/item_meta/name/2/Ident/0",
            json!("Runtime"),
        ),
        ("/translated/type_decls/0/item_meta/is_local", json!(false)),
        (
            "/translated/type_decls/0/item_meta/opacity",
            json!("Opaque"),
        ),
        (
            "/translated/type_decls/0/generics/regions/0/variance",
            json!("Covariant"),
        ),
        (
            "/translated/type_decls/0/generics/types/1/name",
            json!("Other"),
        ),
        (
            "/translated/type_decls/0/kind/Struct/0/name",
            json!("other"),
        ),
        (
            "/translated/type_decls/0/kind/Struct/2/attr_info/public",
            json!(true),
        ),
        (
            "/translated/type_decls/0/kind/Struct/0/ty/HashConsedValue/1",
            json!({"Literal": {"UInt": "U64"}}),
        ),
        (
            "/translated/type_decls/0/kind/Struct/1/ty/HashConsedValue/1",
            json!({"TypeVar": {"Free": 1}}),
        ),
        (
            "/translated/type_decls/0/kind/Struct/2/ty/HashConsedValue/1",
            json!({"TypeVar": {"Free": 0}}),
        ),
    ];
    for (path, value) in controls {
        let mut changed = writer_fixture(10);
        *changed.pointer_mut(path).unwrap() = value;
        assert!(prepare_writer(&changed).is_err(), "accepted {path}");
    }
    let mut extra_runtime = writer_fixture(10);
    let mut wrapper = fixture(10)["translated"]["type_decls"][1].clone();
    wrapper["item_meta"]["name"][0] = json!({"Ident": ["dependent_writer", 0]});
    extra_runtime["translated"]["type_decls"][1] = wrapper;
    assert!(prepare_writer(&extra_runtime).is_err());
}

#[test]
fn writer_rejects_non_marker_and_escaping_arrows() {
    let signature = format!("{MARKER}/HashConsedValue/1/FnPtr/skip_binder");
    for (path, value) in [
        (format!("{signature}/is_unsafe"), json!(true)),
        (format!("{signature}/abi"), json!("C")),
        (format!("{signature}/is_variadic"), json!(true)),
        (
            format!("{signature}/inputs/0/HashConsedValue/1/Ref/2"),
            json!("Mut"),
        ),
        (format!("{signature}/output"), json!({"Deduplicated": 14})),
    ] {
        let mut changed = writer_fixture(10);
        *changed.pointer_mut(&path).unwrap() = value;
        assert!(prepare_writer(&changed).is_err(), "accepted {path}");
    }
    for escaped in [11, 12] {
        let mut changed = writer_fixture(10);
        changed["translated"]["fun_decls"][0]["body"]["ty"] = json!({"Deduplicated": escaped});
        assert!(prepare_writer(&changed).is_err());
    }
}
