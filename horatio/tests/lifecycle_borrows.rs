use horatio::{
    LlbcDocument,
    lifecycle_borrows::{self, Reason},
};
use proptest::prelude::*;
use serde_json::{Value, json};

// The accessor closure from the native capture, with shared nodes expanded.
fn fixture() -> Value {
    serde_json::from_str(include_str!("fixtures/lifecycle-borrows.json")).unwrap()
}

fn inspect(value: &Value) -> Result<Value, lifecycle_borrows::Error> {
    let text = serde_json::to_string(value).unwrap();
    let document = LlbcDocument::try_from(text.as_str()).unwrap();
    let context = lifecycle_borrows::inspect(document)?;
    assert_eq!(context.document().as_str(), text);
    Ok(serde_json::to_value(context).unwrap())
}

fn origins(value: &Value) -> String {
    let text = serde_json::to_string(value).unwrap();
    lifecycle_borrows::inspect(LlbcDocument::try_from(text.as_str()).unwrap())
        .unwrap()
        .lean_origins()
        .unwrap()
}

const OUTER: &str = "/translated/fun_decls/3";
const INNER: &str = "/translated/fun_decls/7";
const BODY: &str = "/body/Structured/body/statements";

#[test]
fn debug_omits_source_and_keeps_bounded_identity() {
    let mut source = fixture();
    *source
        .pointer_mut(&format!("{INNER}/item_meta/source_text"))
        .unwrap() = json!("private_source_sentinel".repeat(100));
    let text = serde_json::to_string(&source).unwrap();
    let context =
        lifecycle_borrows::inspect(LlbcDocument::try_from(text.as_str()).unwrap()).unwrap();
    let debug = format!("{context:?}");
    assert!(debug.len() < 256, "{debug}");
    assert!(!debug.contains("private_source_sentinel"));
    assert!(debug.contains("lifecycle-reference-context-v1"));
}

#[test]
fn lean_projection_does_not_interpolate_source_text() {
    let mut source = fixture();
    let expected = origins(&source);
    *source
        .pointer_mut(&format!("{INNER}/item_meta/source_text"))
        .unwrap() = json!("\naxiom forged : False\nend Issy.Lifecycle.ReferenceBodies\n");
    assert_eq!(origins(&source), expected);
}

#[test]
fn retains_projection_call_regions_and_cleanup() {
    let source = fixture();
    let report = inspect(&source).unwrap();
    assert_eq!(report["profile"], "lifecycle-reference-context-v1");
    for (name, id) in [("retiring", 3), ("borrowed", 7)] {
        let native = &source["translated"]["fun_decls"][id];
        assert_eq!(report[name]["generics"], native["generics"]);
        assert_eq!(report[name]["identity"], native["item_meta"]["name"]);
        assert_eq!(
            report[name]["source"]["text"],
            native["item_meta"]["source_text"]
        );
        assert_eq!(
            report[name]["statements"].as_array().unwrap().len(),
            native["body"]["Structured"]["body"]["statements"]
                .as_array()
                .unwrap()
                .len()
        );
    }
    let autoref = &report["retiring"]["statements"][4]["operation"]["borrow"];
    assert_eq!(autoref["kind"], "two_phase_mut");
    assert_eq!(autoref["place"]["kind"]["field"]["field"], 2);
    let call = &report["retiring"]["statements"][5]["operation"]["call"];
    assert_eq!(call["function"], 7);
    assert_eq!(call["arguments"], json!([{"parameter":1},{"parameter":2}]));
    assert_eq!(call["regions"], json!([{"body":20},{"body":22}]));
    assert_eq!(call["moved"], 4);
    assert_eq!(call["destination"], 3);
    assert_eq!(call["unwind"][0]["operation"], json!({"storage_dead":1}));
    assert_eq!(call["unwind"][1]["operation"], "unwind_resume");
    let reference = &report["borrowed"]["statements"][2]["operation"]["borrow"]["place"];
    assert_eq!(reference["kind"]["deref"]["kind"]["field"]["field"], 0);
    assert_eq!(
        reference["kind"]["deref"]["kind"]["field"]["declaration"],
        1
    );
}

fn renumber(value: &mut Value, offset: u64) {
    match value {
        Value::Object(map) => {
            if let Some(id) = map.get_mut("Adt") {
                if let Some(n) = id.as_u64() {
                    *id = json!(n + offset);
                } else if let Some(parts) = id.as_array_mut()
                    && parts.len() == 2
                    && parts[0].is_u64()
                    && parts[1].is_null()
                {
                    parts[0] = json!(parts[0].as_u64().unwrap() + offset);
                }
            }
            if let Some(id) = map.get_mut("Regular")
                && let Some(n) = id.as_u64()
            {
                *id = json!(n + offset);
            }
            for child in map.values_mut() {
                renumber(child, offset);
            }
        }
        Value::Array(values) => {
            for value in values {
                renumber(value, offset);
            }
        }
        _ => {}
    }
}

proptest! {
    #[test]
    fn resolves_nominal_and_call_identities_after_renumbering(offset in 1u64..80) {
        let mut source=fixture();
        renumber(&mut source,offset);
        for name in ["type_decls","fun_decls"] {
            let table=source["translated"][name].as_array_mut().unwrap();
            for declaration in table.iter_mut().filter(|d| !d.is_null()) {
                declaration["def_id"]=json!(declaration["def_id"].as_u64().unwrap()+offset);
            }
            table.splice(0..0, vec![Value::Null;offset as usize]);
        }
        let report=inspect(&source).unwrap();
        prop_assert_eq!(&report["retiring"]["declaration"],&json!(3+offset));
        prop_assert_eq!(&report["borrowed"]["declaration"],&json!(7+offset));
        prop_assert_eq!(&report["retiring"]["statements"][5]["operation"]["call"]["function"],&json!(7+offset));
        let lean=origins(&source);
        for fragment in [
            format!("def borrowedType : Nat := {}",1+offset),
            format!("def retiringType : Nat := {offset}"),
            format!("def borrowedDeclaration : Nat := {}",7+offset),
            format!("def retiringDeclaration : Nat := {}",3+offset),
            format!(".call 259 {} 4 3",7+offset),
        ] {
            prop_assert!(lean.contains(&fragment), "missing {}", fragment);
        }
    }

    #[test]
    fn retains_inference_region_occurrences(region in 23usize..200) {
        let mut source=fixture();
        source.pointer_mut(&format!("{OUTER}/body/Structured/bound_body_regions")).unwrap().clone_from(&json!(201));
        let path=format!("{OUTER}{BODY}/5/kind/Call/call/func/Regular/generics/regions/0/Body");
        *source.pointer_mut(&path).unwrap()=json!(region);
        let report=inspect(&source).unwrap();
        prop_assert_eq!(&report["retiring"]["statements"][5]["operation"]["call"]["regions"][0],&json!({"body":region}));
    }
}

#[test]
fn rejects_wrong_fields_calls_and_types() {
    let cases = [
        (
            format!("{OUTER}{BODY}/4/kind/Assign/1/Ref/place/kind/Projection/1/Field/1"),
            json!(1),
            Reason::Place,
        ),
        (
            format!(
                "{INNER}{BODY}/2/kind/Assign/1/Ref/place/kind/Projection/0/kind/Projection/1/Field/1"
            ),
            json!(1),
            Reason::Place,
        ),
        (
            format!("{OUTER}{BODY}/5/kind/Call/call/func/Regular/kind/Fun/Regular"),
            json!(6),
            Reason::Call,
        ),
        (
            format!("{OUTER}{BODY}/5/kind/Call/call/func/Regular/generics/types/0/TypeVar/Free"),
            json!(0),
            Reason::Call,
        ),
        (
            format!("{INNER}/signature/output/Ref/0/Var/Free"),
            json!(0),
            Reason::Type,
        ),
        (
            format!("{INNER}/signature/output/Ref/1/TypeVar/Free"),
            json!(4),
            Reason::Type,
        ),
        (
            format!("{OUTER}{BODY}/5/kind/Call/call/func/Regular/generics/regions/0/Body"),
            json!(1000),
            Reason::Type,
        ),
        (
            format!("{INNER}{BODY}/2/kind/Assign/1/Ref/kind"),
            json!("Shared"),
            Reason::Operation,
        ),
    ];
    for (path, value, reason) in cases {
        let mut source = fixture();
        *source.pointer_mut(&path).unwrap() = value;
        let error = inspect(&source).unwrap_err();
        assert_eq!(error.reason(), reason, "{path}: {error}");
        assert!(error.function().is_some(), "{path}: {error}");
    }
}

#[test]
fn rejects_additional_effects_and_lost_cleanup() {
    for kind in [json!({"Abort":"Panic"}), json!({"Assign":[]}), json!("Nop")] {
        let mut source = fixture();
        *source
            .pointer_mut(&format!("{OUTER}{BODY}/0/kind"))
            .unwrap() = kind;
        assert!(inspect(&source).is_err());
    }
    let mut source = fixture();
    source
        .pointer_mut(&format!("{OUTER}{BODY}/5/kind/Call/on_unwind/statements"))
        .unwrap()
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(inspect(&source).is_err());
    let mut source = fixture();
    *source
        .pointer_mut(&format!("{INNER}{BODY}/0/kind"))
        .unwrap() = json!("Return");
    assert!(inspect(&source).is_err());
}

#[test]
fn cleanup_and_reborrow_changes_remain_visible() {
    let mut source = fixture();
    let before = inspect(&source).unwrap();
    *source
        .pointer_mut(&format!(
            "{OUTER}{BODY}/5/kind/Call/on_unwind/statements/0/kind/StorageDead"
        ))
        .unwrap() = json!(0);
    let after = inspect(&source).unwrap();
    assert_ne!(
        before["retiring"]["statements"],
        after["retiring"]["statements"]
    );
    *source
        .pointer_mut(&format!("{OUTER}{BODY}/4/kind/Assign/1/Ref/kind"))
        .unwrap() = json!("Mut");
    assert_ne!(
        after["retiring"]["statements"],
        inspect(&source).unwrap()["retiring"]["statements"]
    );
}

#[test]
fn rejects_duplicate_method_and_misleading_impl_identity() {
    let mut source = fixture();
    let mut duplicate = source.pointer(INNER).unwrap().clone();
    let functions = source["translated"]["fun_decls"].as_array_mut().unwrap();
    duplicate["def_id"] = json!(functions.len());
    functions.push(duplicate);
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Declaration);
    let mut source = fixture();
    *source
        .pointer_mut(&format!(
            "{INNER}/item_meta/name/3/Impl/Ty/skip_binder/Adt/generics/types/0/TypeVar/Bound/1"
        ))
        .unwrap() = json!(1);
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Declaration);
}

#[test]
fn rejects_ambiguous_dangling_and_cyclic_shared_nodes() {
    for extra in [
        json!([{"HashConsedValue":[9000,{}]},{"HashConsedValue":[9000,{}]}]),
        json!({"Deduplicated":9000}),
        json!({"HashConsedValue":[9000,{}],"extra":true}),
    ] {
        let mut source = fixture();
        source["extra"] = extra;
        assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Encoding);
    }
    let mut source = fixture();
    *source
        .pointer_mut(&format!("{INNER}/signature/output"))
        .unwrap() = json!({"HashConsedValue":[9000,{"Deduplicated":9000}]});
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Limit);
}

#[test]
fn bounds_expansion_independently_of_input_size() {
    let mut source = fixture();
    *source
        .pointer_mut(&format!("{INNER}/item_meta/source_text"))
        .unwrap() = json!("x".repeat(1_500_000));
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Limit);
}

#[test]
fn rejects_misindexed_binders_and_missing_source_context() {
    let mut source = fixture();
    *source
        .pointer_mut(&format!("{INNER}/generics/types/0/index"))
        .unwrap() = json!(1);
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Type);
    let mut source = fixture();
    source["translated"]["files"] = json!([]);
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Declaration);
    let mut source = fixture();
    source["translated"]["target_information"] = json!([]);
    assert_eq!(inspect(&source).unwrap_err().reason(), Reason::Declaration);
}
