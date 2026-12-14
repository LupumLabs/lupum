//! Lifecycle outcome contexts: the pinned Charon capture of the annotated
//! `protocol::dispatch` is admitted; each mutation of it is refused.

use horatio::{
    LlbcDocument,
    contracts::{
        Observation,
        lifecycle::{self, Entry},
    },
};
use serde_json::{Value, json};

const CAPTURE: &str = include_str!("fixtures/lifecycle-outcome.json");
const PATH: &[&str] = &["issy_lifecycle", "protocol", "dispatch"];

fn capture() -> Value {
    serde_json::from_str(CAPTURE).unwrap()
}

fn inspect(value: &Value, path: &[&str]) -> Result<Vec<Entry>, String> {
    let text = value.to_string();
    let document = LlbcDocument::try_from(text.as_str()).unwrap();
    lifecycle::outcome_contract(document, path)
        .map(|context| context.entries().to_vec())
        .map_err(|error| error.to_string())
}

fn refused(reason: &str, mutate: impl FnOnce(&mut Value)) {
    let mut value = capture();
    mutate(&mut value);
    let error = inspect(&value, PATH).unwrap_err();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

fn fresh(id: u64, ty: Value) -> Value {
    json!({"HashConsedValue": [id, ty]})
}

#[test]
fn admits_the_pinned_dispatch_capture() {
    let context =
        lifecycle::outcome_contract(LlbcDocument::try_from(CAPTURE).unwrap(), PATH).unwrap();
    assert_eq!(context.document().as_str(), CAPTURE);
    assert_eq!((context.subject().get(), context.predicate().get()), (0, 1));
    assert_eq!(context.entries(), [Entry::Slot, Entry::U32, Entry::Option]);
    assert_eq!(
        context.observations(),
        [
            Observation::Entry(0),
            Observation::Entry(1),
            Observation::Entry(2),
            Observation::Returned
        ]
    );
    assert!(
        context
            .isar_statement()
            .starts_with(r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active"#)
    );
    assert_eq!(context.isar_source_range(), Some(360..564));
    assert_eq!(lifecycle::PROFILE, "lifecycle-outcome-v1");
    assert_eq!(
        serde_json::to_value(context.entries()).unwrap(),
        json!(["slot", "u32", "option"])
    );
}

#[test]
fn refuses_changed_slot_declarations() {
    let slot = "/translated/type_decls/0";
    refused("unexpected lifecycle variant", |value| {
        let variants = value
            .pointer_mut(&format!("{slot}/kind/Enum"))
            .unwrap()
            .as_array_mut()
            .unwrap();
        let first = variants[0]["name"].take();
        variants[0]["name"] = variants[1]["name"].take();
        variants[1]["name"] = first;
    });
    refused("unexpected lifecycle variant", |value| {
        *value
            .pointer_mut(&format!("{slot}/kind/Enum/1/fields/0/ty"))
            .unwrap() = fresh(900_001, json!({"Literal": {"UInt": "U64"}}));
    });
    refused("unexpected lifecycle variant", |value| {
        *value
            .pointer_mut(&format!("{slot}/kind/Enum/2/discriminant"))
            .unwrap() = json!({"Scalar": {"Signed": ["Isize", "7"]}});
    });
    refused("unexpected lifecycle variant", |value| {
        *value
            .pointer_mut(&format!("{slot}/kind/Enum/3/fields"))
            .unwrap() = json!([{"name": null, "ty": {"Deduplicated": 310}}]);
    });
    refused("unexpected lifecycle variants", |value| {
        let _ = value
            .pointer_mut(&format!("{slot}/kind/Enum"))
            .unwrap()
            .as_array_mut()
            .unwrap()
            .pop();
    });
    refused("not a local monomorphic enum", |value| {
        *value
            .pointer_mut(&format!("{slot}/item_meta/is_local"))
            .unwrap() = json!(false);
    });
    refused("unexpected type declaration", |value| {
        *value
            .pointer_mut(&format!("{slot}/item_meta/name/1"))
            .unwrap() = json!({"Ident": ["runtime", 0]});
    });
}

#[test]
fn refuses_changed_decision_and_option_declarations() {
    refused("unexpected lifecycle variant", |value| {
        *value
            .pointer_mut("/translated/type_decls/2/kind/Enum/2/name")
            .unwrap() = json!("Ok");
    });
    refused("unexpected lifecycle variant", |value| {
        *value
            .pointer_mut("/translated/type_decls/2/kind/Enum/0/fields")
            .unwrap() = json!([{"name": null, "ty": {"Deduplicated": 310}}]);
    });
    refused("standard Option declaration", |value| {
        *value
            .pointer_mut("/translated/type_decls/1/item_meta/is_local")
            .unwrap() = json!(true);
    });
    refused("unexpected type declaration", |value| {
        *value
            .pointer_mut("/translated/type_decls/1/item_meta/name/0")
            .unwrap() = json!({"Ident": ["issy_lifecycle", 0]});
    });
    refused("unexpected Option payload", |value| {
        let variants = value
            .pointer_mut("/translated/type_decls/1/kind/Enum")
            .unwrap()
            .as_array_mut()
            .unwrap();
        variants.swap(0, 1);
    });
    refused("duplicate type declaration", |value| {
        let types = value
            .pointer_mut("/translated/type_decls")
            .unwrap()
            .as_array_mut()
            .unwrap();
        let mut copy = types[2].clone();
        copy["def_id"] = json!(3);
        types.push(copy);
    });
}

#[test]
fn refuses_other_inventories_links_and_metadata() {
    for key in ["global_decls", "trait_decls", "trait_impls"] {
        refused("no globals, traits or implementations", |value| {
            value["translated"][key] = json!([{}]);
        });
    }
    refused("exactly the subject and its predicate", |value| {
        let functions = value
            .pointer_mut("/translated/fun_decls")
            .unwrap()
            .as_array_mut()
            .unwrap();
        let mut copy = functions[0].clone();
        copy["def_id"] = json!(2);
        copy["item_meta"]["name"][2] = json!({"Ident": ["poll", 0]});
        copy["item_meta"]["attr_info"]["attributes"] = json!([]);
        functions.push(copy);
    });
    refused("requires an Isar statement", |value| {
        let attributes = value
            .pointer_mut("/translated/fun_decls/1/item_meta/attr_info/attributes")
            .unwrap()
            .as_array_mut()
            .unwrap();
        attributes.retain(|attribute| attribute.get("Unknown").is_none());
    });
    refused("ambiguous or misplaced Isar", |value| {
        let attributes = value
            .pointer_mut("/translated/fun_decls/1/item_meta/attr_info/attributes")
            .unwrap()
            .as_array_mut()
            .unwrap();
        let statement = attributes[1].clone();
        attributes.push(statement);
    });
    refused(
        "predicate parent and specification source disagree",
        |value| {
            *value
                .pointer_mut("/translated/fun_decls/1/src/Spec/kind")
                .unwrap() = json!("Precondition");
        },
    );
    refused("additional specification roles", |value| {
        value["translated"]["fun_decls"][0]["item_meta"]["attr_info"]["attributes"]
            .as_array_mut()
            .unwrap()
            .push(json!({"HasPrecondition": 1}));
    });
    refused("unsupported compiler schema", |value| {
        value["translated"]["crate_name"] = json!("issy_emitted");
    });
    let error = inspect(&capture(), &["issy_lifecycle", "protocol", "poll"]).unwrap_err();
    assert!(error.contains("missing or ambiguous"), "{error}");
}

#[test]
fn refuses_other_signatures() {
    let subject = "/translated/fun_decls/0";
    refused("unsupported lifecycle type application", |value| {
        *value
            .pointer_mut(&format!(
                "{subject}/signature/inputs/2/HashConsedValue/1/Adt/generics/types/0"
            ))
            .unwrap() = fresh(900_002, json!({"Literal": {"UInt": "U64"}}));
    });
    refused("unsupported lifecycle observation type", |value| {
        *value
            .pointer_mut(&format!("{subject}/signature/inputs/1"))
            .unwrap() = fresh(
            900_003,
            json!({"Ref": [{"Var": {"Free": 0}}, {"Deduplicated": 310}, "Mut"]}),
        );
    });
    refused("must return the lifecycle Decision", |value| {
        // The output holds the only definition of the shared Decision node; move it.
        let functions = &mut value["translated"]["fun_decls"];
        let decision = functions[0]["signature"]["output"].take();
        functions[1]["signature"]["inputs"][3] = decision;
        functions[0]["signature"]["output"] = json!({"Deduplicated": 310});
        functions[0]["body"]["Structured"]["locals"]["locals"][0]["ty"] =
            json!({"Deduplicated": 310});
    });
    refused("no lifetimes", |value| {
        *value
            .pointer_mut(&format!("{subject}/generics/regions"))
            .unwrap() = json!([{"index": 0}]);
    });
    refused("unsupported generic parameters", |value| {
        *value
            .pointer_mut(&format!("{subject}/generics/types"))
            .unwrap() = json!([{"index": 0, "name": "T", "variance": "Covariant"}]);
    });
    refused("body parameter identity or type differs", |value| {
        *value
            .pointer_mut(&format!("{subject}/body/Structured/locals/locals/1/ty"))
            .unwrap() = json!({"Deduplicated": 310});
    });
    refused(
        "does not match the entry and returned observations",
        |value| {
            let predicate = &mut value["translated"]["fun_decls"][1];
            let _ = predicate["signature"]["inputs"]
                .as_array_mut()
                .unwrap()
                .pop();
            predicate["body"]["Structured"]["locals"]["arg_count"] = json!(3);
        },
    );
    refused("a Decision is not an entry observation", |value| {
        let subject = &mut value["translated"]["fun_decls"][0];
        subject["signature"]["inputs"][1] = json!({"Deduplicated": 347});
        subject["body"]["Structured"]["locals"]["locals"][2]["ty"] = json!({"Deduplicated": 347});
    });
}
