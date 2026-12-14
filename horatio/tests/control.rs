//! Control topology tests; the extraction probe covers real compiler output.

use horatio::{LlbcDocument, Refusal, control};
use proptest::prelude::*;
use serde_json::{Value, json};

fn pointer(id: usize) -> Value {
    json!({"kind":{"Fun":{"Regular":id}}, "generics":{}})
}

fn call() -> Value {
    json!({"Call":{"call":{"func":{"Regular":pointer(1)},"args":[],"dest":{}},"target":1,"on_unwind":2}})
}

fn fixture(terminators: Vec<Value>) -> Value {
    json!({"charon_version":"0.1.232","has_errors":false,"translated":{
        "options":{"ullbc":true,"precise_drops":true},
        "fun_decls":[{"def_id":0,"item_meta":{"name":[{"Ident":["fixture",0]},{"Ident":["caller",0]}],"is_local":true},
        "body":{"Unstructured":{"body":terminators.into_iter().map(|kind|json!({
            "statements":[],"terminator":{"kind":kind,"span":{"retained":true}}})).collect::<Vec<_>>()}}},
        {"def_id":1,"item_meta":{"name":[]},"body":"Opaque"}]}})
}

fn inspect(value: &Value) -> Result<Value, Refusal> {
    let text = value.to_string();
    let control = control::inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["fixture", "caller"],
    )?;
    assert_eq!(control.document().as_str(), text);
    assert_eq!(control.subject().get(), 0);
    for (block, source) in control.blocks().iter().zip(
        value["translated"]["fun_decls"][0]["body"]["Unstructured"]["body"]
            .as_array()
            .unwrap(),
    ) {
        assert_eq!(block.source(), source);
        assert!(
            block
                .edges()
                .iter()
                .all(|edge| edge.target() < control.blocks().len())
        );
    }
    Ok(serde_json::to_value(control).unwrap())
}

#[test]
fn preserves_source_and_separates_normal_and_unwind_exits() {
    let mut input = fixture(vec![call(), json!("Return"), json!("UnwindResume")]);
    input["translated"]["fun_decls"][0]["body"]["Unstructured"]["body"][0]["statements"] = json!([
        {"kind":{"StorageDead":3}}, {"kind":{"Assign":[{"retained":"place"},{"retained":"value"}]}}
    ]);
    let report = inspect(&input).unwrap();
    assert_eq!(
        report["blocks"][0]["edges"],
        json!([{"kind":"returned","target":1},{"kind":"unwind","target":2}])
    );
    assert_eq!(report["blocks"][0]["callee"], 1);
    assert_ne!(report["blocks"][1]["source"], report["blocks"][2]["source"]);
}

#[test]
fn preserves_precise_drop_and_assertion_edges() {
    for (terminator, normal) in [
        (
            json!({"Drop":{"kind":"Precise","place":{},"fn_ptr":pointer(1),"target":1,"on_unwind":2}}),
            "returned",
        ),
        (
            json!({"Assert":{"assert":{},"target":1,"on_unwind":2}}),
            "asserted",
        ),
    ] {
        let report = inspect(&fixture(vec![
            terminator,
            json!("Return"),
            json!({"Abort":"UnwindTerminate"}),
        ]))
        .unwrap();
        assert_eq!(
            report["blocks"][0]["edges"],
            json!([{"kind":normal,"target":1},{"kind":"unwind","target":2}])
        );
    }
}

#[test]
fn storage_death_is_not_a_destructor_call() {
    let mut input = fixture(vec![json!("Return")]);
    input["translated"]["fun_decls"][0]["body"]["Unstructured"]["body"][0]["statements"] =
        json!([{"kind":{"StorageDead":3}}]);
    let report = inspect(&input).unwrap();
    assert_eq!(report["blocks"][0]["callee"], Value::Null);
    assert_eq!(report["blocks"][0]["edges"], json!([]));
}

#[test]
fn source_selection_is_unique_and_local() {
    let mut input = fixture(vec![json!("Return")]);
    let mut duplicate = input["translated"]["fun_decls"][0].clone();
    duplicate["def_id"] = json!(2);
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    assert_eq!(
        inspect(&input),
        Err(Refusal::Control("ambiguous source path"))
    );
    input["translated"]["fun_decls"][0]["item_meta"]["name"] = json!([]);
    input["translated"]["fun_decls"][2]["item_meta"]["name"] = json!([]);
    assert_eq!(
        inspect(&input),
        Err(Refusal::Control("missing source function"))
    );
}

#[test]
fn bounds_statements_and_branch_edges() {
    let mut input = fixture(vec![json!("Return")]);
    input["translated"]["fun_decls"][0]["body"]["Unstructured"]["body"][0]["statements"] =
        json!(vec![json!({"kind":"Nop"}); 65537]);
    assert_eq!(
        inspect(&input),
        Err(Refusal::Control("statement bound exceeded"))
    );
    let cases: Vec<_> = (0..65536)
        .map(|i| json!([{"Scalar":{"Unsigned":["Usize",i.to_string()]}},0]))
        .collect();
    let input = fixture(vec![
        json!({"Switch":{"discr":{},"targets":{"SwitchInt":[{"UInt":"Usize"},cases,0]}}}),
    ]);
    assert_eq!(
        inspect(&input),
        Err(Refusal::Control("edge bound exceeded"))
    );
}

#[test]
fn preserves_switch_labels_even_when_targets_coincide() {
    let case = json!({"Scalar":{"Signed":["Isize","0"]}});
    let switch =
        json!({"Switch":{"discr":{},"targets":{"SwitchInt":[{"Int":"Isize"},[[case,1]],1]}}});
    let report = inspect(&fixture(vec![switch, json!("Return")])).unwrap();
    assert_eq!(
        report["blocks"][0]["edges"],
        json!([{"kind":{"case":case},"target":1},{"kind":"otherwise","target":1}])
    );
    let switch = json!({"Switch":{"discr":{},"targets":{"If":[1,1]}}});
    let report = inspect(&fixture(vec![switch, json!("Return")])).unwrap();
    assert_eq!(
        report["blocks"][0]["edges"],
        json!([{"kind":{"if":true},"target":1},{"kind":{"if":false},"target":1}])
    );
}

#[test]
fn rejects_missing_unwind_indirect_calls_and_nonprecise_drops() {
    let mut missing = call();
    missing["Call"].as_object_mut().unwrap().remove("on_unwind");
    let mut indirect = call();
    indirect["Call"]["call"]["func"] = json!({"Move":{}});
    let mut extra = call();
    extra["Call"]["new_exit"] = json!(1);
    for terminator in [
        missing,
        indirect,
        extra,
        json!({"Drop":{"kind":"Conditional","place":{},"fn_ptr":pointer(1),"target":1,"on_unwind":2}}),
        json!({"InlineAsm":{"asm":"","targets":[1],"on_unwind":2}}),
        json!({"Call":{"call":{"func":{"Regular":pointer(2)},"args":[],"dest":{}},"target":1,"on_unwind":2}}),
    ] {
        assert!(matches!(
            inspect(&fixture(vec![
                terminator,
                json!("Return"),
                json!("UnwindResume")
            ])),
            Err(Refusal::Control(_))
        ));
    }
}

#[test]
fn refuses_wrong_schema_identity_and_bounds() {
    let source = fixture(vec![json!("Return")]);
    for (path, value) in [
        ("/charon_version", json!("other")),
        ("/has_errors", json!(true)),
        ("/translated/options/precise_drops", json!(false)),
        ("/translated/options/ullbc", json!(false)),
        ("/translated/fun_decls/0/def_id", json!(1)),
        ("/translated/fun_decls/0/item_meta/is_local", json!(false)),
        ("/translated/fun_decls/0/body", json!("Opaque")),
        ("/translated/fun_decls/0/body/Unstructured/body", json!([])),
    ] {
        let mut changed = source.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(inspect(&changed).is_err(), "{path}");
    }
    assert!(inspect(&fixture(vec![json!("Return"); 4097])).is_err());
}

proptest! {
    #[test]
    fn block_targets_must_stay_in_the_selected_body(target in 0usize..10000, unwind in any::<bool>()) {
        let mut terminator=call();
        terminator["Call"][if unwind {"on_unwind"} else {"target"}]=json!(target);
        let result=inspect(&fixture(vec![terminator,json!("Return"),json!("UnwindResume")]));
        prop_assert_eq!(result.is_ok(),target<3);
    }

    #[test]
    fn cycles_do_not_expand_or_disappear(targets in prop::collection::vec(0usize..1000,1..100)) {
        let count=targets.len();
        let terms=targets.iter().map(|t|json!({"Goto":{"target":t%count}})).collect();
        let report=inspect(&fixture(terms)).unwrap();
        for (id,target) in targets.iter().enumerate() {
            prop_assert_eq!(&report["blocks"][id]["edges"],&json!([{"kind":"goto","target":target%count}]));
        }
    }
}
