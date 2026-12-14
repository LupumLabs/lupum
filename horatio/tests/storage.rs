//! Finite field substitution and the boundaries needed by later resource flow.

use horatio::{LlbcDocument, Refusal, control};
use proptest::prelude::*;
use serde_json::{Value, json};

#[derive(Default)]
struct Fixture {
    nodes: Vec<Value>,
    declarations: Vec<Value>,
}

impl Fixture {
    fn ty(&mut self, body: Value) -> Value {
        let id = self.nodes.len();
        self.nodes.push(json!({"HashConsedValue":[id,body]}));
        json!({"Deduplicated":id})
    }

    fn declaration(&mut self, parameters: usize, kind: Value) -> usize {
        let id = self.declarations.len();
        self.declarations.push(json!({"def_id":id,"generics":{
            "types":(0..parameters).map(|i|json!({"index":i})).collect::<Vec<_>>(),
            "regions":[],"const_generics":[],"trait_clauses":[]},"kind":kind}));
        id
    }

    fn adt(&mut self, id: usize, arguments: Vec<Value>) -> Value {
        self.ty(json!({"Adt":{"id":{"Adt":id},"generics":{
            "types":arguments,"regions":[],"const_generics":[],"trait_refs":[]}}}))
    }

    fn document(self, locals: Vec<Value>, arguments: usize) -> Value {
        json!({"charon_version":"0.1.232","has_errors":false,"test_nodes":self.nodes,
            "translated":{"options":{"ullbc":true,"precise_drops":true,"unbind_item_vars":false},
            "type_decls":self.declarations,"fun_decls":[{"def_id":0,
            "item_meta":{"name":[{"Ident":["fixture",0]},{"Ident":["caller",0]}],"is_local":true},
            "signature":{"inputs":&locals[1..=arguments],"output":locals[0]},
            "body":{"Unstructured":{"locals":{"arg_count":arguments,"locals":locals.iter().enumerate()
                .map(|(i,ty)|json!({"index":i,"ty":ty})).collect::<Vec<_>>()},
                "body":[{"statements":[],"terminator":{"kind":"Return"}}]}}}]}})
    }
}

fn inspect(input: &Value) -> Result<Value, Refusal> {
    let text = input.to_string();
    let control = control::inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["fixture", "caller"],
    )?;
    let storage = control::storage::inspect(&control)?;
    assert_eq!(storage.document().as_str(), text);
    for local in storage.locals() {
        assert!(local.shape().index() < storage.shapes().len());
    }
    Ok(serde_json::to_value(storage).unwrap())
}

fn carrier_fixture() -> Value {
    let mut f = Fixture::default();
    let bool_ = f.ty(json!({"Literal":"Bool"}));
    let first = f.ty(json!({"TypeVar":{"Bound":[0,0]}}));
    let second = f.ty(json!({"TypeVar":{"Bound":[0,1]}}));
    let guard = f.declaration(0, json!("Opaque"));
    let guard = f.adt(guard, vec![]);
    let poison = f.declaration(1, json!({"Struct":[{"ty":first}]}));
    let poison = f.adt(poison, vec![guard.clone()]);
    let result = f.declaration(
        2,
        json!({"Enum":[
        {"id":0,"fields":[{"ty":first}]},{"id":1,"fields":[{"ty":second}]}]}),
    );
    let result = f.adt(result, vec![guard.clone(), poison]);
    let borrowed = f.ty(json!({"Ref":["Erased",guard,"Shared"]}));
    f.document(vec![bool_, result, borrowed], 1)
}

#[test]
fn substitutes_nested_error_carriers_and_preserves_roles_and_borrows() {
    let report = inspect(&carrier_fixture()).unwrap();
    assert_eq!(report["locals"][0]["role"], "return");
    assert_eq!(report["locals"][1]["role"], "argument");
    assert_eq!(report["locals"][2]["role"], "temporary");
    let shapes = report["shapes"].as_array().unwrap();
    let result = &shapes[report["locals"][1]["shape"].as_u64().unwrap() as usize]["adt"];
    let guard = result["body"]["enum"][0][0].as_u64().unwrap() as usize;
    let error = result["body"]["enum"][1][0].as_u64().unwrap() as usize;
    assert_eq!(shapes[guard]["adt"]["body"], "opaque");
    assert_eq!(shapes[error]["adt"]["body"]["struct"], json!([guard]));
    let borrowed = &shapes[report["locals"][2]["shape"].as_u64().unwrap() as usize];
    assert_eq!(
        borrowed,
        &json!({"reference":{"mutable":false,"target":guard}})
    );
}

#[test]
fn opacity_is_not_empty_storage_or_ownership_of_generic_arguments() {
    let mut input = carrier_fixture();
    input["translated"]["type_decls"][1]["kind"] = json!("Opaque");
    let report = inspect(&input).unwrap();
    let poison = report["shapes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|shape| shape["adt"]["declaration"] == 1)
        .unwrap();
    assert_eq!(poison["adt"]["body"], "opaque");
    assert_eq!(poison["adt"]["arguments"].as_array().unwrap().len(), 1);
    input["translated"]["type_decls"][1]["kind"] = json!({"Struct":[]});
    let report = inspect(&input).unwrap();
    let poison = report["shapes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|shape| shape["adt"]["declaration"] == 1)
        .unwrap();
    assert_eq!(poison["adt"]["body"], json!({"struct":[]}));
}

#[test]
fn distinguishes_the_two_compiler_binder_conventions() {
    let mut input = carrier_fixture();
    input["translated"]["options"]["unbind_item_vars"] = json!(true);
    assert!(inspect(&input).is_err());
    for (node, index) in [(1, 0), (2, 1)] {
        input["test_nodes"][node]["HashConsedValue"][1] = json!({"TypeVar":{"Free":index}});
    }
    assert!(inspect(&input).is_ok());
    input["translated"]["options"]["unbind_item_vars"] = json!(false);
    assert!(inspect(&input).is_err());
}

#[test]
fn refuses_binder_crossing_open_parameters_and_missing_arguments() {
    for variable in [
        json!({"Bound":[1,0]}),
        json!({"Bound":[0,9]}),
        json!({"Free":0}),
    ] {
        let mut input = carrier_fixture();
        input["test_nodes"][1]["HashConsedValue"][1] = json!({"TypeVar":variable});
        assert!(inspect(&input).is_err());
    }
    let mut input = carrier_fixture();
    input["translated"]["type_decls"][1]["generics"]["types"] = json!([]);
    assert!(inspect(&input).is_err());
}

#[test]
fn refuses_inconsistent_slot_and_argument_metadata() {
    for pointer in [
        "/translated/type_decls/1/def_id",
        "/translated/type_decls/2/kind/Enum/1/id",
        "/translated/fun_decls/0/body/Unstructured/locals/locals/1/index",
        "/translated/fun_decls/0/body/Unstructured/locals/arg_count",
    ] {
        let mut input = carrier_fixture();
        *input.pointer_mut(pointer).unwrap() = json!(8);
        assert!(inspect(&input).is_err(), "{pointer}");
    }
    let mut input = carrier_fixture();
    input["translated"]["fun_decls"][0]["signature"]["inputs"] = json!([]);
    assert!(inspect(&input).is_err());
}

#[test]
fn refuses_duplicate_dangling_and_recursive_shared_types() {
    let mut input = carrier_fixture();
    let node = input["test_nodes"][0].clone();
    input["test_nodes"].as_array_mut().unwrap().push(node);
    assert!(inspect(&input).is_err());
    for value in [json!({"Deduplicated":1000}), json!({"Deduplicated":0})] {
        let mut input = carrier_fixture();
        input["test_nodes"][0]["HashConsedValue"][1] = value;
        assert!(inspect(&input).is_err());
    }
}

#[test]
fn refuses_recursive_fields_and_unsupported_union_storage() {
    let mut f = Fixture::default();
    let recursive = f.adt(0, vec![]);
    f.declaration(0, json!({"Struct":[{"ty":recursive}]}));
    let mut input = f.document(vec![recursive], 0);
    assert!(inspect(&input).is_err());
    input["translated"]["type_decls"][0]["kind"] = json!({"Union":[]});
    assert!(inspect(&input).is_err());
}

#[test]
fn recursive_reference_shapes_are_explicitly_outside_the_finite_profile() {
    let mut f = Fixture::default();
    let node = f.adt(0, vec![]);
    let reference = f.ty(json!({"Ref":["Erased",node.clone(),"Shared"]}));
    f.declaration(0, json!({"Struct":[{"ty":reference}]}));
    assert!(inspect(&f.document(vec![node], 0)).is_err());
}

#[test]
fn retains_empty_alternatives_and_builtin_field_shapes() {
    let mut f = Fixture::default();
    let never = f.ty(json!("Never"));
    let integer = f.ty(json!({"Literal":{"UInt":"U64"}}));
    let tuple = f.ty(json!({"Adt":{"id":"Tuple","generics":{
        "regions":[],"types":[never,integer],"const_generics":[],"trait_refs":[]}}}));
    let choice = f.declaration(
        0,
        json!({"Enum":[
        {"id":0,"fields":[]},{"id":1,"fields":[{"ty":tuple}]}]}),
    );
    let choice = f.adt(choice, vec![]);
    let report = inspect(&f.document(vec![choice], 0)).unwrap();
    let shapes = report["shapes"].as_array().unwrap();
    assert_eq!(shapes[0], "never");
    assert_eq!(shapes[1], json!({"scalar":"UInt::U64"}));
    assert_eq!(shapes[2], json!({"tuple":[0,1]}));
    assert_eq!(shapes[3]["adt"]["body"], json!({"enum":[[],[2]]}));
}

#[test]
fn shares_repeated_products_without_unfolding_them() {
    let mut f = Fixture::default();
    let mut ty = f.ty(json!({"Literal":"Bool"}));
    for _ in 0..24 {
        ty = f.ty(json!({"Adt":{"id":"Tuple","generics":{
            "types":[ty.clone(),ty],"regions":[],"const_generics":[],"trait_refs":[]}}}));
    }
    let result = inspect(&f.document(vec![ty], 0)).unwrap();
    assert_eq!(result["shapes"].as_array().unwrap().len(), 25);
}

#[test]
fn shared_parameters_are_substituted_in_each_instantiation() {
    let mut f = Fixture::default();
    let parameter = f.ty(json!({"TypeVar":{"Bound":[0,0]}}));
    let wrapper = f.declaration(1, json!({"Struct":[{"ty":parameter}]}));
    let bool_ = f.ty(json!({"Literal":"Bool"}));
    let char_ = f.ty(json!({"Literal":"Char"}));
    let first = f.adt(wrapper, vec![bool_]);
    let second = f.adt(wrapper, vec![char_]);
    let report = inspect(&f.document(vec![first, second], 1)).unwrap();
    let a = report["locals"][0]["shape"].as_u64().unwrap() as usize;
    let b = report["locals"][1]["shape"].as_u64().unwrap() as usize;
    assert_ne!(a, b);
    let a = report["shapes"][a]["adt"]["body"]["struct"][0]
        .as_u64()
        .unwrap() as usize;
    let b = report["shapes"][b]["adt"]["body"]["struct"][0]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(report["shapes"][a], json!({"scalar":"Bool"}));
    assert_eq!(report["shapes"][b], json!({"scalar":"Char"}));
}

#[test]
fn rejects_oversized_locals_and_deep_type_graphs() {
    let mut f = Fixture::default();
    let bool_ = f.ty(json!({"Literal":"Bool"}));
    assert!(inspect(&f.document(vec![bool_; 4097], 0)).is_err());
    let mut f = Fixture::default();
    let mut ty = f.ty(json!({"Literal":"Bool"}));
    for _ in 0..66 {
        ty = f.ty(json!({"Ref":["Erased",ty,"Shared"]}));
    }
    assert!(inspect(&f.document(vec![ty], 0)).is_err());
}

#[test]
fn empty_variants_still_consume_the_graph_budget() {
    let mut f = Fixture::default();
    let declaration = f.declaration(
        1,
        json!({"Enum":(0..4096)
        .map(|id|json!({"id":id,"fields":[]})).collect::<Vec<_>>()}),
    );
    let mut locals = Vec::new();
    for _ in 0..17 {
        let argument = f.declaration(0, json!("Opaque"));
        let argument = f.adt(argument, vec![]);
        locals.push(f.adt(declaration, vec![argument]));
    }
    assert!(inspect(&f.document(locals, 0)).is_err());
}

#[test]
fn refuses_signature_shape_mismatch_and_retains_reference_mutability() {
    let mut input = carrier_fixture();
    input["translated"]["fun_decls"][0]["signature"]["inputs"][0] = json!({"Deduplicated":0});
    assert!(inspect(&input).is_err());
    let mut input = carrier_fixture();
    let last = input["test_nodes"].as_array().unwrap().len() - 1;
    input["test_nodes"][last]["HashConsedValue"][1]["Ref"][2] = json!("Mut");
    let report = inspect(&input).unwrap();
    let index = report["locals"][2]["shape"].as_u64().unwrap() as usize;
    assert_eq!(report["shapes"][index]["reference"]["mutable"], true);
}

proptest! {
    #[test]
    fn substitution_respects_each_generic_position(selected in 0usize..8, count in 1usize..9) {
        let selected = selected % count;
        let mut f = Fixture::default();
        let parameter = f.ty(json!({"TypeVar":{"Bound":[0,selected]}}));
        let wrapper = f.declaration(count, json!({"Struct":[{"ty":parameter}]}));
        let mut arguments = Vec::new();
        for _ in 0..count {
            let id = f.declaration(0,json!("Opaque"));
            arguments.push(f.adt(id,vec![]));
        }
        let ty = f.adt(wrapper,arguments);
        let report = inspect(&f.document(vec![ty],0)).unwrap();
        let wrapper = report["shapes"].as_array().unwrap().last().unwrap();
        prop_assert_eq!(&wrapper["adt"]["body"]["struct"][0], &wrapper["adt"]["arguments"][selected]);
    }
}
