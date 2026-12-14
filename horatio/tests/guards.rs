//! Resource-flow regressions; the pinned probe separately exercises real Rust.

use horatio::{
    LlbcDocument,
    control::{
        self,
        guards::{Error, Reason},
    },
};
use proptest::prelude::*;
use serde_json::{Value, json};

fn name(path: &[&str]) -> Value {
    json!(
        path.iter()
            .map(|s| json!({"Ident":[s,0]}))
            .collect::<Vec<_>>()
    )
}
fn generics(types: Vec<Value>) -> Value {
    json!({"types":types,"regions":[],"const_generics":[],"trait_refs":[]})
}
fn adt(id: Value, types: Vec<Value>) -> Value {
    json!({"Adt":{"id":id,"generics":generics(types)}})
}
fn unit() -> Value {
    adt(json!("Tuple"), vec![])
}
fn guard() -> Value {
    adt(json!({"Adt":0}), vec![json!({"Literal":"Bool"})])
}
fn poison() -> Value {
    adt(json!({"Adt":1}), vec![guard()])
}
fn result(a: Value, b: Value) -> Value {
    adt(json!({"Adt":2}), vec![a, b])
}
fn local(i: usize) -> Value {
    json!({"kind":{"Local":i},"ty":null})
}
fn field(base: Value, owner: Value, i: usize) -> Value {
    json!({"kind":{"Projection":[base,{"Field":[owner,i]}]},"ty":null})
}
fn moved(place: Value) -> Value {
    json!({"Move":place})
}
fn assign(i: usize, value: Value) -> Value {
    json!({"kind":{"Assign":[local(i),value]}})
}
fn transfer(to: usize, from: Value) -> Value {
    assign(to, json!({"Use":[moved(from),"Yes"]}))
}
fn block(statements: Vec<Value>, kind: Value) -> Value {
    json!({"statements":statements,"terminator":{"kind":kind}})
}
fn pointer(id: usize) -> Value {
    json!({"kind":{"Fun":{"Regular":id}},"generics":generics(vec![])})
}
fn receive(target: usize, unwind: usize) -> Value {
    json!({"Call":{"call":{"func":{"Regular":pointer(1)},"args":[moved(local(2))],"dest":local(5)},"target":target,"on_unwind":unwind}})
}
fn drop_(place: Value, target: usize, unwind: usize) -> Value {
    json!({"Drop":{"kind":"Precise","place":place,"fn_ptr":pointer(2),"target":target,"on_unwind":unwind}})
}
fn goto(i: usize) -> Value {
    json!({"Goto":{"target":i}})
}
fn declaration(id: usize, path: &[&str], arity: usize, kind: Value) -> Value {
    json!({"def_id":id,"item_meta":{"is_local":false,"name":name(path)},"generics":{
        "types":(0..arity).map(|i|json!({"index":i})).collect::<Vec<_>>(),
        "regions":[],"const_generics":[],"trait_clauses":[]},"kind":kind})
}

fn fixture(first: Value, body: Vec<Value>) -> Value {
    let variable = |i| json!({"TypeVar":{"Bound":[0,i]}});
    let receiver = adt(json!({"Adt":3}), vec![unit()]);
    let ref_receiver = json!({"Ref":["Erased",receiver.clone(),"Shared"]});
    let recv_result = result(unit(), adt(json!({"Adt":4}), vec![]));
    // 0 return; 1 resource argument; 2 receiver; 3 scalar argument; 4 guard temp;
    // 5 receive result; 6 discriminant; 7 guard pair; 8 scalar; 9 resource temp.
    let locals = vec![
        unit(),
        first.clone(),
        ref_receiver,
        json!({"Literal":"Bool"}),
        guard(),
        recv_result,
        json!({"Literal":{"Int":"Isize"}}),
        adt(json!("Tuple"), vec![guard(), guard()]),
        json!({"Literal":"Bool"}),
        first,
    ];
    let guard_name = name(&["std", "sync", "poison", "mutex", "MutexGuard"]);
    let mut drop_name = guard_name.as_array().unwrap().clone();
    drop_name.extend([
        json!({"Impl":{"Trait":0}}),
        json!({"Ident":["drop_glue",0]}),
    ]);
    json!({"charon_version":"0.1.232","has_errors":false,"translated":{
        "options":{"ullbc":true,"precise_drops":true,"unbind_item_vars":false},
        "type_decls":[
            declaration(0,&["std","sync","poison","mutex","MutexGuard"],1,json!("Opaque")),
            declaration(1,&["std","sync","poison","PoisonError"],1,json!({"Struct":[{"ty":variable(0)}]})),
            declaration(2,&["core","result","Result"],2,json!({"Enum":[{"id":0,"fields":[{"ty":variable(0)}]},{"id":1,"fields":[{"ty":variable(1)}]}]})),
            declaration(3,&["std","sync","mpsc","Receiver"],1,json!("Opaque")),
            declaration(4,&["std","sync","mpsc","RecvError"],0,json!({"Struct":[]}))],
        "trait_decls":[{"def_id":0,"item_meta":{"is_local":false,"name":name(&["core","marker","Destruct"])}}],
        "trait_impls":[{"def_id":0,"item_meta":{"is_local":false},"impl_trait":{"id":0,"generics":generics(vec![guard()])}}],
        "fun_decls":[{"def_id":0,"item_meta":{"name":name(&["fixture","caller"]),"is_local":true},
            "signature":{"inputs":&locals[1..=3],"output":locals[0]},
            "body":{"Unstructured":{"locals":{"arg_count":3,"locals":locals.iter().enumerate().map(|(i,ty)|json!({"index":i,"ty":ty})).collect::<Vec<_>>()},"body":body}}},
            {"def_id":1,"item_meta":{"is_local":false,"name":[{"Ident":["std",0]},{"Ident":["sync",0]},{"Ident":["mpsc",0]},{"Impl":{"Ty":{"skip_binder":receiver}}},{"Ident":["recv",0]}]},"body":"Opaque"},
            {"def_id":2,"item_meta":{"is_local":false,"name":drop_name},"body":"Opaque"}]}})
}

fn inspect(input: &Value) -> Result<Value, Error> {
    fn shared(value: &mut Value, next: &mut usize) {
        match value {
            Value::Array(values) => {
                for value in values {
                    shared(value, next);
                }
            }
            Value::Object(map) => {
                for value in map.values_mut() {
                    shared(value, next);
                }
            }
            _ => {}
        }
        let is_type = value.as_object().is_some_and(|map| map.len() == 1)
            && (value.get("TypeVar").is_some()
                || value.get("Ref").is_some()
                || value.get("Adt").is_some_and(Value::is_object)
                || value
                    .get("Literal")
                    .is_some_and(|v| v.is_string() || v.get("Int").is_some()));
        if is_type {
            let body = value.take();
            *value = json!({"HashConsedValue":[*next,body]});
            *next += 1;
        }
    }
    let mut input = input.clone();
    shared(&mut input, &mut 0);
    let text = input.to_string();
    let control = control::inspect(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["fixture", "caller"],
    )?;
    let report = control::guards::inspect(&control)?;
    assert_eq!(report.document().as_str(), text);
    Ok(serde_json::to_value(report).unwrap())
}

fn held(report: &Value) -> Vec<Value> {
    report["blocking_sites"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["may_hold"].clone())
        .collect()
}
fn leaf(local: usize, fields: Vec<Value>) -> Value {
    json!({"local":local,"fields":fields})
}
fn f(variant: Option<usize>, index: usize) -> Value {
    json!({"variant":variant,"index":index})
}

#[test]
fn release_and_storage_death_have_different_meanings() {
    let early = fixture(
        guard(),
        vec![
            block(vec![], drop_(local(1), 1, 2)),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    let report = inspect(&early).unwrap();
    assert_eq!(held(&report), vec![json!([])]);
    assert_eq!(report["requires_no_ambient_guards"], true);
    let dead = fixture(
        guard(),
        vec![
            block(vec![json!({"kind":{"StorageDead":1}})], receive(1, 1)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&dead).unwrap()),
        vec![json!([leaf(1, vec![])])]
    );
}

#[test]
fn unwinding_release_retains_possible_hold_and_joins_do_not_erase_it() {
    let input = fixture(
        guard(),
        vec![
            block(vec![], drop_(local(1), 1, 1)),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([leaf(1, vec![])])]
    );
}

#[test]
fn both_poison_and_success_paths_are_owned_at_entry() {
    let input = fixture(
        result(guard(), poison()),
        vec![block(vec![], receive(1, 1)), block(vec![], json!("Return"))],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([
            leaf(1, vec![f(Some(0), 0)]),
            leaf(1, vec![f(Some(1), 0), f(None, 0)])
        ])]
    );
}

#[test]
fn moves_follow_fields_instead_of_storage_names() {
    let input = fixture(
        poison(),
        vec![
            block(
                vec![
                    transfer(9, local(1)),
                    json!({"kind":{"StorageDead":1}}),
                    transfer(4, field(local(9), json!({"Adt":[1,null]}), 0)),
                ],
                receive(1, 1),
            ),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([leaf(4, vec![])])]
    );
}

#[test]
fn tuple_construction_and_projection_keep_remaining_resources() {
    let pair = adt(json!("Tuple"), vec![guard(), guard()]);
    let input = fixture(
        pair,
        vec![
            block(
                vec![transfer(4, field(local(1), json!({"Tuple":2}), 0))],
                drop_(local(4), 1, 2),
            ),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([leaf(1, vec![f(None, 1)])])]
    );
}

#[test]
fn discriminants_narrow_only_the_named_carrier_and_join_conservatively() {
    let input = fixture(
        result(guard(), poison()),
        vec![
            block(
                vec![assign(6, json!({"Discriminant":local(1)}))],
                json!({"Switch":{"discr":moved(local(6)),"targets":{"SwitchInt":[{"Int":"Isize"},[[{"Scalar":{"Signed":["Isize","0"]}},1]],2]}}}),
            ),
            block(vec![], receive(3, 3)),
            block(vec![], receive(3, 3)),
            block(vec![], receive(4, 4)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![
            json!([leaf(1, vec![f(Some(0), 0)])]),
            json!([leaf(1, vec![f(Some(1), 0), f(None, 0)])]),
            json!([
                leaf(1, vec![f(Some(0), 0)]),
                leaf(1, vec![f(Some(1), 0), f(None, 0)])
            ])
        ]
    );
}

#[test]
fn stale_discriminants_cannot_prune_a_moved_and_reassigned_carrier() {
    let input = fixture(
        result(guard(), poison()),
        vec![
            block(
                vec![
                    assign(6, json!({"Discriminant":local(1)})),
                    transfer(9, local(1)),
                    transfer(1, local(9)),
                ],
                json!({"Switch":{"discr":moved(local(6)),"targets":{"SwitchInt":[{"Int":"Isize"},[[{"Scalar":{"Signed":["Isize","0"]}},1]],2]}}}),
            ),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap())[0].as_array().unwrap().len(),
        2
    );
}

#[test]
fn resource_copy_and_overwrite_are_refusals() {
    for (statements, reason) in [
        (
            vec![assign(4, json!({"Use":[{"Copy":local(1)},"Yes"]}))],
            Reason::Copy,
        ),
        (
            vec![
                transfer(4, local(1)),
                assign(
                    4,
                    json!({"Use":[{"Const":{"kind":{"Literal":{"Bool":true}}}},"Yes"]}),
                ),
            ],
            Reason::Type,
        ),
        (
            vec![transfer(4, local(1)), transfer(4, local(1))],
            Reason::Overwrite,
        ),
    ] {
        let error =
            inspect(&fixture(guard(), vec![block(statements, json!("Return"))])).unwrap_err();
        assert_eq!(error.reason(), reason);
        assert_eq!(error.block(), Some(0));
        assert!(error.statement().is_some());
    }
}

#[test]
fn opacity_unknown_callees_and_wrong_drop_owners_are_refused() {
    let original = fixture(
        guard(),
        vec![
            block(vec![], drop_(local(1), 1, 1)),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    for pointer in [
        "/translated/type_decls/0/item_meta/is_local",
        "/translated/fun_decls/1/item_meta/is_local",
        "/translated/trait_impls/0/item_meta/is_local",
    ] {
        let mut changed = original.clone();
        *changed.pointer_mut(pointer).unwrap() = json!(true);
        assert!(inspect(&changed).is_err(), "{pointer}");
    }
    let mut changed = original.clone();
    changed["translated"]["fun_decls"][0]["body"]["Unstructured"]["body"][0]["terminator"]["kind"]
        ["Drop"]["place"] = local(0);
    assert_eq!(inspect(&changed).unwrap_err().reason(), Reason::Callee);
    let mut changed = fixture(
        poison(),
        vec![block(vec![], receive(1, 1)), block(vec![], json!("Return"))],
    );
    changed["translated"]["type_decls"][1]["kind"] = json!("Opaque");
    assert_eq!(inspect(&changed).unwrap_err().reason(), Reason::Type);
}

#[test]
fn fixed_point_handles_back_edges_without_enumerating_paths() {
    let input = fixture(
        guard(),
        vec![
            block(vec![], goto(1)),
            block(vec![], receive(1, 2)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([leaf(1, vec![])])]
    );
}

#[test]
fn aggregates_rehome_each_guard_without_creating_or_losing_one() {
    let pair = adt(json!("Tuple"), vec![guard(), guard()]);
    let construct = assign(
        7,
        json!({"Aggregate":[
        {"Adt":[{"id":"Tuple","generics":generics(vec![guard(),guard()])},null,null]},
        [moved(field(local(1),json!({"Tuple":2}),1)),moved(field(local(1),json!({"Tuple":2}),0))]]}),
    );
    let input = fixture(
        pair,
        vec![
            block(vec![construct], receive(1, 1)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap()),
        vec![json!([
            leaf(7, vec![f(None, 0)]),
            leaf(7, vec![f(None, 1)])
        ])]
    );
}

#[test]
fn borrowed_guards_are_ambient_not_owned_local_resources() {
    let input = fixture(
        json!({"Ref":["Erased",guard(),"Shared"]}),
        vec![block(vec![], receive(1, 1)), block(vec![], json!("Return"))],
    );
    let report = inspect(&input).unwrap();
    assert_eq!(held(&report), vec![json!([])]);
    assert_eq!(report["requires_no_ambient_guards"], true);
}

#[test]
fn a_shared_target_block_retains_every_branch_label() {
    let input = fixture(
        result(guard(), poison()),
        vec![
            block(
                vec![assign(6, json!({"Discriminant":local(1)}))],
                json!({"Switch":{"discr":moved(local(6)),"targets":{"SwitchInt":[{"Int":"Isize"},[[{"Scalar":{"Signed":["Isize","0"]}},1]],1]}}}),
            ),
            block(vec![], receive(2, 2)),
            block(vec![], json!("Return")),
        ],
    );
    assert_eq!(
        held(&inspect(&input).unwrap())[0].as_array().unwrap().len(),
        2
    );
}

#[test]
fn unsupported_operations_and_analysis_limits_are_explicit() {
    let unknown = fixture(
        guard(),
        vec![block(
            vec![json!({"kind":{"Deinit":local(1)}})],
            json!("Return"),
        )],
    );
    assert_eq!(inspect(&unknown).unwrap_err().reason(), Reason::Operation);
    let large = fixture(guard(), vec![block(vec![], json!("Return")); 129]);
    assert_eq!(inspect(&large).unwrap_err().reason(), Reason::Limit);
    let many = adt(json!("Tuple"), vec![guard(); 257]);
    assert_eq!(
        inspect(&fixture(many, vec![block(vec![], json!("Return"))]))
            .unwrap_err()
            .reason(),
        Reason::Limit
    );
}

#[test]
fn wide_switches_refuse_at_the_work_budget() {
    let cases = (0..65535)
        .map(|i| json!([{"Scalar":{"Signed":["Isize",i.to_string()]}},1]))
        .collect::<Vec<_>>();
    let mut input = fixture(
        guard(),
        vec![
            block(
                vec![json!({"kind":"Nop"})],
                json!({"Switch":{"discr":moved(local(3)),"targets":{"SwitchInt":[{"Int":"Isize"},cases,1]}}}),
            ),
            block(vec![], json!("Return")),
        ],
    );
    input["translated"]["fun_decls"][0]["signature"]["inputs"][2] =
        json!({"Literal":{"Int":"Isize"}});
    input["translated"]["fun_decls"][0]["body"]["Unstructured"]["locals"]["locals"][3]["ty"] =
        json!({"Literal":{"Int":"Isize"}});
    assert_eq!(inspect(&input).unwrap_err().reason(), Reason::Limit);
}

#[test]
fn dangling_primitive_metadata_refuses_without_panicking() {
    let original = fixture(
        guard(),
        vec![
            block(vec![], drop_(local(1), 1, 1)),
            block(vec![], json!("Return")),
        ],
    );
    for pointer in [
        "/translated/fun_decls/2/item_meta/name/5/Impl/Trait",
        "/translated/trait_impls/0/impl_trait/id",
        "/translated/trait_impls/0/impl_trait/generics/types/0/Adt/id/Adt",
    ] {
        let mut changed = original.clone();
        *changed.pointer_mut(pointer).unwrap() = json!(u64::MAX);
        assert!(inspect(&changed).is_err(), "{pointer}");
    }
}

proptest! {
    #[test]
    fn arbitrary_move_chains_preserve_the_single_owned_resource(length in 0usize..40) {
        let mut statements=vec![];
        let mut current=1;
        for _ in 0..length {
            let next=if current==1 {4}else{1};
            statements.push(transfer(next,local(current)));
            statements.push(json!({"kind":{"StorageDead":current}}));
            current=next;
        }
        let report=inspect(&fixture(guard(),vec![block(statements,receive(1,1)),block(vec![],json!("Return"))])).unwrap();
        prop_assert_eq!(held(&report),vec![json!([leaf(current,vec![])])]);
    }
}
