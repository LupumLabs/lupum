//! Synthetic LLBC fixtures exercise refusals; pinned replay checks real compiler output.

use std::collections::BTreeSet;

use proptest::prelude::*;
use serde_json::json;
use sha2::Digest;

use super::*;

fn fixture() -> Value {
    let mut snapshot: Value = serde_json::from_str(SNAPSHOT).unwrap();
    let nodes = snapshot["nodes"].as_array().unwrap().clone();
    fn expand(value: &mut Value, nodes: &[Value], seen: &mut BTreeSet<u64>) {
        if let Some(id) = value.get("Deduplicated").and_then(Value::as_u64) {
            if seen.insert(id) {
                let mut payload = nodes[id as usize].clone();
                expand(&mut payload, nodes, seen);
                *value = json!({"HashConsedValue": [id, payload]});
            }
        } else {
            match value {
                Value::Object(map) => {
                    for value in map.values_mut() {
                        expand(value, nodes, seen);
                    }
                }
                Value::Array(values) => {
                    for value in values {
                        expand(value, nodes, seen);
                    }
                }
                _ => {}
            }
        }
    }
    snapshot.as_object_mut().unwrap().remove("nodes");
    expand(&mut snapshot, &nodes, &mut BTreeSet::new());
    let mut document = json!({"translated": {}});
    for (key, value) in snapshot.as_object().unwrap() {
        if matches!(key.as_str(), "charon_version" | "has_errors") {
            document[key] = value.clone();
        } else {
            document["translated"][key] = value.clone();
        }
    }
    document
}

fn check(value: &Value) -> Result<(), Refusal> {
    let input = serde_json::to_string(value).unwrap();
    audit_prepared_native(LlbcDocument::try_from(input.as_str()).unwrap()).map(|_| ())
}

fn function(document: &mut Value, id: usize) -> &mut Value {
    &mut document["translated"]["fun_decls"][id]
}

fn change_first(value: &mut Value, change: &mut impl FnMut(&mut Value) -> bool) -> bool {
    if change(value) {
        return true;
    }
    match value {
        Value::Object(map) => map.values_mut().any(|value| change_first(value, change)),
        Value::Array(values) => values.iter_mut().any(|value| change_first(value, change)),
        _ => false,
    }
}

#[test]
fn audit_retains_the_exact_input() {
    let input = serde_json::to_string(&fixture()).unwrap();
    let document = LlbcDocument::try_from(input.as_str()).unwrap();
    let audit = audit_prepared_native(document).unwrap();
    assert_eq!(audit.document(), document);
    assert_eq!(audit.events(), FunctionId(77));
    assert_eq!(audit.cumulative(), FunctionId(112));
    assert_eq!(audit.append(), FunctionId(133));
    assert_eq!(
        audit.receiver_prefix().source(),
        ReceiverPrefixSource::AuditedInput
    );
    let emitted = audit.receiver_prefix().lean_program();
    let digest = format!("{:x}", sha2::Sha256::digest(input.as_bytes()));
    assert!(emitted.contains(&format!("Admitted input SHA256: {digest}")));
    assert!(emitted.contains("no fresh compiler invocation is implied"));
    assert_eq!(audit.scalar_control().source_statements(), 78);
    assert_eq!(
        audit.scalar_control().max_statements(ScalarCut::Increment),
        8
    );
}

#[test]
fn rejects_wrong_cumulative_slot() {
    let mut document = fixture();
    assert!(change_first(function(&mut document, 77), &mut |value| {
        let Some(field) = value.pointer_mut("/Projection/1/Field/1") else {
            return false;
        };
        if *field != json!(5) {
            return false;
        }
        *field = json!(2);
        true
    }));
    assert!(check(&document).is_err());
}

#[test]
fn rejects_source_substitution_and_omitted_second_append() {
    let mut source = fixture();
    assert!(change_first(function(&mut source, 112), &mut |value| {
        let Some(local) = value.pointer_mut("/Ref/place/kind/Projection/0/kind/Local") else {
            return false;
        };
        if *local != json!(3) {
            return false;
        }
        *local = json!(4);
        true
    }));
    assert!(check(&source).is_err());

    let mut omitted = fixture();
    let mut calls = 0;
    assert!(change_first(function(&mut omitted, 112), &mut |value| {
        if value.pointer("/kind/Call/call/func/Regular/kind/Fun/Regular") == Some(&json!(133)) {
            calls += 1;
            if calls == 2 {
                value["kind"] = json!("Nop");
                return true;
            }
        }
        false
    }));
    assert!(check(&omitted).is_err());
}

#[test]
fn rejects_changed_push_target_or_increment() {
    let mut target = fixture();
    assert!(change_first(function(&mut target, 133), &mut |value| {
        let Some(id) = value.pointer_mut("/Fun/Regular") else {
            return false;
        };
        if *id != json!(53) {
            return false;
        }
        *id = json!(56);
        true
    }));
    assert!(check(&target).is_err());

    let mut increment = fixture();
    assert!(change_first(function(&mut increment, 133), &mut |value| {
        if let Some(operation) = value.get_mut("Add") {
            *operation = json!("Wrapping");
            return true;
        }
        false
    }));
    assert!(check(&increment).is_err());
}

#[test]
fn rejects_removed_unwind_and_changed_move() {
    let mut unwind = fixture();
    assert!(change_first(function(&mut unwind, 133), &mut |value| {
        value
            .as_object_mut()
            .is_some_and(|map| map.remove("on_unwind").is_some())
    }));
    assert!(check(&unwind).is_err());

    let mut movement = fixture();
    assert!(change_first(function(&mut movement, 112), &mut |value| {
        let Some(map) = value.as_object_mut() else {
            return false;
        };
        if let Some(place) = map.remove("Move") {
            map.insert("Copy".into(), place);
            return true;
        }
        false
    }));
    assert!(check(&movement).is_err());
}

#[test]
fn rejects_disconnected_signatures_methods_and_field_types() {
    for path in [
        "/translated/fun_decls/53/signature",
        "/translated/trait_impls/6/methods/1/skip_binder/id",
        "/translated/type_decls/22/kind",
    ] {
        let mut document = fixture();
        *document.pointer_mut(path).unwrap() = Value::Null;
        assert!(check(&document).is_err(), "{path}");
    }
}

#[test]
fn rejects_missing_bodies_off_slot_ids_and_option_drift() {
    for id in FUNCTIONS {
        let mut document = fixture();
        function(&mut document, id as usize)["body"] = Value::Null;
        assert!(check(&document).is_err());
    }
    let mut document = fixture();
    function(&mut document, 112)["def_id"] = json!(133);
    assert!(check(&document).is_err());
    document = fixture();
    document["translated"]["options"]["skip_borrowck"] = json!(true);
    assert!(check(&document).is_err());
}

#[test]
fn rejects_ambiguous_dangling_and_cyclic_hash_consing() {
    let original = fixture();
    let mut probe = original.clone();
    let mut found = Value::Null;
    assert!(change_first(&mut probe, &mut |value| {
        if value.get("HashConsedValue").is_some() {
            found = value.clone();
            true
        } else {
            false
        }
    }));
    let mut duplicate = original.clone();
    duplicate["duplicate"] = found;
    assert_eq!(
        check(&duplicate),
        Err(refused("ambiguous hash-cons definition"))
    );

    let mut dangling = original.clone();
    assert!(change_first(&mut dangling, &mut |value| {
        if let Some(id) = value.get_mut("Deduplicated") {
            *id = json!(u64::MAX);
            true
        } else {
            false
        }
    }));
    assert_eq!(
        check(&dangling),
        Err(refused("dangling reachable hash-cons reference"))
    );

    let mut cyclic = original;
    assert!(change_first(&mut cyclic, &mut |value| {
        if let Some(parts) = value.get_mut("HashConsedValue") {
            parts[1] = json!({"Deduplicated": parts[0]});
            true
        } else {
            false
        }
    }));
    assert_eq!(
        check(&cyclic),
        Err(refused("cyclic reachable hash-cons graph"))
    );
}

#[test]
fn shared_nodes_are_not_exponentially_unfolded() {
    let mut definitions = vec![json!({"HashConsedValue": [0, "leaf"]})];
    for id in 1..50 {
        definitions.push(json!({"HashConsedValue": [id,
            [{"Deduplicated": id - 1}, {"Deduplicated": id - 1}]]}));
    }
    let input = json!(definitions);
    let mut graph = Graph::new(&input).unwrap();
    graph.normalize(&json!({"Deduplicated": 49}), 0).unwrap();
    assert_eq!(graph.nodes.len(), 50);
    assert!(serde_json::to_string(&graph.nodes).unwrap().len() < 4096);
}

#[test]
fn rejects_excessive_reference_depth_and_malformed_wrappers() {
    let mut definitions = vec![json!({"HashConsedValue": [0, "leaf"]})];
    for id in 1..=MAX_DEPTH {
        definitions.push(json!({"HashConsedValue": [id, {"Deduplicated": id - 1}]}));
    }
    let input = json!(definitions);
    let mut graph = Graph::new(&input).unwrap();
    assert_eq!(
        graph.normalize(&json!({"Deduplicated": MAX_DEPTH}), 0),
        Err(refused("operation audit depth limit exceeded"))
    );

    for malformed in [json!([0]), json!(["zero", null]), json!([0, null, false])] {
        let input = json!({"HashConsedValue": malformed});
        assert!(Graph::new(&input).is_err());
    }
    let input = json!({"HashConsedValue": [0, "leaf"]});
    let mut graph = Graph::new(&input).unwrap();
    assert!(
        graph
            .normalize(&json!({"Deduplicated": 0, "extra": true}), 0)
            .is_err()
    );
}

#[test]
fn rejects_changed_branch_borrow_and_conditional_drop() {
    for (id, key, replacement) in [
        (133, "Lt", json!("Le")),
        (112, "Shared", json!("Mut")),
        (77, "Conditional", json!("Unconditional")),
    ] {
        let mut document = fixture();
        assert!(change_first(function(&mut document, id), &mut |value| {
            if value.as_str() == Some(key) {
                *value = replacement.clone();
                true
            } else {
                false
            }
        }));
        assert!(check(&document).is_err());
    }
}

#[test]
fn builtin_attribute_semantics_remain_checked() {
    for (id, attribute) in [
        (90, json!({"Builtin": {"Inline": ["Never", null]}})),
        (64, json!({"Builtin": "RustcIntrinsic"})),
        (90, json!({"Builtin": {"Inline": ["Hint"]}})),
    ] {
        let mut document = fixture();
        function(&mut document, id)["item_meta"]["attr_info"]["attributes"][0] = attribute;
        assert!(check(&document).is_err());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn hash_cons_numbering_and_source_locations_are_administrative(offset in 1_u64..1_000_000) {
        fn rename(value: &mut Value, offset: u64) {
            match value {
                Value::Object(map) => {
                    if let Some(parts) = map.get_mut("HashConsedValue") {
                        parts[0] = json!(parts[0].as_u64().unwrap() + offset);
                    }
                    if let Some(id) = map.get_mut("Deduplicated") {
                        *id = json!(id.as_u64().unwrap() + offset);
                    }
                    for value in map.values_mut() { rename(value, offset); }
                }
                Value::Array(values) => {
                    for value in values { rename(value, offset); }
                }
                _ => {}
            }
        }
        let mut document = fixture();
        rename(&mut document, offset);
        function(&mut document, 133)["item_meta"]["span"] = json!({"data": {"line": offset}});
        function(&mut document, 133)["item_meta"]["attr_info"]["attributes"]
            .as_array_mut().unwrap().push(json!({"DocComment": "A relocated comment."}));
        let location = json!({
            "data": {"file_id": offset,
                "beg": {"line": offset, "col": offset},
                "end": {"line": offset + 1, "col": offset + 1}},
            "generated_from_span": {"data": {"line": offset}}
        });
        function(&mut document, 90)["item_meta"]["attr_info"]["attributes"][0]
            ["Builtin"]["Inline"][1] = location.clone();
        function(&mut document, 64)["item_meta"]["attr_info"]["attributes"][0]
            ["Builtin"]["TrackCaller"] = location;
        document["translated"]["options"]["dest_file"] = json!("/another/private/desc.llbc");
        prop_assert_eq!(check(&document), Ok(()));
    }
}
