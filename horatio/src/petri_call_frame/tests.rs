//! Public admission controls, including the 36 named legacy checker controls.
use super::{Reason, inspect, test_support::*};
use crate::LlbcDocument;
use serde_json::{Value, json};

fn body(document: &Value) -> &Value {
    &function(document, BODY)["body"]["Structured"]["body"]
}

fn body_mut(document: &mut Value) -> &mut Value {
    &mut function_mut(document, BODY)["body"]["Structured"]["body"]
}

fn report(document: &Value, source: &str) -> Value {
    let text = serde_json::to_string(document).expect("serialize test mutation");
    let context = inspect(
        LlbcDocument::try_from(text.as_str()).expect("bounded test mutation"),
        source,
    )
    .expect("fixture is admitted");
    serde_json::to_value(context.report()).expect("serialize public report")
}

fn rejects(document: &Value, source: &str, expected: Option<&str>) {
    let text = serde_json::to_string(document).expect("serialize test mutation");
    let error = inspect(
        LlbcDocument::try_from(text.as_str()).expect("bounded test mutation"),
        source,
    )
    .expect_err("mutation must be refused by public inspect");
    if let Some(expected) = expected {
        assert!(
            error.detail().contains(expected),
            "expected {expected:?}; got {error}"
        );
    }
}

fn calls(document: &Value, target_name: &str, expected: usize) -> Vec<Value> {
    let id = function_id(document, target_name);
    let b = body(document);
    let values: Vec<_> = statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let node = b.pointer(&path).expect("statement path");
            (call_target(node) == Some(id)).then(|| node.clone())
        })
        .collect();
    assert_eq!(
        values.len(),
        expected,
        "unique expected call sites for {target_name}"
    );
    values
}

fn edit_call<'a>(document: &'a mut Value, exemplar: &Value) -> &'a mut Value {
    statement_mut(body_mut(document), |node| node == exemplar)
}

fn switches(document: &Value) -> Vec<Value> {
    let b = body(document);
    let values: Vec<_> = statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let node = b.pointer(&path).expect("statement path");
            node["kind"].get("Switch").is_some().then(|| node.clone())
        })
        .collect();
    assert_eq!(values.len(), 3, "three concrete production stop gates");
    values
}

fn boolean_type(document: &Value) -> Value {
    references(&function(document, BODY)["signature"]["inputs"][2])
}

fn rejects_at(
    document: &Value,
    source: &str,
    reason: Reason,
    detail: &str,
    function: Option<&str>,
    statement: Option<u64>,
) {
    let text = serde_json::to_string(document).expect("serialize typed mutation");
    let error = inspect(
        LlbcDocument::try_from(text.as_str()).expect("bounded typed mutation"),
        source,
    )
    .expect_err("typed mutation must be refused by public inspect");
    assert_eq!(error.reason(), reason, "{error}");
    assert!(
        error.detail().contains(detail),
        "expected {detail:?}; got {error}"
    );
    if let Some(function) = function {
        assert_eq!(error.function(), Some(function), "{error}");
    }
    if let Some(statement) = statement {
        assert_eq!(error.statement(), Some(statement), "{error}");
    }
}

const PROJECTED_HELPERS: [&str; 4] = [CHOOSE, INDEX, SELECT, SELECTION];

fn helper_body_mut<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    &mut function_mut(document, name)["body"]["Structured"]["body"]
}

fn replace_helper_type(document: &mut Value, name: &str, path: &str, replacement: Value) {
    let index = function_index(document, name);
    replace_type(
        document,
        &format!("/translated/fun_decls/{index}{path}"),
        replacement,
    );
}

fn replace_helper_local_type(document: &mut Value, name: &str, slot: u64, replacement: Value) {
    let locals = function(document, name)["body"]["Structured"]["locals"]["locals"]
        .as_array()
        .unwrap();
    let matching: Vec<_> = locals
        .iter()
        .enumerate()
        .filter_map(|(index, local)| (local["index"].as_u64() == Some(slot)).then_some(index))
        .collect();
    assert_eq!(matching.len(), 1, "unique helper local {slot}");
    replace_helper_type(
        document,
        name,
        &format!("/body/Structured/locals/locals/{}/ty", matching[0]),
        replacement,
    );
}

fn first_helper_assignment(document: &Value, name: &str) -> Value {
    let b = &function(document, name)["body"]["Structured"]["body"];
    normal_statement_paths(b)
        .into_iter()
        .find_map(|path| {
            let node = b.pointer(&path).unwrap();
            node["kind"].get("Assign").is_some().then(|| node.clone())
        })
        .expect("actual helper assignment")
}

fn signature_failure_site(document: &Value, name: &str) -> (&'static str, Option<u64>) {
    if name == SELECTION {
        let call = helper_call(document, SELECT, SELECTION);
        (SELECT, call["id"].as_u64())
    } else {
        let expected = if name == INDEX { 1 } else { 2 };
        let call = calls(document, name, expected).remove(0);
        (BODY, Some(call["id"].as_u64().unwrap()))
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_production_paths() {
    let (document, source) = fixture();
    let result = report(&document, &source);
    assert_eq!(result["primitive_sites"].as_array().unwrap().len(), 2);
    assert_eq!(result["normal_paths"].as_array().unwrap().len(), 4);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_debug_names_and_statement_ids_do_not_prove_flow() {
    let (mut document, source) = fixture();
    let before = report(&document, &source);
    let f = function_mut(&mut document, BODY);
    for local in f["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap()
    {
        local["name"] = json!("renamed");
    }
    let mut index = 100_000_u64;
    statements_mut(&mut f["body"]["Structured"]["body"], &mut |statement| {
        statement["id"] = json!(index);
        index += 1;
    });
    assert!(index > 100_000);
    assert_eq!(report(&document, &source), before);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_missing_or_duplicate_root() {
    for duplicate in [false, true] {
        let (mut document, source) = fixture();
        let index = function_index(&document, BODY);
        let copy = document["translated"]["fun_decls"][index].clone();
        let declarations = document["translated"]["fun_decls"].as_array_mut().unwrap();
        if duplicate {
            declarations.push(copy);
        } else {
            declarations.remove(index);
        }
        rejects(&document, &source, None);
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_unreviewed_schema_or_failed_translation() {
    for (key, value) in [
        ("charon_version", json!("changed")),
        ("has_errors", json!(true)),
    ] {
        let (mut document, source) = fixture();
        document[key] = value;
        rejects(&document, &source, None);
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_embedded_source_drift() {
    for reverse in [false, true] {
        let (mut document, source) = fixture();
        let before = report(&document, &source);
        let files = document["translated"]["files"].as_array_mut().unwrap();
        if reverse {
            files.reverse();
        }
        assert_eq!(report(&document, &source), before);
        let files = document["translated"]["files"].as_array_mut().unwrap();
        let matching: Vec<_> = files
            .iter()
            .enumerate()
            .filter_map(|(i, f)| (f["name"] == json!({"Local":"vave/src/petri.rs"})).then_some(i))
            .collect();
        assert_eq!(matching.len(), 1);
        let entry = &mut files[matching[0]]["contents"];
        *entry = json!(format!("{}\n", entry.as_str().unwrap()));
        rejects(&document, &source, Some("embedded source differs"));
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_wrong_primitive_source_span() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    edit_call(&mut document, &execute[1])["span"] = execute[0]["span"].clone();
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_swapped_primitive_source_spans() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    edit_call(&mut document, &execute[0])["span"] = execute[1]["span"].clone();
    edit_call(&mut document, &execute[1])["span"] = execute[0]["span"].clone();
    rejects(
        &document,
        &source,
        Some("primitive occurrence/flag mismatch"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_wrong_primitive_source_file() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let files = document["translated"]["files"].as_array().unwrap();
    let other = files
        .iter()
        .find(|f| f["name"] != json!({"Local":"vave/src/petri.rs"}))
        .unwrap();
    let id = other["id"].clone();
    assert_eq!(files.iter().filter(|f| f["id"] == id).count(), 1);
    assert_ne!(id, execute[0]["span"]["data"]["file_id"]);
    edit_call(&mut document, &execute[0])["span"]["data"]["file_id"] = id;
    rejects(&document, &source, Some("call site source path drift"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_extra_discarded_call_after_return() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let nodes = body_mut(&mut document)["statements"]
        .as_array_mut()
        .unwrap();
    assert_eq!(nodes.last().unwrap()["kind"], json!("Return"));
    nodes.push(references(&execute[0]));
    rejects(&document, &source, Some("direct call census"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_hidden_call_in_each_stop_branch() {
    for index in 0..3 {
        let (mut document, source) = fixture();
        let execute = calls(&document, EXECUTE, 2);
        let switch = switches(&document)[index].clone();
        let branch = &mut statement_mut(body_mut(&mut document), |n| n == &switch)["kind"]["Switch"]
            ["Match"];
        let stop = if branch[2].is_null() {
            let cases = branch[1].as_array_mut().unwrap();
            let indices: Vec<_> = cases
                .iter()
                .enumerate()
                .filter_map(|(i, p)| (p[0] == json!([0])).then_some(i))
                .collect();
            assert_eq!(indices.len(), 1);
            &mut cases[indices[0]][1]
        } else {
            &mut branch[2]
        };
        stop["statements"]
            .as_array_mut()
            .unwrap()
            .insert(0, references(&execute[0]));
        rejects(&document, &source, Some("direct call census"));
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_hidden_call_on_unwind() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let first = calls(&document, SELECT, 2)[0].clone();
    edit_call(&mut document, &first)["kind"]["Call"]["on_unwind"]["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, references(&execute[0]));
    rejects(&document, &source, Some("unreviewed cleanup operation"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_dynamic_target() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let call = &mut edit_call(&mut document, &execute[1])["kind"]["Call"]["call"];
    call["func"] = json!({"Move":call["args"][0]["Move"]});
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_substituted_target() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let first = calls(&document, SELECT, 2)[0].clone();
    edit_call(&mut document, &execute[1])["kind"]["Call"]["call"]["func"] =
        first["kind"]["Call"]["call"]["func"].clone();
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_guard_polarity() {
    let (mut document, source) = fixture();
    let switch = switches(&document)[0].clone();
    statement_mut(body_mut(&mut document), |n| n == &switch)["kind"]["Switch"]["Match"][1][0][0] =
        json!([0]);
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_retired_guard_uses_wrong_value() {
    let (mut document, source) = fixture();
    let gates = switches(&document);
    statement_mut(body_mut(&mut document), |n| n == &gates[1])["kind"]["Switch"]["Match"][0] =
        gates[0]["kind"]["Switch"]["Match"][0].clone();
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_tail_receives_original_owner() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    edit_call(&mut document, &execute[1])["kind"]["Call"]["call"]["args"][0]["Move"]["kind"] =
        json!({"Local":2});
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_copied_owner() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let call = &mut edit_call(&mut document, &execute[0])["kind"]["Call"]["call"];
    call["args"][0] = json!({"Copy":call["args"][0]["Move"]});
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_owner_cannot_move_through_a_shared_reference() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let owner = references(&execute[0]["kind"]["Call"]["call"]["args"][0]["Move"]);
    let region = resolved(
        &document,
        &function(&document, BODY)["signature"]["inputs"][0],
    )["Ref"][0]
        .clone();
    let borrowed_type = json!({"Ref":[region,references(&owner["ty"]),"Shared"]});
    let f = function_mut(&mut document, BODY);
    let declarations = f["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    let slot = declarations.len();
    assert!(declarations.iter().all(|l| l["index"] != json!(slot)));
    declarations.push(json!({"index":slot,"name":"borrowed_owner","ty":borrowed_type}));
    let borrowed = json!({"kind":{"Local":slot},"ty":borrowed_type});
    let b = &mut f["body"]["Structured"]["body"];
    let template = statement_mut(b, |n| {
        n["kind"]["Assign"][0]["kind"] == json!({"Local":10})
            && n["kind"]["Assign"][1].get("Ref").is_some()
    })["kind"]["Assign"][1]["Ref"]
        .clone();
    let mut reference = references(&template);
    reference["place"] = owner.clone();
    let mut live = references(&b["statements"][0]);
    live["kind"] = json!({"StorageLive":slot});
    let mut assign = live.clone();
    assign["kind"] = json!({"Assign":[borrowed,{"Ref":reference}]});
    insert_before_unique(b, |n| n == &execute[0], vec![live, assign]);
    statement_mut(b, |n| n == &execute[0])["kind"]["Call"]["call"]["args"][0] =
        json!({"Move":{"kind":{"Projection":[borrowed,"Deref"]},"ty":owner["ty"]}});
    rejects(
        &document,
        &source,
        Some("moved execution owner through a shared reference"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_owner_copy_cannot_forge_boolean_type_metadata() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let mut owner = references(&execute[0]["kind"]["Call"]["call"]["args"][0]["Move"]);
    owner["ty"] = boolean_type(&document);
    edit_call(&mut document, &execute[0])["kind"]["Call"]["call"]["args"][0] =
        json!({"Copy":owner});
    rejects(
        &document,
        &source,
        Some("local place type differs from its declaration"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_destination_cannot_forge_boolean_type_metadata() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let boolean = boolean_type(&document);
    edit_call(&mut document, &execute[0])["kind"]["Call"]["call"]["dest"]["ty"] = boolean;
    rejects(
        &document,
        &source,
        Some("local place type differs from its declaration"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_root_return_signatures_are_checked() {
    for name in [BODY, RUN] {
        let (mut document, source) = fixture();
        let f = function_mut(&mut document, name);
        f["signature"]["output"] = references(&f["signature"]["inputs"][2]);
        rejects(&document, &source, Some("client return type differs"));
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_owner_temporary_must_be_declared() {
    let (mut document, source) = fixture();
    fn rename(node: &mut Value) {
        if node.get("Local") == Some(&json!(18)) {
            node["Local"] = json!(1000);
        }
        match node {
            Value::Object(map) => {
                for child in map.values_mut() {
                    rename(child)
                }
            }
            Value::Array(xs) => {
                for child in xs {
                    rename(child)
                }
            }
            _ => {}
        }
    }
    let b = body_mut(&mut document);
    let count = statement_paths(b)
        .iter()
        .filter(|p| b.pointer(p).unwrap()["kind"]["Assign"][0]["kind"] == json!({"Local":18}))
        .count();
    assert_eq!(count, 1);
    rename(b);
    rejects(&document, &source, Some("undeclared local"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_owner_assignment_must_match_declared_type() {
    let (mut document, source) = fixture();
    let boolean = boolean_type(&document);
    let f = function_mut(&mut document, BODY);
    local_declaration_mut(f, 18)["ty"] = boolean.clone();
    fn retype(node: &mut Value, boolean: &Value) {
        // Preserve cleanup pointer/place agreement while isolating the
        // assignment's normal-flow type mismatch.
        if node
            .get("kind")
            .is_some_and(|kind| kind.get("Drop").is_some())
        {
            return;
        }
        if node.get("kind") == Some(&json!({"Local":18})) {
            node["ty"] = boolean.clone();
        }
        match node {
            Value::Object(map) => {
                for (key, child) in map {
                    if key != "on_unwind" {
                        retype(child, boolean)
                    }
                }
            }
            Value::Array(xs) => {
                for child in xs {
                    retype(child, boolean)
                }
            }
            _ => {}
        }
    }
    retype(&mut f["body"]["Structured"]["body"], &boolean);
    rejects(
        &document,
        &source,
        Some("assignment or call result type differs from destination"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_returned_owner_cannot_be_moved_away() {
    let (mut document, source) = fixture();
    let f = function_mut(&mut document, BODY);
    let declarations = f["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    assert_eq!(declarations[0]["index"], json!(0));
    let mut extra = references(&declarations[0]);
    let slot = declarations.len();
    extra["index"] = json!(slot);
    declarations.push(extra.clone());
    let b = &mut f["body"]["Structured"]["body"];
    let mut assignment = references(&b["statements"][0]);
    assignment["kind"] = json!({"Assign":[{"kind":{"Local":slot},"ty":references(&extra["ty"])},{"Use":[{"Move":{"kind":{"Local":0},"ty":references(&extra["ty"]) }},"Yes"]}]});
    let mut live = references(&b["statements"][0]);
    live["kind"] = json!({"StorageLive":slot});
    let tail = b["statements"].as_array_mut().unwrap();
    assert_eq!(tail.last().unwrap()["kind"], json!("Return"));
    let index = tail.len() - 1;
    tail.splice(index..index, vec![live, assignment]);
    rejects(&document, &source, Some("returned value was moved"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_dead_storage_cannot_be_assigned() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document);
    let first = statement_mut(b, |n| {
        n["kind"]["Assign"][0]["kind"] == json!({"Local":10})
            && n["kind"]["Assign"][1].get("Ref").is_some()
    })
    .clone();
    let slot = first["kind"]["Assign"][0]["kind"]["Local"]
        .as_u64()
        .unwrap();
    let mut dead = references(&first);
    dead["kind"] = json!({"StorageDead":slot});
    insert_before_unique(b, |n| n == &first, vec![dead]);
    rejects(
        &document,
        &source,
        Some("write to storage that is not live"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_dead_storage_cannot_be_dropped() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document);
    let paths = normal_statement_paths(b);
    let path = paths
        .iter()
        .find(|p| b.pointer(p).unwrap()["kind"].get("Drop").is_some())
        .unwrap();
    let dropped = b.pointer(path).unwrap().clone();
    let slot = dropped["kind"]["Drop"]["place"]["kind"]["Local"]
        .as_u64()
        .unwrap();
    let mut dead = references(&dropped);
    dead["kind"] = json!({"StorageDead":slot});
    insert_before_unique(b, |n| n == &dropped, vec![dead]);
    rejects(&document, &source, Some("drop on storage that is not live"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_owner_storage_cannot_be_restarted_or_ended_before_use() {
    for operation in ["StorageLive", "StorageDead"] {
        let (mut document, source) = fixture();
        let b = body_mut(&mut document);
        let mut statement = references(&b["statements"][0]);
        statement["kind"] = json!({operation:2});
        b["statements"].as_array_mut().unwrap().insert(0, statement);
        rejects(&document, &source, Some("read of an uninitialized local"));
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_tail_commit_comes_from_first_flag() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    edit_call(&mut document, &execute[1])["kind"]["Call"]["call"]["args"][2]["Move"]["kind"] =
        json!({"Local":3});
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_tail_request_comes_from_first_choice() {
    let (mut document, source) = fixture();
    let choose = calls(&document, CHOOSE, 2);
    let destination = choose[1]["kind"]["Call"]["call"]["args"][0]["Move"]["kind"].clone();
    let exemplar = statement_mut(body_mut(&mut document), |n| {
        n["kind"]["Assign"][0]["kind"] == destination
    })
    .clone();
    let projection =
        &exemplar["kind"]["Assign"][1]["Use"][0]["Copy"]["kind"]["Projection"][1]["Field"];
    let type_id = projection[0]["Adt"][0].as_u64().unwrap();
    let field = projection[1].as_u64().unwrap() as usize;
    let declarations = document["translated"]["type_decls"].as_array().unwrap();
    let types: Vec<_> = declarations
        .iter()
        .filter(|d| d["def_id"].as_u64() == Some(type_id))
        .collect();
    assert_eq!(types.len(), 1);
    assert_eq!(types[0]["kind"]["Struct"][field]["name"], json!("then"));
    statement_mut(body_mut(&mut document), |n| n == &exemplar)["kind"]["Assign"][1]["Use"][0]["Copy"]
        ["kind"]["Projection"][1]["Field"][1] = json!(2);
    rejects(
        &document,
        &source,
        Some("primitive gates, requests, owner flow or returns differ"),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_final_return_uses_first_owner() {
    let (mut document, source) = fixture();
    statement_mut(body_mut(&mut document), |n| {
        n["kind"]["Assign"][0]["kind"] == json!({"Local":49})
    })["kind"]["Assign"][1]["Use"][0]["Move"]["kind"] = json!({"Local":15});
    rejects(&document, &source, None);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_hidden_call_in_selector() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    function_mut(&mut document, SELECT)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, references(&execute[0]));
    rejects(&document, &source, Some("direct call census"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_extra_call_in_retained_source_wrapper() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    function_mut(&mut document, RUN)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, references(&execute[0]));
    rejects(&document, &source, Some("direct call census"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_opaque_primitive_becomes_local_body() {
    let (mut document, source) = fixture();
    let local = references(&function(&document, BODY)["body"]);
    assert_eq!(function(&document, EXECUTE)["body"], json!("Opaque"));
    function_mut(&mut document, EXECUTE)["body"] = local;
    rejects(&document, &source, Some("canonical call lost opacity"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_new_loop_is_rejected() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document);
    let loop_body = references(b);
    b["statements"][0]["kind"] = json!({"Loop":loop_body});
    rejects(&document, &source, Some("unreviewed helper statement"));
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_duplicate_json_keys() {
    let (_, source) = fixture();
    let text = "{\"has_errors\":true,\"has_errors\":false}";
    let error = inspect(LlbcDocument::try_from(text).unwrap(), &source)
        .expect_err("duplicate raw key must be refused");
    assert!(error.detail().contains("duplicate"), "{error}");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_input_bound() {
    let (document, source) = fixture();
    let mut text = serde_json::to_string(&document).unwrap();
    let limit = super::MAX_LLBC_BYTES;
    assert!(text.len() < limit);
    text.extend(std::iter::repeat_n(' ', limit - text.len()));
    assert_eq!(text.len(), limit);
    inspect(LlbcDocument::try_from(text.as_str()).unwrap(), &source)
        .expect("valid fixture remains admitted at inclusive cap");
    text.push(' ');
    let error = inspect(LlbcDocument::try_from(text.as_str()).unwrap(), &source)
        .expect_err("selected cap is separate from LlbcDocument cap");
    assert!(error.detail().contains("input bound"), "{error}");
}

/// Positive cleanup control in addition to the exact 36-name migration.
#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn permitted_cleanup_remains_accepted() {
    let (mut document, source) = fixture();
    let before = report(&document, &source);
    let first = calls(&document, SELECT, 2)[0].clone();
    let mut administrative = references(&body(&document)["statements"][0]);
    administrative["kind"] = json!({"StorageDead":2});
    administrative["id"] = json!(1_000_000);
    edit_call(&mut document, &first)["kind"]["Call"]["on_unwind"]["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, administrative);
    assert_eq!(report(&document, &source), before);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_duplicate_nominal_name_cannot_replace_owner_place_type() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let annotation = &execute[0]["kind"]["Call"]["call"]["args"][0]["Move"]["ty"];
    let mut replacement = references(&resolved(&document, annotation));
    let original_id = replacement["Adt"]["id"]["Adt"].as_u64().unwrap();
    let declarations = document["translated"]["type_decls"].as_array_mut().unwrap();
    let matching: Vec<_> = declarations
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            (declaration["def_id"].as_u64() == Some(original_id)).then_some(index)
        })
        .collect();
    assert_eq!(matching.len(), 1, "original nominal declaration");
    let original = &declarations[matching[0]];
    let original_name = original["item_meta"]["name"].clone();
    let new_id = declarations.len() as u64;
    assert_ne!(new_id, original_id);
    let mut alias = references(original);
    alias["def_id"] = json!(new_id);
    assert_eq!(
        alias["item_meta"]["name"], original_name,
        "identical full canonical name"
    );
    declarations.push(alias);
    replacement["Adt"]["id"]["Adt"] = json!(new_id);
    edit_call(&mut document, &execute[0])["kind"]["Call"]["call"]["args"][0]["Move"]["ty"] =
        replacement;
    // Ambiguity can be detected before any function/statement site exists.
    rejects_at(
        &document,
        &source,
        Reason::Declaration,
        "duplicate nominal type name",
        None,
        None,
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_argument_local_types_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let boolean = boolean_type(&document);
        let f = function_mut(&mut document, name);
        let local = local_declaration_mut(f, 1);
        assert_ne!(local["ty"], boolean, "helper input is not bool");
        replace_helper_local_type(&mut document, name, 1, boolean);
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "argument local types differ",
            Some(name),
            None,
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_temporary_local_types_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let assignment = first_helper_assignment(&document, name);
        let slot = assignment["kind"]["Assign"][0]["kind"]["Local"]
            .as_u64()
            .unwrap();
        let original = resolved(&document, &assignment["kind"]["Assign"][0]["ty"]);
        let boolean = boolean_type(&document);
        let wrong = if original == resolved(&document, &boolean) {
            references(&function(&document, INDEX)["signature"]["output"])
        } else {
            boolean
        };
        assert_ne!(original, resolved(&document, &wrong));
        let f = function_mut(&mut document, name);
        assert!(
            slot > f["body"]["Structured"]["locals"]["arg_count"]
                .as_u64()
                .unwrap(),
            "used temporary is not an argument"
        );
        replace_helper_local_type(&mut document, name, slot, wrong);
        rejects_at(
            &document,
            &source,
            Reason::Place,
            "local place type differs from its declaration",
            Some(name),
            assignment["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_arg_counts_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let f = function_mut(&mut document, name);
        let inputs = f["signature"]["inputs"].as_array().unwrap().len();
        assert_eq!(
            f["body"]["Structured"]["locals"]["arg_count"],
            json!(inputs)
        );
        f["body"]["Structured"]["locals"]["arg_count"] = json!(inputs + 1);
        rejects_at(
            &document,
            &source,
            Reason::Declaration,
            "local argument count differs from signature",
            Some(name),
            None,
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_input_signatures_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let (caller, statement) = signature_failure_site(&document, name);
        let boolean = boolean_type(&document);
        let f = function_mut(&mut document, name);
        assert_ne!(f["signature"]["inputs"][0], boolean);
        replace_helper_type(&mut document, name, "/signature/inputs/0", boolean);
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "call argument types differ",
            Some(caller),
            statement,
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_return_local_types_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let boolean = boolean_type(&document);
        let f = function_mut(&mut document, name);
        let returned = local_declaration_mut(f, 0);
        assert_ne!(returned["ty"], boolean);
        replace_helper_local_type(&mut document, name, 0, boolean);
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "return local type differs",
            Some(name),
            None,
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_return_signatures_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let (caller, statement) = signature_failure_site(&document, name);
        let boolean = boolean_type(&document);
        let f = function_mut(&mut document, name);
        assert_ne!(f["signature"]["output"], boolean);
        replace_helper_type(&mut document, name, "/signature/output", boolean);
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "assignment or call result type differs from destination",
            Some(caller),
            statement,
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_input_place_annotations_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let boolean = boolean_type(&document);
        let b = helper_body_mut(&mut document, name);
        let (statement, path) = normal_statement_paths(b)
            .into_iter()
            .find_map(|path| {
                let statement = b.pointer(&path).unwrap();
                place_paths(statement).into_iter().find_map(|place| {
                    (statement.pointer(&place).unwrap()["kind"] == json!({"Local": 1}))
                        .then_some((path.clone(), format!("{path}{place}")))
                })
            })
            .expect("actual helper input place");
        let statement_id = b.pointer(&statement).unwrap()["id"].as_u64().unwrap();
        let place = b.pointer_mut(&path).unwrap();
        assert_ne!(place["ty"], boolean);
        replace_helper_type(
            &mut document,
            name,
            &format!("/body/Structured/body{path}/ty"),
            boolean,
        );
        rejects_at(
            &document,
            &source,
            Reason::Place,
            "local place type differs from its declaration",
            Some(name),
            Some(statement_id),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_projection_annotations_are_checked() {
    for name in [CHOOSE, SELECT] {
        let (mut document, source) = fixture();
        let boolean = boolean_type(&document);
        let b = helper_body_mut(&mut document, name);
        let (statement, place) = normal_statement_paths(b)
            .into_iter()
            .find_map(|path| {
                let statement = b.pointer(&path).unwrap();
                place_paths(statement).into_iter().find_map(|place| {
                    statement.pointer(&place).unwrap()["kind"]
                        .get("Projection")
                        .map(|_| (path.clone(), format!("{path}{place}")))
                })
            })
            .expect("actual helper projection");
        let id = b.pointer(&statement).unwrap()["id"].as_u64().unwrap();
        let projection = b.pointer_mut(&place).unwrap();
        assert_ne!(projection["ty"], boolean);
        replace_helper_type(
            &mut document,
            name,
            &format!("/body/Structured/body{place}/ty"),
            boolean,
        );
        rejects_at(
            &document,
            &source,
            Reason::Place,
            "projected place type",
            Some(name),
            Some(id),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_helper_undeclared_local_places_are_checked() {
    for name in PROJECTED_HELPERS {
        let (mut document, source) = fixture();
        let assignment = first_helper_assignment(&document, name);
        let locals = function(&document, name)["body"]["Structured"]["locals"]["locals"]
            .as_array()
            .unwrap();
        assert!(locals.iter().all(|local| local["index"] != json!(1000)));
        statement_mut(helper_body_mut(&mut document, name), |node| {
            node == &assignment
        })["kind"]["Assign"][0]["kind"] = json!({"Local": 1000});
        rejects_at(
            &document,
            &source,
            Reason::Place,
            "undeclared local",
            Some(name),
            assignment["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_excess_primitives_on_large_source_fail_before_source_extraction() {
    let (mut document, source) = fixture();
    let execute = calls(&document, EXECUTE, 2);
    let span = &execute[0]["span"]["data"];
    let line = span["beg"]["line"].as_u64().unwrap() as usize;
    assert_eq!(span["end"]["line"], json!(line));
    let mut lines: Vec<String> = source.lines().map(str::to_owned).collect();
    assert!(source.ends_with('\n') && line > 0 && line <= lines.len());
    lines[line - 1].push_str(&" ".repeat(1024 * 1024));
    let large_source = lines.join("\n") + "\n";
    let file = production_file_mut(&mut document);
    assert_eq!(file["contents"], json!(source));
    let original_file_id = file["id"].clone();
    file["contents"] = json!(large_source);
    assert_eq!(file["id"], original_file_id);
    let mut excess = references(&execute[0]);
    // A Source refusal here would show extraction happened before count refusal.
    excess["span"]["data"]["beg"]["line"] = json!(0);
    excess["span"]["data"]["end"]["line"] = json!(0);
    let first_excess_id = 9_000_000_u64;
    let siblings = body_mut(&mut document)["statements"]
        .as_array_mut()
        .unwrap();
    assert_eq!(siblings.last().unwrap()["kind"], json!("Return"));
    for index in 0..1024_u64 {
        let mut call = excess.clone();
        call["id"] = json!(first_excess_id + index);
        siblings.push(call);
    }
    let bytes = serde_json::to_string(&document).unwrap();
    assert!(
        bytes.len() <= super::MAX_LLBC_BYTES,
        "resource mutant is within selected raw cap"
    );
    assert_eq!(
        production_file_mut(&mut document)["contents"],
        json!(large_source),
        "source binding is preserved"
    );
    rejects_at(
        &document,
        &large_source,
        Reason::Call,
        "direct call census differs",
        Some(BODY),
        Some(first_excess_id),
    );
}

fn helper_call(document: &Value, caller: &str, callee: &str) -> Value {
    let target = function_id(document, callee);
    let b = &function(document, caller)["body"]["Structured"]["body"];
    let matching: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let statement = b.pointer(&path).expect("normal call site");
            (call_target(statement) == Some(target)).then(|| statement.clone())
        })
        .collect();
    assert_eq!(matching.len(), 1, "unique actual {caller} -> {callee} call");
    matching.into_iter().next().expect("one call")
}

fn contract_site(document: &Value, callee: &str) -> (&'static str, Value) {
    if callee == VIEW_VALUE {
        (SELECTION, helper_call(document, SELECTION, VIEW_VALUE))
    } else if callee == SELECTION {
        (SELECT, helper_call(document, SELECT, SELECTION))
    } else {
        let expected = if callee == INDEX { 1 } else { 2 };
        (BODY, calls(document, callee, expected).remove(0))
    }
}

fn usize_type(document: &Value) -> Value {
    references(&function(document, INDEX)["signature"]["output"])
}

fn profile(document: &Value, source: &str) -> String {
    let text = serde_json::to_string(document).expect("serialize actual call instance");
    inspect(
        LlbcDocument::try_from(text.as_str()).expect("bounded actual call instance"),
        source,
    )
    .expect("call instance is admitted")
    .lean_profile()
    .expect("actual instruction profile")
}

/// A used type parameter at the actual opaque helper call. Its correct
/// instantiation preserves the concrete input and erased instruction profile.
fn generic_value_call(document: &mut Value, argument: Value) {
    let parameter = document["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|declaration| {
            declaration["generics"]["types"]
                .as_array()?
                .first()
                .map(references)
        })
        .expect("actual type-parameter metadata");
    assert_eq!(parameter["index"], json!(0));
    let f = function_mut(document, VIEW_VALUE);
    assert!(f["generics"]["types"].as_array().unwrap().is_empty());
    f["generics"]["types"] = json!([parameter]);
    replace_helper_type(
        document,
        VIEW_VALUE,
        "/signature/inputs/0",
        json!({"TypeVar":{"Free":0}}),
    );
    let call = helper_call(document, SELECTION, VIEW_VALUE);
    let pointer = &mut statement_mut(helper_body_mut(document, SELECTION), |n| n == &call)["kind"]
        ["Call"]["call"]["func"]["Regular"];
    assert!(pointer["generics"]["types"].as_array().unwrap().is_empty());
    pointer["generics"]["types"] = json!([argument]);
}

fn signature_property_is_checked(key: &str, replacement: Value, callees: &[&str], detail: &str) {
    for callee in callees {
        let (mut document, source) = fixture();
        let (caller, call) = contract_site(&document, callee);
        let signature = &mut function_mut(&mut document, callee)["signature"];
        assert_eq!(
            signature[key],
            if key == "abi" {
                json!("Rust")
            } else {
                json!(false)
            },
            "reviewed signature property"
        );
        signature[key] = replacement.clone();
        rejects_at(
            &document,
            &source,
            Reason::Declaration,
            detail,
            Some(caller),
            call["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_opaque_helper_result_type_is_checked() {
    let (mut document, source) = fixture();
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    let boolean = boolean_type(&document);
    assert_eq!(
        resolved(
            &document,
            &function(&document, VIEW_VALUE)["signature"]["output"]
        ),
        resolved(&document, &boolean)
    );
    assert_eq!(
        resolved(&document, &call["kind"]["Call"]["call"]["dest"]["ty"]),
        resolved(&document, &boolean)
    );
    let wrong = usize_type(&document);
    replace_helper_type(&mut document, VIEW_VALUE, "/signature/output", wrong);
    rejects_at(
        &document,
        &source,
        Reason::Type,
        "assignment or call result type differs from destination",
        Some(SELECTION),
        call["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_opaque_helper_argument_type_is_checked() {
    let (mut document, source) = fixture();
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    let wrong = boolean_type(&document);
    assert_ne!(
        resolved(
            &document,
            &function(&document, VIEW_VALUE)["signature"]["inputs"][0]
        ),
        resolved(&document, &wrong)
    );
    replace_helper_type(&mut document, VIEW_VALUE, "/signature/inputs/0", wrong);
    rejects_at(
        &document,
        &source,
        Reason::Type,
        "call argument types differ",
        Some(SELECTION),
        call["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_helper_argument_arity_is_checked() {
    for extra in [false, true] {
        let (mut document, source) = fixture();
        let call = helper_call(&document, SELECTION, VIEW_VALUE);
        let arguments = &mut statement_mut(helper_body_mut(&mut document, SELECTION), |n| {
            n == &call
        })["kind"]["Call"]["call"]["args"];
        let arguments = arguments.as_array_mut().unwrap();
        assert_eq!(arguments.len(), 1);
        if extra {
            arguments.push(references(&arguments[0]));
        } else {
            arguments.clear();
        }
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "call argument types differ",
            Some(SELECTION),
            call["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_used_generic_instance_remains_accepted() {
    let (mut document, source) = fixture();
    let before = report(&document, &source);
    let before_profile = profile(&document, &source);
    let actual_input = references(&function(&document, VIEW_VALUE)["signature"]["inputs"][0]);
    generic_value_call(&mut document, actual_input);
    assert_eq!(report(&document, &source), before);
    assert_eq!(profile(&document, &source), before_profile);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_generic_instantiation_is_checked() {
    let (mut document, source) = fixture();
    let wrong = boolean_type(&document);
    generic_value_call(&mut document, wrong);
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    rejects_at(
        &document,
        &source,
        Reason::Type,
        "call argument types differ",
        Some(SELECTION),
        call["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_generic_argument_arity_is_checked() {
    for extra in [false, true] {
        let (mut document, source) = fixture();
        let actual_input = references(&function(&document, VIEW_VALUE)["signature"]["inputs"][0]);
        generic_value_call(&mut document, actual_input);
        let call = helper_call(&document, SELECTION, VIEW_VALUE);
        let unused = boolean_type(&document);
        let arguments = &mut statement_mut(helper_body_mut(&mut document, SELECTION), |n| {
            n == &call
        })["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"];
        let arguments = arguments.as_array_mut().unwrap();
        assert_eq!(arguments.len(), 1);
        if extra {
            arguments.push(unused);
        } else {
            arguments.clear();
        }
        rejects_at(
            &document,
            &source,
            Reason::Call,
            "call type argument arity differs",
            Some(SELECTION),
            call["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_unused_extra_type_argument_is_checked() {
    let (mut document, source) = fixture();
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    let unused = boolean_type(&document);
    let pointer = &mut statement_mut(helper_body_mut(&mut document, SELECTION), |n| n == &call)["kind"]
        ["Call"]["call"]["func"]["Regular"];
    assert!(pointer["generics"]["types"].as_array().unwrap().is_empty());
    pointer["generics"]["types"] = json!([unused]);
    rejects_at(
        &document,
        &source,
        Reason::Call,
        "call type argument arity differs",
        Some(SELECTION),
        call["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_generic_parameter_indices_are_checked() {
    let (mut document, source) = fixture();
    let actual_input = references(&function(&document, VIEW_VALUE)["signature"]["inputs"][0]);
    generic_value_call(&mut document, actual_input);
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    function_mut(&mut document, VIEW_VALUE)["generics"]["types"][0]["index"] = json!(1);
    rejects_at(
        &document,
        &source,
        Reason::Declaration,
        "call type parameter indices are not contiguous",
        Some(SELECTION),
        call["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_generic_declaration_constraints_are_checked() {
    for key in ["const_generics", "trait_clauses"] {
        let (mut document, source) = fixture();
        let call = helper_call(&document, SELECTION, VIEW_VALUE);
        let constraint = if key == "const_generics" {
            json!({"index":0,"name":"N","ty":usize_type(&document)})
        } else {
            document["translated"]["fun_decls"]
                .as_array()
                .unwrap()
                .iter()
                .find_map(|declaration| {
                    declaration["generics"]["trait_clauses"]
                        .as_array()?
                        .first()
                        .map(references)
                })
                .expect("actual trait-clause metadata")
        };
        let generics = &mut function_mut(&mut document, VIEW_VALUE)["generics"];
        assert!(generics[key].as_array().unwrap().is_empty());
        generics[key] = json!([constraint]);
        rejects_at(
            &document,
            &source,
            Reason::Call,
            "unreviewed call generic constraints",
            Some(SELECTION),
            call["id"].as_u64(),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_local_unsafe_is_checked() {
    signature_property_is_checked(
        "is_unsafe",
        json!(true),
        &PROJECTED_HELPERS,
        "unsafe call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_local_abi_is_checked() {
    signature_property_is_checked(
        "abi",
        json!("C"),
        &PROJECTED_HELPERS,
        "unsupported call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_local_variadic_is_checked() {
    signature_property_is_checked(
        "is_variadic",
        json!(true),
        &PROJECTED_HELPERS,
        "unsupported call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_opaque_unsafe_is_checked() {
    signature_property_is_checked(
        "is_unsafe",
        json!(true),
        &[EXECUTE, VIEW_VALUE],
        "unsafe call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_opaque_abi_is_checked() {
    signature_property_is_checked(
        "abi",
        json!("C"),
        &[EXECUTE, VIEW_VALUE],
        "unsupported call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_opaque_variadic_is_checked() {
    signature_property_is_checked(
        "is_variadic",
        json!(true),
        &[EXECUTE, VIEW_VALUE],
        "unsupported call signature",
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_reflected_constant_declared_type_is_checked() {
    for scalar in ["0", "1"] {
        let (mut document, source) = fixture();
        let wrong = boolean_type(&document);
        let b = helper_body_mut(&mut document, INDEX);
        let path = unique_statement_path(b, |statement| {
            statement.pointer("/kind/Assign/1/Use/0/Const/kind/Literal/Scalar/Unsigned")
                == Some(&json!(["Usize", scalar]))
        });
        let statement_id = b.pointer(&path).unwrap()["id"].as_u64().unwrap();
        replace_helper_type(
            &mut document,
            INDEX,
            &format!("/body/Structured/body{path}/kind/Assign/1/Use/0/Const/ty"),
            wrong,
        );
        rejects_at(
            &document,
            &source,
            Reason::Type,
            "reflected constant type differs",
            Some(INDEX),
            Some(statement_id),
        );
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_call_contract_coherent_retyping_cannot_change_aggregate_field() {
    let (mut document, source) = fixture();
    let wrong = usize_type(&document);
    assert_eq!(
        resolved(&document, &wrong),
        json!({"Literal":{"UInt":"Usize"}})
    );
    let original = boolean_type(&document);
    assert_eq!(resolved(&document, &original), json!({"Literal":"Bool"}));
    let call = helper_call(&document, SELECTION, VIEW_VALUE);
    assert_eq!(
        call["kind"]["Call"]["call"]["dest"]["kind"],
        json!({"Local":4})
    );
    let b = helper_body_mut(&mut document, SELECTION);
    let aggregate = statement_mut(b, |statement| {
        statement["kind"]["Assign"][1].get("Aggregate").is_some()
    })
    .clone();
    let affected: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .flat_map(|statement_path| {
            let statement = b.pointer(&statement_path).unwrap();
            place_paths(statement)
                .into_iter()
                .filter_map(move |place_path| {
                    (statement.pointer(&place_path).unwrap()["kind"] == json!({"Local":4}))
                        .then_some(format!(
                            "/body/Structured/body{statement_path}{place_path}/ty"
                        ))
                })
        })
        .collect();
    assert_eq!(
        affected.len(),
        2,
        "actual call destination and aggregate payload"
    );
    let nominal = aggregate["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["id"]["Adt"]
        .as_u64()
        .expect("actual Selection nominal ID");
    let declarations = document["translated"]["type_decls"].as_array().unwrap();
    let matching: Vec<_> = declarations
        .iter()
        .filter(|declaration| declaration["def_id"].as_u64() == Some(nominal))
        .collect();
    assert_eq!(matching.len(), 1, "actual Selection field declaration");
    let fields = matching[0]["kind"]["Struct"].clone();
    assert_eq!(fields[1]["name"], json!("value"));
    assert_eq!(
        resolved(&document, &fields[1]["ty"]),
        resolved(&document, &original)
    );

    replace_helper_type(
        &mut document,
        VIEW_VALUE,
        "/signature/output",
        wrong.clone(),
    );
    replace_helper_local_type(&mut document, SELECTION, 4, wrong.clone());
    for path in affected {
        replace_helper_type(&mut document, SELECTION, &path, wrong.clone());
    }
    assert_eq!(
        document["translated"]["type_decls"]
            .as_array()
            .unwrap()
            .iter()
            .find(|declaration| declaration["def_id"].as_u64() == Some(nominal))
            .unwrap()["kind"]["Struct"],
        fields,
        "aggregate's declared Bool field remains unchanged"
    );
    rejects_at(
        &document,
        &source,
        Reason::Type,
        "aggregate payload types differ",
        Some(SELECTION),
        aggregate["id"].as_u64(),
    );
}

fn option_declaration_index(document: &Value) -> usize {
    let name = json!([
        {"Ident":["core",0]},
        {"Ident":["option",0]},
        {"Ident":["Option",0]}
    ]);
    let declarations = document["translated"]["type_decls"].as_array().unwrap();
    let matches: Vec<_> = declarations
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            (declaration["item_meta"]["name"] == name).then_some(index)
        })
        .collect();
    assert_eq!(matches.len(), 1, "unique actual Option declaration");
    let index = matches[0];
    assert_eq!(declarations[index]["def_id"], json!(index));
    index
}

fn option_variants_mut(document: &mut Value) -> &mut Vec<Value> {
    let index = option_declaration_index(document);
    document["translated"]["type_decls"][index]["kind"]["Enum"]
        .as_array_mut()
        .expect("actual Option enum variants")
}

fn option_layout_rejects(document: &Value, source: &str, detail: &str) {
    let first = switches(document).remove(0);
    let place = &first["kind"]["Switch"]["Match"][0];
    let ty = resolved(document, &place["ty"]);
    assert_eq!(
        ty["Adt"]["id"]["Adt"],
        json!(option_declaration_index(document)),
        "first actual gate consumes this Option declaration"
    );
    rejects_at(
        document,
        source,
        Reason::Type,
        detail,
        Some(BODY),
        first["id"].as_u64(),
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_baseline_retains_exact_report_and_profile() {
    use sha2::{Digest, Sha256};

    let (document, source) = fixture();
    let index = option_declaration_index(&document);
    let variants = document["translated"]["type_decls"][index]["kind"]["Enum"]
        .as_array()
        .unwrap();
    assert_eq!(variants.len(), 2);
    assert_eq!(variants[0]["id"], json!(0));
    assert_eq!(variants[0]["name"], json!("None"));
    assert_eq!(variants[0]["fields"], json!([]));
    assert_eq!(variants[1]["id"], json!(1));
    assert_eq!(variants[1]["name"], json!("Some"));
    assert_eq!(variants[1]["fields"].as_array().unwrap().len(), 1);
    assert!(variants[1]["fields"][0]["name"].is_null());
    assert_eq!(
        resolved(&document, &variants[1]["fields"][0]["ty"]),
        json!({"TypeVar":{"Free":0}})
    );
    // Exact canonical CLI receipts, without the terminal newline. Receipt-family
    // extraction roots move the same validated Petri file from index 5 to 6;
    // the instruction profile and every non-span report field are unchanged.
    let report = serde_json::to_string_pretty(&report(&document, &source)).unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(report.as_bytes())),
        "06008705cd7470124a63c03bd8f6e3947f7857e4db0f25f8de9ae8b55b3be3a3"
    );
    assert_eq!(
        format!(
            "{:x}",
            Sha256::digest(profile(&document, &source).as_bytes())
        ),
        "7568c6e33e3f0bda7e6f9c279d1176be35964ef3658d5e3af280d4697438bab6"
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_appended_third_variant_is_rejected() {
    let (mut document, source) = fixture();
    let before = report(&document, &source);
    let before_profile = profile(&document, &source);
    assert_eq!(before["normal_paths"].as_array().unwrap().len(), 4);
    let variants = option_variants_mut(&mut document);
    assert_eq!(variants.len(), 2);
    let mut extra = references(&variants[0]);
    extra["id"] = json!(2);
    extra["name"] = json!("Unreviewed");
    variants.push(extra);
    assert_eq!(variants.len(), 3);
    let text = serde_json::to_string(&document).unwrap();
    if let Ok(context) = inspect(LlbcDocument::try_from(text.as_str()).unwrap(), &source) {
        assert_eq!(serde_json::to_value(context.report()).unwrap(), before);
        assert_eq!(context.lean_profile().unwrap(), before_profile);
        panic!(
            "public inspect admitted a third variant with four unchanged paths and the exact two-way instruction profile"
        );
    }
    option_layout_rejects(&document, &source, "option layout variant count differs");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_missing_variant_is_rejected() {
    for missing in [0, 1] {
        let (mut document, source) = fixture();
        let variants = option_variants_mut(&mut document);
        assert_eq!(variants.len(), 2);
        variants.remove(missing);
        option_layout_rejects(&document, &source, "option layout variant count differs");
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_variant_ids_are_exact() {
    for (slot, replacement) in [(0, 2), (1, 2), (1, 0)] {
        let (mut document, source) = fixture();
        let variants = option_variants_mut(&mut document);
        assert_eq!(variants[slot]["id"], json!(slot));
        variants[slot]["id"] = json!(replacement);
        option_layout_rejects(&document, &source, "option layout variant IDs differ");
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_variant_order_is_exact() {
    let (mut document, source) = fixture();
    let variants = option_variants_mut(&mut document);
    assert_eq!(variants.len(), 2);
    variants.swap(0, 1);
    option_layout_rejects(&document, &source, "option layout variant IDs differ");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_variant_names_are_exact() {
    for (slot, old, replacement) in [(0, "None", "Absent"), (1, "Some", "Present")] {
        let (mut document, source) = fixture();
        let variants = option_variants_mut(&mut document);
        assert_eq!(variants[slot]["name"], json!(old));
        variants[slot]["name"] = json!(replacement);
        option_layout_rejects(&document, &source, "option layout variant names differ");
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_payload_arity_is_exact() {
    for change in [
        "None has a payload",
        "Some lacks a payload",
        "Some has two payloads",
    ] {
        let (mut document, source) = fixture();
        let variants = option_variants_mut(&mut document);
        let payload = references(&variants[1]["fields"][0]);
        match change {
            "None has a payload" => variants[0]["fields"] = json!([payload]),
            "Some lacks a payload" => variants[1]["fields"] = json!([]),
            "Some has two payloads" => variants[1]["fields"] = json!([payload.clone(), payload]),
            _ => unreachable!(),
        }
        let detail = if change == "None has a payload" {
            "option layout None payload differs"
        } else {
            "option layout Some payload differs"
        };
        option_layout_rejects(&document, &source, detail);
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_some_payload_is_unnamed() {
    let (mut document, source) = fixture();
    let variants = option_variants_mut(&mut document);
    assert!(variants[1]["fields"][0]["name"].is_null());
    variants[1]["fields"][0]["name"] = json!("payload");
    option_layout_rejects(&document, &source, "option layout Some payload differs");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_some_payload_remains_generic() {
    for concrete in [false, true] {
        let (mut document, source) = fixture();
        let index = option_declaration_index(&document);
        let replacement = if concrete {
            let gate = switches(&document).remove(0);
            let ty = resolved(&document, &gate["kind"]["Switch"]["Match"][0]["ty"]);
            let arguments = ty["Adt"]["generics"]["types"].as_array().unwrap();
            assert_eq!(arguments.len(), 1);
            // This concrete type equals T at the actual first gate. An
            // instantiated equality check would miss the lost generic binder.
            references(&resolved(&document, &arguments[0]))
        } else {
            json!({"TypeVar":{"Free":1}})
        };
        assert_ne!(replacement, json!({"TypeVar":{"Free":0}}));
        replace_type(
            &mut document,
            &format!("/translated/type_decls/{index}/kind/Enum/1/fields/0/ty"),
            replacement,
        );
        option_layout_rejects(&document, &source, "option layout Some payload differs");
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_option_layout_repr_discriminants_do_not_change_variant_ids() {
    let (mut document, source) = fixture();
    let before = report(&document, &source);
    let before_profile = profile(&document, &source);
    let variants = option_variants_mut(&mut document);
    variants[0]["discriminant"]["Scalar"]["Signed"][1] = json!("11");
    variants[1]["discriminant"]["Scalar"]["Signed"][1] = json!("29");
    assert_eq!(variants[0]["id"], json!(0));
    assert_eq!(variants[1]["id"], json!(1));
    assert_eq!(report(&document, &source), before);
    assert_eq!(profile(&document, &source), before_profile);
}

const PATH_OPAQUE_HELPERS: [&str; 5] = [
    "vav::vector::CapturedView::apply",
    "vav::vector::ViewApplication::index",
    VIEW_VALUE,
    "minerva::metis::petri::affine::AffineContent::numerator",
    "minerva::metis::petri::affine::AffineContent::denominator",
];
const PATH_METHODS: [&str; 11] = [
    RUN,
    BODY,
    CHOOSE,
    SELECTION,
    EXECUTE,
    "minerva::metis::petri::fusion::Record::retired",
    PATH_OPAQUE_HELPERS[0],
    PATH_OPAQUE_HELPERS[1],
    PATH_OPAQUE_HELPERS[2],
    PATH_OPAQUE_HELPERS[3],
    PATH_OPAQUE_HELPERS[4],
];

fn ident_path(name: &str) -> Value {
    json!(
        name.split("::")
            .map(|part| json!({"Ident":[part,0]}))
            .collect::<Vec<_>>()
    )
}

fn path_type_index(document: &Value, name: &str) -> usize {
    let path = ident_path(name);
    let matching: Vec<_> = document["translated"]["type_decls"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            (declaration["item_meta"]["name"] == path).then_some(index)
        })
        .collect();
    assert_eq!(matching.len(), 1, "unique nominal declaration {name}");
    matching[0]
}

fn impl_path(document: &Value, name: &str) -> String {
    let index = function_index(document, name);
    let matching: Vec<_> = document["translated"]["fun_decls"][index]["item_meta"]["name"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .filter_map(|(slot, component)| component.get("Impl").map(|_| slot))
        .collect();
    assert_eq!(matching.len(), 1, "unique inherent component {name}");
    let path = format!(
        "/translated/fun_decls/{index}/item_meta/name/{}/Impl/Ty",
        matching[0]
    );
    assert_eq!(
        document.pointer(&path).unwrap()["kind"],
        "InherentImplBlock"
    );
    path
}

fn fixture_value(value: &Value, predicate: &impl Fn(&Value) -> bool) -> Option<Value> {
    if predicate(value) {
        return Some(references(value));
    }
    match value {
        Value::Object(object) => object
            .values()
            .find_map(|child| fixture_value(child, predicate)),
        Value::Array(array) => array
            .iter()
            .find_map(|child| fixture_value(child, predicate)),
        _ => None,
    }
}

fn generic_metadata(document: &Value, owner: &str, field: &str) -> Value {
    let container = fixture_value(document, &|value| {
        value.get(owner).is_some()
            && value
                .get(field)
                .and_then(Value::as_array)
                .is_some_and(|items| !items.is_empty())
    })
    .unwrap_or_else(|| panic!("actual {owner}/{field} metadata"));
    references(&container[field][0])
}

// Accumulate every case before asserting, so a vulnerable baseline records each
// actual admission rather than stopping at the first member of a table.
fn path_refusal(
    failures: &mut Vec<String>,
    label: &str,
    document: &Value,
    source: &str,
    detail: &str,
    function: Option<&str>,
) {
    let text = serde_json::to_string(document).unwrap();
    match inspect(LlbcDocument::try_from(text.as_str()).unwrap(), source) {
        Ok(_) => failures.push(format!("{label}: admitted by public inspect")),
        Err(error) => {
            if error.reason() != Reason::Declaration
                || error.detail() != detail
                || function.is_some_and(|name| error.function() != Some(name))
                || error.statement().is_some()
            {
                failures.push(format!("{label}: expected Declaration {detail:?}, function {function:?}, no statement; got {error}"));
            }
        }
    }
}

fn finish_path_cases(failures: &[String]) {
    assert!(
        failures.is_empty(),
        "{} mismatched path cases:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

fn full_ident_cases(names: &[&str]) {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for &name in names {
        let mut document = baseline.clone();
        let index = function_index(&document, name);
        replace_type(
            &mut document,
            &format!("/translated/fun_decls/{index}/item_meta/name"),
            json!([{"Ident":[name,0]}]),
        );
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "invalid symbol identifier",
            None,
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_full_ident_primitive_is_rejected() {
    full_ident_cases(&PATH_METHODS[4..6]);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_full_ident_root_is_rejected() {
    full_ident_cases(&[RUN, BODY]);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_full_ident_helper_is_rejected() {
    full_ident_cases(&[
        CHOOSE,
        SELECTION,
        SELECT,
        INDEX,
        PATH_OPAQUE_HELPERS[0],
        PATH_OPAQUE_HELPERS[1],
        PATH_OPAQUE_HELPERS[2],
        PATH_OPAQUE_HELPERS[3],
        PATH_OPAQUE_HELPERS[4],
    ]);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_full_ident_nominal_is_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for name in [
        "vave::petri::Prepared",
        "vave::petri::Selection",
        "core::option::Option",
        "minerva::metis::petri::fusion::Execution",
    ] {
        let mut document = baseline.clone();
        let index = path_type_index(&document, name);
        replace_type(
            &mut document,
            &format!("/translated/type_decls/{index}/item_meta/name"),
            json!([{"Ident":[name,0]}]),
        );
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "invalid symbol identifier",
            None,
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_empty_identifier_is_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for name in [RUN, EXECUTE, SELECTION, VIEW_VALUE] {
        let mut document = baseline.clone();
        let index = function_index(&document, name);
        document["translated"]["fun_decls"][index]["item_meta"]["name"][0]["Ident"][0] = json!("");
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "invalid symbol identifier",
            None,
        );
    }
    let mut document = baseline;
    let index = path_type_index(&document, "vave::petri::Prepared");
    document["translated"]["type_decls"][index]["item_meta"]["name"][0]["Ident"][0] = json!("");
    path_refusal(
        &mut failures,
        "nominal Prepared",
        &document,
        &source,
        "invalid symbol identifier",
        None,
    );
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_all_ident_method_counterfeit_is_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for name in PATH_METHODS {
        let mut document = baseline.clone();
        let index = function_index(&document, name);
        impl_path(&document, name);
        replace_type(
            &mut document,
            &format!("/translated/fun_decls/{index}/item_meta/name"),
            ident_path(name),
        );
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "function path shape differs",
            Some(name),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_same_leaf_wrong_namespace_is_rejected() {
    let (baseline, source) = fixture();
    let original = path_type_index(&baseline, "vave::petri::Prepared");
    let other = path_type_index(&baseline, "vave::Prepared");
    assert_ne!(original, other);
    let mut failures = Vec::new();
    for name in [RUN, BODY] {
        let mut document = baseline.clone();
        let path = format!("{}/skip_binder", impl_path(&document, name));
        let mut ty = references(&resolved(&document, document.pointer(&path).unwrap()));
        assert_eq!(ty["Adt"]["id"]["Adt"], json!(original));
        ty["Adt"]["id"]["Adt"] = json!(other);
        replace_type(&mut document, &path, ty);
        assert_eq!(
            document["translated"]["type_decls"][original],
            baseline["translated"]["type_decls"][original]
        );
        assert_eq!(
            document["translated"]["type_decls"][other],
            baseline["translated"]["type_decls"][other]
        );
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "impl nominal identity differs",
            Some(name),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_wrong_nominal_id_cannot_supply_root() {
    let (mut document, source) = fixture();
    let other = path_type_index(&document, "vave::petri::Selection");
    let path = format!("{}/skip_binder", impl_path(&document, RUN));
    let mut ty = references(&resolved(&document, document.pointer(&path).unwrap()));
    ty["Adt"]["id"]["Adt"] = json!(other);
    replace_type(&mut document, &path, ty);
    let mut failures = Vec::new();
    path_refusal(
        &mut failures,
        "Prepared::run bound to Selection",
        &document,
        &source,
        &format!("missing or duplicate function: {RUN}"),
        None,
    );
    finish_path_cases(&failures);
}

fn impl_argument_cases(field: &str) {
    let (baseline, source) = fixture();
    let argument = match field {
        "types" => boolean_type(&baseline),
        "const_generics" => generic_metadata(&baseline, "trait_refs", field),
        "trait_refs" => generic_metadata(&baseline, "const_generics", field),
        _ => unreachable!(),
    };
    let mut failures = Vec::new();
    for name in PATH_METHODS {
        let mut document = baseline.clone();
        let path = format!("{}/skip_binder", impl_path(&document, name));
        let mut ty = references(&resolved(&document, document.pointer(&path).unwrap()));
        assert!(ty["Adt"]["generics"][field].as_array().unwrap().is_empty());
        ty["Adt"]["generics"][field] = json!([argument]);
        replace_type(&mut document, &path, ty);
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "impl type arguments differ",
            Some(name),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_impl_type_arguments_are_rejected() {
    impl_argument_cases("types");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_impl_const_arguments_are_rejected() {
    impl_argument_cases("const_generics");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_impl_trait_arguments_are_rejected() {
    impl_argument_cases("trait_refs");
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_impl_binder_constraints_are_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for name in [RUN, VIEW_VALUE] {
        for field in [
            "types",
            "const_generics",
            "trait_clauses",
            "trait_type_constraints",
        ] {
            let mut document = baseline.clone();
            let entry = match field {
                "types" => generic_metadata(&baseline, "trait_clauses", field),
                "const_generics" => json!({"index":0,"name":"N","ty":usize_type(&baseline)}),
                "trait_clauses" => generic_metadata(&baseline, "const_generics", field),
                "trait_type_constraints" => generic_metadata(&baseline, "types", field),
                _ => unreachable!(),
            };
            let path = format!("{}/params/{field}", impl_path(&document, name));
            assert!(
                document
                    .pointer(&path)
                    .unwrap()
                    .as_array()
                    .unwrap()
                    .is_empty()
            );
            replace_type(&mut document, &path, json!([entry]));
            path_refusal(
                &mut failures,
                &format!("{name}/{field}"),
                &document,
                &source,
                "impl type arguments differ",
                Some(name),
            );
        }
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_impl_kind_is_rejected() {
    let (baseline, source) = fixture();
    let kind = fixture_value(&baseline, &|value| value.get("TraitMethod").is_some())
        .expect("actual trait-method binder kind");
    let mut failures = Vec::new();
    for name in PATH_METHODS {
        let mut document = baseline.clone();
        let path = format!("{}/kind", impl_path(&document, name));
        replace_type(&mut document, &path, kind.clone());
        path_refusal(
            &mut failures,
            name,
            &document,
            &source,
            "function path shape differs",
            Some(name),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_region_metadata_is_erased() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    for name in [RUN, VIEW_VALUE] {
        let mut document = baseline.clone();
        let path = impl_path(&document, name);
        let binder = document.pointer_mut(&path).unwrap();
        let regions = binder["params"]["regions"].as_array_mut().unwrap();
        assert!(regions.len() >= 2);
        for region in regions {
            region["name"] = json!("'renamed");
        }
        // Existing bound regions 0 and 1; this metadata is erased by this
        // LLBC model, without establishing Rust lifetime or borrow adequacy.
        binder["params"]["regions_outlive"] =
            json!([{"regions":[],"skip_binder":[{"Var":{"Bound":[0,0]}},{"Var":{"Bound":[0,1]}}]}]);
        assert_eq!(report(&document, &source), before);
        assert_eq!(profile(&document, &source), before_profile);
    }
}

fn cleanup_name(tuple: bool) -> &'static str {
    if tuple {
        "vave::<tuple_2>::trait-impl::drop_glue"
    } else {
        "minerva::metis::petri::fusion::Execution::trait-impl::drop_glue"
    }
}

fn cleanup_function_index(document: &Value, tuple: bool) -> usize {
    let prefix = if tuple {
        ident_path("vave::<tuple_2>")
    } else {
        ident_path("minerva::metis::petri::fusion::Execution")
    };
    let prefix = prefix.as_array().unwrap();
    let matching: Vec<_> = document["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            let path = declaration["item_meta"]["name"].as_array()?;
            (path.len() == prefix.len() + 2
                && path[..prefix.len()] == prefix[..]
                && path[prefix.len()]["Impl"]["Trait"].as_u64().is_some()
                && path.last()? == &json!({"Ident":["drop_glue",0]}))
                .then_some(index)
        })
        .collect();
    assert_eq!(
        matching.len(),
        1,
        "unique cleanup declaration {}",
        cleanup_name(tuple)
    );
    matching[0]
}

fn cleanup_impl_path(document: &Value, tuple: bool) -> String {
    let function = cleanup_function_index(document, tuple);
    let name = document["translated"]["fun_decls"][function]["item_meta"]["name"]
        .as_array()
        .unwrap();
    let id = name[name.len() - 2]["Impl"]["Trait"].as_u64().unwrap();
    let matching: Vec<_> = document["translated"]["trait_impls"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| {
            (declaration["def_id"].as_u64() == Some(id)).then_some(index)
        })
        .collect();
    assert_eq!(matching.len(), 1, "unique cleanup trait impl {id}");
    let path = format!("/translated/trait_impls/{}", matching[0]);
    let methods = document.pointer(&path).unwrap()["methods"]
        .as_array()
        .unwrap();
    assert_eq!(methods.len(), 1, "single actual drop method");
    assert_eq!(
        methods[0]["skip_binder"]["id"],
        document["translated"]["fun_decls"][function]["def_id"]
    );
    path
}

fn cleanup_drop(document: &Value, tuple: bool) -> Value {
    let index = cleanup_function_index(document, tuple);
    let target = document["translated"]["fun_decls"][index]["def_id"]
        .as_u64()
        .unwrap();
    let b = body(document);
    statement_paths(b)
        .into_iter()
        .find_map(|path| {
            let statement = b.pointer(&path).unwrap();
            (statement["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"]["Regular"].as_u64() == Some(target))
                .then(|| statement.clone())
        })
        .expect("actual normal or unwind Drop for selected cleanup")
}

fn drop_refusal(
    failures: &mut Vec<String>,
    label: &str,
    document: &Value,
    source: &str,
    expected: (Reason, &str, u64),
) {
    let text = serde_json::to_string(document).unwrap();
    match inspect(LlbcDocument::try_from(text.as_str()).unwrap(), source) {
        Ok(_) => failures.push(format!("{label}: admitted by public inspect")),
        Err(error) => {
            if error.reason() != expected.0
                || error.detail() != expected.1
                || error.function() != Some(BODY)
                || error.statement() != Some(expected.2)
            {
                failures.push(format!(
                    "{label}: expected {:?} {:?} at {BODY}/{}; got {error}",
                    expected.0, expected.1, expected.2
                ));
            }
        }
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_trait_component_is_checked() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        for change in ["alias", "unknown", "Ident"] {
            let mut document = baseline.clone();
            let index = cleanup_function_index(&document, tuple);
            let other = cleanup_function_index(&document, !tuple);
            let name = &document["translated"]["fun_decls"][other]["item_meta"]["name"];
            let alias = name[name.as_array().unwrap().len() - 2]["Impl"]["Trait"].clone();
            let unknown = document["translated"]["trait_impls"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|declaration| declaration["def_id"].as_u64())
                .max()
                .unwrap()
                + 1;
            let name = &mut document["translated"]["fun_decls"][index]["item_meta"]["name"];
            let slot = name.as_array().unwrap().len() - 2;
            let detail = match change {
                "alias" => {
                    name[slot]["Impl"]["Trait"] = alias;
                    "cleanup impl identity differs"
                }
                "unknown" => {
                    name[slot]["Impl"]["Trait"] = json!(unknown);
                    "cleanup impl identity differs"
                }
                "Ident" => {
                    name[slot] = json!({"Ident":["trait-impl",0]});
                    "cleanup function path shape differs"
                }
                _ => unreachable!(),
            };
            path_refusal(
                &mut failures,
                &format!("{}/{change}", cleanup_name(tuple)),
                &document,
                &source,
                detail,
                Some(cleanup_name(tuple)),
            );
        }
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_method_function_id_is_checked() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        let mut document = baseline.clone();
        let path = cleanup_impl_path(&document, tuple);
        let other = cleanup_function_index(&document, !tuple);
        let id = document["translated"]["fun_decls"][other]["def_id"].clone();
        document.pointer_mut(&path).unwrap()["methods"][0]["skip_binder"]["id"] = id;
        path_refusal(
            &mut failures,
            cleanup_name(tuple),
            &document,
            &source,
            "cleanup method identity differs",
            Some(cleanup_name(tuple)),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_destruct_identity_is_checked() {
    let (baseline, source) = fixture();
    let other = baseline["translated"]["trait_decls"]
        .as_array()
        .unwrap()
        .iter()
        .find(|declaration| {
            declaration["item_meta"]["name"] == ident_path("vave::continuation::protected::Invoker")
        })
        .expect("actual distinct Invoker trait")["def_id"]
        .clone();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        let mut document = baseline.clone();
        let path = cleanup_impl_path(&document, tuple);
        assert_ne!(document.pointer(&path).unwrap()["impl_trait"]["id"], other);
        document.pointer_mut(&path).unwrap()["impl_trait"]["id"] = other.clone();
        path_refusal(
            &mut failures,
            cleanup_name(tuple),
            &document,
            &source,
            "cleanup trait identity differs",
            Some(cleanup_name(tuple)),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_self_declaration_is_checked() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        let mut document = baseline.clone();
        let path = format!(
            "{}/impl_trait/generics/types/0",
            cleanup_impl_path(&document, tuple)
        );
        let mut ty = references(&resolved(&document, document.pointer(&path).unwrap()));
        if tuple {
            assert_eq!(ty["Adt"]["id"], "Tuple");
            assert_eq!(
                resolved(&document, &ty["Adt"]["generics"]["types"][0]),
                json!({"TypeVar":{"Free":0}})
            );
            ty["Adt"]["generics"]["types"][0] = boolean_type(&document);
        } else {
            ty["Adt"]["id"]["Adt"] = json!(path_type_index(&document, "vave::petri::Choice"));
        }
        replace_type(&mut document, &path, ty);
        path_refusal(
            &mut failures,
            cleanup_name(tuple),
            &document,
            &source,
            "cleanup self type differs",
            Some(cleanup_name(tuple)),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_method_generic_references_are_checked() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        for field in ["types", "const_generics", "trait_refs"] {
            let mut document = baseline.clone();
            let entry = match field {
                "types" => boolean_type(&document),
                "const_generics" => generic_metadata(&document, "trait_refs", field),
                "trait_refs" => generic_metadata(&document, "const_generics", field),
                _ => unreachable!(),
            };
            let path = format!(
                "{}/methods/0/skip_binder/generics/{field}",
                cleanup_impl_path(&document, tuple)
            );
            let mut replacement = references(document.pointer(&path).unwrap());
            let arguments = replacement.as_array_mut().unwrap();
            if field == "types" && tuple {
                assert_eq!(arguments.len(), 2);
                arguments[0] = entry;
            } else {
                assert!(arguments.is_empty());
                arguments.push(entry);
            }
            replace_type(&mut document, &path, replacement);
            path_refusal(
                &mut failures,
                &format!("{}/{field}", cleanup_name(tuple)),
                &document,
                &source,
                "cleanup method type arguments differ",
                Some(cleanup_name(tuple)),
            );
        }
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_pointer_arity_and_self_are_checked() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for change in ["Execution extra", "tuple missing", "tuple changed"] {
        let tuple = change != "Execution extra";
        let mut document = baseline.clone();
        let drop = cleanup_drop(&document, tuple);
        let boolean = boolean_type(&document);
        let paths: Vec<_> = statement_paths(body(&document))
            .into_iter()
            .filter(|path| body(&document).pointer(path).unwrap() == &drop)
            .collect();
        assert_eq!(paths.len(), 1, "unique selected Drop occurrence");
        let path = format!(
            "/translated/fun_decls/{}/body/Structured/body{}/kind/Drop/fn_ptr/generics/types",
            function_index(&document, BODY),
            paths[0]
        );
        let mut replacement = references(document.pointer(&path).unwrap());
        let arguments = replacement.as_array_mut().unwrap();
        let expected = match change {
            "Execution extra" => {
                assert!(arguments.is_empty());
                arguments.push(boolean);
                (Reason::Call, "drop type argument arity differs")
            }
            "tuple missing" => {
                assert_eq!(arguments.len(), 2);
                arguments.pop();
                (Reason::Call, "drop type argument arity differs")
            }
            "tuple changed" => {
                assert_eq!(arguments.len(), 2);
                arguments[0] = boolean;
                (Reason::Type, "drop self type differs")
            }
            _ => unreachable!(),
        };
        replace_type(&mut document, &path, replacement);
        drop_refusal(
            &mut failures,
            change,
            &document,
            &source,
            (expected.0, expected.1, drop["id"].as_u64().unwrap()),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_unconditional_drop_is_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        let mut document = baseline.clone();
        let drop = cleanup_drop(&document, tuple);
        assert_eq!(drop["kind"]["Drop"]["kind"], "Conditional");
        statement_mut(body_mut(&mut document), |node| node == &drop)["kind"]["Drop"]["kind"] =
            json!("Unconditional");
        drop_refusal(
            &mut failures,
            cleanup_name(tuple),
            &document,
            &source,
            (
                Reason::Ownership,
                "unconditional drop in call frame",
                drop["id"].as_u64().unwrap(),
            ),
        );
    }
    finish_path_cases(&failures);
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_symbol_path_cleanup_unsupported_target_is_rejected() {
    let (baseline, source) = fixture();
    let mut failures = Vec::new();
    for tuple in [false, true] {
        let mut document = baseline.clone();
        let drop = cleanup_drop(&document, tuple);
        let target = function_id(&document, EXECUTE);
        statement_mut(body_mut(&mut document), |node| node == &drop)["kind"]["Drop"]["fn_ptr"]["kind"]
            ["Fun"]["Regular"] = json!(target);
        drop_refusal(
            &mut failures,
            cleanup_name(tuple),
            &document,
            &source,
            (
                Reason::Call,
                "unreviewed drop target",
                drop["id"].as_u64().unwrap(),
            ),
        );
    }
    finish_path_cases(&failures);
}

fn pointer_metadata_sites(document: &Value) -> Vec<(&'static str, String, u64)> {
    let mut sites = Vec::new();
    for (name, count) in [
        (RUN, 2),
        (BODY, 5),
        (CHOOSE, 0),
        (INDEX, 0),
        (SELECT, 1),
        (SELECTION, 2),
    ] {
        let index = function_index(document, name);
        let b = &function(document, name)["body"]["Structured"]["body"];
        let paths: Vec<_> = normal_statement_paths(b)
            .into_iter()
            .filter(|path| b.pointer(path).unwrap()["kind"]["Assign"][1]["Ref"]["kind"] == "Shared")
            .collect();
        assert_eq!(paths.len(), count, "actual shared Ref sites for {name}");
        for path in &paths {
            let statement = b.pointer(path).unwrap();
            let id = statement["id"].as_u64().unwrap();
            assert_eq!(
                paths
                    .iter()
                    .filter(|other| b.pointer(other).unwrap()["id"].as_u64() == Some(id))
                    .count(),
                1,
                "unique shared Ref statement {name}/{id}"
            );
            let metadata = &statement["kind"]["Assign"][1]["Ref"]["ptr_metadata"];
            assert_eq!(metadata.as_object().unwrap().len(), 1);
            assert_eq!(metadata["Const"]["kind"], json!({"Adt":[null,[]]}));
            assert_eq!(
                resolved(document, &metadata["Const"]["ty"]),
                json!({"Adt":{"id":"Tuple","generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}})
            );
            sites.push((
                name,
                format!(
                    "/translated/fun_decls/{index}/body/Structured/body{path}/kind/Assign/1/Ref"
                ),
                id,
            ));
        }
    }
    assert_eq!(sites.len(), 10);
    sites
}

fn pointer_metadata_cases(forms: &[&str]) {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let sites = pointer_metadata_sites(&baseline);
    let mut failures = Vec::new();
    for &form in forms {
        let (reason, detail) = if form == "Move" || form == "Copy" {
            (Reason::Operation, "non-unit pointer metadata")
        } else {
            (Reason::Encoding, "expected one LLBC variant")
        };
        for &(name, ref path, id) in &sites {
            let mut document = baseline.clone();
            let borrow = document.pointer(path).unwrap();
            let place = references(&borrow["place"]);
            let mut metadata = references(&borrow["ptr_metadata"]);
            match form {
                "Const+Move" => metadata["Move"] = place,
                "Const+Copy" => metadata["Copy"] = place,
                "empty" => metadata = json!({}),
                "array" => metadata = json!([]),
                "Move" => metadata = json!({"Move":place}),
                "Copy" => metadata = json!({"Copy":place}),
                _ => unreachable!(),
            }
            replace_type(&mut document, &format!("{path}/ptr_metadata"), metadata);
            operand_tag_refusal(
                &mut failures,
                &format!("{form}/{name}/{id}"),
                &document,
                &source,
                (reason, detail, name, id),
                (&before, &before_profile),
            );
        }
    }
    assert!(
        failures.is_empty(),
        "{} pointer metadata cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_operand_tags_pointer_metadata_requires_a_single_const() {
    pointer_metadata_cases(&["Const+Move", "Const+Copy", "empty", "array", "Move", "Copy"]);
}

// Record every table member's observed boundary before asserting. An admitted
// malformed tag must not disappear behind the same erased report/profile.
fn operand_tag_refusal(
    failures: &mut Vec<String>,
    label: &str,
    document: &Value,
    source: &str,
    expected: (Reason, &str, &str, u64),
    before: (&Value, &str),
) {
    let text = serde_json::to_string(document).unwrap();
    match inspect(LlbcDocument::try_from(text.as_str()).unwrap(), source) {
        Ok(context) => {
            let report_matches = serde_json::to_value(context.report()).unwrap() == *before.0;
            let profile_matches = context.lean_profile().is_ok_and(|value| value == before.1);
            failures.push(format!("{label}: admitted by public inspect; report parity={report_matches}, profile parity={profile_matches}"));
        }
        Err(error) => {
            if error.reason() != expected.0
                || error.detail() != expected.1
                || error.function() != Some(expected.2)
                || error.statement() != Some(expected.3)
            {
                failures.push(format!(
                    "{label}: expected {:?}/{} at {}/{}; got {error}",
                    expected.0, expected.1, expected.2, expected.3
                ));
            }
        }
    }
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_operand_tags_reflected_constants_require_single_nested_variants() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let index = function_index(&baseline, INDEX);
    let b = &function(&baseline, INDEX)["body"]["Structured"]["body"];
    let paths: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter(|path| {
            b.pointer(path).unwrap()["kind"]["Assign"][1]["Use"][0]
                .get("Const")
                .is_some()
        })
        .collect();
    assert_eq!(paths.len(), 2, "actual continuation_index constants");
    let unit_kind = fixture_value(&baseline, &|node| {
        node.get("Const")
            .is_some_and(|constant| constant["kind"] == json!({"Adt":[null,[]]}))
    })
    .unwrap()["Const"]["kind"]
        .clone();
    let boolean = fixture_value(&baseline, &|node| {
        node.get("Literal")
            .is_some_and(|literal| literal.get("Bool").is_some())
    })
    .unwrap()["Literal"]
        .clone();
    let signed = fixture_value(&baseline, &|node| {
        node.get("Scalar")
            .is_some_and(|scalar| scalar.get("Signed").is_some())
    })
    .unwrap()["Scalar"]
        .clone();
    let mut failures = Vec::new();
    for (ordinal, path) in paths.iter().enumerate() {
        let statement = b.pointer(path).unwrap();
        let id = statement["id"].as_u64().unwrap();
        let constant = &statement["kind"]["Assign"][1]["Use"][0]["Const"];
        assert_eq!(
            constant["kind"],
            json!({"Literal":{"Scalar":{"Unsigned":["Usize",ordinal.to_string()]}}})
        );
        assert_eq!(
            resolved(&baseline, &constant["ty"]),
            json!({"Literal":{"UInt":"Usize"}})
        );
        let root = format!(
            "/translated/fun_decls/{index}/body/Structured/body{path}/kind/Assign/1/Use/0/Const/kind"
        );
        for (suffix, alternative) in [
            ("", &unit_kind),
            ("/Literal", &boolean),
            ("/Literal/Scalar", &signed),
        ] {
            for ambiguous in [true, false] {
                let mut document = baseline.clone();
                let selected = format!("{root}{suffix}");
                let mut replacement = if ambiguous {
                    references(document.pointer(&selected).unwrap())
                } else {
                    json!({})
                };
                replacement
                    .as_object_mut()
                    .unwrap()
                    .extend(alternative.as_object().unwrap().clone());
                replace_type(&mut document, &selected, replacement);
                operand_tag_refusal(
                    &mut failures,
                    &format!("constant/{ordinal}/{suffix}/ambiguous={ambiguous}"),
                    &document,
                    &source,
                    if ambiguous {
                        (Reason::Encoding, "expected one LLBC variant", INDEX, id)
                    } else {
                        (
                            Reason::Operation,
                            "unreviewed reflected constant",
                            INDEX,
                            id,
                        )
                    },
                    (&before, &before_profile),
                );
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} reflected constant cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_operand_tags_aggregate_requires_a_single_adt_variant() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let index = function_index(&baseline, SELECTION);
    let b = &function(&baseline, SELECTION)["body"]["Structured"]["body"];
    let paths: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter(|path| {
            b.pointer(path).unwrap()["kind"]["Assign"][1]
                .get("Aggregate")
                .is_some()
        })
        .collect();
    assert_eq!(paths.len(), 1, "actual Selection::new aggregate");
    let path = &paths[0];
    let statement = b.pointer(path).unwrap();
    let id = statement["id"].as_u64().unwrap();
    let aggregate = &statement["kind"]["Assign"][1]["Aggregate"];
    assert_eq!(
        aggregate[0]["Adt"][0]["id"]["Adt"],
        path_type_index(&baseline, "vave::petri::Selection")
    );
    assert_eq!(aggregate[1].as_array().unwrap().len(), 2);
    let array = fixture_value(&baseline, &|node| {
        node.get("Aggregate")
            .and_then(Value::as_array)
            .is_some_and(|aggregate| aggregate[0].get("Array").is_some())
    })
    .unwrap()["Aggregate"][0]
        .clone();
    let selected = format!(
        "/translated/fun_decls/{index}/body/Structured/body{path}/kind/Assign/1/Aggregate/0"
    );
    let mut failures = Vec::new();
    for form in ["Adt+Array", "Array", "empty", "array"] {
        let mut document = baseline.clone();
        let replacement = match form {
            "Adt+Array" => {
                let mut value = references(document.pointer(&selected).unwrap());
                value["Array"] = array["Array"].clone();
                value
            }
            "Array" => array.clone(),
            "empty" => json!({}),
            "array" => json!([]),
            _ => unreachable!(),
        };
        replace_type(&mut document, &selected, replacement);
        operand_tag_refusal(
            &mut failures,
            form,
            &document,
            &source,
            if form == "Array" {
                (
                    Reason::Operation,
                    "unreviewed aggregate kind",
                    SELECTION,
                    id,
                )
            } else {
                (Reason::Encoding, "expected one LLBC variant", SELECTION, id)
            },
            (&before, &before_profile),
        );
    }
    assert!(
        failures.is_empty(),
        "{} aggregate cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_operand_tags_field_projection_requires_a_single_owner() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let index = function_index(&baseline, RUN);
    let b = &function(&baseline, RUN)["body"]["Structured"]["body"];
    let paths: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter(|path| {
            let statement = b.pointer(path).unwrap();
            statement["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"][1]["Field"]
                == json!([{"Tuple":2},0])
        })
        .collect();
    assert_eq!(
        paths.len(),
        1,
        "actual first returned-owner tuple projection"
    );
    let path = &paths[0];
    let id = b.pointer(path).unwrap()["id"].as_u64().unwrap();
    let selected = format!(
        "/translated/fun_decls/{index}/body/Structured/body{path}/kind/Assign/1/Use/0/Move/kind/Projection/1/Field/0"
    );
    let option = path_type_index(&baseline, "core::option::Option");
    let mut failures = Vec::new();
    for form in ["Tuple+Adt", "empty", "array"] {
        let mut document = baseline.clone();
        let replacement = match form {
            "Tuple+Adt" => json!({"Tuple":2,"Adt":[option,1]}),
            "empty" => json!({}),
            "array" => json!([]),
            _ => unreachable!(),
        };
        replace_type(&mut document, &selected, replacement);
        operand_tag_refusal(
            &mut failures,
            form,
            &document,
            &source,
            (Reason::Encoding, "expected one LLBC variant", RUN, id),
            (&before, &before_profile),
        );
    }
    assert!(
        failures.is_empty(),
        "{} field-owner cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_operand_tags_used_declarations_require_a_single_kind() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let mut failures = Vec::new();
    for (nominal, original_kind, alternative) in [
        ("vave::petri::Selection", "Struct", "Enum"),
        ("vave::petri::State", "Enum", "Struct"),
    ] {
        let index = path_type_index(&baseline, nominal);
        let selected = format!("/translated/type_decls/{index}/kind");
        let kind = baseline.pointer(&selected).unwrap();
        assert_eq!(kind.as_object().unwrap().len(), 1);
        assert!(kind[original_kind].as_array().is_some());
        let b = &function(&baseline, BODY)["body"]["Structured"]["body"];
        let paths: Vec<_> = normal_statement_paths(b)
            .into_iter()
            .filter(|path| {
                let statement = b.pointer(path).unwrap();
                if original_kind == "Struct" {
                    place_paths(statement).into_iter().any(|place| {
                        statement.pointer(&place).unwrap()["kind"]["Projection"][1]["Field"][0]
                            ["Adt"][0] == index
                    })
                } else {
                    statement["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["id"]["Adt"] == index
                }
            })
            .collect();
        assert_eq!(
            paths.len(),
            if original_kind == "Struct" { 2 } else { 4 },
            "actual {nominal} payload uses"
        );
        let id = b.pointer(&paths[0]).unwrap()["id"].as_u64().unwrap();
        for form in ["ambiguous", "empty", "array"] {
            let mut document = baseline.clone();
            let replacement = match form {
                "ambiguous" => {
                    let mut value = references(kind);
                    value[alternative] = json!([]);
                    value
                }
                "empty" => json!({}),
                "array" => json!([]),
                _ => unreachable!(),
            };
            replace_type(&mut document, &selected, replacement);
            operand_tag_refusal(
                &mut failures,
                &format!("{nominal}/{form}"),
                &document,
                &source,
                (Reason::Encoding, "expected one LLBC variant", BODY, id),
                (&before, &before_profile),
            );
        }
    }
    assert!(
        failures.is_empty(),
        "{} declaration-kind cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

fn layout_constructor_sites(document: &Value, caller: &str, nominal: &str) -> Vec<(String, u64)> {
    let nominal_id = path_type_index(document, nominal);
    let function_id = function_index(document, caller);
    let b = &function(document, caller)["body"]["Structured"]["body"];
    let sites: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let statement = b.pointer(&path).unwrap();
            (statement["kind"]["Assign"][1]["Aggregate"][0]["Adt"][0]["id"]["Adt"] == nominal_id)
                .then(|| {
                    (
                        format!("/translated/fun_decls/{function_id}/body/Structured/body{path}"),
                        statement["id"].as_u64().unwrap(),
                    )
                })
        })
        .collect();
    assert_eq!(
        sites.len(),
        if nominal == "vave::petri::State" {
            4
        } else {
            1
        },
        "actual {nominal} constructors"
    );
    sites
}

fn constructor_layout_mutant(
    document: &mut Value,
    case: &str,
) -> (Reason, &'static str, &'static str, u64) {
    if case == "Report commit/next_commit" {
        let sites = layout_constructor_sites(document, RUN, "vave::petri::Report");
        let index = path_type_index(document, "vave::petri::Report");
        let fields = &document["translated"]["type_decls"][index]["kind"]["Struct"];
        assert_eq!(
            fields
                .as_array()
                .unwrap()
                .iter()
                .map(|field| field["name"].as_str().unwrap())
                .collect::<Vec<_>>(),
            ["source", "commit", "next_commit", "state"]
        );
        assert_eq!(
            resolved(document, &fields[1]["ty"]),
            json!({"Literal":"Bool"})
        );
        assert_eq!(
            resolved(document, &fields[2]["ty"]),
            json!({"Literal":"Bool"})
        );
        let fields = &mut document["translated"]["type_decls"][index]["kind"]["Struct"];
        fields[1]["name"] = json!("next_commit");
        fields[2]["name"] = json!("commit");
        return (
            Reason::Type,
            "interpreted field identities differ",
            RUN,
            sites[0].1,
        );
    }
    if case == "Selection coherent index Bool" {
        let index = path_type_index(document, "vave::petri::Selection");
        let fields = &document["translated"]["type_decls"][index]["kind"]["Struct"];
        assert_eq!(fields[0]["name"], "index");
        assert_eq!(
            resolved(document, &fields[0]["ty"]),
            json!({"Literal":{"UInt":"Usize"}})
        );
        let boolean = boolean_type(document);
        let first_site = layout_projection_sites(document, BODY, "vave::petri::Selection")[0].2;
        let b = &function(document, SELECTION)["body"]["Structured"]["body"];
        let affected: Vec<_> = normal_statement_paths(b)
            .into_iter()
            .flat_map(|path| {
                let statement = b.pointer(&path).unwrap();
                place_paths(statement).into_iter().filter_map(move |place| {
                    (statement.pointer(&place).unwrap()["kind"] == json!({"Local":2}))
                        .then_some(format!("/body/Structured/body{path}{place}/ty"))
                })
            })
            .collect();
        assert_eq!(
            affected.len(),
            2,
            "actual index call destination and aggregate input"
        );
        replace_type(
            document,
            &format!("/translated/type_decls/{index}/kind/Struct/0/ty"),
            boolean.clone(),
        );
        replace_helper_type(
            document,
            "vav::vector::ViewApplication::index",
            "/signature/output",
            boolean.clone(),
        );
        replace_helper_local_type(document, SELECTION, 2, boolean.clone());
        for path in affected {
            replace_helper_type(document, SELECTION, &path, boolean.clone());
        }
        return (
            Reason::Type,
            "interpreted field types differ",
            BODY,
            first_site,
        );
    }
    let sites = layout_constructor_sites(document, BODY, "vave::petri::State");
    let index = path_type_index(document, "vave::petri::State");
    let variants = document["translated"]["type_decls"][index]["kind"]["Enum"]
        .as_array()
        .unwrap();
    assert_eq!(
        variants
            .iter()
            .map(|variant| (
                variant["id"].as_u64().unwrap(),
                variant["name"].as_str().unwrap()
            ))
            .collect::<Vec<_>>(),
        [
            (0, "NotSelected"),
            (1, "Stopped"),
            (2, "SelectionRefused"),
            (3, "Continued")
        ]
    );
    let fields = &variants[3]["fields"];
    assert_eq!(
        fields
            .as_array()
            .unwrap()
            .iter()
            .map(|field| field["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["selection", "first", "next", "tail"]
    );
    assert!(
        fields
            .as_array()
            .unwrap()
            .iter()
            .all(|field| field.get("id").is_none()),
        "field identities are array slots"
    );
    if case == "State duplicate Continued" {
        let mut duplicate = references(&variants[3]);
        duplicate["id"] = json!(4);
        duplicate["discriminant"]["Scalar"]["Signed"][1] = json!("4");
        document["translated"]["type_decls"][index]["kind"]["Enum"]
            .as_array_mut()
            .unwrap()
            .push(duplicate);
        let matches: Vec<_> = sites
            .iter()
            .filter(|(path, _)| {
                document.pointer(path).unwrap()["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] == 3
            })
            .collect();
        assert_eq!(matches.len(), 1, "actual Continued constructor");
        document.pointer_mut(&matches[0].0).unwrap()["kind"]["Assign"][1]["Aggregate"][0]["Adt"]
            [1] = json!(4);
        return (
            Reason::Type,
            "state variant identities differ",
            BODY,
            sites[0].1,
        );
    }
    let (left, right) = match case {
        "State selection/next" => (0, 2),
        "State first/tail" => (1, 3),
        _ => unreachable!(),
    };
    assert_eq!(
        resolved(document, &fields[left]["ty"]),
        resolved(document, &fields[right]["ty"]),
        "same-typed positional fields"
    );
    let left_name = fields[left]["name"].clone();
    let right_name = fields[right]["name"].clone();
    let fields = &mut document["translated"]["type_decls"][index]["kind"]["Enum"][3]["fields"];
    fields[left]["name"] = right_name;
    fields[right]["name"] = left_name;
    (
        Reason::Type,
        "interpreted field identities differ",
        BODY,
        sites[0].1,
    )
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_struct_layout_constructors_bind_ordered_field_identities() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let mut failures = Vec::new();
    for case in [
        "Report commit/next_commit",
        "State selection/next",
        "State first/tail",
        "State duplicate Continued",
        "Selection coherent index Bool",
    ] {
        let mut document = baseline.clone();
        let expected = constructor_layout_mutant(&mut document, case);
        operand_tag_refusal(
            &mut failures,
            case,
            &document,
            &source,
            expected,
            (&before, &before_profile),
        );
    }
    assert!(
        failures.is_empty(),
        "{} constructor layout cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

fn layout_projection_sites(
    document: &Value,
    caller: &str,
    nominal: &str,
) -> Vec<(String, String, u64)> {
    let index = path_type_index(document, nominal);
    let b = &function(document, caller)["body"]["Structured"]["body"];
    normal_statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let statement = b.pointer(&path).unwrap();
            let places: Vec<_> = place_paths(statement)
                .into_iter()
                .filter(|place| {
                    statement.pointer(place).unwrap()["kind"]["Projection"][1]["Field"][0]["Adt"][0]
                        == index
                })
                .collect();
            assert!(
                places.len() <= 1,
                "one direct {nominal} field at a selected statement"
            );
            places
                .into_iter()
                .next()
                .map(|place| (path, place, statement["id"].as_u64().unwrap()))
        })
        .collect()
}

fn duplicate_struct_projection(
    document: &mut Value,
    nominal: &str,
    caller: &str,
    field: &str,
) -> u64 {
    let index = path_type_index(document, nominal);
    let fields = document["translated"]["type_decls"][index]["kind"]["Struct"]
        .as_array()
        .unwrap();
    assert_eq!(
        fields
            .iter()
            .map(|field| field["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        if caller == CHOOSE {
            vec!["when_false", "when_true"]
        } else {
            vec!["source", "first_index", "first", "then"]
        }
    );
    assert!(fields.iter().all(|field| field.get("id").is_none()));
    let matching: Vec<_> = fields
        .iter()
        .enumerate()
        .filter(|(_, item)| item["name"] == field)
        .collect();
    assert_eq!(matching.len(), 1, "unique actual {nominal}.{field}");
    let original_slot = matching[0].0;
    let duplicate = references(matching[0].1);
    let new_slot = fields.len();
    let b = &function(document, caller)["body"]["Structured"]["body"];
    let sites = layout_projection_sites(document, caller, nominal);
    assert_eq!(
        sites.len(),
        if caller == CHOOSE { 2 } else { 5 },
        "actual {nominal} field projections"
    );
    assert_eq!(
        b.pointer(&sites[0].0)
            .unwrap()
            .pointer(&sites[0].1)
            .unwrap()["kind"]["Projection"][1]["Field"][1],
        0
    );
    let selected_sites: Vec<_> = sites
        .iter()
        .filter(|(path, place, _)| {
            b.pointer(path).unwrap().pointer(place).unwrap()["kind"]["Projection"][1]["Field"][1]
                == original_slot
        })
        .collect();
    assert_eq!(selected_sites.len(), 1, "unique actual {field} projection");
    let function_index = function_index(document, caller);
    let selected = format!(
        "/translated/fun_decls/{function_index}/body/Structured/body{}{}",
        selected_sites[0].0, selected_sites[0].1
    );
    let first_site = sites[0].2;
    assert_eq!(
        resolved(document, &duplicate["ty"]),
        resolved(document, &document.pointer(&selected).unwrap()["ty"])
    );
    document["translated"]["type_decls"][index]["kind"]["Struct"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    document.pointer_mut(&selected).unwrap()["kind"]["Projection"][1]["Field"][1] = json!(new_slot);
    first_site
}

#[test]
#[ignore = "requires fresh PETRI_FRAME_LLBC and PETRI_FRAME_SOURCE"]
fn test_struct_layout_distinct_fields_cannot_share_a_projection_name() {
    let (baseline, source) = fixture();
    let before = report(&baseline, &source);
    let before_profile = profile(&baseline, &source);
    let mut failures = Vec::new();
    for (nominal, caller, field) in [
        ("vave::petri::Choice", CHOOSE, "when_true"),
        ("vave::petri::Prepared", BODY, "then"),
    ] {
        let mut document = baseline.clone();
        let id = duplicate_struct_projection(&mut document, nominal, caller, field);
        operand_tag_refusal(
            &mut failures,
            &format!("{nominal} duplicate {field}/redirected slot"),
            &document,
            &source,
            (Reason::Place, "duplicate struct field name", caller, id),
            (&before, &before_profile),
        );
    }
    assert!(
        failures.is_empty(),
        "{} duplicate field cases differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
