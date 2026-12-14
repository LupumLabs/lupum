//! Fresh-fixture mutation helpers. None bypasses public admission.
use serde_json::{Map, Value, json};
use std::{collections::BTreeMap, env, fs};

pub(super) const BODY: &str = "vave::petri::Prepared::run_state";
pub(super) const RUN: &str = "vave::petri::Prepared::run";
pub(super) const SELECT: &str = "vave::petri::select";
pub(super) const CHOOSE: &str = "vave::petri::Choice::select";
pub(super) const EXECUTE: &str = "minerva::metis::petri::fusion::Execution::execute";
pub(super) const INDEX: &str = "vave::petri::continuation_index";
pub(super) const SELECTION: &str = "vave::petri::Selection::new";
pub(super) const VIEW_VALUE: &str = "vav::vector::ViewApplication::value";

pub(super) fn fixture() -> (Value, String) {
    let llbc =
        env::var_os("PETRI_FRAME_LLBC").expect("set PETRI_FRAME_LLBC to fresh production LLBC");
    let source =
        env::var_os("PETRI_FRAME_SOURCE").expect("set PETRI_FRAME_SOURCE to production petri.rs");
    let bytes = fs::read(llbc).expect("read fresh fixture");
    assert!(
        bytes.len() <= 16 * 1024 * 1024,
        "fixture already exceeds selected input cap"
    );
    let document = serde_json::from_slice(&bytes).expect("fixture is valid JSON");
    (
        document,
        fs::read_to_string(source).expect("read production source"),
    )
}

fn collect(value: &Value, pool: &mut BTreeMap<u64, Value>) {
    match value {
        Value::Object(object) => {
            if let Some(definition) = object.get("HashConsedValue") {
                let pair = definition.as_array().expect("interned definition pair");
                assert_eq!(pair.len(), 2);
                let id = pair[0].as_u64().expect("interned ID");
                assert!(
                    pool.insert(id, pair[1].clone()).is_none(),
                    "fixture has duplicate interned ID {id}"
                );
            }
            for child in object.values() {
                collect(child, pool);
            }
        }
        Value::Array(array) => {
            for child in array {
                collect(child, pool);
            }
        }
        _ => {}
    }
}

fn resolve_with<'a>(mut node: &'a Value, pool: &'a BTreeMap<u64, Value>) -> &'a Value {
    let mut seen = Vec::new();
    loop {
        let (id, next) = if let Some(pair) = node.get("HashConsedValue") {
            (pair[0].as_u64().expect("interned ID"), &pair[1])
        } else if let Some(id) = node.get("Deduplicated").and_then(Value::as_u64) {
            (id, pool.get(&id).expect("resolved fixture reference"))
        } else {
            return node;
        };
        assert!(!seen.contains(&id), "cyclic fixture reference {id}");
        seen.push(id);
        node = next;
    }
}

pub(super) fn resolved(document: &Value, node: &Value) -> Value {
    let mut pool = BTreeMap::new();
    collect(document, &mut pool);
    resolve_with(node, &pool).clone()
}

fn qualified_name(document: &Value, path: &Value, pool: &BTreeMap<u64, Value>) -> Option<String> {
    let mut names = Vec::new();
    for part in path.as_array()? {
        if let Some(ident) = part.get("Ident") {
            if ident[1].as_u64()? != 0 {
                return None;
            }
            names.push(ident[0].as_str()?.to_owned());
        } else {
            let implementation = part.get("Impl")?.get("Ty")?;
            let ty = resolve_with(implementation.get("skip_binder")?, pool);
            let id = ty.get("Adt")?.get("id")?.get("Adt")?.as_u64()?;
            let declarations = document["translated"]["type_decls"].as_array()?;
            let matching: Vec<_> = declarations
                .iter()
                .filter(|d| d["def_id"].as_u64() == Some(id))
                .collect();
            if matching.len() != 1 {
                return None;
            }
            names = qualified_name(document, &matching[0]["item_meta"]["name"], pool)?
                .split("::")
                .map(str::to_owned)
                .collect();
        }
    }
    Some(names.join("::"))
}

pub(super) fn function_index(document: &Value, name: &str) -> usize {
    let mut pool = BTreeMap::new();
    collect(document, &mut pool);
    let declarations = document["translated"]["fun_decls"]
        .as_array()
        .expect("function declarations");
    let matching: Vec<_> = declarations
        .iter()
        .enumerate()
        .filter_map(|(i, declaration)| {
            (qualified_name(document, &declaration["item_meta"]["name"], &pool).as_deref()
                == Some(name))
            .then_some(i)
        })
        .collect();
    assert_eq!(
        matching.len(),
        1,
        "expected one fixture function {name}; found {}",
        matching.len()
    );
    matching[0]
}

pub(super) fn function<'a>(document: &'a Value, name: &str) -> &'a Value {
    &document["translated"]["fun_decls"][function_index(document, name)]
}

pub(super) fn function_mut<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    let index = function_index(document, name);
    &mut document["translated"]["fun_decls"][index]
}

pub(super) fn function_id(document: &Value, name: &str) -> u64 {
    function(document, name)["def_id"]
        .as_u64()
        .expect("function ID")
}

/// Clones inserted nodes without introducing a second interned definition.
pub(super) fn references(value: &Value) -> Value {
    match value {
        Value::Object(object) => {
            if let Some(pair) = object.get("HashConsedValue") {
                assert_eq!(object.len(), 1);
                json!({"Deduplicated": pair[0]})
            } else {
                Value::Object(
                    object
                        .iter()
                        .map(|(key, child)| (key.clone(), references(child)))
                        .collect::<Map<_, _>>(),
                )
            }
        }
        Value::Array(array) => Value::Array(array.iter().map(references).collect()),
        value => value.clone(),
    }
}

/// Retype one selected annotation without turning the mutant into a dangling-
/// reference encoding test. Removed definitions move to an existing reference;
/// their values and all remaining annotation references stay unchanged.
pub(super) fn replace_type(document: &mut Value, path: &str, replacement: Value) {
    fn reference_paths(value: &Value, path: &str, id: u64, output: &mut Vec<String>) {
        match value {
            Value::Object(object) => {
                if object.get("Deduplicated").and_then(Value::as_u64) == Some(id) {
                    assert_eq!(object.len(), 1, "concrete interned reference");
                    output.push(path.to_owned());
                }
                for (key, child) in object {
                    reference_paths(child, &format!("{path}/{}", escaped(key)), id, output);
                }
            }
            Value::Array(array) => {
                for (index, child) in array.iter().enumerate() {
                    reference_paths(child, &format!("{path}/{index}"), id, output);
                }
            }
            _ => {}
        }
    }

    fn preserve(document: &mut Value, removed: &Value) {
        if let Some(pair) = removed.get("HashConsedValue") {
            let id = pair[0].as_u64().expect("removed interned ID");
            let mut paths = Vec::new();
            reference_paths(document, "", id, &mut paths);
            if let Some(path) = paths.first() {
                let selected = document.pointer_mut(path).expect("selected reference");
                assert_eq!(*selected, json!({"Deduplicated": id}));
                *selected = removed.clone();
            } else {
                // The outer type is unused; nested definitions can still be used.
                preserve(document, &pair[1]);
            }
        } else {
            match removed {
                Value::Object(object) => {
                    for child in object.values() {
                        preserve(document, child);
                    }
                }
                Value::Array(array) => {
                    for child in array {
                        preserve(document, child);
                    }
                }
                _ => {}
            }
        }
    }

    let selected = document
        .pointer_mut(path)
        .expect("selected type annotation");
    let removed = std::mem::replace(selected, replacement);
    preserve(document, &removed);
    let mut pool = BTreeMap::new();
    collect(document, &mut pool);
}

pub(super) fn is_statement(value: &Value) -> bool {
    value.get("kind").is_some() && value.get("comments_before").is_some()
}

pub(super) fn statements_mut(value: &mut Value, visitor: &mut impl FnMut(&mut Value)) {
    if is_statement(value) {
        visitor(value);
    }
    match value {
        Value::Object(object) => {
            for child in object.values_mut() {
                statements_mut(child, visitor);
            }
        }
        Value::Array(array) => {
            for child in array {
                statements_mut(child, visitor);
            }
        }
        _ => {}
    }
}

fn escaped(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

pub(super) fn statement_paths(value: &Value) -> Vec<String> {
    fn visit(value: &Value, path: &str, output: &mut Vec<String>) {
        if is_statement(value) {
            output.push(path.to_owned());
        }
        match value {
            Value::Object(object) => {
                for (key, child) in object {
                    visit(child, &format!("{path}/{}", escaped(key)), output);
                }
            }
            Value::Array(array) => {
                for (i, child) in array.iter().enumerate() {
                    visit(child, &format!("{path}/{i}"), output);
                }
            }
            _ => {}
        }
    }
    let mut output = Vec::new();
    visit(value, "", &mut output);
    output
}

pub(super) fn normal_statement_paths(block: &Value) -> Vec<String> {
    fn visit(block: &Value, prefix: &str, output: &mut Vec<String>) {
        for (i, statement) in block["statements"]
            .as_array()
            .expect("block statements")
            .iter()
            .enumerate()
        {
            let path = format!("{prefix}/statements/{i}");
            output.push(path.clone());
            if let Some(switch) = statement["kind"].get("Switch") {
                if let Some(branch) = switch.get("If") {
                    for j in [1, 2] {
                        visit(&branch[j], &format!("{path}/kind/Switch/If/{j}"), output);
                    }
                } else if let Some(branch) = switch.get("Match") {
                    for (j, pair) in branch[1]
                        .as_array()
                        .expect("match branches")
                        .iter()
                        .enumerate()
                    {
                        visit(
                            &pair[1],
                            &format!("{path}/kind/Switch/Match/1/{j}/1"),
                            output,
                        );
                    }
                    if !branch[2].is_null() {
                        visit(&branch[2], &format!("{path}/kind/Switch/Match/2"), output);
                    }
                } else {
                    panic!("unsupported fixture switch");
                }
            }
        }
    }
    let mut output = Vec::new();
    visit(block, "", &mut output);
    output
}

pub(super) fn unique_statement_path(block: &Value, predicate: impl Fn(&Value) -> bool) -> String {
    let paths: Vec<_> = statement_paths(block)
        .into_iter()
        .filter(|path| predicate(block.pointer(path).expect("statement path")))
        .collect();
    assert_eq!(
        paths.len(),
        1,
        "expected unique fixture statement; found {}",
        paths.len()
    );
    paths.into_iter().next().expect("one statement")
}

pub(super) fn statement_mut(block: &mut Value, predicate: impl Fn(&Value) -> bool) -> &mut Value {
    let path = unique_statement_path(block, predicate);
    block.pointer_mut(&path).expect("unique statement path")
}

pub(super) fn insert_before_unique(
    block: &mut Value,
    predicate: impl Fn(&Value) -> bool,
    inserted: Vec<Value>,
) {
    let path = unique_statement_path(block, predicate);
    let (parent, index) = path.rsplit_once('/').expect("statement array slot");
    let index: usize = index.parse().expect("statement index");
    let siblings = block
        .pointer_mut(parent)
        .and_then(Value::as_array_mut)
        .expect("statement siblings");
    assert!(index < siblings.len());
    siblings.splice(index..index, inserted);
}

pub(super) fn local_declaration_mut(function: &mut Value, slot: u64) -> &mut Value {
    let declarations = function["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .expect("local declarations");
    let matching: Vec<_> = declarations
        .iter()
        .enumerate()
        .filter_map(|(i, d)| (d["index"].as_u64() == Some(slot)).then_some(i))
        .collect();
    assert_eq!(matching.len(), 1, "unique declared local {slot}");
    &mut declarations[matching[0]]
}

pub(super) fn call_target(statement: &Value) -> Option<u64> {
    statement
        .pointer("/kind/Call/call/func/Regular/kind/Fun/Regular")
        .and_then(Value::as_u64)
}

/// Direct typed places of one statement, including nested projection bases.
/// Child statements have their own sites and are selected by normal traversal.
pub(super) fn place_paths(value: &Value) -> Vec<String> {
    fn visit(value: &Value, path: &str, output: &mut Vec<String>) {
        if !path.is_empty() && is_statement(value) {
            return;
        }
        if value.get("ty").is_some()
            && (value["kind"].get("Local").is_some() || value["kind"].get("Projection").is_some())
        {
            output.push(path.to_owned());
        }
        match value {
            Value::Object(object) => {
                for (key, child) in object {
                    visit(child, &format!("{path}/{}", escaped(key)), output);
                }
            }
            Value::Array(array) => {
                for (index, child) in array.iter().enumerate() {
                    visit(child, &format!("{path}/{index}"), output);
                }
            }
            _ => {}
        }
    }
    let mut output = Vec::new();
    visit(value, "", &mut output);
    output
}

pub(super) fn production_file_mut(document: &mut Value) -> &mut Value {
    let files = document["translated"]["files"]
        .as_array_mut()
        .expect("source files");
    let matching: Vec<_> = files
        .iter()
        .enumerate()
        .filter_map(|(index, file)| {
            (file["name"] == json!({"Local": "vave/src/petri.rs"})).then_some(index)
        })
        .collect();
    assert_eq!(matching.len(), 1, "unique production source binding");
    &mut files[matching[0]]
}
