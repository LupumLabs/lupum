use super::*;

fn retained() -> Value {
    reconstructed(&serde_json::from_str(SELECTED).unwrap())
}

fn projected(raw: &Value) -> Result<Program, Refusal> {
    let doc = Document::new(raw)?;
    project_commit(&doc, doc.find_function("affectio::desc::prepared::commit")?)
}

fn control(raw: &Value) -> Result<(), Refusal> {
    let doc = Document::new(raw)?;
    let mut count = 0;
    for name in [
        "affectio::desc::prepared::commit",
        "vave::continuation::protected::invoke",
    ] {
        scan_control(
            &doc,
            doc.body(doc.find_function(name)?)?,
            name,
            0,
            &mut count,
        )?;
    }
    Ok(())
}

fn commit_statements(raw: &mut Value) -> &mut Vec<Value> {
    raw["translated"]["fun_decls"][4]["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn reconstructed(snapshot: &Value) -> Value {
    fn expand(value: &mut Value, nodes: &[Value], seen: &mut BTreeSet<usize>) {
        if let Some(id) = value.get("Deduplicated").and_then(Value::as_u64) {
            let id = id as usize;
            if seen.insert(id) {
                let mut payload = nodes[id].clone();
                expand(&mut payload, nodes, seen);
                *value = json!({"HashConsedValue":[id,payload]});
            }
        } else {
            match value {
                Value::Object(fields) => {
                    for child in fields.values_mut() {
                        expand(child, nodes, seen)
                    }
                }
                Value::Array(fields) => {
                    for child in fields {
                        expand(child, nodes, seen)
                    }
                }
                _ => {}
            }
        }
    }
    let mut raw = snapshot["document"].clone();
    expand(
        &mut raw,
        array(&snapshot["nodes"]).unwrap(),
        &mut BTreeSet::new(),
    );
    raw
}

// Keep actual records/branches multiline; only short scalar leaf records are inline.
fn readable_json(value: &Value, indent: usize) -> String {
    fn depth(value: &Value) -> usize {
        match value {
            Value::Array(xs) => 1 + xs.iter().map(depth).max().unwrap_or(0),
            Value::Object(xs) => 1 + xs.values().map(depth).max().unwrap_or(0),
            _ => 0,
        }
    }
    let compact = serde_json::to_string(value).unwrap();
    if compact.len() <= 100 && depth(value) <= 2 {
        return compact;
    }
    let padding = " ".repeat(indent);
    let child = " ".repeat(indent + 2);
    match value {
        Value::Array(xs) => format!(
            "[\n{}\n{padding}]",
            xs.iter()
                .map(|value| format!("{child}{}", readable_json(value, indent + 2)))
                .collect::<Vec<_>>()
                .join(",\n")
        ),
        Value::Object(xs) => format!(
            "{{\n{}\n{padding}}}",
            xs.iter()
                .map(|(key, value)| format!(
                    "{child}{}: {}",
                    serde_json::to_string(key).unwrap(),
                    readable_json(value, indent + 2)
                ))
                .collect::<Vec<_>>()
                .join(",\n")
        ),
        _ => compact,
    }
}

#[test]
#[ignore = "explicit pinned capture review only; writes private review data, never adopted expectations"]
fn capture_review_data() {
    let input = std::env::var("HORATIO_PREPARED_COMMIT_LLBC").expect("native LLBC path");
    let source_root =
        std::env::var("HORATIO_PREPARED_COMMIT_SOURCE_ROOT").expect("actual source root");
    let destination =
        std::env::var("HORATIO_PREPARED_COMMIT_REVIEW_DIR").expect("private review directory");
    let raw: Value = parse_exact(&std::fs::read_to_string(&input).unwrap()).unwrap();
    let normalized = normalized(&raw).unwrap();
    let mut sources = serde_json::Map::new();
    for path in SOURCE_PATHS {
        let text = std::fs::read_to_string(std::path::Path::new(&source_root).join(path)).unwrap();
        sources.insert((*path).into(), sha(text.as_bytes()).into());
    }
    let bindings = json!({"format":FORMAT,"normalized_sha256":sha(serde_json::to_string(&normalized).unwrap().as_bytes()),"sources":sources});
    let selected = selected_source(&raw).unwrap();
    let doc = Document::new(&raw).unwrap();
    let program = project_commit(
        &doc,
        doc.find_function("affectio::desc::prepared::commit")
            .unwrap(),
    )
    .unwrap();
    let caller = project_caller(
        &doc,
        doc.find_function("vave::continuation::protected::invoke")
            .unwrap(),
    )
    .unwrap();
    std::fs::write(
        std::path::Path::new(&destination).join("bindings.json"),
        serde_json::to_string_pretty(&bindings).unwrap() + "\n",
    )
    .unwrap();
    std::fs::write(
        std::path::Path::new(&destination).join("selected.json"),
        readable_json(&selected, 0) + "\n",
    )
    .unwrap();
    std::fs::write(
        std::path::Path::new(&destination).join("program.json"),
        serde_json::to_string_pretty(&json!({"program":program,"caller":caller})).unwrap() + "\n",
    )
    .unwrap();
}

#[test]
fn retained_projection_has_real_ordered_custody_and_denial_origins() {
    let snapshot: Value = serde_json::from_str(SELECTED).unwrap();
    let raw = reconstructed(&snapshot);
    let doc = Document::new(&raw).unwrap();
    let program = project_commit(
        &doc,
        doc.find_function("affectio::desc::prepared::commit")
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        program.operations,
        vec![
            Operation::LeaseWrite {
                table: Origin::StoreLeases,
                key: Origin::RenewedKey,
                value: Origin::RenewedLease
            },
            Operation::StateReplace {
                table: Origin::StoreResources,
                key: Origin::RenewedKey,
                incoming: Origin::CandidateState,
                displaced: Origin::DisplacedState
            },
            Operation::TraceReplace {
                previous: Origin::StoreTrace,
                incoming: Origin::CandidateTrace,
                displaced: Origin::DisplacedTrace
            }
        ]
    );
    assert_eq!(program.resource_guard, Origin::CandidateResource);
    assert_eq!(program.some_resource.owner, Some(Origin::Renewed));
    assert_eq!(program.no_resource.owner, None);
    for receipt in [&program.some_resource, &program.no_resource] {
        assert_eq!(receipt.outcome, Origin::CandidateOutcome);
        assert_eq!(receipt.retired_state, Origin::DisplacedState);
        assert_eq!(receipt.retired_trace, Origin::DisplacedTrace);
    }
    let caller = project_caller(
        &doc,
        doc.find_function("vave::continuation::protected::invoke")
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        caller.prepare_arguments,
        vec![
            CallerOrigin::Store,
            CallerOrigin::SourceProgram,
            CallerOrigin::Owner,
            CallerOrigin::EmptyEnvironment,
            CallerOrigin::Limits
        ]
    );
    assert_eq!(caller.commit_argument, CallerOrigin::PreparedSuccess);
    assert_eq!(caller.returned_receipt, CallerOrigin::CommittedReceipt);
    assert_eq!(caller.propagated_error, CallerOrigin::PrepareError);
    control(&raw).unwrap();
}

#[test]
fn replacement_key_is_the_actual_renewed_key_not_its_same_typed_lease() {
    let mut raw = retained();
    let expected = projected(&raw).unwrap();
    // Actual local16 is copied from Handle.key immediately before resource indexing.
    let field = &mut commit_statements(&mut raw)[37]["kind"]["Assign"][1]["Use"][0]["Copy"]["kind"]
        ["Projection"][1]["Field"][1];
    assert_eq!(*field, json!(1));
    *field = json!(2);
    let changed = projected(&raw).unwrap();
    assert_ne!(changed, expected);
    assert!(matches!(
        changed.operations[1],
        Operation::StateReplace {
            key: Origin::RenewedLease,
            ..
        }
    ));
}

#[test]
fn omitted_lease_write_and_reordered_replacements_change_the_program() {
    let raw = retained();
    let expected = projected(&raw).unwrap();
    let mut omitted = raw.clone();
    assert!(
        commit_statements(&mut omitted)[27]["kind"]["Assign"][0]["kind"]
            .get("Projection")
            .is_some()
    );
    commit_statements(&mut omitted).remove(27);
    assert_ne!(projected(&omitted).unwrap(), expected);
    let mut reordered = raw;
    let statements = commit_statements(&mut reordered);
    // Keep the real lease value/index locals alive, but delay its actual write.
    let write = statements.remove(27);
    statements.insert(46, write);
    let changed = projected(&reordered).unwrap();
    assert_ne!(changed, expected);
    assert!(matches!(
        changed.operations[0],
        Operation::StateReplace { .. }
    ));
}

#[test]
fn owner_arm_inversion_is_visible_and_drop_flag_cannot_replace_resource_guard() {
    let raw = retained();
    let expected = projected(&raw).unwrap();
    let mut inverted = raw.clone();
    let branches = commit_statements(&mut inverted)[68]["kind"]["Switch"]["If"]
        .as_array_mut()
        .unwrap();
    branches.swap(1, 2);
    let changed = projected(&inverted).unwrap();
    assert_ne!(changed, expected);
    assert_eq!(changed.some_resource.owner, None);
    let mut redirected = raw;
    let guard = &mut commit_statements(&mut redirected)[68]["kind"]["Switch"]["If"][0];
    assert_eq!(guard["Move"]["kind"]["Local"], json!(23));
    let mut flag = guard["Move"].clone();
    flag["kind"]["Local"] = json!(30);
    *guard = json!({"Copy":flag});
    assert!(projected(&redirected).is_err());
}

#[test]
fn lost_retired_trace_and_owned_copy_are_not_hidden_by_payload_type() {
    let raw = retained();
    let expected = projected(&raw).unwrap();
    let mut lost = raw.clone();
    let trace =
        &mut commit_statements(&mut lost)[78]["kind"]["Assign"][1]["Aggregate"][1][3]["Move"];
    assert_eq!(trace["kind"]["Local"], json!(29));
    trace["kind"]["Local"] = json!(21);
    let changed = projected(&lost).unwrap();
    assert_ne!(changed, expected);
    assert_eq!(changed.some_resource.retired_trace, Origin::CandidateTrace);
    let mut copied = raw;
    let trace = &mut commit_statements(&mut copied)[78]["kind"]["Assign"][1]["Aggregate"][1][3];
    *trace = json!({"Copy":trace["Move"].clone()});
    assert!(projected(&copied).is_err());
}

#[test]
fn extra_opaque_call_and_changed_abnormal_cleanup_are_rejected() {
    let mut raw = retained();
    let call = &mut commit_statements(&mut raw)[46]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]
        ["Fun"]["Regular"];
    assert_eq!(*call, json!(12));
    *call = json!(22);
    assert!(control(&raw).is_err());
    let mut raw = retained();
    let unwind = &mut commit_statements(&mut raw)[24]["kind"]["Call"]["on_unwind"]["statements"];
    assert!(unwind.as_array().unwrap().len() > 1);
    unwind[0]["kind"] = json!({"Abort":"UnreviewedAllocation"});
    assert!(control(&raw).is_err());
}

#[test]
fn actual_caller_denial_and_return_cannot_be_rebound() {
    let mut raw = retained();
    let body = &mut raw["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"];
    let factory = &mut body[27]["kind"]["Call"]["call"]["args"];
    assert_eq!(factory.as_array().unwrap().len(), 5);
    factory.as_array_mut().unwrap().swap(1, 2);
    let doc = Document::new(&raw).unwrap();
    let caller = project_caller(&doc, 0).unwrap();
    assert_ne!(
        caller.prepare_arguments,
        vec![
            CallerOrigin::Store,
            CallerOrigin::SourceProgram,
            CallerOrigin::Owner,
            CallerOrigin::EmptyEnvironment,
            CallerOrigin::Limits
        ]
    );
    let mut raw = retained();
    let branches = &mut raw["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
        [35]["kind"]["Switch"]["Match"][1];
    branches.as_array_mut().unwrap().remove(1);
    let doc = Document::new(&raw).unwrap();
    assert!(project_caller(&doc, 0).is_err());
}

#[test]
fn duplicate_or_dangling_typed_nodes_are_rejected() {
    let mut raw = retained();
    raw["translated"]["fun_decls"][4]["signature"]["output"] = json!({"Deduplicated":99999999});
    let doc = Document::new(&raw).unwrap();
    assert!(
        doc.resolve(&raw["translated"]["fun_decls"][4]["signature"]["output"])
            .is_err()
    );
    let mut raw = retained();
    raw["duplicate"] =
        json!([{"HashConsedValue":[99999999,"Bool"]},{"HashConsedValue":[99999999,"Bool"]}]);
    assert!(Document::new(&raw).is_err());
}

#[test]
#[ignore = "requires the complete actual pinned compiler input and its exact source root"]
fn actual_input_passes_source_and_control_profile() {
    let path = std::env::var("HORATIO_PREPARED_COMMIT_LLBC").expect("native LLBC path");
    let root = std::env::var("HORATIO_PREPARED_COMMIT_SOURCE_ROOT").expect("actual source root");
    let bytes = std::fs::read_to_string(path).unwrap();
    let texts = SOURCE_PATHS
        .iter()
        .map(|path| std::fs::read_to_string(std::path::Path::new(&root).join(path)).unwrap())
        .collect::<Vec<_>>();
    let sources = SOURCE_PATHS
        .iter()
        .zip(&texts)
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    let audit =
        audit_prepared_commit(LlbcDocument::try_from(bytes.as_str()).unwrap(), &sources).unwrap();
    assert!(
        audit
            .report_json()
            .unwrap()
            .contains("prepared-commit-source/v1")
    );
    assert!(
        audit
            .lean_program()
            .unwrap()
            .contains("namespace Desc.PreparedCommitProgram")
    );
    let mut changed = texts.clone();
    changed[0].push_str("\n// source corruption\n");
    let changed_sources = SOURCE_PATHS
        .iter()
        .zip(&changed)
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    assert!(
        audit_prepared_commit(
            LlbcDocument::try_from(bytes.as_str()).unwrap(),
            &changed_sources
        )
        .is_err()
    );
    let mut duplicate = sources.clone();
    duplicate[0] = duplicate[1];
    assert!(
        audit_prepared_commit(LlbcDocument::try_from(bytes.as_str()).unwrap(), &duplicate).is_err()
    );
    let mut raw = parse_exact(&bytes).unwrap();
    raw["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .reverse();
    raw["translated"]["options"]["dest_file"] = "different-output-location".into();
    let reordered = serde_json::to_string(&raw).unwrap();
    let same = audit_prepared_commit(
        LlbcDocument::try_from(reordered.as_str()).unwrap(),
        &sources,
    )
    .unwrap();
    assert_eq!(same.lean_program().unwrap(), audit.lean_program().unwrap());
    commit_statements(&mut raw)[68]["kind"]["Switch"]["If"][0]["Move"]["kind"]["Local"] = json!(30);
    let corrupted = serde_json::to_string(&raw).unwrap();
    assert!(
        audit_prepared_commit(
            LlbcDocument::try_from(corrupted.as_str()).unwrap(),
            &sources
        )
        .is_err()
    );
}
