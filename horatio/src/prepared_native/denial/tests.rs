use super::*;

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
                Value::Object(xs) => {
                    for value in xs.values_mut() {
                        expand(value, nodes, seen);
                    }
                }
                Value::Array(xs) => {
                    for value in xs {
                        expand(value, nodes, seen);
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

fn retained() -> Value {
    reconstructed(&serde_json::from_str(SELECTED).unwrap())
}

fn site<'a>(raw: &'a mut Value, function: usize, path: &str) -> &'a mut Value {
    fn descend<'a>(block: &'a mut Value, parts: &[&str]) -> &'a mut Value {
        let statement = &mut block["statements"][parts[0].parse::<usize>().unwrap()];
        if parts.len() == 1 {
            return statement;
        }
        let block = match parts[1] {
            "true" => &mut statement["kind"]["Switch"]["If"][1],
            "false" => &mut statement["kind"]["Switch"]["If"][2],
            branch => {
                let id = match branch {
                    "Continue" => 0,
                    "Break" => 1,
                    _ => panic!("test source branch"),
                };
                let branch = statement["kind"]["Switch"]["Match"][1]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|branch| branch[0] == json!([id]))
                    .unwrap();
                &mut branch[1]
            }
        };
        descend(block, &parts[2..])
    }
    descend(
        &mut raw["translated"]["fun_decls"][function]["body"]["Structured"]["body"],
        &path.split('/').collect::<Vec<_>>(),
    )
}

fn real_sources() -> Vec<(&'static str, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    SOURCE_PATHS
        .iter()
        .map(|path| (*path, std::fs::read_to_string(root.join(path)).unwrap()))
        .collect()
}

#[test]
#[ignore = "explicit pinned capture review; writes only a caller-selected scratch directory"]
fn capture_review_data() {
    let raw: Value = parse_exact(
        &std::fs::read_to_string(std::env::var("HORATIO_PREPARED_DENIAL_LLBC").unwrap()).unwrap(),
    )
    .unwrap();
    let destination =
        std::path::PathBuf::from(std::env::var("HORATIO_PREPARED_DENIAL_REVIEW_DIR").unwrap());
    let cuts = project(&raw).unwrap();
    let normalized = source::normalized(&raw).unwrap();
    let sources = real_sources()
        .into_iter()
        .map(|(path, text)| (path.to_owned(), Value::String(sha(text.as_bytes()))))
        .collect::<serde_json::Map<_, _>>();
    let bindings = json!({"format":FORMAT,"normalized_sha256":sha(serde_json::to_string(&normalized).unwrap().as_bytes()),"sources":sources});
    std::fs::write(
        destination.join("bindings.json"),
        serde_json::to_string_pretty(&bindings).unwrap() + "\n",
    )
    .unwrap();
    std::fs::write(
        destination.join("selected.json"),
        serde_json::to_string(&source::selected(&raw).unwrap()).unwrap() + "\n",
    )
    .unwrap();
    std::fs::write(
        destination.join("cuts.json"),
        serde_json::to_string_pretty(&cuts).unwrap() + "\n",
    )
    .unwrap();
}

#[test]
fn retained_actual_capture_decodes_all_eight_initialized_cuts() {
    let cuts = project(&retained()).unwrap();
    assert_eq!(cuts.len(), 8);
    assert_eq!(
        cuts.iter().map(|c| c.initialized.len()).collect::<Vec<_>>(),
        [0, 0, 1, 2, 3, 4, 2, 5]
    );
    let resource = cuts.iter().find(|c| c.phase == Phase::Resource).unwrap();
    assert_eq!(resource.initialized[2].root.local, 113);
    assert_eq!(
        resource.initialized[3].root,
        Root {
            local: 113,
            fields: vec![
                "Vec.element".into(),
                "Packet.view".into(),
                "State.prefix".into()
            ]
        }
    );
    assert_eq!(
        resource.cleanup,
        ["tuplePacketView", "tupleHistory", "trace", "statePrefix"]
    );
    assert_eq!(
        resource
            .source_drops
            .iter()
            .map(|root| root.local)
            .collect::<Vec<_>>(),
        [113, 72, 48]
    );
}

#[test]
fn copy_state_length_and_initializer_keep_the_actual_prefix_field_root() {
    let mut wrong_length = retained();
    let field = &mut site(&mut wrong_length, 13, "9")["kind"]["Assign"][1]["Ref"]["place"]["kind"]
        ["Projection"][1]["Field"][1];
    assert_eq!(*field, json!(2));
    *field = json!(1);
    assert!(project(&wrong_length).is_err());
    let mut wrong_initializer = retained();
    site(&mut wrong_initializer, 13, "57")["kind"]["Assign"][1]["Aggregate"][1]
        .as_array_mut()
        .unwrap()
        .swap(0, 2);
    assert!(project(&wrong_initializer).is_err());
}

#[test]
fn materialize_state_initializer_rejects_another_same_typed_scalar_field() {
    let mut raw = retained();
    let fields = site(&mut raw, 0, "79/Continue/63")["kind"]["Assign"][1]["Aggregate"][1]
        .as_array_mut()
        .unwrap();
    // Both source operands are u64, but key and allowance have distinct origins.
    fields.swap(0, 3);
    assert!(project(&raw).is_err());
}

#[test]
fn denial_payload_must_come_from_the_actual_break_variant() {
    let mut raw = retained();
    let variant = &mut site(&mut raw, 0, "25/Break/1")["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]
        ["Projection"][1]["Field"][0]["Adt"][1];
    assert_eq!(*variant, json!(1));
    *variant = json!(0);
    assert!(project(&raw).is_err());
}

#[test]
fn resource_denial_follows_the_real_history_move_into_tuple_operand() {
    let mut raw = retained();
    let value = &mut site(
        &mut raw,
        0,
        "79/Continue/86/Continue/45/false/14/Continue/28/Continue/32",
    )["kind"]["Assign"][1]["Use"][0];
    let moved = value["Move"].clone();
    assert_eq!(moved["kind"]["Local"], json!(87));
    *value = json!({"Copy":moved});
    assert!(project(&raw).is_err());
}

#[test]
fn packet_view_copy_and_packet_initializer_reject_another_root() {
    let mut raw = retained();
    let local = &mut site(
        &mut raw,
        0,
        "79/Continue/86/Continue/45/false/14/Continue/19",
    )["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Local"];
    assert_eq!(*local, json!(48));
    *local = json!(25);
    assert!(project(&raw).is_err());
    let mut raw = retained();
    site(
        &mut raw,
        0,
        "79/Continue/86/Continue/45/false/14/Continue/28/Continue/19",
    )["kind"]["Assign"][1]["Aggregate"][1]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert!(project(&raw).is_err());
}

#[test]
fn fault_branch_and_unknown_effects_are_not_accepted_by_shape() {
    let mut raw = retained();
    site(&mut raw, 0, "79/Continue/86/Continue/45")["kind"]["Switch"]["If"]
        .as_array_mut()
        .unwrap()
        .swap(1, 2);
    assert!(project(&raw).is_err());
    let mut raw = retained();
    site(&mut raw, 13, "40")["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] =
        json!(0);
    assert!(project(&raw).is_err());
    let mut raw = retained();
    site(&mut raw, 0, "0")["kind"] = json!({"Abort":"UndefinedBehavior"});
    assert!(project(&raw).is_err());
}

#[test]
fn returning_source_drop_operands_cover_the_initialized_moved_fields() {
    let mut raw = retained();
    let drop = site(
        &mut raw,
        0,
        "79/Continue/86/Continue/45/false/14/Continue/28/Continue/48/Break/13",
    );
    assert_eq!(drop["kind"]["Drop"]["place"]["kind"]["Local"], json!(113));
    drop["kind"] = json!("Nop");
    assert!(project(&raw).is_err());
    let mut raw = retained();
    site(
        &mut raw,
        0,
        "79/Continue/86/Continue/45/false/14/Continue/28/Continue/48/Break/13",
    )["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"]["Regular"] = json!(2);
    assert!(project(&raw).is_err());
}

#[test]
#[ignore = "requires fresh actual pinned LLBC via HORATIO_PREPARED_DENIAL_LLBC"]
fn actual_input_passes_source_profile_and_source_drift_controls() {
    let text =
        std::fs::read_to_string(std::env::var("HORATIO_PREPARED_DENIAL_LLBC").unwrap()).unwrap();
    let sources = real_sources();
    let bound = sources
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    let input = LlbcDocument::try_from(text.as_str()).unwrap();
    let audit = audit_prepared_denial(input, &bound).unwrap();
    assert_eq!(audit.document().as_str(), text);
    assert_eq!(audit.lean_program().unwrap(), audit.lean_program().unwrap());
    let mut changed = sources.clone();
    let prepared = &mut changed
        .iter_mut()
        .find(|(path, _)| *path == "affectio/src/desc/prepared.rs")
        .unwrap()
        .1;
    assert!(prepared.contains("key: state.key,"));
    *prepared = prepared.replace("key: state.key,", "key: state.allowance,");
    let changed = changed
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    assert!(audit_prepared_denial(input, &changed).is_err());
    let mut raw: Value = parse_exact(&text).unwrap();
    raw["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]["kind"] =
        json!("Nop");
    let changed = serde_json::to_string(&raw).unwrap();
    assert!(
        audit_prepared_denial(LlbcDocument::try_from(changed.as_str()).unwrap(), &bound).is_err()
    );
}
