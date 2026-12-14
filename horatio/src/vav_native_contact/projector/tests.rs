use super::*;
use std::sync::OnceLock;

fn fixture() -> Result<(Document<'static>, Vec<u8>, Value)> {
    static RAW: OnceLock<Value> = OnceLock::new();
    let raw = RAW.get_or_init(|| encoding::parse(super::super::tests::FROZEN).unwrap());
    let bytes = super::super::tests::FROZEN.as_bytes().to_vec();
    let pins = encoding::parse(bindings::PINS)?;
    Ok((Document::new(raw)?, bytes, pins))
}
#[test]
fn production_provenance_and_projection() -> Result<()> {
    let (document, _bytes, pins) = fixture()?;
    admission::check(
        &document,
        &pins,
        &super::super::tests::sources(),
        bindings::BASELINE_DESTINATION,
    )?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let projected = project(&functions, &pins["sources"], "production")?;
    assert!(projected.lean.contains(".drop 489"));
    assert!(projected.lean.contains(".assign 429"));
    assert!(projected.lean.contains(".switch 781"));
    Ok(())
}
#[test]
fn semantic_mutants_are_independently_redecoded() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let original = project(&functions, &pins["sources"], "production")?;
    for name in MUTANTS {
        let changed = project(&mutate(&functions, name)?, &pins["sources"], name)
            .map_err(|e| error(e.category, format!("mutant {name}: {}", e.context)))?;
        assert_ne!(
            changed.lean,
            original.lean.replace("production", name),
            "{name}"
        );
    }
    Ok(())
}
#[test]
fn late_overwrites_preserve_named_events_and_declared_destination_sorts() -> Result<()> {
    let (document, _, _) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    for (name, function_id, assigned, boundary) in [
        ("lateOwnedOk", 125, 1543, 1672),
        ("lateOwnedErr", 125, 1623, 1672),
        ("lateComposeReturn", 11, 1092, 1196),
        ("lateChargedReturn", 11, 1362, 1428),
        ("lateChargeOkStatus", 11, 1331, 1428),
        ("lateChargeErrStatus", 11, 1348, 1428),
        ("lateContinueMap", 0, 490, 839),
        ("lateBreakMap", 0, 490, 778),
        ("lateContinueAllowance", 0, 786, 839),
        ("lateBreakAllowance", 0, 786, 778),
    ] {
        let mut original = functions[&function_id].clone();
        let assignment = find_mut(&mut original, assigned)
            .ok_or_else(|| error(Category::Unsupported, "named assignment"))?
            .clone();
        let terminal = find_mut(&mut original, boundary)
            .ok_or_else(|| error(Category::Unsupported, "boundary"))?
            .clone();
        let mut changed = mutate(&functions, name)?;
        let function = changed
            .get_mut(&function_id)
            .ok_or_else(|| error(Category::Unsupported, "function"))?;
        assert_eq!(find_mut(function, assigned).unwrap(), &assignment, "{name}");
        assert_eq!(find_mut(function, boundary).unwrap(), &terminal, "{name}");
        let late = find_mut(function, 9001).unwrap();
        assert_eq!(
            late["kind"]["Assign"][0]["ty"], assignment["kind"]["Assign"][0]["ty"],
            "{name}"
        );
    }
    Ok(())
}
#[test]
fn complete_drop_unwind_nodes_are_retained() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let projected = project(&functions, &pins["sources"], "production")?;
    for (function, statement) in [(0, 489), (0, 982), (125, 1667), (11, 1188), (11, 1420)] {
        let source = find_mut(
            functions
                .get_mut(&function)
                .ok_or_else(|| error(Category::Unsupported, "function"))?,
            statement,
        )
        .ok_or_else(|| error(Category::Unsupported, "drop statement"))?;
        assert!(projected.lean.contains(&quote(&json(source)?)));
        assert!(source["kind"]["Drop"]["on_unwind"].is_object());
    }
    Ok(())
}
#[test]
fn selector_controls_preserve_complete_declared_sort() -> Result<()> {
    let (document, _, _) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    for (name, id, statement) in [
        ("wrongAdapterSelector", 0, 781),
        ("wrongComposeSelector", 11, 1199),
        ("wrongChargeSelector", 11, 1354),
        ("wrongOwnedSelector", 125, 1647),
    ] {
        let mut original = functions[&id].clone();
        let expected =
            find_mut(&mut original, statement).unwrap()["kind"]["Switch"]["Match"][0]["ty"].clone();
        let mut changed = mutate(&functions, name)?;
        let actual = find_mut(changed.get_mut(&id).unwrap(), statement).unwrap()["kind"]["Switch"]
            ["Match"][0]["ty"]
            .clone();
        assert_eq!(expected, actual, "{name}");
    }
    Ok(())
}
#[test]
fn duplicate_statement_in_unwind_is_rejected() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let function = functions
        .get_mut(&0)
        .ok_or_else(|| error(Category::Unsupported, "caller"))?;
    let unwind = &mut find_mut(function, 489)
        .ok_or_else(|| error(Category::Unsupported, "drop"))?["kind"]["Drop"]["on_unwind"]["statements"];
    let duplicate = unwind[0].clone();
    unwind
        .as_array_mut()
        .ok_or_else(|| error(Category::Unsupported, "unwind"))?
        .push(duplicate);
    let rejected = project(&functions, &pins["sources"], "duplicate")
        .err()
        .ok_or_else(|| error(Category::Unsupported, "duplicate accepted"))?;
    assert_eq!(rejected.category, Category::Unsupported);
    assert!(rejected.context.contains("duplicate statement 429"));
    Ok(())
}
#[test]
fn duplicate_variant_is_rejected() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let function = functions
        .get_mut(&0)
        .ok_or_else(|| error(Category::Unsupported, "caller"))?;
    let arms = find_mut(function, 781).ok_or_else(|| error(Category::Unsupported, "match"))?["kind"]["Switch"]["Match"][1]
            .as_array_mut().ok_or_else(|| error(Category::Unsupported, "arms"))?;
    arms[1][0][0] = 0.into();
    assert_eq!(
        project(&functions, &pins["sources"], "duplicate")
            .err()
            .ok_or_else(|| error(Category::Unsupported, "variant accepted"))?
            .category,
        Category::Unsupported
    );
    Ok(())
}
#[test]
fn branch_product_is_bounded() {
    let arm = serde_json::json!({"statements":[]});
    let statement = serde_json::json!({"id":1,"kind":{"Switch":{"Match":[null,[[[0],arm.clone()],[[1],arm]],null]}}});
    let block = serde_json::json!({"statements":vec![statement;7]});
    assert_eq!(
        branch_bound(&block, 0).unwrap_err().category,
        Category::Limit
    );
}
#[test]
fn truncated_type_record_is_contextually_rejected() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut raw = document.raw.clone();
    raw["translated"]["type_decls"]
        .as_array_mut()
        .ok_or_else(|| error(Reason::Unsupported, "type declarations"))?
        .truncate(20);
    let rejected = admission::check(
        &Document::new(&raw)?,
        &pins,
        &super::super::tests::sources(),
        bindings::BASELINE_DESTINATION,
    )
    .unwrap_err();
    assert_eq!(rejected.reason(), Reason::Provenance);
    Ok(())
}

#[test]
fn source_binding_mismatch_is_provenance_rejected() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut sources = super::super::tests::sources();
    sources[0].contents = "changed";
    assert_eq!(
        admission::check(&document, &pins, &sources, bindings::BASELINE_DESTINATION)
            .unwrap_err()
            .reason(),
        Reason::Provenance
    );
    Ok(())
}

#[test]
fn tuple_projection_retains_arity() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let original = project(&functions, &pins["sources"], "production")?;
    let changed = project(
        &mutate(&functions, "changedTupleArity")?,
        &pins["sources"],
        "changed",
    )?;
    assert!(original.lean.contains(".tuple 2 1"));
    assert!(changed.lean.contains(".tuple 3 1"));
    Ok(())
}
#[test]
fn prepared_collection_rejects_duplicate_names() {
    assert_eq!(
        PreparedArtifacts::new(vec![
            ("Artifact.lean".into(), "x".into()),
            ("Artifact.lean".into(), "y".into())
        ])
        .unwrap_err()
        .reason(),
        Reason::Unsupported
    );
}

#[test]
fn duplicate_json_key_rejected() {
    assert!(encoding::parse(r#"{"x":1,"x":2}"#).is_err());
}
#[test]
fn oversized_input_rejected() {
    assert_eq!(
        encoding::parse(&" ".repeat(MAX_LLBC_BYTES + 1))
            .unwrap_err()
            .category,
        Category::Limit
    );
}
#[test]
fn nonadministrative_change_is_provenance_rejected() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut raw = document.raw.clone();
    raw["translated"]["options"]["no_code_duplication"] = true.into();
    assert_eq!(
        admission::check(
            &Document::new(&raw)?,
            &pins,
            &super::super::tests::sources(),
            bindings::BASELINE_DESTINATION
        )
        .unwrap_err()
        .reason(),
        Reason::Provenance
    );
    Ok(())
}

#[test]
fn nested_unreviewed_payload_is_borrowed_and_provenance_refused() -> Result<()> {
    let (baseline, _, pins) = fixture()?;
    let mut raw = baseline.raw.clone();
    let mut payload = Value::String("x".repeat(64 * 1024));
    for _ in 0..96 {
        payload = Value::Array(vec![payload]);
    }
    raw["unreviewed_nested_payload"] = payload;
    let document = Document::new(&raw)?;
    assert!(std::ptr::eq(document.raw, &raw));
    let text = json(&raw)?;
    assert!(text.len() < MAX_LLBC_BYTES);
    let rejected = admission::check(
        &document,
        &pins,
        &super::super::tests::sources(),
        bindings::BASELINE_DESTINATION,
    )
    .unwrap_err();
    assert_eq!(rejected.reason(), Reason::Provenance);
    assert_eq!(rejected.detail(), "complete normalized document differs");
    assert_eq!(
        inspect(
            LlbcDocument::try_from(text.as_str()).unwrap(),
            &super::super::tests::sources(),
            bindings::BASELINE_DESTINATION,
        )
        .unwrap_err()
        .reason(),
        Reason::Provenance
    );
    Ok(())
}

#[test]
fn interner_collection_borrows_overlapping_payloads_and_visits_each_node_once() -> Result<()> {
    let (baseline, _, _) = fixture()?;
    let mut raw = baseline.raw.clone();
    let first_id = baseline.interned.keys().next_back().copied().unwrap() + 1;
    let mut payload = Value::String("x".repeat(64 * 1024));
    for id in first_id..first_id + 24 {
        payload = serde_json::json!({"HashConsedValue":[id,payload]});
    }
    raw["unreviewed_interned_payload"] = payload;
    let mut document = Document {
        raw: &raw,
        interned: BTreeMap::new(),
    };
    let mut visited = 0;
    document.collect(&raw, 0, &mut visited)?;

    let mut pending = vec![&raw];
    let mut expected = 0;
    while let Some(node) = pending.pop() {
        expected += 1;
        match node {
            Value::Object(fields) => pending.extend(fields.values()),
            Value::Array(values) => pending.extend(values),
            _ => {}
        }
    }
    assert_eq!(visited, expected);
    assert_eq!(document.interned.len(), baseline.interned.len() + 24);
    let mut node = &raw["unreviewed_interned_payload"];
    for id in (first_id..first_id + 24).rev() {
        let child = &node["HashConsedValue"][1];
        assert!(std::ptr::eq(document.interned[&id], child));
        node = child;
    }
    assert_eq!(node.as_str().unwrap().len(), 64 * 1024);
    Ok(())
}

#[test]
fn projected_destination_is_unsupported() -> Result<()> {
    let (document, _, _) = fixture()?;
    let function = document.function(0)?;
    let decoder = Decoder::new(&function)?;
    let root = &function["body"]["Structured"]["body"]["statements"][49]["kind"]["Loop"];
    let mut changed = root.clone();
    let statement =
        find_mut(&mut changed, 490).ok_or_else(|| error(Category::Unsupported, "statement"))?;
    let old = statement["kind"]["Assign"][0].clone();
    statement["kind"]["Assign"][0] = serde_json::json!({"kind":{"Projection":[old,{"Field":[{"Adt":[3,null]},2]}]},"ty":old["ty"]});
    assert_eq!(
        Decoder {
            count: 0,
            ..decoder
        }
        .block(&changed, 0)
        .unwrap_err()
        .category,
        Category::Unsupported
    );
    Ok(())
}
#[test]
fn unsupported_normal_statement_is_rejected() -> Result<()> {
    let (document, _, _) = fixture()?;
    let function = document.function(0)?;
    let mut root = function["body"]["Structured"]["body"]["statements"][49]["kind"]["Loop"].clone();
    find_mut(&mut root, 786).ok_or_else(|| error(Category::Unsupported, "statement"))?["kind"] =
        serde_json::json!({"Assume":true});
    assert_eq!(
        Decoder::new(&function)?
            .block(&root, 0)
            .unwrap_err()
            .category,
        Category::Unsupported
    );
    Ok(())
}

#[test]
fn sub_panic_is_retained_without_accepting_other_arithmetic() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let mut functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    assert!(
        project(&functions, &pins["sources"], "production")?
            .lean
            .contains(".subPanic")
    );
    find_mut(functions.get_mut(&0).unwrap(), 910).unwrap()["kind"]["Assign"][1]["BinaryOp"][0] =
        serde_json::json!({"Add":"Panic"});
    assert_eq!(
        project(&functions, &pins["sources"], "unsupported")
            .err()
            .unwrap()
            .category,
        Category::Unsupported
    );
    Ok(())
}

#[test]
fn compact_reconstruction_preserves_every_decoded_field() -> Result<()> {
    let (document, _, pins) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let production = project(&functions, &pins["sources"], "production")?;
    for name in MUTANTS {
        let decoded = project(&mutate(&functions, name)?, &pins["sources"], name)?;
        let compact = decoded.compact_against(&production, name)?;
        let mut reconstructed = production.fields.clone();
        for (field, original) in reconstructed.iter_mut().zip(&decoded.fields) {
            if field.1 != original.1 {
                assert!(
                    compact.contains(&format!(" {} := {}", original.0, original.1)),
                    "{name}:{}",
                    original.0
                );
                field.1.clone_from(&original.1);
            }
        }
        assert_eq!(reconstructed, decoded.fields, "{name}");
        assert_eq!(decoded.evidence["parent"], mutate(&functions, name)?[&0]);
    }
    // Header/source/suffix fields use the same mechanical selection as bodies.
    for index in 0..production.fields.len() {
        let mut changed = project(&functions, &pins["sources"], "changed")?;
        changed.fields[index].1.push_str("--changed");
        let compact = changed.compact_against(&production, "changed")?;
        assert!(compact.contains(&format!(
            " {} := {}",
            changed.fields[index].0, changed.fields[index].1
        )));
    }
    Ok(())
}

#[test]
#[ignore = "requires an explicit external output directory for kernel reconstruction inputs"]
fn emit_complete_reconstruction_kernel_controls() -> Result<()> {
    let destination = std::env::var("HORATIO_VAV_NATIVE_CONTACT_RECONSTRUCTION_DIR")
        .expect("external output directory");
    let (document, _, pins) = fixture()?;
    let functions = FUNCTIONS
        .iter()
        .map(|i| Ok((*i, document.function(*i)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut lean =
        String::from("import Vav.NativeContact.Artifact\n\nnamespace Vav.NativeContact\n\n");
    for name in [
        "wrongAdvanceAllowance",
        "lateChargedReturn",
        "lateOwnedErr",
        "projectedSuffixDrop",
        "lateContinueMap",
    ] {
        let decoded = project(
            &mutate(&functions, name)?,
            &pins["sources"],
            &format!("{name}Full"),
        )?;
        lean.push_str(&decoded.lean);
        lean.push_str(&format!(
            "\ntheorem {name}_reconstruction : {name} = {name}Full := by rfl\n\n"
        ));
        for export in [format!("{name}Full"), format!("{name}_reconstruction")] {
            lean.push_str(&data_guard(&export));
        }
    }
    lean.push_str("end Vav.NativeContact\n");
    std::fs::create_dir_all(&destination).expect("external fixture directory");
    std::fs::write(
        std::path::Path::new(&destination).join("CompactReconstruction.lean"),
        lean,
    )
    .expect("external fixture output");
    Ok(())
}
