//! Closed-admission controls for the causal-merge lane.
//!
//! Capture-dependent controls are explicitly run by the extraction script with
//! its freshly produced LLBC and generated files. Encoding controls need no tools.

use horatio::{
    causal_merge::{self, *},
    proof_tooling::{self, JsonFormat},
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

fn historical_inventory() -> Value {
    parse_closed(include_bytes!(
        "../../proofs/MinervaExtract/causal-merge-inventory.json"
    ))
    .unwrap()
}
fn workspace_replay() -> Option<Value> {
    let capture = PathBuf::from(std::env::var_os("MINERVA_CAUSAL_MERGE_CAPTURE")?);
    let manifest = parse_closed(&fs::read(capture.join("source-manifest.json")).unwrap()).unwrap();
    (manifest["libAppend"]["file"] == MEMBER_MINERVA_LIB).then(|| {
        parse_closed(include_bytes!(
            "../../proofs/MinervaExtract/causal-merge-workspace-replay.json"
        ))
        .unwrap()
    })
}
fn inventory() -> Value {
    let inventory = historical_inventory();
    match workspace_replay() {
        Some(replay) => workspace_inventory(inventory, &replay).unwrap(),
        None => inventory,
    }
}
fn raw() -> Value {
    let path = std::env::var("MINERVA_CAUSAL_MERGE_RAW")
        .expect("set MINERVA_CAUSAL_MERGE_RAW to the current strict capture");
    parse_closed(&fs::read(path).unwrap()).unwrap()
}
fn compact(value: &Value) -> Vec<u8> {
    proof_tooling::encode_json(value, JsonFormat::InsertionCompact, 32 * 1024 * 1024).unwrap()
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn complete_admitted_capture_normalizes_with_only_inventoried_edits() {
    let inventory = inventory();
    let result = normalize_value(&raw(), &inventory).unwrap();
    assert_eq!(result["has_errors"], false);
    for edit in inventory["metadataEdits"].as_array().unwrap() {
        let mut cursor = &result;
        for key in edit["path"].as_array().unwrap() {
            let key = key.as_str().unwrap();
            cursor = if cursor.is_array() {
                &cursor[key.parse::<usize>().unwrap()]
            } else {
                &cursor[key]
            };
        }
        assert_eq!(*cursor, edit["after"]);
    }
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn documented_output_path_varies_in_source_identity() {
    let mut copy = raw();
    copy["translated"]["options"]["dest_file"] = json!("/another/output.llbc");
    normalize_value(&copy, &inventory()).unwrap();
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn arbitrary_short_name_permutations_preserve_complete_admitted_artifact() {
    let raw = raw();
    let expected = normalize_value(&raw, &inventory()).unwrap();
    for variant in 0..3 {
        let mut copy = raw.clone();
        let rows = copy["translated"]["short_names"].as_array_mut().unwrap();
        match variant {
            0 => rows.reverse(),
            1 => rows.rotate_left(83),
            _ => rows.sort_by_key(|row| std::cmp::Reverse(compact(&row["key"]))),
        }
        assert_eq!(
            input_identity(&copy).unwrap(),
            input_identity(&raw).unwrap()
        );
        assert_eq!(normalize_value(&copy, &inventory()).unwrap(), expected);
    }
    let mut before = raw["translated"]["short_names"]
        .as_array()
        .unwrap()
        .iter()
        .map(compact)
        .collect::<Vec<_>>();
    let mut after = canonical_short_names(&raw["translated"]["short_names"])
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(compact)
        .collect::<Vec<_>>();
    before.sort();
    after.sort();
    assert_eq!(before, after, "no row or field discarded");
}

macro_rules! mutation {
    ($name:ident, $label:literal, $mutate:expr) => {
        #[test]
        #[ignore = "requires a fresh strict causal-merge capture"]
        fn $name() {
            let raw = raw();
            let mut copy = raw.clone();
            ($mutate)(&mut copy);
            assert_ne!(
                proof_tooling::sha256(&compact(&copy)),
                proof_tooling::sha256(&compact(&raw)),
                "negative control must change input"
            );
            let refusal = normalize_value(&copy, &inventory())
                .unwrap_err()
                .to_string();
            assert!(
                refusal.contains("unadmitted source capture identity")
                    || refusal.contains("short-name map entry"),
                "{}: {refusal}",
                $label
            );
        }
    };
}
mutation!(refuses_method_body_drift, "method body", |d: &mut Value| {
    d["translated"]["fun_decls"][2]["body"] = Value::Null
});
mutation!(
    refuses_method_signature_drift,
    "method signature",
    |d: &mut Value| d["translated"]["fun_decls"][2]["signature"] = Value::Null
);
mutation!(
    refuses_generic_parameters_drift,
    "generic parameters",
    |d: &mut Value| {
        let name = d["translated"]["fun_decls"][2]["generics"]["types"][0]["name"]
            .as_str()
            .unwrap()
            .to_owned();
        d["translated"]["fun_decls"][2]["generics"]["types"][0]["name"] =
            json!(format!("{name}_changed"));
    }
);
mutation!(
    refuses_implementation_methods_drift,
    "implementation methods",
    |d: &mut Value| d["translated"]["trait_impls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| !row.is_null())
        .unwrap()["methods"] = json!([])
);
mutation!(
    refuses_implied_trait_references_drift,
    "implied trait references",
    |d: &mut Value| d["translated"]["trait_impls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| !row.is_null())
        .unwrap()["implied_trait_refs"]
        .as_array_mut()
        .unwrap()
        .push(json!({"unexpected":true}))
);
mutation!(
    refuses_unapproved_source_linkage_drift,
    "unapproved source linkage",
    |d: &mut Value| d["translated"]["fun_decls"][2]["src"]["TraitImpl"]["reuses_default"] =
        json!(false)
);
mutation!(
    refuses_source_files_drift,
    "source files",
    |d: &mut Value| d["translated"]["files"]
        .as_array_mut()
        .unwrap()
        .push(json!({"unexpected":true}))
);
mutation!(
    refuses_target_drift,
    "target",
    |d: &mut Value| d["translated"]["target_information"] = json!({})
);
mutation!(
    refuses_options_drift,
    "options",
    |d: &mut Value| d["translated"]["options"]["precise_drops"] = json!(true)
);
mutation!(refuses_name_map_drift, "name map", |d: &mut Value| {
    d["translated"]["item_names"]
        .as_array_mut()
        .unwrap()
        .push(json!({"unexpected":true}))
});
mutation!(
    refuses_short_name_map_drift,
    "short name map",
    |d: &mut Value| d["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .push(json!({"unexpected":true}))
);
mutation!(
    refuses_missing_short_name_entry,
    "missing short-name entry",
    |d: &mut Value| {
        d["translated"]["short_names"].as_array_mut().unwrap().pop();
    }
);
mutation!(
    refuses_extra_short_name_entry,
    "extra short-name entry",
    |d: &mut Value| d["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .push(json!({"key":{"Fun":999999},"value":[]}))
);
mutation!(
    refuses_changed_short_name_key,
    "changed short-name key",
    |d: &mut Value| {
        let key = d["translated"]["short_names"][0]["key"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        d["translated"]["short_names"][0]["key"][key] = json!(999999);
    }
);
mutation!(
    refuses_changed_short_name_value,
    "changed short-name value",
    |d: &mut Value| d["translated"]["short_names"][0]["value"] = json!([])
);
mutation!(
    refuses_extra_short_name_field,
    "extra short-name field",
    |d: &mut Value| d["translated"]["short_names"][0]["unexpected"] = json!(true)
);
mutation!(
    refuses_duplicate_item_name_entry,
    "duplicate item-name entry",
    |d: &mut Value| {
        let extra = d["translated"]["item_names"][0].clone();
        d["translated"]["item_names"]
            .as_array_mut()
            .unwrap()
            .push(extra);
    }
);
mutation!(
    refuses_declaration_order_drift,
    "declaration order",
    |d: &mut Value| d["translated"]["ordered_decls"]
        .as_array_mut()
        .unwrap()
        .reverse()
);
mutation!(
    refuses_extra_missing_implementation,
    "extra missing implementation",
    |d: &mut Value| d["translated"]["trait_impls"]
        .as_array_mut()
        .unwrap()
        .push(Value::Null)
);
mutation!(
    refuses_extra_field,
    "extra field",
    |d: &mut Value| d["translated"]["extra"] = Value::Null
);
mutation!(
    refuses_prior_error,
    "prior error",
    |d: &mut Value| d["has_errors"] = json!(true)
);

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn refuses_duplicate_typed_ids_in_encoded_short_name_map() {
    let mut copy = raw();
    let row = copy["translated"]["short_names"][0].clone();
    copy["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .push(row);
    assert!(
        normalize_value(&copy, &inventory())
            .unwrap_err()
            .to_string()
            .contains("duplicate short-name map key")
    );
    copy["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap()["value"] = json!([]);
    assert!(
        normalize_value(&copy, &inventory())
            .unwrap_err()
            .to_string()
            .contains("duplicate short-name map key")
    );
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn refuses_invalid_encoded_short_name_ids_before_canonicalization() {
    for key in [
        json!({"Fun":-1}),
        json!({"Fun":0,"Type":0}),
        json!({"Unknown":0}),
        json!({"Fun":0.5}),
        json!(["Fun", 0]),
    ] {
        let mut copy = raw();
        copy["translated"]["short_names"][0]["key"] = key;
        assert!(
            normalize_value(&copy, &inventory())
                .unwrap_err()
                .to_string()
                .contains("short-name item ID")
        );
    }
}

#[test]
fn refuses_duplicate_decoded_object_keys() {
    assert!(parse_closed(br#"{"a":0,"\u0061":1}"#).is_err());
}

#[test]
fn refuses_unsafe_numbers_excess_nesting_and_trailing_data() {
    assert!(parse_closed(b"9007199254740992").is_err());
    assert!(parse_closed(format!("{}0{}", "[".repeat(514), "]".repeat(514)).as_bytes()).is_err());
    assert!(parse_closed(b"{} {}").is_err());
}

#[test]
fn canonical_safe_integer_tokens_refuse_coercion_aliases() {
    for token in ["0", "1", "-1", "9007199254740991", "-9007199254740991"] {
        assert_eq!(
            compact(&parse_closed(token.as_bytes()).unwrap()),
            token.as_bytes()
        );
    }
    for token in [
        "-0",
        "1.0",
        "1.0000000000000001",
        "9007199254740991.1",
        "0e-999",
        "1e0",
        "9007199254740992",
        "-9007199254740992",
        "00",
        "-01",
        "+1",
        "1e",
        "1.",
        "--1",
    ] {
        assert!(
            parse_closed(token.as_bytes()).is_err(),
            "must refuse {token}"
        );
    }
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn repair_inventory_cannot_edit_function_body_signature_or_generics() {
    let raw = raw();
    for field in ["body", "signature", "generics"] {
        let mut inventory = inventory();
        inventory["metadataEdits"].as_array_mut().unwrap().push(json!({"path":["translated","fun_decls","2",field],"before":raw["translated"]["fun_decls"][2][field],"after":null}));
        assert!(
            normalize_value(&raw, &inventory)
                .unwrap_err()
                .to_string()
                .contains("nonmetadata repair path")
        );
    }
    let mut inventory = inventory();
    let path = inventory["metadataEdits"][0]["path"]
        .as_array_mut()
        .unwrap();
    let index = path
        .iter_mut()
        .find(|part| part.as_str().unwrap().bytes().all(|b| b.is_ascii_digit()))
        .unwrap();
    *index = json!(format!("0{}", index.as_str().unwrap()));
    assert!(
        normalize_value(&raw, &inventory)
            .unwrap_err()
            .to_string()
            .contains("noncanonical array index")
    );
}

#[test]
#[ignore = "requires a fresh strict causal-merge capture"]
fn five_linkage_erasures_are_explicit_and_function_trees_remain_exact() {
    let raw = raw();
    let inventory = inventory();
    let result = normalize_value(&raw, &inventory).unwrap();
    let erased = inventory["metadataEdits"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|edit| edit["path"].as_array().unwrap().last().unwrap() == "src")
        .map(|edit| edit["path"][2].as_str().unwrap().parse::<usize>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(erased, [2, 3, 9, 10, 34]);
    for (before, after) in raw["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .zip(result["translated"]["fun_decls"].as_array().unwrap())
    {
        if before.is_null() {
            continue;
        }
        for field in ["body", "signature", "generics"] {
            assert_eq!(before[field], after[field]);
        }
    }
}

#[test]
#[ignore = "requires fresh strict causal-merge capture and generated modules"]
fn canonical_sharing_keeps_every_admitted_new_body_and_rejects_mutations() {
    let inventory = historical_inventory();
    let generated_root = PathBuf::from(
        std::env::var("MINERVA_CAUSAL_MERGE_GENERATED")
            .expect("set MINERVA_CAUSAL_MERGE_GENERATED"),
    );
    let canonical_root = std::env::var_os("MINERVA_CAUSAL_MERGE_CANONICAL")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("proofs/MinervaExtract")
        });
    let mut generated = inventory["generatedSha256"]
        .as_object()
        .unwrap()
        .keys()
        .map(|leaf| {
            (
                format!("{leaf}.lean"),
                fs::read_to_string(generated_root.join(format!("{leaf}.lean"))).unwrap(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let owners = inventory["canonicalSha256"]
        .as_object()
        .unwrap()
        .keys()
        .map(|file| {
            (
                file.clone(),
                fs::read_to_string(canonical_root.join(file)).unwrap(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let replay = workspace_replay();
    let raw = replay.as_ref().map(|_| raw());
    let share = |generated: &BTreeMap<String, String>| {
        if let (Some(replay), Some(raw)) = (&replay, &raw) {
            let local_files = raw["translated"]["files"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|file| file["name"]["Local"].as_str())
                .collect::<BTreeSet<_>>();
            causal_merge::share_workspace(generated, &owners, &inventory, replay, &local_files)
        } else {
            causal_merge::share(generated, &owners, &inventory)
        }
    };
    let output = share(&generated).unwrap();
    assert!(output["Types.lean"].contains("FnMut_MutArgs_21"));
    assert!(output["Funs.lean"].contains("causal_merge_from_loop"));
    assert!(!output["Types.lean"].contains("structure metis.dot_fun.DotFun"));
    for (file, contents) in output {
        assert_eq!(
            contents,
            fs::read_to_string(canonical_root.join("DotFun/CausalMerge").join(file)).unwrap()
        );
    }
    let old = generated["Funs.lean"].clone();
    generated.insert("Funs.lean".into(), old.replace("if in_both", "if false"));
    assert!(
        share(&generated)
            .unwrap_err()
            .to_string()
            .contains("generated interface/body drift")
    );
    generated.insert("Funs.lean".into(), old);
    generated
        .get_mut("FunsExternal_Template.lean")
        .unwrap()
        .push_str("\naxiom hidden : False\n");
    assert!(
        share(&generated)
            .unwrap_err()
            .to_string()
            .contains("generated interface/body drift")
    );
}

#[test]
#[ignore = "requires both monomorphic caller captures"]
fn delivery_repair_changes_only_one_display_name() {
    use delivery::Delivery;

    let capture = PathBuf::from(std::env::var_os("MINERVA_CAUSAL_MERGE_CAPTURE").unwrap());
    let replay = workspace_replay().expect("workspace caller captures");
    for lane in Delivery::BOTH {
        let root = capture.join(lane.module());
        let raw = parse_closed(&fs::read(root.join("selected.llbc")).unwrap()).unwrap();
        let pins = &replay[lane.module()];
        let fixed = lane.normalize(raw.clone(), pins).unwrap();
        assert_eq!(
            compact(&fixed),
            fs::read(root.join("normalized.llbc")).unwrap()
        );
        let mut expected = raw.clone();
        let name = expected["translated"]["type_decls"][1]["item_meta"]["name"]
            .as_array_mut()
            .unwrap();
        assert!(name.pop().unwrap().get("Instantiated").is_some());
        assert_eq!(fixed, expected);

        let other = match lane {
            Delivery::U8 => Delivery::Bool,
            Delivery::Bool => Delivery::U8,
        };
        assert!(other.normalize(raw.clone(), pins).is_err());
        let mut mutated = raw;
        let body = &mut mutated["translated"]["fun_decls"][1]["body"];
        assert!(body.is_object());
        *body = Value::Null;
        assert!(lane.normalize(mutated, pins).is_err());
    }
}

#[test]
#[ignore = "requires generated delivery and agreement directories"]
fn delivery_and_agreement_match_admitted_outputs_before_installation() {
    let capture = PathBuf::from(std::env::var_os("MINERVA_CAUSAL_MERGE_CAPTURE").unwrap());
    let replay = workspace_replay().expect("workspace captures");
    let callers = delivery::Delivery::BOTH.map(delivery::Delivery::module);
    for name in callers.into_iter().chain(["Agreement"]) {
        let generated = capture.join(name).join("generated/DotFun").join(name);
        let expected = replay[name]["generatedSha256"].as_object().unwrap();
        let mut actual = BTreeMap::new();
        for file in fs::read_dir(generated).unwrap() {
            let path = file.unwrap().path();
            assert_eq!(path.extension().unwrap(), "lean");
            let leaf = path.file_stem().unwrap().to_str().unwrap().to_owned();
            let digest = proof_tooling::sha256(&fs::read(path).unwrap());
            assert!(actual.insert(leaf, digest).is_none());
        }
        assert_eq!(json!(actual), json!(expected), "{name} generated surface");
    }
}
