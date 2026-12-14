use super::*;

pub(super) const FROZEN: &str = include_str!("../../tests/fixtures/vav-native-contact/frozen.llbc");
const REPLAY: &str = include_str!("../../tests/fixtures/vav-native-contact/replay.llbc");
const REPLAY_DESTINATION: &str = "vav-native-contact-encoding-noise.llbc";

pub(super) fn sources() -> Vec<SourceBinding<'static>> {
    vec![
        SourceBinding {
            path: "vav/src/quiver.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/quiver.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/lib.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/lib.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/telescope.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/telescope.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/telescope/substitution.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/telescope/substitution.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/quiver/error.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/quiver/error.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/quiver/composition.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/quiver/composition.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/quiver/charging.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/quiver/charging.rs"
            ),
        },
        SourceBinding {
            path: "vav/src/quiver/iteration.rs",
            contents: include_str!(
                "../../tests/fixtures/vav-native-contact/sources/vav/src/quiver/iteration.rs"
            ),
        },
    ]
}

fn admitted<'a>(input: &'a str, destination: &str) -> Result<Context<'a>> {
    inspect(
        LlbcDocument::try_from(input).unwrap(),
        &sources(),
        destination,
    )
}

#[test]
fn frozen_input_is_admitted() -> Result<()> {
    let context = admitted(FROZEN, bindings::BASELINE_DESTINATION)?;
    assert_eq!(context.document().as_str(), FROZEN);
    assert!(context.report_json()?.contains(bindings::NORMALIZED_SHA256));
    Ok(())
}

/// The synthetic replay: the frozen capture with `REPLAY_DESTINATION` as its
/// declared destination and its typed short-name entries reversed, reserialized
/// compactly with key order kept.
fn replay_from(frozen: &str) -> String {
    let mut value: Value = serde_json::from_str(frozen).expect("frozen capture");
    value["translated"]["options"]["dest_file"] = REPLAY_DESTINATION.into();
    value["translated"]["short_names"]
        .as_array_mut()
        .expect("short names")
        .reverse();
    serde_json::to_string(&value).expect("replay encoding")
}

#[test]
fn replay_fixture_is_derived_from_frozen() {
    assert!(
        REPLAY == replay_from(FROZEN),
        "regenerate fixtures/replay.llbc"
    );
}

#[test]
#[ignore = "writes the derived replay to a new file named by HORATIO_VAV_NATIVE_CONTACT_REPLAY_OUT"]
fn write_replay_for_review() {
    let path = std::env::var_os("HORATIO_VAV_NATIVE_CONTACT_REPLAY_OUT")
        .expect("set HORATIO_VAV_NATIVE_CONTACT_REPLAY_OUT to a new output file");
    let mut output = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .expect("new replay output file");
    std::io::Write::write_all(&mut output, replay_from(FROZEN).as_bytes())
        .expect("write replay output");
}

#[test]
fn synthetic_encoding_noise_is_admitted() -> Result<()> {
    let original = admitted(FROZEN, bindings::BASELINE_DESTINATION)?;
    let replay = admitted(REPLAY, REPLAY_DESTINATION)?;
    assert_eq!(original.positive.lean, replay.positive.lean);
    let pretty = serde_json::to_string_pretty(&encoding::parse(FROZEN)?).unwrap();
    assert_eq!(
        admitted(&pretty, bindings::BASELINE_DESTINATION)?
            .positive
            .lean,
        original.positive.lean
    );
    Ok(())
}

fn named_file<'a>(prepared: &'a PreparedArtifacts, name: &str) -> &'a str {
    prepared.files().find(|(file, _)| *file == name).unwrap().1
}

fn artifact_parity(prepared: &PreparedArtifacts) -> Result<()> {
    let expected = encoding::parse(include_str!(
        "../../tests/fixtures/vav-native-contact/expected-output-sha256.json"
    ))?;
    assert_eq!(prepared.files().len(), projector::MUTANTS.len() + 3);
    let mut total = 0usize;
    for (name, text) in prepared.files() {
        if name == "projection-record.json" {
            let mut record = encoding::parse(text)?;
            // The sole diagnostic field may differ for a fresh admitted replay.
            record["input_sha256"] =
                "0fd5a217a489a872258b1962d915af1ae1638423390fd7fdcc85e45375c63a2c".into();
            assert_eq!(
                sha(json(&record)?.as_bytes()),
                expected[name].as_str().unwrap()
            );
        } else {
            assert_eq!(
                sha(text.as_bytes()),
                expected[name].as_str().unwrap(),
                "{name}"
            );
        }
        assert!(text.len() <= MAX_OUTPUT_BYTES);
        total += text.len();
    }
    assert_eq!(prepared.total_bytes(), total);
    assert!(total <= MAX_TOTAL_OUTPUT_BYTES);
    let artifact = named_file(prepared, "Artifact.lean");
    assert!(artifact.starts_with("import Vav.NativeContact.Core\n"));
    assert!(artifact.ends_with("end Vav.NativeContact\n"));
    assert_eq!(
        artifact.matches("#print axioms Vav.NativeContact.").count(),
        projector::MUTANTS.len() + 1
    );
    Ok(())
}

#[test]
fn complete_control_artifacts_match_frozen_projection_and_guarded_namespace() -> Result<()> {
    artifact_parity(&admitted(FROZEN, bindings::BASELINE_DESTINATION)?.prepare(Mode::Controls)?)
}

#[test]
fn production_is_a_complete_three_file_collection() -> Result<()> {
    let prepared = admitted(FROZEN, bindings::BASELINE_DESTINATION)?.prepare(Mode::Production)?;
    assert_eq!(prepared.files().len(), 3);
    assert_eq!(
        named_file(&prepared, "Artifact.lean")
            .matches("#print axioms Vav.NativeContact.")
            .count(),
        1
    );
    assert_eq!(
        prepared.total_bytes(),
        prepared.files().map(|(_, text)| text.len()).sum::<usize>()
    );
    Ok(())
}

#[test]
fn canonical_encoding_is_explicit_under_horatio_features() -> Result<()> {
    let value = encoding::parse(r#"{"z":{"b":2,"a":1},"a":[2,1]}"#)?;
    assert_eq!(json(&value)?, r#"{"a":[2,1],"z":{"a":1,"b":2}}"#);
    for input in [
        "1.0",
        "1e0",
        "1E0",
        "-0",
        "18446744073709551616",
        "-9223372036854775809",
        r#"{"$serde_json::private::Number":"1"}"#,
        r#"{"x":1,"x":2}"#,
        r#"{"a":{"x":1,"x":2}}"#,
        "0 0",
    ] {
        assert_eq!(
            encoding::parse(input).unwrap_err().reason(),
            Reason::Encoding,
            "{input}"
        );
    }
    assert_eq!(
        encoding::parse(r#"{"text":"-0 1e0 \" 18446744073709551616"}"#)?["text"],
        "-0 1e0 \" 18446744073709551616"
    );
    for input in ["0", "18446744073709551615", "-9223372036854775808"] {
        assert_eq!(json(&encoding::parse(input)?)?, input);
    }
    Ok(())
}

fn reject_document(mutator: impl FnOnce(&mut Value), expected: Reason) -> Result<()> {
    let mut value = encoding::parse(FROZEN)?;
    mutator(&mut value);
    let text = json(&value)?;
    assert_eq!(
        admitted(&text, bindings::BASELINE_DESTINATION)
            .unwrap_err()
            .reason(),
        expected
    );
    Ok(())
}

#[test]
fn typed_short_names_are_unique_complete_and_value_preserving() -> Result<()> {
    reject_document(
        |value| {
            let names = value["translated"]["short_names"].as_array_mut().unwrap();
            names.push(names[0].clone());
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["short_names"]
                .as_array_mut()
                .unwrap()
                .pop();
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["short_names"][0]["value"] = Value::Null;
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["short_names"][0]["key"] = serde_json::json!({"Unknown":0});
        },
        Reason::Provenance,
    )?;
    let mut value = encoding::parse(FROZEN)?;
    value["translated"]["short_names"]
        .as_array_mut()
        .unwrap()
        .reverse();
    admitted(&json(&value)?, bindings::BASELINE_DESTINATION)?;
    Ok(())
}

#[test]
fn destination_is_checked_before_its_single_normalization() -> Result<()> {
    assert_eq!(
        admitted(FROZEN, "different.llbc").unwrap_err().reason(),
        Reason::Provenance
    );
    assert_eq!(
        admitted(FROZEN, "").unwrap_err().reason(),
        Reason::Provenance
    );
    let mut value = encoding::parse(FROZEN)?;
    value["translated"]["options"]["dest_file"] = "fresh-declared.llbc".into();
    admitted(&json(&value)?, "fresh-declared.llbc")?;
    reject_document(
        |value| {
            value["translated"]["options"]["dest_file"] = "not-declared.llbc".into();
        },
        Reason::Provenance,
    )
}

#[test]
fn every_other_document_field_remains_bound() -> Result<()> {
    reject_document(
        |value| {
            value["translated"]["options"]["rustc_args"] = serde_json::json!([]);
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["options"]["desugar_drops"] = true.into();
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["options"]["skip_borrowck"] = true.into();
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["extra"] = true.into();
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                .as_array_mut()
                .unwrap()
                .swap(0, 1);
        },
        Reason::Provenance,
    )?;
    reject_document(
        |value| {
            value["translated"]["fun_decls"][1] = Value::Null;
        },
        Reason::Provenance,
    )
}

#[test]
fn source_bindings_are_exact_and_duplicate_free() -> Result<()> {
    let input = LlbcDocument::try_from(FROZEN).unwrap();
    let mut source = sources();
    source.pop();
    assert_eq!(
        inspect(input, &source, bindings::BASELINE_DESTINATION)
            .unwrap_err()
            .reason(),
        Reason::Provenance
    );
    let mut source = sources();
    source[1] = source[0];
    assert_eq!(
        inspect(input, &source, bindings::BASELINE_DESTINATION)
            .unwrap_err()
            .reason(),
        Reason::Provenance
    );
    let mut source = sources();
    source[0].path = "unreviewed.rs";
    assert_eq!(
        inspect(input, &source, bindings::BASELINE_DESTINATION)
            .unwrap_err()
            .reason(),
        Reason::Provenance
    );
    let mut source = sources();
    source[0].contents = "secret-source-payload";
    assert!(!format!("{:?}", source[0]).contains("secret-source-payload"));
    let rejected = inspect(input, &source, bindings::BASELINE_DESTINATION).unwrap_err();
    assert_eq!(rejected.reason(), Reason::Provenance);
    assert!(!rejected.to_string().contains("secret-source-payload"));
    reject_document(
        |value| {
            let files = value["translated"]["files"].as_array_mut().unwrap();
            let file = files
                .iter_mut()
                .find(|file| file["contents"].is_string())
                .unwrap();
            file["contents"] = "changed-embedded-source".into();
        },
        Reason::Provenance,
    )
}

#[test]
fn input_and_output_bounds_are_refusals() -> Result<()> {
    let depth = format!(
        "{}0{}",
        "[".repeat(MAX_DEPTH + 1),
        "]".repeat(MAX_DEPTH + 1)
    );
    assert_eq!(encoding::parse(&depth).unwrap_err().reason(), Reason::Limit);
    let many = format!("[{}null]", "null,".repeat(MAX_NODES));
    assert_eq!(encoding::parse(&many).unwrap_err().reason(), Reason::Limit);
    assert_eq!(
        encoding::canonical(&Value::String("long".into()), 4)
            .unwrap_err()
            .reason(),
        Reason::Limit
    );
    assert_eq!(
        PreparedArtifacts::new(vec![("x".into(), "x".repeat(MAX_OUTPUT_BYTES + 1))])
            .unwrap_err()
            .reason(),
        Reason::Limit
    );
    assert_eq!(
        PreparedArtifacts::new(
            (0..3)
                .map(|i| (i.to_string(), "x".repeat(MAX_OUTPUT_BYTES)))
                .collect()
        )
        .unwrap_err()
        .reason(),
        Reason::Limit
    );
    Ok(())
}

#[test]
#[ignore = "requires a fresh pinned native LLBC and its actual source root"]
fn fresh_artifact_admission_and_controls() -> Result<()> {
    let path = std::env::var("HORATIO_VAV_NATIVE_CONTACT_LLBC").expect("fresh LLBC path");
    let source_root = std::env::var("HORATIO_VAV_NATIVE_CONTACT_SOURCE_ROOT").expect("source root");
    let input = std::fs::read_to_string(&path).expect("fresh LLBC");
    let contents = SOURCE_PATHS
        .iter()
        .map(|relative| {
            std::fs::read_to_string(std::path::Path::new(&source_root).join(relative))
                .expect("source binding")
        })
        .collect::<Vec<_>>();
    let sources = SOURCE_PATHS
        .iter()
        .zip(&contents)
        .map(|(path, contents)| SourceBinding { path, contents })
        .collect::<Vec<_>>();
    let context = inspect(
        LlbcDocument::try_from(input.as_str()).unwrap(),
        &sources,
        &path,
    )?;
    artifact_parity(&context.prepare(Mode::Controls)?)
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config { failure_persistence: None, ..proptest::test_runner::Config::default() })]
    #[test]
    fn canonical_object_order_is_independent_of_insertion(
        entries in proptest::collection::btree_map("[a-z]{1,8}", proptest::collection::vec(proptest::num::u64::ANY, 0..4), 0..12)
    ) {
        let forward = entries.iter().map(|(key, values)| (key.clone(), serde_json::json!({"values":values,"key":key}))).collect::<Map<_,_>>();
        let reverse = entries.iter().rev().map(|(key, values)| (key.clone(), serde_json::json!({"key":key,"values":values}))).collect::<Map<_,_>>();
        proptest::prop_assert_eq!(json(&Value::Object(forward)).unwrap(), json(&Value::Object(reverse)).unwrap());
    }
}
