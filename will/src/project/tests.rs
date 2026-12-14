use super::*;
pub(crate) use crate::fixture::{MANIFEST, pin, project};

fn refusal(from: &str, to: &str) -> String {
    assert!(MANIFEST.contains(from), "fixture lacks {from:?}");
    Project::new(&MANIFEST.replacen(from, to, 1), pin())
        .unwrap_err()
        .to_string()
}

#[test]
fn the_fixture_validates_with_derived_inputs_and_outputs() {
    let project = project();
    let lean = project
        .evidence_item(&EvidenceId::new("add-lean").unwrap())
        .unwrap();
    let inputs: Vec<String> = lean.inputs().iter().map(ToString::to_string).collect();
    assert_eq!(
        inputs,
        [
            "merci:lean/Demo/Budget/Funs.lean",
            "merci:lean/Demo/Budget/Proofs.lean",
            "merci:lean/Demo/Budget/Types.lean",
        ]
    );
    let translation = project
        .evidence_item(&EvidenceId::new("add-translation").unwrap())
        .unwrap();
    let outputs: Vec<String> = translation
        .outputs()
        .iter()
        .map(ToString::to_string)
        .collect();
    assert_eq!(
        outputs,
        [
            "merci:lean/Demo/Budget/Funs.lean",
            "merci:lean/Demo/Budget/Types.lean"
        ]
    );
    let reach = project.uses_closure(&ComponentId::new("audit").unwrap());
    assert_eq!(reach.len(), 2);
}

#[test]
fn model_evidence_cannot_check_an_implementation_directly() {
    let error = refusal(
        r#"{ evidence = "add-kani" }"#,
        r#"{ evidence = "add-lean" }"#,
    );
    assert!(error.contains("not the implementation"), "{error}");
    let error = refusal(
        r#"{ evidence = "add-kani" }"#,
        r#"{ evidence = "add-lean", theorem = "Demo.add_spec" }"#,
    );
    assert!(error.contains("implementation support"), "{error}");
}

#[test]
fn a_model_claim_needs_a_lean_theorem_its_evidence_checks() {
    let error = refusal(
        r#"supports = [{ evidence = "add-lean", theorem = "Demo.add_spec" }]"#,
        r#"supports = [{ evidence = "add-kani" }]"#,
    );
    assert!(error.contains("model support"), "{error}");
    let error = refusal(
        r#"supports = [{ evidence = "add-lean", theorem = "Demo.add_spec" }]"#,
        r#"supports = [{ evidence = "add-lean", theorem = "Demo.other" }]"#,
    );
    assert!(error.contains("does not check Demo.other"), "{error}");
    let error = refusal(
        r#"modules = ["Demo.Budget.Types", "Demo.Budget.Funs", "Demo.Budget.Proofs"]"#,
        r#"modules = ["Demo.Budget.Proofs"]"#,
    );
    assert!(
        error.contains("does not compile Demo.Budget.Funs"),
        "{error}"
    );
}

#[test]
fn a_correspondence_links_exactly_its_component_and_model() {
    let error = refusal(
        r#"start = ["crate::budget::add"]"#,
        r#"start = ["crate::budget::other"]"#,
    );
    assert!(
        error.contains("does not start from crate::budget::add"),
        "{error}"
    );
    let error = refusal(r#"module = "Demo.Budget""#, r#"module = "Demo.Other""#);
    assert!(
        error.contains("does not generate Demo.Budget.Funs"),
        "{error}"
    );
    let error = refusal(
        r#"evidence = "add-translation""#,
        r#"evidence = "add-lean""#,
    );
    assert!(error.contains("is not a translation"), "{error}");
    let swapped = MANIFEST.replacen(
        "[[claim]]\nid = \"AUDIT\"",
        "[[model]]\nid = \"other-model\"\ndeclaration = \"demo.budget.add\"\nmodule = \"Demo.Budget.Funs\"\n\n\
         [[correspondence]]\nid = \"other-link\"\ncomponent = \"add\"\nmodel = \"other-model\"\n\
         method = \"generated\"\nevidence = \"add-translation\"\n\n[[claim]]\nid = \"AUDIT\"",
        1,
    );
    let swapped = swapped.replacen(
        r#"correspondence = "add-generated" }"#,
        r#"correspondence = "other-link" }"#,
        1,
    );
    let error = Project::new(&swapped, pin()).unwrap_err().to_string();
    assert!(
        error.contains("links add to other-model, not add to add-model"),
        "{error}"
    );
}

#[test]
fn proof_edges_follow_software_edges() {
    let error = refusal("uses = [\"add\"]\n", "");
    assert!(error.contains("which it does not use"), "{error}");
    let error = refusal("premises = [\"ADD\"]", "premises = [\"ADD-MODEL\"]");
    assert!(
        error.contains("carry it over with a correspondence"),
        "{error}"
    );
    let error = refusal("relies = [\"ADD\"]", "relies = [\"ADD-MODEL\"]");
    assert!(
        error.contains("rely on the implementation claim"),
        "{error}"
    );
}

#[test]
fn premises_may_not_form_a_cycle() {
    let cyclic = MANIFEST.replacen(
        "statement = \"add accepts exactly when the sum fits.\"",
        "statement = \"add accepts exactly when the sum fits.\"\npremises = [\"ADD\"]",
        1,
    );
    let error = Project::new(&cyclic, pin()).unwrap_err().to_string();
    assert!(error.contains("closes a cycle"), "{error}");
}

#[test]
fn checks_name_pinned_files_and_configured_tools() {
    let error = refusal(
        r#"file = "src/budget.rs"
harness"#,
        r#"file = "src/gone.rs"
harness"#,
    );
    assert!(
        error.contains("src/gone.rs is not a file at the pinned revision"),
        "{error}"
    );
    let error = refusal("kani = \"0.62.0\"\n", "");
    assert!(error.contains("pins no kani"), "{error}");
    let error = refusal(r#"files = ["src/budget.rs"]"#, r#"files = ["README.md"]"#);
    assert!(error.contains("not a Rust file under src/"), "{error}");
    let error = refusal(
        r#"start = ["crate::budget::add"]"#,
        r#"start = ["demo::budget::add"]"#,
    );
    assert!(error.contains("is not under crate::"), "{error}");
}

#[test]
fn identifiers_and_fields_are_closed() {
    assert!(
        refusal(r#"id = "add-kani""#, r#"id = "add-lean""#).contains("duplicate evidence add-lean")
    );
    assert!(
        refusal(
            "anchor = \"pub fn add\"",
            "anchor = \"pub fn add\"\ncolour = 1"
        )
        .contains("manifest")
    );
    assert!(refusal(r#"checker = "kani""#, r#"checker = "shell""#).contains("manifest"));
    assert!(
        refusal(
            "harness = \"add_is_exact\"",
            "harness = \"add_is_exact\"\nshell = \"rm\""
        )
        .contains("unknown field")
    );
    assert!(refusal(r#"file = "src/lib.rs""#, r#"file = "../lib.rs""#).contains("relative path"));
    assert!(refusal(r#"id = "demo""#, r#"id = "other""#).contains("pin is for project demo"));
}

#[test]
fn definitions_change_with_their_configuration() {
    let project = project();
    let kani = project
        .evidence_item(&EvidenceId::new("add-kani").unwrap())
        .unwrap();
    let before = project.definition(kani);
    let bumped = Project::new(&MANIFEST.replacen("0.62.0", "0.63.0", 1), pin()).unwrap();
    let after = bumped.definition(bumped.evidence_item(&kani.id).unwrap());
    assert_ne!(before, after);
    assert_eq!(before, project.definition(kani));
}

#[test]
fn a_correspondence_is_generated_by_evidence_or_open_with_an_obligation() {
    let error = refusal(
        "method = \"open\"\nobligation = \"Show that audit refines Demo.audit_spec.\"",
        "method = \"open\"\nevidence = \"add-translation\"",
    );
    assert!(
        error.contains("an open one states its obligation"),
        "{error}"
    );
    let error = refusal(
        "method = \"generated\"\nevidence = \"add-translation\"",
        "method = \"generated\"\nobligation = \"later\"",
    );
    assert!(
        error.contains("a generated correspondence names its evidence"),
        "{error}"
    );
    let error = refusal(
        "obligation = \"Show that audit refines Demo.audit_spec.\"",
        "obligation = \" \"",
    );
    assert!(error.contains("obligation is empty"), "{error}");
}

#[test]
fn definitions_hash_keys_in_byte_order_whatever_the_map_order() {
    // In a workspace build serde_json may keep insertion order; the digest
    // input must not.
    let value = serde_json::json!({ "b": [1, { "d": 1, "c": "é\"" }], "a": null });
    let mut out = String::new();
    write_canonical(&value, &mut out);
    assert_eq!(out, r#"{"a":null,"b":[1,{"c":"é\"","d":1}]}"#);
}

#[test]
fn kani_evidence_covers_exactly_one_pinned_width() {
    let error = refusal("pointer-width = 64\n", "");
    assert!(error.contains("pins no pointer-width"), "{error}");
}

#[test]
fn a_maximal_translation_prefix_still_names_its_outputs() {
    let long = format!("Demo.{}", "A".repeat(MAX_NAME_FOR_TEST - 5));
    let manifest = MANIFEST.replacen(
        "module = \"Demo.Budget\"",
        &format!("module = \"{long}\""),
        1,
    );
    // The correspondence then names a module the translation does not
    // produce; the refusal must be a rule, not a panic.
    let error = Project::new(&manifest, pin()).unwrap_err().to_string();
    assert!(error.contains("does not generate"), "{error}");
}

const MAX_NAME_FOR_TEST: usize = crate::MAX_NAME;

#[test]
fn a_generated_model_is_the_translation_of_its_own_component() {
    // Two functions in one generated module: the model of one cannot stand
    // for the other.
    let error = refusal(
        "declaration = \"demo.budget.add\"",
        "declaration = \"demo.budget.other\"",
    );
    assert!(
        error.contains("translates add to demo.budget.add, not demo.budget.other"),
        "{error}"
    );
}

#[test]
fn lean_evidence_pins_its_library() {
    let error = refusal(
        "lean-library = \"daa85d7e89400fa978be83fedbc7e475a83f0889\"\n",
        "",
    );
    assert!(error.contains("pins no lean-library"), "{error}");
}

#[test]
fn a_translation_covers_exactly_one_pinned_width() {
    // The translation configuration is the second to pin a width.
    let manifest = MANIFEST.replacen(
        "e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c\" }\npointer-width = 64\n",
        "e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c\" }\n",
        1,
    );
    let error = Project::new(&manifest, pin()).unwrap_err().to_string();
    assert!(
        error.contains("configuration translation pins no pointer-width"),
        "{error}"
    );
}

#[test]
fn a_translation_pins_the_driver_charon_runs() {
    let error = refusal(
        ", driver-sha256 = \"e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c\"",
        "",
    );
    assert!(
        error.contains("pins no charon with rustc and driver-sha256"),
        "{error}"
    );
}

#[test]
fn a_project_is_private_unless_its_manifest_says_public() {
    assert_eq!(project().visibility, Visibility::Public);
    let silent = MANIFEST
        .replacen("visibility = \"public\"\n", "", 1)
        .replacen("workspace = \"https://marcellus.example/p/demo\"\n", "", 1);
    let private = Project::new(&silent, pin()).unwrap();
    assert_eq!(private.visibility, Visibility::Private);
    assert_eq!(private.workspace, None);
    assert!(
        refusal("visibility = \"public\"", "visibility = \"unlisted\"").contains("unknown variant")
    );
}

#[test]
fn a_workspace_is_a_page_safe_https_url_without_a_query() {
    const AT: &str = "workspace = \"https://marcellus.example/p/demo\"";
    for bad in [
        "http://marcellus.example/p/demo",
        "https://",
        "https:///p/demo",
        "https://marcellus.example/p/demo?rev=1",
        "https://marcellus.example/p/demo#top",
        "https://marcellus.example/p/de mo",
        "https://marcellus.example/p/\\\"x",
        "https://marcellus.example/p/<x>",
        "javascript:alert(1)",
    ] {
        let message = refusal(AT, &format!("workspace = \"{bad}\""));
        assert!(
            message.contains("workspace must be an https URL"),
            "{bad}: {message}"
        );
    }
}

#[test]
fn a_checkout_is_one_plain_directory_named_by_the_manifest_or_the_id() {
    assert_eq!(project().checkout, "demo");
    assert_eq!(Project::checkout_name(MANIFEST).unwrap(), "demo");
    let named = MANIFEST.replacen(
        "visibility = \"public\"\n",
        "visibility = \"public\"\ncheckout = \"demo-audit\"\n",
        1,
    );
    assert_eq!(Project::new(&named, pin()).unwrap().checkout, "demo-audit");
    assert_eq!(Project::checkout_name(&named).unwrap(), "demo-audit");
    for bad in ["../demo", "a/b", ".hidden", "", "with space"] {
        let manifest = MANIFEST.replacen(
            "visibility = \"public\"\n",
            &format!("visibility = \"public\"\ncheckout = \"{bad}\"\n"),
            1,
        );
        let message = Project::new(&manifest, pin()).unwrap_err().to_string();
        assert!(
            message.contains("checkout must be one directory name"),
            "{bad}: {message}"
        );
        assert!(Project::checkout_name(&manifest).is_err(), "{bad}");
    }
}
