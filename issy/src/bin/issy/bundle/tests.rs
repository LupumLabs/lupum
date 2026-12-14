use std::path::{Component, Path};

use proptest::prelude::*;
use serde_json::Value;

use super::{
    Bundle, BundleError, MAX_CONTRACT_BYTES, MAX_MODULE_BYTES, MAX_MODULES, Modules, module_path,
};
use crate::artifact::Source;
use belle::frontend::contract::ModuleName;

const SOURCE: &str = include_str!("../../../../tests/fixtures/meet.rs");
const SPEC: &str = include_str!("../../../../tests/agda/VavBoolSpec.agda");

fn modules(entries: &[(&str, &str)]) -> Modules {
    let mut modules = Modules::default();
    for (name, text) in entries {
        modules
            .insert(ModuleName::parse(name).unwrap(), (*text).to_owned())
            .unwrap();
    }
    modules
}

fn json(source_text: &str, inputs: Modules, respell: bool) -> Value {
    let source = Source::parse(source_text.to_owned()).unwrap();
    let emitted = source.emit().unwrap();
    let artifact = if respell {
        emitted.as_str().replace("(lit false)", "( lit\tfalse )")
    } else {
        emitted.as_str().to_owned()
    };
    let checked = source.check(&artifact).unwrap();
    serde_json::from_str(&Bundle::new(checked, inputs).unwrap().json().unwrap()).unwrap()
}

#[test]
fn inputs_retain_exact_sources_and_sort_portable_paths() {
    let value = json(
        SOURCE,
        modules(&[("VavBoolSpec", SPEC), ("Example.Helper", "helper")]),
        true,
    );
    assert_eq!(value["source"], SOURCE);
    assert_eq!(value["format"], "cubical-proof-input-v1");
    assert_eq!(value["required_checker"]["version"], "2.8.0.2");
    let files = value["files"].as_array().unwrap();
    let paths = files
        .iter()
        .map(|file| file["path"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        paths,
        [
            "Cubical/Contract.agda",
            "Cubical/Transport.agda",
            "Example/Helper.agda",
            "Vav/Boolean.agda",
            "Vav/Encoding.agda",
            "Vav/Function.agda",
            "Vav/Scope.agda",
            "Vav/Target.agda",
            "VavBoolSpec.agda",
            "VavGenerated.agda"
        ]
    );
    assert_eq!(files[8]["source"], SPEC);
    assert!(
        files[9]["source"]
            .as_str()
            .unwrap()
            .contains("( lit\tfalse )")
    );
    assert_eq!(
        files[3]["source"],
        vav::boolean::AGDA_MODULES
            .iter()
            .find(|module| module.name() == "Vav.Boolean")
            .unwrap()
            .source()
    );
}

#[test]
fn identity_is_order_independent_and_covers_every_selected_input() {
    let original = json(
        SOURCE,
        modules(&[("VavBoolSpec", SPEC), ("Helper", "one")]),
        false,
    );
    let reordered = json(
        SOURCE,
        modules(&[("Helper", "one"), ("VavBoolSpec", SPEC)]),
        false,
    );
    assert_eq!(original, reordered);
    for changed in [
        json(
            &format!("{SOURCE}\n"),
            modules(&[("VavBoolSpec", SPEC), ("Helper", "one")]),
            false,
        ),
        json(
            SOURCE,
            modules(&[("VavBoolSpec", SPEC), ("Helper", "one")]),
            true,
        ),
        json(
            SOURCE,
            modules(&[("VavBoolSpec", &format!("{SPEC}\n")), ("Helper", "one")]),
            false,
        ),
        json(
            SOURCE,
            modules(&[("VavBoolSpec", SPEC), ("Helper", "two")]),
            false,
        ),
        json(
            SOURCE,
            modules(&[("VavBoolSpec", SPEC), ("Other", "one")]),
            false,
        ),
        json(SOURCE, modules(&[("VavBoolSpec", SPEC)]), false),
    ] {
        assert_ne!(original["identity_sha256"], changed["identity_sha256"]);
    }
}

#[test]
fn reserved_and_case_colliding_modules_are_refused() {
    for name in [
        "Vav",
        "vAv.Target",
        "Cubical.Contract",
        "cUbIcAl.Other",
        "Agda.Builtin.Bool",
        "AGDA",
        "VavGenerated",
        "vavgenerated.Other",
    ] {
        assert!(matches!(
            Modules::default().insert(ModuleName::parse(name).unwrap(), String::new()),
            Err(BundleError::ReservedModule(_))
        ));
    }
    let mut inputs = modules(&[("Example.Spec", "first")]);
    for name in ["Example.Spec", "example.spec"] {
        assert!(matches!(
            inputs.insert(ModuleName::parse(name).unwrap(), "second".to_owned()),
            Err(BundleError::DuplicateModule(_))
        ));
    }
    let source = Source::parse(SOURCE.to_owned()).unwrap();
    assert!(matches!(
        Bundle::new(source.emit().unwrap(), inputs),
        Err(BundleError::MissingContract(_))
    ));
}

#[test]
fn all_resource_limits_accept_the_endpoint_and_refuse_the_next_input() {
    let mut inputs = Modules::default();
    for index in 0..MAX_MODULES {
        inputs
            .insert(
                ModuleName::parse(&format!("M{index}")).unwrap(),
                String::new(),
            )
            .unwrap();
    }
    assert!(matches!(
        inputs.insert(ModuleName::parse("Extra").unwrap(), String::new()),
        Err(BundleError::ModuleLimit)
    ));

    let mut inputs = Modules::default();
    assert!(matches!(
        inputs.insert(
            ModuleName::parse("TooLarge").unwrap(),
            "x".repeat(MAX_MODULE_BYTES + 1)
        ),
        Err(BundleError::ModuleByteLimit)
    ));
    for index in 0..MAX_CONTRACT_BYTES / MAX_MODULE_BYTES {
        inputs
            .insert(
                ModuleName::parse(&format!("M{index}")).unwrap(),
                "x".repeat(MAX_MODULE_BYTES),
            )
            .unwrap();
    }
    assert!(matches!(
        inputs.insert(ModuleName::parse("Extra").unwrap(), "x".to_owned()),
        Err(BundleError::TotalByteLimit)
    ));
    inputs
        .insert(ModuleName::parse("Empty").unwrap(), String::new())
        .unwrap();
}

#[test]
fn module_names_refuse_paths_and_share_the_annotation_limit() {
    for name in [
        "",
        ".",
        "..",
        "Spec..Inner",
        "/Spec",
        "Spec/Inner",
        "Spec\\Inner",
        "Spec-agda",
        "Spec.agda/Other",
        "Spec\0",
        "9Spec",
        "Spéc",
        ".Hidden",
    ] {
        assert!(ModuleName::parse(name).is_none(), "{name:?}");
    }
    assert!(ModuleName::parse(&"A".repeat(128)).is_some());
    assert!(ModuleName::parse(&"A".repeat(129)).is_none());
}

proptest! {
    #[test]
    fn accepted_names_map_injectively_to_relative_agda_paths(text in "[ -~]{0,150}") {
        if let Some(name) = ModuleName::parse(&text) {
            let path = module_path(&name);
            prop_assert!(Path::new(&path).components().all(|part| matches!(part, Component::Normal(_))));
            prop_assert!(!Path::new(&path).is_absolute());
            prop_assert_eq!(path.strip_suffix(".agda").unwrap().replace('/', "."), text);
        }
    }
}
