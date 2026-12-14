//! `#[issy::settle]` in a separate consumer: warning-free admission and spanned refusals.

use std::{fs, path::Path, process::Command};

// Each refusal is a `compile_error!` without an error code, so the location
// and message are the observable contract.
const REFUSALS: &[(&str, &str, &str)] = &[
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\", receipt = \"r\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "receipt",
        "unknown contract argument; expected `module`, `predicate`, or `proof`",
    ),
    (
        "#[issy::settle(proof = \"law\", module = \"Spec\", proof = \"law\", predicate = \"Law\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "proof = \"law\", predicate",
        "duplicate contract argument `proof`",
    ),
    (
        "#[issy::settle(module = Spec, predicate = \"Law\", proof = \"law\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "Spec,",
        "contract argument `module` expects a string literal",
    ),
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "#[issy",
        "missing contract argument `proof`",
    ),
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law --\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "\"law --\"",
        "contract argument `proof` expects an ASCII Agda name",
    ),
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\")]\n\
         pub fn f(x: u64) -> u64 { x }\n",
        "u64 {",
        "expected ::core::primitive::bool",
    ),
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\")]\n\
         pub fn f() -> ::core::primitive::bool { panic!(\"effect\") }\n",
        "panic!",
        "unsupported Boolean expression",
    ),
    (
        "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\")]\n\
         /// Documented.\n\
         #[issy::settle(module = \"Spec\", predicate = \"Other\", proof = \"other\")]\n\
         pub fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x }\n",
        "#[issy::settle(module = \"Spec\", predicate = \"Other\"",
        "only documentation attributes may accompany an admitted function",
    ),
];

#[test]
fn consumer_compiles_without_warnings_and_refusals_are_spanned() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    fs::create_dir(root.join("src")).unwrap();
    let macros = env!("CARGO_MANIFEST_DIR")
        .replace('\\', "\\\\")
        .replace('"', "\\\"");
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"
[package]
name = "issy-settle-consumer"
version = "0.0.0"
edition = "2024"
[dependencies]
issy = {{ path = "{macros}", features = ["macros"] }}
[workspace]
"#
        ),
    )
    .unwrap();
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.lock"),
        root.join("Cargo.lock"),
    )
    .unwrap();
    let check = || {
        Command::new(env!("CARGO"))
            .args(["check", "--offline", "--quiet"])
            .current_dir(root)
            .env("CARGO_TARGET_DIR", root.join("target"))
            .env("CARGO_TERM_COLOR", "never")
            .output()
            .unwrap()
    };
    fs::write(
        root.join("src/lib.rs"),
        r#"//! Admitted contracts in a `no_std` library that denies warnings.
#![no_std]
#![deny(warnings, missing_docs, unused_doc_comments)]

/// Conjunction.
#[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
pub const fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {
    x && y
}

#[issy::settle(proof = "select-contract", module = "VavBoolSpec", predicate = "Select",)]
fn select(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {
    if !x { y || x } else { x && y }
}

/// Calls an annotated inner item.
pub fn outer(a: bool) -> bool {
    #[issy::settle(module = "Spec.Inner", predicate = "Law", proof = "law-1")]
    fn inner(r#x: ::core::primitive::bool) -> ::core::primitive::bool {
        !x
    }
    inner(a) || select(a, a)
}

const _: () = assert!(meet(true, true) && !meet(true, false));
"#,
    )
    .unwrap();
    let accepted = check();
    assert!(
        accepted.status.success() && accepted.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    for (source, needle, message) in REFUSALS {
        fs::write(root.join("src/lib.rs"), source).unwrap();
        let refused = check();
        assert!(!refused.status.success(), "accepted: {source}");
        let diagnostic = String::from_utf8_lossy(&refused.stderr);
        let offset = source.find(needle).unwrap();
        let line = source[..offset].matches('\n').count() + 1;
        let column = offset - source[..offset].rfind('\n').map_or(0, |end| end + 1) + 1;
        let location = format!("src/lib.rs:{line}:{column}");
        for expected in [location.as_str(), message] {
            assert!(
                diagnostic.contains(expected),
                "missing {expected}: {diagnostic}"
            );
        }
        assert!(!diagnostic.contains("error[E"), "{diagnostic}");
    }
}

#[test]
fn renamed_core_crate_is_refused() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    fs::create_dir_all(root.join("stand-in/src")).unwrap();
    fs::create_dir(root.join("src")).unwrap();
    let macros = env!("CARGO_MANIFEST_DIR")
        .replace('\\', "\\\\")
        .replace('"', "\\\"");
    let manifest = |dependency: &str| {
        format!(
            "[package]\nname = \"issy-settle-renamed-core\"\nversion = \"0.0.0\"\n\
             edition = \"2024\"\n[dependencies]\n\
             issy = {{ path = \"{macros}\", features = [\"macros\"] }}\n\
             {dependency}\n[workspace]\n"
        )
    };
    fs::write(
        root.join("stand-in/Cargo.toml"),
        "[package]\nname = \"stand-in\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    // Under the name `core`, this `bool` makes `!x` return `x`.
    fs::write(
        root.join("stand-in/src/lib.rs"),
        "pub mod primitive {\n\
         #[allow(non_camel_case_types)]\n\
         #[derive(Clone, Copy)]\n\
         pub struct bool(pub ::core::primitive::bool);\n\
         impl ::core::ops::Not for bool { type Output = bool; fn not(self) -> bool { self } }\n\
         }\n",
    )
    .unwrap();
    let source = "#[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\")]\n\
                  pub fn negate(x: ::core::primitive::bool) -> ::core::primitive::bool { !x }\n";
    fs::write(root.join("src/lib.rs"), source).unwrap();
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.lock"),
        root.join("Cargo.lock"),
    )
    .unwrap();
    let check = || {
        Command::new(env!("CARGO"))
            .args(["check", "--offline", "--quiet"])
            .current_dir(root)
            .env("CARGO_TARGET_DIR", root.join("target"))
            .env("CARGO_TERM_COLOR", "never")
            .output()
            .unwrap()
    };
    fs::write(root.join("Cargo.toml"), manifest("")).unwrap();
    let control = check();
    assert!(
        control.status.success() && control.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&control.stderr)
    );
    fs::write(
        root.join("Cargo.toml"),
        manifest("core = { package = \"stand-in\", path = \"stand-in\" }"),
    )
    .unwrap();
    let refused = check();
    assert!(!refused.status.success(), "accepted a stand-in core");
    let diagnostic = String::from_utf8_lossy(&refused.stderr);
    // Each spelled type is refused at its own location.
    for (offset, _) in source.match_indices("::core::primitive::bool") {
        let column = offset - source[..offset].rfind('\n').unwrap();
        let expected = format!("src/lib.rs:2:{column}");
        assert!(
            diagnostic.contains(&expected),
            "missing {expected}: {diagnostic}"
        );
    }
    assert!(diagnostic.contains("error[E0308]"), "{diagnostic}");
}
