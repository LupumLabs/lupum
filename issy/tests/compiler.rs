//! Macro expansion in a `no_std` consumer and source diagnostics.

use std::{fs, process::Command};

#[test]
fn no_std_consumer_and_source_spanned_refusals() {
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
name = "issy-macro-consumer"
version = "0.0.0"
edition = "2024"
[dependencies]
issy = {{ path = "{macros}", default-features = false, features = ["macros"] }}
[workspace]
[lints.rust]
unexpected_cfgs = {{ level = "deny", check-cfg = ["cfg(issy_verify)"] }}
"#
        ),
    )
    .unwrap();
    fs::copy(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.lock"),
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
        r#"
#![no_std]
#![forbid(unreachable_code)]
use issy::issy;
issy! { definition choose (x :: bool) (y :: bool) where if x then y else False }
issy! { assert definition tautology (x :: bool) where if x then x else True }
#[allow(non_upper_case_globals)]
pub const checked: bool = true;
#[allow(non_upper_case_globals)]
pub const __issy_case: bool = true;
pub fn allowed(x: bool, y: bool) -> bool {
    let selected = issy! { term if x then y else False };
    selected == choose(x, y)
}
#[issy::post(|returned| returned == old(target) && target == value)]
pub fn replace(value: bool, target: &mut bool) -> bool {
    let previous = *target;
    *target = value;
    previous
}
#[issy::settle(module = "Spec", predicate = "Law", proof = "law")]
pub const fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {
    x && y
}
#[issy::post(|returned| returned == value)]
pub fn unbudgeted_body(value: bool) -> bool {
    #![allow(unused_variables)]
    let negated = !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!value;
    value
}
"#,
    )
    .unwrap();
    let mut consumer = fs::read_to_string(root.join("src/lib.rs")).unwrap();
    for fixture in [
        "../proofs/Issy/contract/try_replace_u32.rs",
        "examples/rollback/workflow.rs",
    ] {
        let source =
            fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture))
                .unwrap();
        consumer.push_str(&source);
    }
    consumer.push_str(
        r#"
macro_rules! forward_block {
    ($name:ident, $value:ident, $body:block) => {
        #[inline]
        #[issy::post(|returned| returned == $value)]
        pub fn $name($value: bool) -> bool $body
    };
}
forward_block!(forwarded_block, value, {
    let _negated = !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!value;
    value
});
macro_rules! forward_item {
    ($statement:expr, $item:item) => { #[issy::post($statement)] $item };
}
forward_item!("lemma forwarded: \"True\"", #[inline] pub fn forwarded_item(value: bool) -> bool {
    #![allow(unused_variables)]
    let saved = value;
    value
});
pub struct ForwardSlot;
pub enum ForwardDecision { Native }
forward_item!("lemma forwarded_named: \"True\"",
    pub fn forwarded_named(slot: ForwardSlot, owner: Option<u32>, decision: ForwardDecision) -> ForwardDecision {
        #![allow(dead_code, unused_variables)]
        struct ForwardSlot;
        enum ForwardDecision { Local }
        decision
    }
);
macro_rules! forward_isar {
    ($name:ident, $statement:expr, $value:ident, $body:block) => {
        #[issy::post($statement)] pub fn $name($value: bool) -> bool $body
    };
}
macro_rules! forward_predicate {
    ($name:ident, $predicate:expr) => {
        #[issy::post($predicate)] pub fn $name(value: bool) -> bool { value }
    };
}
"#,
    );
    for bytes in [2048, 16384] {
        let proposition = "x".repeat(bytes - "lemma forwarded: \"\"".len());
        consumer.push_str(&format!(
            "forward_isar!(forwarded_isar_{bytes}, r#\"lemma forwarded: \"{proposition}\"\"#, value, {{ value }});\n"
        ));
    }
    consumer.push_str(&format!(
        "forward_predicate!(forwarded_depth_33, |returned| {}returned);\n",
        "!".repeat(32)
    ));
    fs::write(root.join("src/lib.rs"), consumer).unwrap();
    let accepted = check();
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    for (source, location, message) in [
        (
            "#[issy::post(|returned| missing)]\nfn replace(target: &mut bool) -> bool { *target }\n",
            "src/lib.rs:1:",
            "unknown postcondition parameter",
        ),
        (
            "#[issy::post(|returned| returned)]\n#[issy::post(|returned| !returned)]\nfn stacked(value: bool) -> bool { value }\n",
            "src/lib.rs:2:",
            "a function admits one postcondition annotation",
        ),
        (
            "#[issy::post(|target| target)]\nfn replace(target: &mut bool) -> bool { *target }\n",
            "src/lib.rs:1:",
            "return binder shadows a parameter",
        ),
        (
            "#[issy::post(\n    r#\"lemma x: \"final_value = returned\"\"#\n)]\nfn f(value: bool) -> bool { value }\n",
            "src/lib.rs:2:5",
            "Isar reference at byte 10 is not an observation of this target, which offers entry_value, returned",
        ),
        (
            "use issy::issy;\nissy! {\n    definition broken where\n    missing\n}\n",
            "src/lib.rs:4:5",
            "expected a function parameter",
        ),
        (
            "use issy::issy;\npub fn bad() {\n    let _ = issy! { term unknown };\n}\n",
            "src/lib.rs:3:",
            "cannot find value `unknown`",
        ),
        (
            "use issy::issy;\npub fn bad() {\n    let count = 4_u32;\n    let _ = issy! { term count };\n}\n",
            "src/lib.rs:4:",
            "expected `bool`, found `u32`",
        ),
        (
            "use issy::issy;\nissy! { assert definition bad where False }\n",
            "src/lib.rs:2:",
            "Belle assertion bad failed: closed definition",
        ),
        (
            "use issy::issy;\nissy! { assert definition bad (x :: bool) where x }\n",
            "src/lib.rs:2:",
            "Belle assertion bad failed: x=false",
        ),
        (
            "use issy::issy;\nissy! { assert definition bad (x :: bool) where if x then False else True }\n",
            "src/lib.rs:2:",
            "Belle assertion bad failed: x=true",
        ),
        (
            "use issy::issy;\nissy! { assert definition bad (r#type :: bool) (café :: bool) where if r#type then if café then True else False else True }\n",
            "src/lib.rs:2:",
            "Belle assertion bad failed: r#type=true café=false",
        ),
        (
            "use issy::issy;\npub fn bad(a: bool) {\n    let _ = issy! { term if a then a else if a then a else if a then a else if a then a else a };\n}\n",
            "src/lib.rs:3:",
            "a term captures at most eight identifier occurrences, counting repeats",
        ),
        (
            "use issy::issy;\npub fn bad() {\n    let _ = issy! { term true };\n}\n",
            "src/lib.rs:3:",
            "expected `True`; Belle capitalizes Boolean literals",
        ),
        (
            "use issy::issy;\nissy! { assert definition last (a :: bool) (b :: bool) (c :: bool) (d :: bool) (e :: bool) (f :: bool) (g :: bool) (h :: bool) where if a then if b then if c then if d then if e then if f then if g then if h then False else True else True else True else True else True else True else True else True }\n",
            "src/lib.rs:2:",
            "Belle assertion last failed: a=true b=true c=true d=true e=true f=true g=true h=true",
        ),
    ] {
        fs::write(root.join("src/lib.rs"), source).unwrap();
        let refused = check();
        assert!(
            !refused.status.success(),
            "accepted invalid source: {source}"
        );
        let diagnostic = String::from_utf8_lossy(&refused.stderr);
        for expected in [location, message] {
            assert!(
                diagnostic.contains(expected),
                "missing {expected}: {diagnostic}"
            );
        }
    }
    for (attribute, message) in [
        (
            format!(
                "r#\"lemma forwarded: \"{}\"\"#",
                "x".repeat(16385 - "lemma forwarded: \"\"".len())
            ),
            "Isar statement exceeds 16384 bytes",
        ),
        (
            format!("|returned| {}returned", "!".repeat(33)),
            "postcondition depth exceeds 32",
        ),
        (
            format!(
                "r#\"lemma forwarded: \"{}\"\"# + \"tail\"",
                "x".repeat(2048)
            ),
            "literal exceeds 1024 bytes",
        ),
    ] {
        let source = format!(
            "macro_rules! forward {{ ($statement:expr, $body:block) => {{ #[issy::post($statement)] fn refused(value: bool) -> bool $body }}; }}\nforward!({attribute}, {{ true }});\n"
        );
        fs::write(root.join("src/lib.rs"), &source).unwrap();
        let refused = check();
        assert!(
            !refused.status.success(),
            "accepted invalid source: {source}"
        );
        let diagnostic = String::from_utf8_lossy(&refused.stderr);
        assert!(
            diagnostic.contains(message),
            "missing {message}: {diagnostic}"
        );
        assert!(diagnostic.contains("src/lib.rs:2:"), "{diagnostic}");
    }
}

#[test]
fn stand_in_core_panic_cannot_pass_a_false_case() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    fs::create_dir_all(root.join("stand-in/src")).unwrap();
    fs::create_dir(root.join("src")).unwrap();
    let macros = env!("CARGO_MANIFEST_DIR")
        .replace('\\', "\\\\")
        .replace('"', "\\\"");
    fs::write(
        root.join("Cargo.toml"),
        format!(
            "[package]\nname = \"issy-stand-in-core\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [dependencies]\nissy = {{ path = \"{macros}\", features = [\"macros\"] }}\n\
             core ={{ package = \"stand-in\", path = \"stand-in\" }}\n[workspace]\n"
        ),
    )
    .unwrap();
    fs::write(
        root.join("stand-in/Cargo.toml"),
        "[package]\nname = \"stand-in\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::copy(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.lock"),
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
    // Each stand-in keeps the real `bool`, which passes the settle check, and
    // replaces `panic!` with nothing, bindings and a function that shadow the
    // definition and its parameter, or an expression.
    for arms in [
        "($($tokens:tt)*) => {};",
        "($($tokens:tt)*) => { let bad = true; let x = false; \
         #[allow(dead_code)] const fn bad(_: bool) -> bool { true } };",
        "($($tokens:tt)*) => { 0 };",
    ] {
        fs::write(
            root.join("stand-in/src/lib.rs"),
            format!(
                "#![no_std]\npub use ::core::*;\n#[macro_export]\nmacro_rules! panic {{ {arms} }}\n"
            ),
        )
        .unwrap();
        fs::write(
            root.join("src/lib.rs"),
            "use issy::issy;\n\
             issy! { assert definition fine (x :: bool) where if x then x else True }\n\
             #[issy::settle(module = \"Spec\", predicate = \"Law\", proof = \"law\")]\n\
             pub const fn negate(x: ::core::primitive::bool) -> ::core::primitive::bool { !x }\n\
             const _: () = ::std::assert!(negate(false) && !negate(true));\n",
        )
        .unwrap();
        let accepted = check();
        assert!(
            accepted.status.success(),
            "{arms}: {}",
            String::from_utf8_lossy(&accepted.stderr)
        );
        fs::write(
            root.join("src/lib.rs"),
            "use issy::issy;\nissy! { assert definition bad (x :: bool) where x }\n",
        )
        .unwrap();
        let refused = check();
        assert!(
            !refused.status.success(),
            "accepted a false assertion: {arms}"
        );
        let diagnostic = String::from_utf8_lossy(&refused.stderr);
        for expected in ["src/lib.rs:2:27", "index out of bounds"] {
            assert!(
                diagnostic.contains(expected),
                "missing {expected}: {diagnostic}"
            );
        }
    }
}
