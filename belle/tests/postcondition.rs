//! Source annotation observations, refusals, and parsing bounds.
#![cfg(feature = "frontend")]

use belle::frontend::{Error, expand_post};
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};

fn expand(property: &str, function: &str) -> Result<proc_macro2::TokenStream, String> {
    expand_post(property.parse().unwrap(), function.parse().unwrap())
        .map_err(|error| error.to_string())
}

const FUNCTION: &str = "fn replace(enabled: bool, target: &mut bool) -> bool { let previous = *target; *target = enabled; previous }";

#[test]
fn inline_isar_admits_headers_without_claiming_truth() {
    for text in [
        r#"lemma replacement: "returned = entry_target""#,
        r#"theorem refusal: \<open>False\<close>"#,
        "lemma opaque: \"not a typed proposition\"",
        "lemma x: \"True\" by simp",
        "lemma x: \"True\" proof - show ?thesis by simp qed",
    ] {
        let attribute = syn::LitStr::new(text, proc_macro2::Span::call_site());
        assert!(expand_post(quote::quote!(#attribute), FUNCTION.parse().unwrap()).is_ok());
    }
    for text in [
        "",
        "lemma name:",
        "lemma proof: \"True\"",
        "lemma x: \"True\" ML_prf \\<open>error \"bad\"\\<close>",
    ] {
        let attribute = syn::LitStr::new(text, proc_macro2::Span::call_site());
        assert!(expand_post(quote::quote!(#attribute), FUNCTION.parse().unwrap()).is_err());
    }
    let too_large = syn::LitStr::new(
        &"x".repeat(belle::isar::MAX_SOURCE_BYTES + 1),
        proc_macro2::Span::call_site(),
    );
    assert!(
        expand_post(quote::quote!(#too_large), FUNCTION.parse().unwrap())
            .unwrap_err()
            .to_string()
            .contains("Isar statement exceeds 16384 bytes")
    );
    assert!(
        expand(
            r##"r#"lemma x: "True""#"##,
            "fn f(café: &mut bool) -> bool { *café }"
        )
        .unwrap_err()
        .contains("ASCII")
    );
}

#[test]
fn supported_observations_and_boolean_logic() {
    for property in [
        "|returned| returned == old(target) && target == enabled",
        "|returned| if !enabled { returned != target } else { target || returned }",
        "|returned| { old(enabled) == enabled }",
    ] {
        assert!(expand(property, FUNCTION).is_ok(), "{property}");
    }
    assert!(expand(
        "|résultat| résultat == old(r#type) && r#type == café",
        "pub fn replace(café: bool, r#type: &mut ::core::primitive::bool) -> bool { let old = *r#type; *r#type = café; old }"
    ).is_ok());
}

#[test]
fn refuses_unbound_and_effectful_predicates() {
    for (property, diagnostic) in [
        ("|returned| missing", "unknown postcondition parameter"),
        (
            "|returned| old(returned)",
            "unknown postcondition parameter",
        ),
        ("|returned| old(!target)", "old expects a parameter name"),
        ("|target| target", "return binder shadows a parameter"),
        (
            "|returned| effect(target)",
            "unsupported postcondition expression",
        ),
        ("|returned| *target", "unsupported postcondition expression"),
        (
            "|returned| target = false",
            "unsupported postcondition expression",
        ),
        (
            "|returned| { let x = target; x }",
            "expected one Boolean expression",
        ),
        (
            "|returned| if enabled { target }",
            "postcondition if requires else",
        ),
        ("|returned| loop {}", "unsupported postcondition expression"),
        (
            "|returned| unsafe { target }",
            "unsupported postcondition expression",
        ),
        (
            "|returned| external::value",
            "expected a parameter or return binder",
        ),
        ("move |returned| returned", "expected |returned| predicate"),
        ("|returned: bool| returned", "expected a named parameter"),
        ("|a, b| a == b", "expected |returned| predicate"),
    ] {
        let error = expand(property, FUNCTION).unwrap_err();
        assert!(error.contains(diagnostic), "{property}: {error}");
    }
}

#[test]
fn refuses_unsupported_function_shapes() {
    for function in [
        "async fn f(target: &mut bool) -> bool { *target }",
        "unsafe fn f(target: &mut bool) -> bool { *target }",
        "extern \"C\" fn f(target: &mut bool) -> bool { *target }",
        "fn f<T>(target: &mut bool) -> bool { *target }",
        "fn f(target: &bool) -> bool { *target }",
        "fn f(left: &mut bool, right: &mut bool) -> bool { *left }",
        "fn f() -> bool { true }",
        "fn f(target: &mut u8) -> bool { true }",
        "fn f(target: &mut core::primitive::bool) -> bool { true }",
        "fn f(target: &mut std::primitive::bool) -> bool { true }",
        "fn f(target: &mut bool) -> u8 { 0 }",
        "fn f((target,): (&mut bool,)) -> bool { *target }",
        "fn f(#[cfg(test)] target: &mut bool) -> bool { *target }",
        "fn f(&self, target: &mut bool) -> bool { *target }",
        "fn f(target: &mut bool, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool, g: bool, h: bool) -> bool { *target }",
    ] {
        assert!(
            expand("|returned| returned", function).is_err(),
            "{function}"
        );
    }
}

#[test]
fn bounds_parsing_before_recursive_syntax_analysis() {
    let property = format!("|returned| {}target", "!".repeat(100));
    assert!(
        expand(&property, FUNCTION)
            .unwrap_err()
            .contains("token budget")
    );
    let property = format!("|returned| {}target{}", "(".repeat(40), ")".repeat(40));
    assert!(
        expand(&property, FUNCTION)
            .unwrap_err()
            .contains("token budget")
    );
}

#[test]
fn result_payloads_are_scoped_and_both_outcomes_are_observed() {
    let function = "fn update(reject: bool, cell: &mut bool) -> Result<bool, bool> { let old = *cell; *cell = reject; if reject { Err(old) } else { Ok(old) } }";
    for property in [
        "|r| match r { Ok(value) => value == old(cell) && !reject, Err(error) => error == old(cell) && reject }",
        "|r| cell == reject && match r { Err(value) => value == old(cell), Ok(value) => value == old(cell) }",
        "|r| match r { Ok(r#type) => { r#type == old(cell) }, Err(café) => café == old(cell) }",
    ] {
        assert!(expand(property, function).is_ok(), "{property}");
    }
    for property in [
        "|r| r",
        "|r| r == cell",
        "|r| match cell { Ok(v) => v, Err(e) => e }",
        "|r| match r { Ok(v) => v }",
        "|r| match r { Ok(v) => v, Ok(e) => e }",
        "|r| match r { Ok(v) if cell => v, Err(e) => e }",
        "|r| match r { Ok(cell) => cell, Err(e) => e }",
        "|r| match r { Ok(r) => r, Err(e) => e }",
        "|r| match r { Ok(v) => old(v), Err(e) => e }",
        "|r| match r { Ok(v) => v, Err(e) => v }",
        "|r| match r { Ok(v) => v, _ => true }",
    ] {
        assert!(expand(property, function).is_err(), "{property}");
    }
    for output in [
        "Result<bool, u8>",
        "Result<bool, bool, bool>",
        "local::Result<bool, bool>",
        "Result<Result<bool, bool>, bool>",
    ] {
        assert!(expand("|r| true", &function.replace("Result<bool, bool>", output)).is_err());
    }
}

#[test]
fn pure_postconditions_have_no_final_parameter() {
    for property in [
        "|returned| returned == value",
        "|returned| returned == old(value)",
    ] {
        let expanded = expand(property, "fn identity(value: bool) -> bool { value }").unwrap();
        let syntax: syn::ItemFn = syn::parse2(expanded).unwrap();
        let syn::Stmt::Expr(syn::Expr::Block(block), _) = &syntax.block.stmts[0] else {
            panic!("annotation block")
        };
        let syn::Stmt::Item(syn::Item::Fn(predicate)) = &block.block.stmts[0] else {
            panic!("linked predicate")
        };
        assert_eq!(predicate.sig.inputs.len(), 2);
        assert_eq!(syntax.block.stmts.len(), 2);
    }
}

#[test]
fn u32_isar_observations_preserve_scalar_types() {
    let property = r##"r#"lemma replacement: "True""#"##;
    let function = "fn replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> { Ok(*target) }";
    let expanded = expand(property, function).unwrap().to_string();
    for parameter in [
        "__issy_entry_0 : u32 ,",
        "__issy_entry_1 : u32 ,",
        "__issy_entry_2 : bool ,",
        "__issy_final : u32 ,",
    ] {
        assert!(expanded.contains(parameter), "{expanded}");
    }
    for changed in [
        function.replace("&mut u32", "&mut bool"),
        function.replace("&mut u32", "u32"),
        function.replace("Result<u32, u32>", "Result<u32, bool>"),
        function.replace("Result<u32, u32>", "u32"),
        // A second cell must be a `&mut u32`; `post_two_cell.rs` admits that shape.
        function.replace("requested: u32", "requested: &mut bool"),
        function.replace("requested: u32", "requested: u64"),
    ] {
        assert!(expand(property, &changed).is_err(), "{changed}");
    }
    assert!(expand("|returned| true", function).is_err());
}

#[test]
fn isar_references_resolve_to_offered_observations() {
    let refusal = |text: &str, function: &str| {
        let attribute = format!("r#\"{text}\"#");
        let error = expand_post(attribute.parse().unwrap(), function.parse().unwrap()).err()?;
        // The refusal spans the whole literal: a literal has no stable subspans.
        assert_eq!(error.span().byte_range(), 0..attribute.len());
        Some(error.to_string())
    };
    let offers = "which offers entry_enabled, entry_target, returned, final_target";
    for text in [
        // The header binds a lemma name; it is not a reference.
        r#"lemma entry_check: "returned = entry_target \<and> final_target = entry_enabled""#,
        r#"lemma x: "Entry_target \<and> returned_value \<and> x_entry_target \<and> 'entry_a""#,
        r#"lemma x: "returned" by (simp add: entry_target)"#,
    ] {
        assert_eq!(refusal(text, FUNCTION), None, "{text}");
    }
    for (text, offset) in [
        (r#"lemma x: "final_enabled = entry_target""#, 10),
        (r#"lemma x: \<open>entry_target' = returned\<close>"#, 16),
        (r#"lemma x: "True" by (simp add: entry_missing)"#, 30),
        (r#"lemma x: "True" (* final_note *)"#, 19),
        (r#"lemma x: "(_entry_other)""#, 12),
    ] {
        let error = refusal(text, FUNCTION).expect(text);
        let expected = format!("Isar reference at byte {offset} is not an observation");
        assert!(
            error.contains(&expected) && error.ends_with(offers),
            "{text}: {error}"
        );
    }
    let pure = "fn identity(value: bool) -> bool { value }";
    assert_eq!(refusal(r#"lemma x: "returned = entry_value""#, pure), None);
    assert!(
        refusal(r#"lemma x: "returned = final_value""#, pure)
            .unwrap()
            .ends_with("which offers entry_value, returned")
    );
    let word = "fn f(target: &mut u32, allowed: bool) -> Result<u32, u32> { Ok(*target) }";
    assert!(
        refusal(r#"lemma x: "final_allowed = entry_allowed""#, word)
            .unwrap()
            .ends_with("which offers entry_target, entry_allowed, returned, final_target")
    );
    assert!(
        expand("|returned| true", word)
            .unwrap_err()
            .contains("u32 observations require an Isar statement")
    );
}

const DISPATCH: &str = "pub fn dispatch(slot: Slot, notification: u32, owner: Option<u32>) -> Decision { let _ = (slot, notification, owner); Decision::Stale }";
const DISPATCH_CLAIM: &str = r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active entry_notification then (if entry_owner = Some entry_notification then Decision.Ready else Decision.NeedsOwner) else Decision.Stale)""#;

fn isar(text: &str, function: &str) -> Result<String, String> {
    let attribute = syn::LitStr::new(text, proc_macro2::Span::call_site());
    expand_post(quote::quote!(#attribute), function.parse().unwrap())
        .map(|tokens| tokens.to_string())
        .map_err(|error| error.to_string())
}

#[test]
fn outcome_targets_copy_named_types_and_observe_entries_and_return() {
    let expanded = isar(DISPATCH_CLAIM, DISPATCH).unwrap();
    for parameter in [
        "__issy_entry_0 : Slot ,",
        "__issy_entry_1 : u32 ,",
        "__issy_entry_2 : Option < u32 > ,",
        "__issy_returned : Decision ,)",
    ] {
        assert!(expanded.contains(parameter), "{expanded}");
    }
    assert!(!expanded.contains("__issy_final"), "{expanded}");
    for function in [
        DISPATCH.replace("Option<u32>", "::core::option::Option<u32>"),
        DISPATCH.replace(
            "Option<u32>",
            "::std::option::Option<::core::primitive::u32>",
        ),
        DISPATCH.replace("notification: u32", "notification: bool"),
        DISPATCH.replace("slot: Slot", "slot: r#Slot"),
        "fn f(flag: bool) -> Decision { Decision::Stale }".to_string(),
    ] {
        assert!(isar(r#"lemma x: "True""#, &function).is_ok(), "{function}");
    }
}

#[test]
fn outcome_targets_refuse_closures_proofs_and_unexposed_projections() {
    let closure = expand("|returned| true", DISPATCH).unwrap_err();
    assert!(
        closure.contains("Option<u32> and named observations require an Isar statement"),
        "{closure}"
    );
    for proof in [" by simp", "\nproof -\n  show ?thesis by simp\nqed"] {
        let error = isar(&format!("{DISPATCH_CLAIM}{proof}"), DISPATCH).unwrap_err();
        assert!(error.contains("admits no proof body"), "{error}");
    }
    // F3: the final state of an input is not an observation of this profile.
    let text = r#"lemma unexposed: "entry_slot = Slot.Active entry_notification \<longrightarrow> final_slot = entry_slot""#;
    let error = isar(text, DISPATCH).unwrap_err();
    let offset = text.find("final_slot").unwrap();
    assert!(
        error.contains(&format!(
            "Isar reference at byte {offset} is not an observation"
        )) && error.ends_with("which offers entry_slot, entry_notification, entry_owner, returned"),
        "{error}"
    );
}

#[test]
fn outcome_targets_admit_only_their_signature_shapes() {
    for function in [
        DISPATCH.replace("slot: Slot", "slot: &mut Slot"),
        DISPATCH.replace("slot: Slot", "slot: &Slot"),
        DISPATCH.replace("notification: u32", "notification: &mut u32"),
        DISPATCH.replace("slot: Slot", "slot: protocol::Slot"),
        DISPATCH.replace("slot: Slot", "slot: Slot<u32>"),
        DISPATCH.replace("slot: Slot", "slot: Self"),
        DISPATCH.replace("slot: Slot", "slot: u8"),
        DISPATCH.replace("Option<u32>", "Option<u64>"),
        DISPATCH.replace("Option<u32>", "Option<Slot>"),
        DISPATCH.replace("Option<u32>", "Option<&u32>"),
        DISPATCH.replace("Option<u32>", "local::Option<u32>"),
        DISPATCH.replace("Option<u32>", "::core::result::Option<u32>"),
        DISPATCH.replace("-> Decision", "-> bool"),
        DISPATCH.replace("-> Decision", "-> Result<bool, bool>"),
        DISPATCH.replace("-> Decision", "-> Option<u32>"),
        DISPATCH.replace("-> Decision", "-> protocol::Decision"),
        DISPATCH.replace("-> Decision", "-> char"),
        DISPATCH.replace("-> Decision", "-> Self"),
        DISPATCH.replace("-> Decision", ""),
        DISPATCH.replace("pub fn dispatch(", "pub fn dispatch<T>("),
        DISPATCH.replace("pub fn", "pub async fn"),
        DISPATCH.replace("(slot: Slot,", "(&self, slot: Slot,"),
        "fn f(target: &mut u32) -> Decision { Decision::Stale }".to_string(),
        "fn f() -> Decision { Decision::Stale }".to_string(),
    ] {
        assert!(isar(r#"lemma x: "True""#, &function).is_err(), "{function}");
    }
    let mixed = isar(
        r#"lemma x: "True""#,
        "fn f(slot: Slot, target: &mut u32) -> Result<u32, u32> { Ok(*target) }",
    )
    .unwrap_err();
    assert!(
        mixed.contains("Option<u32> and named observations require an Isar statement, no &mut input, and a named return"),
        "{mixed}"
    );
}

/// Type-checks `source` as a stable library crate; returns the compiler diagnostics on failure.
fn compile(source: &str) -> Result<(), String> {
    compile_against(source, None)
}

/// [`compile`], with `core` in the extern prelude naming the metadata at `core`.
fn compile_against(source: &str, core: Option<&std::path::Path>) -> Result<(), String> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("lib.rs");
    std::fs::write(&path, source).unwrap();
    let mut command =
        std::process::Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into()));
    command.args([
        "--edition",
        "2024",
        "--crate-type",
        "lib",
        "--emit",
        "metadata",
        "-A",
        "warnings",
    ]);
    if let Some(core) = core {
        command
            .arg("--extern")
            .arg(format!("core={}", core.display()));
    }
    let output = command
        .arg("--out-dir")
        .arg(directory.path())
        .arg(&path)
        .output()
        .unwrap();
    if output.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).into_owned())
    }
}

/// The expansion with its verification-only attributes removed, so that stable
/// rustc type-checks the linked predicate.
fn verification_view(expanded: &str) -> String {
    let view = match expanded.split_once("# [charon :: issy :: isar_v2 (") {
        Some((head, rest)) => {
            let (_, tail) = rest.split_once(")] ").expect("isar metadata end");
            format!("{head}{tail}")
        }
        None => expanded.to_string(),
    };
    view.replacen("# [cfg (issy_verify)]", "", 1)
        .replacen("# [charon :: postcondition]", "", 1)
}

/// `view` with a constant beside the linked predicate that fixes its type.
fn pinned(view: &str, ty: &str) -> String {
    let predicate = "fn issy_postcondition";
    assert_eq!(view.matches(predicate).count(), 1, "{view}");
    view.replacen(
        predicate,
        &format!("const _: {ty} = issy_postcondition; {predicate}"),
        1,
    )
}

// Signatures in each profile, with the linked predicate's type in Rust's own spelling.
const STAND_IN_CASES: &[(&str, &str, &str)] = &[
    (
        "|returned| returned != x",
        "pub fn negate(x: bool) -> bool { !x }",
        "fn(bool, bool) -> bool",
    ),
    (
        "|r| match r { Ok(v) => v == cell, Err(e) => !e }",
        "pub fn check(flag: bool, cell: &mut bool) -> Result<bool, bool> { *cell = flag; if flag { Ok(flag) } else { Err(flag) } }",
        "fn(bool, bool, Result<bool, bool>, bool) -> bool",
    ),
    (
        r#""lemma x: \"True\"""#,
        "pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> { let previous = *target; if allowed { *target = requested; Ok(previous) } else { Err(previous) } }",
        "fn(u32, u32, bool, Result<u32, u32>, u32) -> bool",
    ),
    (
        r#""lemma x: \"True\"""#,
        "pub fn dispatch(slot: Slot, notification: u32, owner: Option<u32>) -> Decision { let _ = (slot, notification, owner); Decision::Stale }",
        "fn(Slot, u32, Option<u32>, Decision) -> bool",
    ),
];
const STAND_IN_TYPES: &str = "pub enum Slot { Free } pub enum Decision { Stale }\n";

#[test]
fn a_stand_in_core_cannot_change_the_linked_predicate() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("stand_in.rs");
    // Under the name `core`, this `bool` makes `!x` return `x`, and `Result`
    // and `Option` are look-alikes.
    std::fs::write(
        &source,
        "pub mod primitive {\n\
         #[allow(non_camel_case_types)] #[derive(Clone, Copy)] pub struct bool(pub ::core::primitive::bool);\n\
         impl ::core::ops::Not for bool { type Output = bool; fn not(self) -> bool { self } }\n\
         #[allow(non_camel_case_types)] #[derive(Clone, Copy)] pub struct u32;\n\
         }\n\
         pub mod result { pub enum Result<T, E> { Err(T), Ok(E) } }\n\
         pub mod option { pub enum Option<T> { None, Some(T) } }\n",
    )
    .unwrap();
    let core = directory.path().join("libstand_in.rmeta");
    let built = std::process::Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into()))
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit",
            "metadata",
        ])
        .args(["--crate-name", "stand_in", "-o"])
        .arg(&core)
        .arg(&source)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let mut controls = 0;
    for (attribute, function, ty) in STAND_IN_CASES {
        let expanded = expand(attribute, function).unwrap().to_string();
        let view = pinned(&verification_view(&expanded), ty);
        assert!(!view.contains("core"), "{view}");
        let source = format!("{STAND_IN_TYPES}{view}");
        compile(&source).unwrap();
        // The stand-in reaches neither the predicate nor the function.
        compile_against(&source, Some(&core)).unwrap();
        // Control: the first input respelled through `::core` takes the stand-in.
        for scalar in ["bool", "u32"] {
            let spelled = source.replacen(
                &format!("__issy_entry_0 : {scalar} ,"),
                &format!("__issy_entry_0 : :: core :: primitive :: {scalar} ,"),
                1,
            );
            if spelled != source {
                compile(&spelled).unwrap_or_else(|error| panic!("{function}: {error}"));
                let error = compile_against(&spelled, Some(&core)).unwrap_err();
                assert!(error.contains("E0308"), "{function}: {error}");
                controls += 1;
            }
        }
    }
    assert_eq!(controls, 3);
}

#[test]
fn outcome_predicates_resolve_named_types_outside_the_body() {
    // Items in the body shadow both copied names; the predicate must not see them.
    let function = "pub fn dispatch(slot: Slot, owner: Option<u32>) -> Decision {
        type Slot<T> = core::option::Option<T>;
        struct Decision;
        use core::primitive::u8 as Option;
        let _: Slot<u32> = owner;
        let _: Option = 0;
        let _ = (Decision, slot);
        crate::Decision::Stale
    }";
    let types = "pub enum Slot { Free } pub enum Decision { Stale }\n";
    let expanded = isar(r#"lemma x: "returned = Decision.Stale""#, function).unwrap();
    let view = verification_view(&expanded);
    assert!(view.contains("fn issy_postcondition"), "{view}");
    assert!(
        !view.contains("charon") && !view.contains("issy_verify"),
        "{view}"
    );
    compile(&format!("{types}{view}")).unwrap();
    // Control: the same predicate beside the body items fails to resolve.
    let signature = "-> Decision {";
    assert_eq!(view.matches(signature).count(), 1, "{view}");
    let beside = view.replacen(signature, "-> Decision { type Slot<T> = Option<T>;", 1);
    let error = compile(&format!("{types}{beside}")).unwrap_err();
    assert!(error.contains("E0107"), "{error}");
}

// The predicate's bare `bool` and the signature's `Result` resolve at the call
// site. A module item of either name reaches them as it reaches the signature.
// Unless it is the builtin `bool` or `core::result::Result`, the verification
// build fails or Horatio refuses the capture: its observation types are the
// builtin `bool` and `u32` and the foreign `core::result::Result` only.
#[test]
fn module_items_named_bool_or_result_reach_the_predicate_as_the_signature() {
    let shadow =
        "#[allow(non_camel_case_types)] #[derive(Clone, Copy, PartialEq)] pub struct bool;\n";
    // Through `::core` the signature keeps the primitive, so only the predicate's
    // return is shadowed; every predicate body is a primitive `bool`.
    let spelled = "pub fn same(x: ::core::primitive::bool) -> ::core::primitive::bool { x }";
    for attribute in [
        "|returned| returned == x",
        "|returned| returned",
        r#""lemma x: \"True\"""#,
    ] {
        let view = verification_view(&expand(attribute, spelled).unwrap().to_string());
        compile(&view).unwrap();
        let error = compile(&format!("{shadow}{view}")).unwrap_err();
        assert!(error.contains("E0308"), "{attribute}: {error}");
    }
    // Spelled bare, the signature and the predicate share the struct. This
    // compiles; the capture's `bool` is then an ADT, not `Literal(Bool)`.
    let bare = "pub fn same(x: bool) -> bool { x }";
    let view = verification_view(&expand("|returned| returned", bare).unwrap().to_string());
    compile(&format!(
        "{shadow}{}",
        pinned(&view, "fn(bool, bool) -> bool")
    ))
    .unwrap();
    let view = verification_view(
        &expand("|returned| returned == x", bare)
            .unwrap()
            .to_string(),
    );
    let error = compile(&format!("{shadow}{view}")).unwrap_err();
    assert!(error.contains("E0308"), "{error}");
    // A local `Result` is the signature's and the arms'. This compiles; the
    // capture's carrier is then a local ADT, not `core::result::Result`.
    let local = "pub enum Result<T, E> { Ok(T), Err(E) }\n";
    let function = "pub fn check(flag: bool) -> Result<bool, bool> { Result::Ok(flag) }";
    let expanded = expand("|r| match r { Ok(v) => v, Err(e) => !e }", function).unwrap();
    let view = pinned(
        &verification_view(&expanded.to_string()),
        "fn(bool, Result<bool, bool>) -> bool",
    );
    assert!(view.contains("Result :: Ok (__issy_payload)"), "{view}");
    compile(&format!("{local}{view}")).unwrap();
    // An alias to the standard `Result` is that `Result`, variants included.
    let alias = "pub type Result<T, E> = ::core::result::Result<E, T>;\n";
    let view = pinned(
        &verification_view(&expanded.to_string()),
        "fn(bool, ::core::result::Result<bool, bool>) -> bool",
    );
    compile(&format!("{alias}{view}")).unwrap();
}

// The macro reads its profile from tokens and the verifier reads its own from
// resolved types. Here the macro admits the word profile while every resolved
// type is `bool`; predicate and function agree, and the proof concerns the latter.
#[test]
fn an_alias_can_make_the_admitted_and_verified_profiles_differ() {
    let alias = "#[allow(non_camel_case_types)] pub type u32 = bool;\n";
    let function = "pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> { let previous = *target; if allowed { *target = requested; Ok(previous) } else { Err(previous) } }";
    let expanded = expand(r#""lemma x: \"True\"""#, function).unwrap();
    let view = pinned(
        &verification_view(&expanded.to_string()),
        "fn(bool, bool, bool, Result<bool, bool>, bool) -> bool",
    );
    let function = "const _: fn(&mut bool, bool, bool) -> Result<bool, bool> = try_replace;\n";
    compile(&format!("{alias}{view}\n{function}")).unwrap();
}

#[test]
fn body_items_named_bool_or_result_do_not_reach_the_predicate() {
    let items = "#[allow(non_camel_case_types, dead_code)] struct bool; \
                 #[allow(dead_code)] enum Result<T, E> { Ok(T), Err(E) }";
    let function = format!(
        "pub fn check(flag: bool, cell: &mut bool) -> Result<bool, bool> {{ {items} *cell = flag; Ok(flag) }}"
    );
    let expanded = expand(
        "|r| match r { Ok(v) => v == cell, Err(e) => !e }",
        &function,
    )
    .unwrap();
    let view = pinned(
        &verification_view(&expanded.to_string()),
        "fn(bool, bool, Result<bool, bool>, bool) -> bool",
    );
    compile(&view).unwrap();
    // Control: the same items beside the predicate take its copied names.
    let beside = view.replacen("const _:", &format!("{items} const _:"), 1);
    let error = compile(&beside).unwrap_err();
    assert!(error.contains("check::bool"), "{error}");
}

#[test]
fn identifier_length_is_bounded_before_binder_comparison() {
    let long = format!("cafe{}", "\u{301}".repeat(64));
    for function in [
        format!("fn f({long}: bool) -> bool {{ true }}"),
        format!("fn f({long}: bool, {long}: bool) -> bool {{ true }}"),
        format!("async fn f({long}: bool) -> bool {{ true }}"),
    ] {
        let error = expand("|returned| returned", &function).unwrap_err();
        assert!(error.contains("identifier exceeds 64 bytes"), "{error}");
    }
}

#[test]
fn post_and_term_keep_their_existing_depth_acceptance() {
    for levels in [32, 33] {
        let predicate = format!("|returned| {}enabled", "!".repeat(levels - 1));
        assert!(expand(&predicate, FUNCTION).is_ok(), "post depth {levels}");
    }
    let predicate = format!("|returned| {}enabled", "!".repeat(33));
    assert!(
        expand(&predicate, FUNCTION)
            .unwrap_err()
            .contains("postcondition depth exceeds 32")
    );
    for levels in [31, 32] {
        let term = format!(
            "term {}True{}",
            "(".repeat(levels - 1),
            ")".repeat(levels - 1)
        );
        assert!(
            belle::frontend::expand(term.parse().unwrap()).is_ok(),
            "term depth {levels}"
        );
    }
    let term = format!("term {}True{}", "(".repeat(32), ")".repeat(32));
    assert!(belle::frontend::expand(term.parse().unwrap()).is_err());
}

#[test]
fn return_and_result_payloads_use_normalized_binder_identity() {
    assert!(
        expand(
            "|résultat| re\u{301}sultat == café",
            "fn f(cafe\u{301}: bool) -> bool { café }"
        )
        .is_ok()
    );
    assert!(
        expand("|cafe\u{301}| true", "fn f(café: bool) -> bool { café }")
            .unwrap_err()
            .contains("shadows a parameter")
    );
    let result = "fn f(café: bool) -> Result<bool, bool> { Ok(café) }";
    assert!(
        expand(
            "|r| match r { Ok(cafe\u{301}) => true, Err(e) => true }",
            result
        )
        .is_err()
    );
    assert!(
        expand(
            "|r| match r { Ok(cafe\u{301}v) => cafév, Err(e) => true }",
            result
        )
        .is_ok()
    );
}

// A statement of exactly `bytes` decoded bytes, placed on the second line.
fn isar_attribute(bytes: usize) -> TokenStream {
    let proposition = "x".repeat(bytes - "lemma big: \"\"".len());
    format!("\n    r#\"lemma big: \"{proposition}\"\"#")
        .parse()
        .unwrap()
}

#[test]
fn isar_statements_have_the_isar_source_budget() {
    let accepted = expand_post(isar_attribute(10 * 1024), FUNCTION.parse().unwrap());
    assert!(accepted.is_ok());
    let limit = expand_post(
        isar_attribute(belle::isar::MAX_SOURCE_BYTES),
        FUNCTION.parse().unwrap(),
    );
    assert!(limit.is_ok());
    let refused = expand_post(isar_attribute(17 * 1024), FUNCTION.parse().unwrap()).unwrap_err();
    assert!(matches!(refused, Error::TokenBudget(_)));
    assert!(
        refused
            .to_string()
            .contains("Isar statement exceeds 16384 bytes")
    );
    assert_eq!(refused.span().start().line, 2);
    assert_eq!(refused.span().start().column, 4);
}

// Model the invisible groups supplied for forwarded macro fragments.
fn transparent(mut tokens: TokenStream, levels: usize) -> TokenStream {
    let span = tokens.clone().into_iter().next().unwrap().span();
    for _ in 0..levels {
        let mut group = Group::new(Delimiter::None, tokens);
        group.set_span(span);
        tokens = TokenTree::Group(group).into();
    }
    tokens
}

#[test]
fn transparent_isar_literals_keep_the_decoded_budget_and_source_span() {
    for levels in [1, 32] {
        for bytes in [2 * 1024, belle::isar::MAX_SOURCE_BYTES] {
            assert!(
                expand_post(
                    transparent(isar_attribute(bytes), levels),
                    FUNCTION.parse().unwrap(),
                )
                .is_ok(),
                "{bytes} decoded bytes in {levels} transparent groups"
            );
        }
        let refused = expand_post(
            transparent(isar_attribute(belle::isar::MAX_SOURCE_BYTES + 1), levels),
            FUNCTION.parse().unwrap(),
        )
        .unwrap_err();
        assert!(matches!(refused, Error::TokenBudget(_)));
        assert!(
            refused
                .to_string()
                .contains("Isar statement exceeds 16384 bytes")
        );
        assert_eq!(refused.span().start().line, 2);
        assert_eq!(refused.span().start().column, 4);
    }
    // The literal spelling may exceed 16 KiB when its decoded source does not.
    let escaped = format!(
        "\"lemma big: \\\"{}\\\"\"",
        "\\x78".repeat(10 * 1024 - "lemma big: \"\"".len())
    );
    assert!(
        expand_post(
            transparent(escaped.parse().unwrap(), 1),
            FUNCTION.parse().unwrap(),
        )
        .is_ok()
    );
}

#[test]
fn transparent_attributes_retain_nonliteral_budgets_and_predicate_depth() {
    let refused = expand_post(
        transparent(isar_attribute(2048), 33),
        FUNCTION.parse().unwrap(),
    )
    .unwrap_err();
    assert!(matches!(refused, Error::TokenBudget(_)));
    assert!(
        refused
            .to_string()
            .contains("transparent group depth exceeds 32")
    );

    let mut nonliteral = isar_attribute(2048);
    nonliteral.extend("+ true".parse::<TokenStream>().unwrap());
    let parenthesized: TokenStream =
        TokenTree::Group(Group::new(Delimiter::Parenthesis, isar_attribute(2048))).into();
    for attribute in [transparent(nonliteral, 1), parenthesized] {
        let refused = expand_post(attribute, FUNCTION.parse().unwrap()).unwrap_err();
        assert!(matches!(refused, Error::TokenBudget(_)));
        assert!(refused.to_string().contains("literal exceeds 1024 bytes"));
    }

    assert!(
        expand_post(
            transparent("|returned| true".parse().unwrap(), 32),
            FUNCTION.parse().unwrap(),
        )
        .is_ok()
    );
    let predicate = format!("|returned| {}returned", "!".repeat(32));
    assert!(
        expand_post(
            transparent(predicate.parse().unwrap(), 1),
            FUNCTION.parse().unwrap(),
        )
        .is_ok()
    );
    let predicate = format!("|returned| {}returned", "!".repeat(33));
    let refused = expand_post(
        transparent(predicate.parse().unwrap(), 1),
        FUNCTION.parse().unwrap(),
    )
    .unwrap_err();
    assert!(
        refused
            .to_string()
            .contains("postcondition depth exceeds 32")
    );
}

fn unwrap_transparent(mut tokens: TokenStream, levels: usize) -> TokenStream {
    for _ in 0..levels {
        let mut stream = tokens.into_iter();
        let Some(TokenTree::Group(group)) = stream.next() else {
            panic!("transparent group")
        };
        assert_eq!(group.delimiter(), Delimiter::None);
        assert!(stream.next().is_none());
        tokens = group.stream();
    }
    tokens
}

#[test]
fn transparent_items_and_blocks_keep_attributes_opaque_tokens_and_spans() {
    let function = format!(
        "#[inline]\n#[doc = \"{}\"]\nfn f(value: bool) -> bool {{\n#![allow(unused)]\nlet _large = \"{}\";\nlet _deep = {}true{};\nvalue\n}}",
        "x".repeat(4096),
        "x".repeat(4096),
        "{".repeat(40),
        "}".repeat(40),
    );
    let mut original: Vec<TokenTree> = function
        .parse::<TokenStream>()
        .unwrap()
        .into_iter()
        .collect();
    let TokenTree::Group(body) = original.pop().unwrap() else {
        panic!("body")
    };
    let attributes: TokenStream = original[..4].iter().cloned().collect();
    let body_tokens: Vec<TokenTree> = body.stream().into_iter().collect();
    let item_span = original[0].span();
    original.extend(transparent(TokenTree::Group(body.clone()).into(), 32));
    let expanded = expand_post(
        "|returned| returned == value".parse().unwrap(),
        transparent(original.into_iter().collect(), 32),
    )
    .unwrap();
    let TokenTree::Group(item_wrapper) = expanded.clone().into_iter().next().unwrap() else {
        panic!("item wrapper")
    };
    assert_eq!(item_wrapper.span().start(), item_span.start());
    assert_eq!(item_wrapper.span().end(), item_span.end());
    let mut expanded: Vec<TokenTree> = unwrap_transparent(expanded, 32).into_iter().collect();
    assert_eq!(
        expanded[..4]
            .iter()
            .cloned()
            .collect::<TokenStream>()
            .to_string(),
        attributes.to_string()
    );
    let wrapper = expanded.pop().unwrap();
    assert_eq!(wrapper.span().start(), body.span().start());
    assert_eq!(wrapper.span().end(), body.span().end());
    let TokenTree::Group(expanded_body) = unwrap_transparent(wrapper.into(), 32)
        .into_iter()
        .next()
        .unwrap()
    else {
        panic!("expanded body")
    };
    assert_eq!(expanded_body.delimiter(), Delimiter::Brace);
    assert_eq!(expanded_body.span().start(), body.span().start());
    assert_eq!(expanded_body.span().end(), body.span().end());
    let emitted: Vec<TokenTree> = expanded_body.stream().into_iter().collect();
    // The inner attribute precedes the inserted cfg block; the remaining
    // statements stay verbatim in their own block, which keeps the body's span.
    let [.., TokenTree::Group(statements)] = emitted.as_slice() else {
        panic!("original statements")
    };
    assert_eq!(emitted.len(), 7);
    assert_eq!(statements.delimiter(), Delimiter::Brace);
    assert_eq!(statements.span().start(), body.span().start());
    assert_eq!(statements.span().end(), body.span().end());
    let statements: Vec<TokenTree> = statements.stream().into_iter().collect();
    for (actual, expected) in emitted[..3].iter().chain(&statements).zip(&body_tokens) {
        assert_eq!(actual.to_string(), expected.to_string());
        assert_eq!(actual.span().start(), expected.span().start());
        assert_eq!(actual.span().end(), expected.span().end());
    }
    assert_eq!(statements.len() + 3, body_tokens.len());
}

#[test]
fn transparent_function_fragments_retain_bounds_and_refusals() {
    for item in [
        transparent("fn f(value: bool) -> bool { value }".parse().unwrap(), 33),
        {
            let mut head: TokenStream = "fn f(value: bool) -> bool".parse().unwrap();
            head.extend(transparent("{ value }".parse().unwrap(), 33));
            head
        },
    ] {
        let refused = expand_post("|returned| returned".parse().unwrap(), item).unwrap_err();
        assert!(matches!(refused, Error::TokenBudget(_)));
        assert!(
            refused
                .to_string()
                .contains("transparent group depth exceeds 32")
        );
    }
    let mut head: TokenStream = "fn f(value: bool) -> bool".parse().unwrap();
    head.extend(transparent("(value)".parse().unwrap(), 1));
    let refused = expand_post("|returned| returned".parse().unwrap(), head).unwrap_err();
    assert!(
        refused
            .to_string()
            .contains("expected a function with a body")
    );

    let stacked = transparent(
        "#[issy::post(|returned| returned)] fn f(value: bool) -> bool { value }"
            .parse()
            .unwrap(),
        1,
    );
    let refused = expand_post("|returned| returned".parse().unwrap(), stacked).unwrap_err();
    assert!(
        refused
            .to_string()
            .contains("a function admits one postcondition annotation")
    );
    let head = format!("fn f(value: {}bool) -> bool {{ true }}", "&".repeat(70));
    let refused = expand_post(
        "|returned| returned".parse().unwrap(),
        transparent(head.parse().unwrap(), 1),
    )
    .unwrap_err();
    assert!(matches!(refused, Error::TokenBudget(_)));
}

// The expanded body: the inserted predicate block, then everything else.
fn expanded_body(expanded: TokenStream) -> Vec<TokenTree> {
    let Some(TokenTree::Group(body)) = expanded.into_iter().last() else {
        panic!("function body")
    };
    body.stream().into_iter().collect()
}

#[test]
fn bodies_are_emitted_verbatim_without_the_syntax_budget() {
    let statements: String = (0..200)
        .map(|index| format!("let _value{index} = !enabled || enabled;"))
        .collect();
    let deep = format!("{}true{}", "{".repeat(40), "}".repeat(40));
    let long = "x".repeat(4096);
    let body = format!(
        "{statements} let _deep = {deep}; let _long = \"{long}\"; let previous = *target; *target = enabled; previous"
    );
    let function =
        format!("/// {long}\nfn replace(enabled: bool, target: &mut bool) -> bool {{ {body} }}");
    let expanded = expand("|returned| returned == old(target)", &function).unwrap();
    let tokens = expanded_body(expanded);
    // `#`, `[cfg(issy_verify)]`, and the predicate block precede the original
    // statements, which keep their own block.
    let [_, _, _, TokenTree::Group(statements)] = tokens.as_slice() else {
        panic!("original statements")
    };
    assert_eq!(statements.delimiter(), Delimiter::Brace);
    assert_eq!(
        statements.stream().to_string(),
        body.parse::<TokenStream>().unwrap().to_string()
    );
}

#[test]
fn inner_attributes_precede_the_predicate_block() {
    let body = "#![allow(unused)] //! Inner documentation.\n enabled";
    let expanded = expand(
        "|returned| returned == enabled",
        &format!("fn keep(enabled: bool) -> bool {{ {body} }}"),
    )
    .unwrap();
    let tokens = expanded_body(expanded.clone());
    let original: Vec<TokenTree> = body.parse::<TokenStream>().unwrap().into_iter().collect();
    // Two inner attributes, then the predicate block, then the original statements.
    assert_eq!(
        TokenStream::from_iter(tokens[..6].iter().cloned()).to_string(),
        TokenStream::from_iter(original[..6].iter().cloned()).to_string()
    );
    assert_eq!(tokens[9..].len(), 1);
    let function: syn::ItemFn = syn::parse2(expanded).unwrap();
    assert_eq!(function.attrs.len(), 2);
    assert_eq!(function.block.stmts.len(), 2);
}

#[test]
fn signatures_retain_the_syntax_budget() {
    let deep = format!("fn f(value: {}bool) -> bool {{ true }}", "&".repeat(70));
    assert!(
        expand("|returned| returned", &deep)
            .unwrap_err()
            .contains("token budget")
    );
    let nested = format!(
        "fn f(value: {}bool{}) -> bool {{ true }}",
        "(".repeat(40),
        ")".repeat(40)
    );
    assert!(
        expand("|returned| returned", &nested)
            .unwrap_err()
            .contains("token budget")
    );
    assert!(
        expand("|returned| returned", "fn f(value: bool) -> bool;")
            .unwrap_err()
            .contains("expected a function with a body")
    );
}

#[test]
fn a_function_admits_one_postcondition_annotation() {
    for stacked in [
        "#[issy::post(|returned| !returned)]",
        "#[::issy::post(|returned| !returned)]",
        "#[post(|returned| !returned)]",
        r#"#[issy::post("lemma x: \"True\"")]"#,
    ] {
        let function = format!("#[inline]\n{stacked}\nfn f(value: bool) -> bool {{ value }}");
        let error = expand_post(
            "|returned| returned".parse().unwrap(),
            function.parse().unwrap(),
        )
        .unwrap_err();
        assert!(matches!(error, Error::Syntax(_)), "{stacked}");
        assert!(
            error
                .to_string()
                .contains("a function admits one postcondition annotation")
        );
        assert_eq!(error.span().start().line, 2, "{stacked}");
    }
    for other in [
        "#[inline]",
        "#[doc = \"post\"]",
        "#[other::post]",
        "#[cfg_attr(test, inline)]",
    ] {
        let function = format!("{other} fn f(value: bool) -> bool {{ value }}");
        assert!(expand("|returned| returned", &function).is_ok(), "{other}");
    }
}

#[test]
fn named_outcome_raw_body_keeps_its_nested_scope_and_inner_attributes() {
    let body = "#![allow(unused)] struct Slot; enum Decision { Local } let _body_literal = \""
        .to_owned()
        + &"x".repeat(4096)
        + "\"; Decision::Local";
    let function = format!("fn dispatch(slot: Slot, owner: Option<u32>) -> Decision {{ {body} }}");
    let tokens = expanded_body(expand(r##"r#"lemma x: "True""#"##, &function).unwrap());
    assert!(matches!(
        &tokens[..3],
        [
            TokenTree::Punct(_),
            TokenTree::Punct(_),
            TokenTree::Group(_)
        ]
    ));
    let TokenTree::Group(original) = tokens.last().unwrap() else {
        panic!("isolated body")
    };
    assert_eq!(
        original.stream().to_string(),
        body.parse::<TokenStream>()
            .unwrap()
            .into_iter()
            .skip(3)
            .collect::<TokenStream>()
            .to_string()
    );
}

#[test]
fn predicate_reference_bounds_precede_normalization_and_keep_raw_aliases() {
    let declaration = "a".repeat(belle::frontend::MAX_IDENTIFIER_BYTES);
    let function = format!("fn f({declaration}: bool) -> bool {{ {declaration} }}");
    assert!(expand(&format!("|r| r#{declaration}"), &function).is_ok());
    let long = format!("cafe{}", "\u{301}".repeat(256));
    let function = "fn f(cell: &mut bool) -> Result<bool, bool> { Ok(*cell) }";
    for predicate in [
        format!("|r| {long}"),
        format!("|r| old({long})"),
        format!("|r| match {long} {{ Ok(v) => v, Err(e) => e }}"),
    ] {
        let error = expand(&predicate, function).unwrap_err();
        assert!(
            error.contains("postcondition reference exceeds 66 bytes"),
            "{error}"
        );
    }
}
