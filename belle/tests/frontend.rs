//! Complete admission, generated Rust, and Vav capture semantics.

#![cfg(feature = "frontend")]

use belle::frontend::{Definition, Error, MAX_EXPRESSION_DEPTH, MAX_IDENTIFIER_BYTES};
use proc_macro2::{Ident, Span, TokenStream};
use proptest::prelude::*;
use quote::quote;
use vav::{assignment, boolean, record, vector};

#[test]
fn macro_admission_retains_existing_definition_rules() {
    for source in [
        "definition p where True",
        "definition p (x :: bool) where if x then False else True",
        "definition p (x :: bool) where missing",
        "definition p (x :: bool) (x :: bool) where x",
        "definition p where True;",
    ] {
        let tokens: TokenStream = source.parse().unwrap();
        assert_eq!(
            belle::frontend::expand(tokens.clone()).is_ok(),
            Definition::parse(tokens).is_ok(),
            "{source}"
        );
    }
}

#[test]
fn term_admission_rejects_effects_proof_claims_and_trailing_input() {
    for source in [
        "term",
        "term f()",
        "term x.field",
        "term *x",
        "term { x }",
        "term if True then x",
        "term True;",
        "term True term False",
        "lemma p where True",
        "term if x then f() else False",
    ] {
        assert!(
            matches!(
                belle::frontend::expand(source.parse().unwrap()),
                Err(Error::Syntax(_))
            ),
            "{source}"
        );
    }
}

#[test]
fn lowercase_boolean_literals_name_the_belle_spelling() {
    for (source, spelling) in [
        ("term true", "True"),
        ("term if x then false else True", "False"),
        (
            "definition p (x :: bool) where if x then True else false",
            "False",
        ),
    ] {
        let error = belle::frontend::expand(source.parse().unwrap()).unwrap_err();
        assert!(matches!(error, Error::Syntax(_)), "{source}");
        assert_eq!(
            error.to_string(),
            format!("Belle syntax: expected `{spelling}`; Belle capitalizes Boolean literals")
        );
    }
}

#[test]
fn term_admission_preserves_token_depth_and_occurrence_bounds() {
    let eight = "term if a then b else if c then d else if e then f else if g then h else False";
    assert!(belle::frontend::expand(eight.parse().unwrap()).is_ok());
    let nine = eight.replace("False", "i");
    let repeated = "term if a then a else if a then a else if a then a else if a then a else a";
    for source in [nine.as_str(), repeated] {
        let error = belle::frontend::expand(source.parse().unwrap()).unwrap_err();
        assert!(matches!(error, Error::Vav(_)), "{source}");
        assert_eq!(
            error.to_string(),
            "Belle Vav admission: a term captures at most eight identifier occurrences, counting repeats"
        );
    }
    let deep = format!("term {}True{}", "(".repeat(32), ")".repeat(32));
    assert!(matches!(
        belle::frontend::expand(deep.parse().unwrap()),
        Err(Error::Syntax(_))
    ));
    let excessive = format!("term {}", "True ".repeat(1025));
    assert!(matches!(
        belle::frontend::expand(excessive.parse().unwrap()),
        Err(Error::TokenBudget(_))
    ));
}

fn quotation(program: boolean::Program) -> boolean::Quotation {
    let term = program.lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn label(program: boolean::Program, first: bool, second: bool) -> bool {
    let condition = assignment::Quotation::new(
        quotation(program),
        assignment::Lengths {
            when_false: 0,
            when_true: 1,
        },
    )
    .unwrap();
    let program = record::Program::new(condition, record::Body::first(2).unwrap()).unwrap();
    !program.bind_boolean(&first, &[second]).unwrap().is_empty()
}

#[test]
fn definitions_enter_existing_owned_capture_boundaries() {
    let definition = Definition::parse(quote! {
        definition invert (value :: bool) where if value then False else True
    })
    .unwrap();
    assert_eq!(definition.name(), "invert");
    assert_eq!(definition.program().arity(), 1);
    let captured = vector::Program::new(quotation(definition.into_program()))
        .unwrap()
        .capture(vector::Environment::new(2, vec![false, true]).unwrap());
    for (index, expected) in [true, false].into_iter().enumerate() {
        let output = captured.apply(index).unwrap();
        assert_eq!(output.value(), expected);
        assert!(std::ptr::eq(output.captured(), &captured));
    }
    assert!(captured.apply(2).is_none());
}

#[test]
fn second_input_retains_its_exact_quotation_and_all_four_results() {
    for first in [false, true] {
        for second in [false, true] {
            let definition = Definition::parse(quote! {
                definition second (first :: bool) (second :: bool) where second
            })
            .unwrap();
            let lowered = definition.program().lower();
            assert_eq!(lowered.arity(), 2);
            assert_eq!(lowered.agda().unwrap().as_str(), "(param (fsuc fzero))");
            let wrong_slot = lowered.check_bytes(2, b"(param fzero)").err().unwrap();
            assert_eq!(wrong_slot.kind(), boolean::EncodingErrorKind::Parameter);
            let wrong_scope = lowered
                .check_bytes(3, b"(param (fsuc fzero))")
                .err()
                .unwrap();
            assert_eq!(wrong_scope.kind(), boolean::EncodingErrorKind::Arity);
            assert_eq!(label(definition.into_program(), first, second), second);
        }
    }
}

#[test]
fn second_input_preserves_the_complete_record_through_continuation() {
    let source = quote! {
        definition second (first :: bool) (second :: bool) where second
    };
    let condition = quotation(Definition::parse(source.clone()).unwrap().into_program());
    let assignment = assignment::Quotation::new(
        condition,
        assignment::Lengths {
            when_false: 0,
            when_true: 1,
        },
    )
    .unwrap();
    let program = record::Program::new(assignment, record::Body::first(2).unwrap()).unwrap();
    let consumer = record::continuation::Continuation::new(
        false,
        quotation(Definition::parse(source).unwrap().into_program()),
    )
    .unwrap();
    for first in [false, true] {
        for second in [false, true] {
            let captures = [second];
            let returned = program.bind_boolean(&first, &captures).unwrap();
            assert!(std::ptr::eq(returned.witness(), &first));
            assert_eq!(returned.len(), usize::from(second));
            for index in 0..=2 {
                assert_eq!(returned.get(index), (second && index == 0).then_some(true));
            }
            assert_eq!(consumer.apply(&returned), second);
            assert!(std::ptr::eq(returned.witness(), &first));
            assert_eq!(*returned.witness(), first);
            assert_eq!(returned.get(0), second.then_some(true));
            assert!(matches!(
                program.bind_boolean(&first, &[]),
                Err(record::Error::Captures)
            ));
            assert_eq!(captures, [second]);
        }
    }
}

#[test]
fn generated_rust_preserves_macro_hygiene_raw_names_and_parameter_order() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let macro_root = root.join("macros");
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::create_dir_all(macro_root.join("src")).unwrap();
    std::fs::write(
        root.join("Cargo.toml"),
        r#"
[package]
name = "belle-compiler-regression"
version = "0.0.0"
edition = "2024"
[dependencies]
belle-regression-macros = { path = "macros" }
[workspace]
"#,
    )
    .unwrap();
    let belle_path = env!("CARGO_MANIFEST_DIR")
        .replace('\\', "\\\\")
        .replace('"', "\\\"");
    std::fs::write(
        macro_root.join("Cargo.toml"),
        format!(
            r#"
[package]
name = "belle-regression-macros"
version = "0.0.0"
edition = "2024"
[lib]
proc-macro = true
[dependencies]
belle = {{ path = "{belle_path}", features = ["frontend"] }}
proc-macro2 = "1"
quote = "1"
"#
        ),
    )
    .unwrap();
    std::fs::copy(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.lock"),
        root.join("Cargo.lock"),
    )
    .unwrap();
    std::fs::write(
        macro_root.join("src/lib.rs"),
        r#"
use belle::frontend::Definition;
use proc_macro::TokenStream;
use proc_macro2::{Ident, Span};
use quote::quote;

#[proc_macro]
pub fn belle(input: TokenStream) -> TokenStream {
    match Definition::parse(input.into()) {
        Ok(definition) => definition.rust().into(),
        Err(error) => error.to_compile_error().into(),
    }
}

#[proc_macro]
pub fn mixed_hygiene(_: TokenStream) -> TokenStream {
    let parameter = Ident::new("value", Span::call_site());
    let reference = Ident::new("value", Span::mixed_site());
    Definition::parse(quote! {
        definition hygienic (#parameter :: bool) where #reference
    }).unwrap().rust().into()
}
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.rs"),
        r#"
use belle_regression_macros::{belle, mixed_hygiene};
#[allow(non_camel_case_types, dead_code)]
type bool = u8;
mixed_hygiene!();
belle! { definition choose (condition :: bool) (value :: bool) where
    if condition then value else False }
belle! { definition r#match (r#type :: bool) where r#type }
belle! { definition café (café :: bool) where café }
belle! { definition second (first :: bool) (second :: bool) where second }
fn main() {
    for condition in [false, true] {
        assert_eq!(hygienic(condition), condition);
        assert_eq!(r#match(condition), condition);
        assert_eq!(café(condition), condition);
        for value in [false, true] {
            assert_eq!(choose(condition, value), condition && value);
            assert_eq!(second(condition, value), value);
        }
    }
}
"#,
    )
    .unwrap();
    let compiled = std::process::Command::new(env!("CARGO"))
        .args(["run", "--offline", "--quiet"])
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    std::fs::write(
        root.join("src/main.rs"),
        "use belle_regression_macros::belle;\nbelle! {\n    definition broken where\n    missing\n}\nbelle! {\n    definition also_broken where\n    else\n}\nfn main() {}\n",
    )
    .unwrap();
    let refused = std::process::Command::new(env!("CARGO"))
        .args(["check", "--offline", "--quiet"])
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .env("CARGO_TERM_COLOR", "never")
        .output()
        .unwrap();
    assert!(!refused.status.success());
    let diagnostic = String::from_utf8_lossy(&refused.stderr);
    for location in ["src/main.rs:4:5", "src/main.rs:8:5"] {
        assert!(diagnostic.contains(location), "{diagnostic}");
    }
}

#[test]
fn unsupported_forms_and_trailing_tokens_are_refused() {
    for source in [
        "lemma p where True",
        "definition p where true",
        "definition p (x :: u8) where True",
        "definition p (x :: bool, y :: bool) where x",
        "definition p where if True then False",
        "definition p where (True False)",
        "definition p where { True }",
        "definition p where True + False",
        "definition p where True;",
        "definition p where True definition q where False",
        "definition p (then :: bool) where True",
        "definition p (r#True :: bool) where True",
        "definition p (r#if :: bool) where r#if",
        "definition r#else where True",
        "definition r#where where True",
    ] {
        let error = Definition::parse(source.parse().unwrap()).err().unwrap();
        assert!(matches!(error, Error::Syntax(_)), "{source}: {error}");
        assert!(!error.to_compile_error().is_empty());
    }
}

#[test]
fn vav_resolves_names_and_checks_every_branch() {
    for source in [
        "definition p (x :: bool) (x :: bool) where x",
        "definition p (x :: bool) (r#x :: bool) where x",
        "definition p (café :: bool) (cafe\u{301} :: bool) where café",
        "definition p (x :: bool) where if True then x else missing",
    ] {
        assert!(
            matches!(
                Definition::parse(source.parse().unwrap()),
                Err(Error::Vav(_))
            ),
            "{source}"
        );
    }
    let definition = Definition::parse(quote! {
        definition identity (r#match :: bool) where r#match
    })
    .unwrap();
    assert_eq!(definition.program().arity(), 1);
}

#[test]
fn boundaries_refuse_excessive_syntax_before_elaboration() {
    let name = "n".repeat(MAX_IDENTIFIER_BYTES);
    assert!(Definition::parse(format!("definition {name} where True").parse().unwrap()).is_ok());
    assert!(matches!(
        Definition::parse(format!("definition {name}n where True").parse().unwrap()),
        Err(Error::Syntax(_))
    ));
    let raw = format!("r#{}", "n".repeat(MAX_IDENTIFIER_BYTES - 2));
    assert!(Definition::parse(format!("definition {raw} where True").parse().unwrap()).is_ok());
    assert!(matches!(
        Definition::parse(format!("definition {raw}n where True").parse().unwrap()),
        Err(Error::Syntax(_))
    ));
    let body = format!(
        "{}True{}",
        "(".repeat(MAX_EXPRESSION_DEPTH),
        ")".repeat(MAX_EXPRESSION_DEPTH)
    );
    assert!(matches!(
        Definition::parse(format!("definition p where {body}").parse().unwrap()),
        Err(Error::Syntax(_))
    ));
    let body = format!("{}True{}", "(".repeat(34), ")".repeat(34));
    assert!(matches!(
        Definition::parse(format!("definition p where {body}").parse().unwrap()),
        Err(Error::TokenBudget(_))
    ));
    let tokens = "True ".repeat(1025).parse().unwrap();
    assert!(matches!(
        Definition::parse(tokens),
        Err(Error::TokenBudget(_))
    ));
    let bindings = (0..9)
        .map(|i| format!("(p{i} :: bool)"))
        .collect::<String>();
    assert!(matches!(
        Definition::parse(
            format!("definition p {bindings} where True")
                .parse()
                .unwrap()
        ),
        Err(Error::Vav(_))
    ));
}

#[test]
fn rust_projection_must_fit_vav_budgets() {
    let tail = (0..29).fold(String::from("True"), |tail, _| {
        format!("if True then True else {tail}")
    });
    let tokens =
        format!("definition p where if True then if False then True else False else {tail}")
            .parse::<TokenStream>()
            .unwrap();
    assert!(vav::syntax::BoundedTokens::new(tokens.clone()).is_ok());
    assert!(matches!(Definition::parse(tokens), Err(Error::Vav(_))));
}

#[derive(Clone, Debug)]
enum Expression {
    Literal(bool),
    Parameter(bool),
    If(Box<Self>, Box<Self>, Box<Self>),
    Parenthesized(Box<Self>),
}

impl Expression {
    fn tokens(&self, first: &Ident, second: &Ident) -> TokenStream {
        match self {
            Self::Literal(true) => quote!(True),
            Self::Literal(false) => quote!(False),
            Self::Parameter(false) => quote!(#first),
            Self::Parameter(true) => quote!(#second),
            Self::If(condition, yes, no) => {
                let condition = condition.tokens(first, second);
                let yes = yes.tokens(first, second);
                let no = no.tokens(first, second);
                quote!(if #condition then #yes else #no)
            }
            Self::Parenthesized(inner) => {
                let inner = inner.tokens(first, second);
                quote!((#inner))
            }
        }
    }

    fn evaluate(&self, first: bool, second: bool) -> bool {
        match self {
            Self::Literal(value) => *value,
            Self::Parameter(false) => first,
            Self::Parameter(true) => second,
            Self::If(condition, yes, no) => if condition.evaluate(first, second) {
                yes
            } else {
                no
            }
            .evaluate(first, second),
            Self::Parenthesized(inner) => inner.evaluate(first, second),
        }
    }
}

fn expressions() -> impl Strategy<Value = Expression> {
    prop_oneof![
        any::<bool>().prop_map(Expression::Literal),
        any::<bool>().prop_map(Expression::Parameter)
    ]
    // Three ternary layers fit both input and generated-program budgets.
    .prop_recursive(3, 24, 3, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone(), inner.clone()).prop_map(|(c, y, n)| Expression::If(
                Box::new(c),
                Box::new(y),
                Box::new(n)
            )),
            inner.prop_map(|value| Expression::Parenthesized(Box::new(value))),
        ]
    })
}

proptest! {
    #[test]
    fn elaboration_preserves_boolean_meaning_and_alpha_renaming(expression in expressions()) {
        let mut canonical = None;
        for (first, second) in [("a", "b"), ("left", "right")] {
            let first = Ident::new(first, Span::call_site());
            let second = Ident::new(second, Span::call_site());
            let body = expression.tokens(&first, &second);
            let tokens = quote!(definition f (#first :: bool) (#second :: bool) where #body);
            let definition = Definition::parse(tokens.clone()).unwrap();
            let term = definition.program().lower();
            let bytes = term.agda().unwrap().as_str().to_owned();
            if let Some(previous) = &canonical { prop_assert_eq!(&bytes, previous); }
            canonical = Some(bytes);
            for a in [false, true] {
                for b in [false, true] {
                    let program = Definition::parse(tokens.clone()).unwrap().into_program();
                    let expected = expression.evaluate(a, b);
                    prop_assert_eq!(label(program, a, b), expected);
                    prop_assert_eq!(term.apply(&[a, b]), Ok(expected));
                }
            }
        }
    }

    #[test]
    fn tokenizable_text_never_panics(text in "[a-zA-Z0-9_():;{} ]{0,4096}") {
        if let Ok(tokens) = text.parse() {
            let _ = Definition::parse(tokens);
        }
    }
}

#[test]
fn assertion_admission_retains_definition_scope_and_bounds() {
    for source in [
        "definition p where True",
        "definition p (x :: bool) where if x then x else True",
        "definition p (x :: bool) where False",
        "definition p (x :: bool) where missing",
        "definition p (x :: bool) (x :: bool) where True",
        "definition p where True;",
        "definition p (a :: bool) (b :: bool) (c :: bool) (d :: bool) (e :: bool) (f :: bool) (g :: bool) (h :: bool) (i :: bool) where True",
        "definition p where f()",
    ] {
        assert_eq!(
            belle::frontend::expand(format!("assert {source}").parse().unwrap()).is_ok(),
            Definition::parse(source.parse().unwrap()).is_ok(),
            "{source}"
        );
    }
    for source in [
        "assert term True",
        "assert True",
        "assert definition p where",
    ] {
        assert!(belle::frontend::expand(source.parse().unwrap()).is_err());
    }
}
