//! Contract arguments, Agda obligation assembly, saved-module binding, and expansion.

#![cfg(feature = "frontend")]

use belle::frontend::{
    Error,
    contract::{self, Declaration, EmissionError, MAX_AGDA_BYTES, MAX_NAME_BYTES, ModuleName},
};
use proc_macro2::{TokenStream, TokenTree};
use proptest::prelude::*;

const ARGUMENTS: &str = r#"module = "Spec", predicate = "Law", proof = "law""#;

fn function(body: &str) -> String {
    format!(
        "fn f(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}"
    )
}

fn admit(source: &str) -> Result<Declaration, Error> {
    Declaration::parse(ARGUMENTS.parse().unwrap(), source.parse().unwrap())
}

fn arguments(attribute: &str) -> Result<Declaration, Error> {
    Declaration::parse(attribute.parse().unwrap(), function("x").parse().unwrap())
}

// The refusal must be a syntax error at `needle`, naming what it refuses.
fn refused_at(attribute: &str, needle: &str, message: &str) {
    let Err(Error::Syntax(error)) = arguments(attribute) else {
        panic!("expected a contract syntax refusal: {attribute}");
    };
    let start = attribute.find(needle).expect("needle in attribute");
    assert_eq!(
        error.span().byte_range(),
        start..start + needle.len(),
        "{attribute}"
    );
    assert_eq!(error.to_string(), message, "{attribute}");
}

#[test]
fn arguments_in_any_order_name_the_same_contract() {
    let declaration =
        arguments(r#"proof = "law", module = "Spec.Laws", predicate = "Law-2","#).unwrap();
    let contract = declaration.contract();
    assert_eq!(contract.module().as_str(), "Spec.Laws");
    assert_eq!(contract.predicate(), "Law-2");
    assert_eq!(contract.proof(), "law");
    assert_eq!(declaration.arity(), 2);
    let raw = arguments(r##"module = r"Spec", predicate = r#"Law"#, proof = "law""##).unwrap();
    assert_eq!(raw.contract(), arguments(ARGUMENTS).unwrap().contract());
}

#[test]
fn unknown_argument_is_refused_at_its_key() {
    for (attribute, key) in [
        (
            r#"module = "Spec", predicate = "Law", proof = "law", receipt = "r""#,
            "receipt",
        ),
        (
            r#"extra = "x", module = "Spec", predicate = "Law", proof = "law""#,
            "extra",
        ),
        (
            r#"Module = "Spec", predicate = "Law", proof = "law""#,
            "Module",
        ),
        (
            r#"r#module = "Spec", predicate = "Law", proof = "law""#,
            "r#module",
        ),
        (r#"type = "Spec", predicate = "Law", proof = "law""#, "type"),
    ] {
        refused_at(
            attribute,
            key,
            "unknown contract argument; expected `module`, `predicate`, or `proof`",
        );
    }
}

#[test]
fn duplicate_argument_is_refused_at_its_second_key() {
    for (attribute, key) in [
        (
            r#"module = "Spec", module = "Spec", predicate = "Law", proof = "law""#,
            "module",
        ),
        (
            r#"module = "Spec", predicate = "Law", predicate = "Law", proof = "law""#,
            "predicate",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = "law", proof = "other""#,
            "proof",
        ),
    ] {
        let Err(Error::Syntax(error)) = arguments(attribute) else {
            panic!("expected a duplicate refusal: {attribute}");
        };
        let second = attribute.rfind(&format!("{key} =")).unwrap();
        assert_eq!(error.span().byte_range(), second..second + key.len());
        assert_eq!(
            error.to_string(),
            format!("duplicate contract argument `{key}`")
        );
    }
}

#[test]
fn wrong_value_kind_is_refused_at_the_value_naming_its_key() {
    for (attribute, value, key) in [
        (
            r#"module = Spec, predicate = "Law", proof = "law""#,
            "Spec",
            "module",
        ),
        (
            r#"module = "Spec", predicate = 1, proof = "law""#,
            "1",
            "predicate",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = true"#,
            "true",
            "proof",
        ),
        (
            r#"module = b"Spec", predicate = "Law", proof = "law""#,
            "b\"Spec\"",
            "module",
        ),
        (
            r#"module = "Spec", predicate = 'L', proof = "law""#,
            "'L'",
            "predicate",
        ),
        (
            r#"module = "Spec"x, predicate = "Law", proof = "law""#,
            "\"Spec\"x",
            "module",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = include_str!("proof")"#,
            "include_str",
            "proof",
        ),
        (
            r#"module = "Spec", predicate = ("Law"), proof = "law""#,
            "(\"Law\")",
            "predicate",
        ),
        (
            r#"module = "Spec", predicate = -1, proof = "law""#,
            "-1",
            "predicate",
        ),
    ] {
        refused_at(
            attribute,
            value,
            &format!("contract argument `{key}` expects a string literal"),
        );
    }
}

#[test]
fn malformed_argument_lists_are_refused_at_the_offending_token() {
    for (attribute, needle, message) in [
        (
            r#"module("Spec"), predicate = "Law", proof = "law""#,
            "(\"Spec\")",
            "expected `=` after contract argument `module`",
        ),
        (
            r#"module = "Spec" predicate = "Law", proof = "law""#,
            "predicate",
            "expected `,` after contract argument `module`",
        ),
        (
            r#""module" = "Spec", predicate = "Law", proof = "law""#,
            "\"module\"",
            "expected a contract argument: `module`, `predicate`, or `proof`",
        ),
        (
            r#"module = "Spec",, predicate = "Law", proof = "law""#,
            ",,",
            "expected a contract argument: `module`, `predicate`, or `proof`",
        ),
    ] {
        let start = attribute.find(needle).unwrap();
        // `,,` reports the second comma.
        let (start, needle) = if needle == ",," {
            (start + 1, ",")
        } else {
            (start, needle)
        };
        let Err(Error::Syntax(error)) = arguments(attribute) else {
            panic!("expected a syntax refusal: {attribute}");
        };
        assert_eq!(
            error.span().byte_range(),
            start..start + needle.len(),
            "{attribute}"
        );
        assert_eq!(error.to_string(), message, "{attribute}");
    }
}

#[test]
fn each_missing_argument_is_named() {
    for (attribute, key) in [
        ("", "module"),
        (r#"predicate = "Law", proof = "law""#, "module"),
        (r#"module = "Spec", proof = "law""#, "predicate"),
        (r#"module = "Spec", predicate = "Law""#, "proof"),
        (r#"module = "Spec""#, "predicate"),
    ] {
        let Err(Error::Syntax(error)) = arguments(attribute) else {
            panic!("expected a missing-argument refusal: {attribute}");
        };
        assert_eq!(
            error.to_string(),
            format!("missing contract argument `{key}`")
        );
    }
}

#[test]
fn names_that_could_inject_agda_are_refused_at_the_literal() {
    let long = "A".repeat(MAX_NAME_BYTES + 1);
    let longest = "A".repeat(MAX_NAME_BYTES);
    assert!(
        arguments(&format!(
            r#"module = "{longest}", predicate = "{longest}", proof = "{longest}""#
        ))
        .is_ok()
    );
    for (attribute, literal, key) in [
        (
            r#"module = "Spec\npostulate", predicate = "Law", proof = "law""#,
            "\"Spec\\npostulate\"",
            "module",
        ),
        (
            r#"module = "../Spec", predicate = "Law", proof = "law""#,
            "\"../Spec\"",
            "module",
        ),
        (
            r#"module = "Spec.", predicate = "Law", proof = "law""#,
            "\"Spec.\"",
            "module",
        ),
        (
            r#"module = "Spec-1", predicate = "Law", proof = "law""#,
            "\"Spec-1\"",
            "module",
        ),
        (
            r#"module = "", predicate = "Law", proof = "law""#,
            "\"\"",
            "module",
        ),
        (
            r#"module = "Spec", predicate = "Law implementation", proof = "law""#,
            "\"Law implementation\"",
            "predicate",
        ),
        (
            r#"module = "Spec", predicate = "Spec.Law", proof = "law""#,
            "\"Spec.Law\"",
            "predicate",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = "law --""#,
            "\"law --\"",
            "proof",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = "-law""#,
            "\"-law\"",
            "proof",
        ),
        (
            r#"module = "Spec", predicate = "Law", proof = "läw""#,
            "\"läw\"",
            "proof",
        ),
    ] {
        let Err(Error::Syntax(error)) = arguments(attribute) else {
            panic!("expected a name refusal: {attribute}");
        };
        let start = attribute.find(literal).unwrap();
        assert_eq!(
            error.span().byte_range(),
            start..start + literal.len(),
            "{attribute}"
        );
        assert!(
            error
                .to_string()
                .starts_with(&format!("contract argument `{key}` expects ")),
            "{error}"
        );
    }
    for attribute in [
        format!(r#"module = "{long}", predicate = "Law", proof = "law""#),
        format!(r#"module = "Spec", predicate = "{long}", proof = "law""#),
        format!(r#"module = "Spec", predicate = "Law", proof = "{long}""#),
    ] {
        assert!(
            matches!(arguments(&attribute), Err(Error::Syntax(_))),
            "{attribute}"
        );
    }
}

#[test]
fn module_names_for_bundles_use_the_annotation_grammar() {
    for name in ["Spec", "Spec.Laws", "A1.B2"] {
        assert_eq!(ModuleName::parse(name).unwrap().to_string(), name);
    }
    for name in [
        "", ".", "Spec.", ".Spec", "1Spec", "Spec-Law", "Spec/Law", "Spéc",
    ] {
        assert!(ModuleName::parse(name).is_none(), "{name}");
    }
    assert!(ModuleName::parse(&"A".repeat(MAX_NAME_BYTES + 1)).is_none());
}

#[test]
fn refusal_boundaries_are_typed() {
    assert!(matches!(
        admit("fn f(x: u64) -> u64 { x + 1 }"),
        Err(Error::Vav(_))
    ));
    assert!(matches!(
        admit(&function("{ panic!(\"effect\") }")),
        Err(Error::Vav(_))
    ));
    assert!(matches!(
        Declaration::parse(
            ARGUMENTS.parse().unwrap(),
            format!(
                "fn f() -> ::core::primitive::bool {{ {} }}",
                "true || ".repeat(400) + "true"
            )
            .parse()
            .unwrap()
        ),
        Err(Error::TokenBudget(_))
    ));
}

#[test]
fn binds_the_named_proof_to_the_generated_implementation() {
    let declaration = admit(&function("x && !y")).unwrap();
    let checked = declaration.agda().unwrap();
    let result = checked.as_str();
    assert!(result.contains("term : Term 2\nterm = (branch (param fzero) (branch (param (fsuc fzero)) (lit false) (lit true)) (lit false))"));
    assert!(result.contains("implementation a0 a1 = eval term (a0 ∷ a1 ∷ [])"));
    assert!(result.contains("obligation : Spec.Law implementation\nobligation = Spec.law"));
    assert!(result.starts_with("{-# OPTIONS --safe --cubical #-}"));
    assert!(std::ptr::eq(checked.declaration(), &declaration));
}

// Regression: the module text the pilot emitted for its `meet` fixture.
#[test]
fn obligation_module_layout_is_unchanged() {
    let declaration = Declaration::parse(
        r#"module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract""#
            .parse()
            .unwrap(),
        "pub const fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool { x && y }"
            .parse()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        declaration.agda().unwrap().as_str(),
        "{-# OPTIONS --safe --cubical #-}\n\n\
         module VavGenerated where\n\n\
         open import Vav.Boolean using (Bool; true; false)\n\
         open import Vav.Target using (Term; lit; param; branch; fzero; fsuc; []; _∷_; eval)\n\
         import VavBoolSpec as Spec\n\n\
         term : Term 2\n\
         term = (branch (param fzero) (param (fsuc fzero)) (lit false))\n\n\
         implementation : Bool → Bool → Bool\n\
         implementation a0 a1 = eval term (a0 ∷ a1 ∷ [])\n\n\
         obligation : Spec.Meet implementation\n\
         obligation = Spec.meet-contract\n"
    );
}

#[test]
fn checked_modules_bind_the_whole_declaration() {
    let declaration = admit(&function("x && y")).unwrap();
    let generated = declaration.agda().unwrap();
    let generated = generated.as_str();
    for (before, after) in [
        ("--safe --cubical", "--cubical"),
        ("module VavGenerated where", "module Different where"),
        ("Vav.Boolean", "Other.Boolean"),
        ("Vav.Target", "Other.Target"),
        ("import Spec as Spec", "import Other as Spec"),
        ("term : Term 2", "term : Term 1"),
        ("(lit false)", "(lit true)"),
        (
            "implementation : Bool → Bool → Bool",
            "implementation : Bool → Bool",
        ),
        ("implementation a0 a1", "implementation a1 a0"),
        ("implementation a0 a1", "implementation a0 a0"),
        ("a0 ∷ a1 ∷ []", "a1 ∷ a0 ∷ []"),
        ("a0 ∷ a1 ∷ []", "a0 ∷ []"),
        ("a0 ∷ a1 ∷ []", "a0 ∷ a1 ∷ a0 ∷ []"),
        ("eval term", "eval other"),
        ("Spec.Law implementation", "Spec.Other implementation"),
        ("obligation = Spec.law", "obligation = Spec.other"),
    ] {
        let altered = generated.replace(before, after);
        assert_ne!(altered, generated, "missing mutation anchor: {before}");
        assert!(declaration.check_agda(&altered).is_err(), "{before}");
    }
    for altered in [
        format!("{generated}\n"),
        format!("{generated}postulate secret : Set\n"),
        generated.trim_end().to_owned(),
    ] {
        assert!(declaration.check_agda(&altered).is_err());
    }
    let respelled = generated.replace("(lit false)", "( lit\tfalse )");
    let checked = declaration.check_agda(&respelled).unwrap();
    assert_eq!(checked.as_str(), respelled);
}

#[test]
fn equivalent_functions_cannot_replace_the_actual_lowering() {
    let original = admit(&function("if x { y } else { y }")).unwrap();
    let replacement = admit(&function("y")).unwrap();
    let simplified = replacement.agda().unwrap();
    assert!(original.check_agda(simplified.as_str()).is_err());
}

#[test]
fn module_checks_bound_bytes_before_scanning_lines() {
    let declaration = admit(&function("true")).unwrap();
    assert!(matches!(
        declaration.check_agda(&"x".repeat(MAX_AGDA_BYTES + 1)),
        Err(EmissionError::ByteLimit)
    ));
    assert!(matches!(
        declaration.check_agda("{-# OPTIONS --safe --cubical #-}\n\nmodule Other where\n"),
        Err(EmissionError::Layout { line: 3 })
    ));
}

#[test]
fn refuses_resource_exhaustion_before_emission() {
    let nested = format!("{}true{}", "(".repeat(40), ")".repeat(40));
    assert!(admit(&function(&nested)).is_err());
    for count in [40, 900] {
        assert!(admit(&function(&format!("{}x", "!".repeat(count)))).is_err());
    }
    assert!(vav::syntax::BoundedTokens::new("x ".repeat(1025).parse().unwrap()).is_err());
    let parameters = (0..9)
        .map(|index| format!("a{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(",");
    assert!(
        admit(&format!(
            "fn f({parameters}) -> ::core::primitive::bool {{ true }}"
        ))
        .is_err()
    );
}

#[test]
fn expansion_prepends_one_doc_attribute_and_checks_each_spelled_type() {
    let item = "/// Conjunction.\n#[inline]\npub const fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool { x && y }";
    let item_tokens: TokenStream = item.parse().unwrap();
    // `#[inline]` is outside Vav's fragment, so admission refuses it first.
    assert!(matches!(
        contract::expand(ARGUMENTS.parse().unwrap(), item_tokens),
        Err(Error::Vav(_))
    ));
    let item = "/// Conjunction.\npub const fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool { x && y }";
    let expand = || contract::expand(ARGUMENTS.parse().unwrap(), item.parse().unwrap()).unwrap();
    let expanded = expand();
    assert_eq!(expanded.to_string(), expand().to_string());
    let mut tokens = expanded.into_iter();
    let (Some(TokenTree::Punct(pound)), Some(TokenTree::Group(attribute))) =
        (tokens.next(), tokens.next())
    else {
        panic!("expected a leading attribute");
    };
    assert_eq!(pound.as_char(), '#');
    let declaration = admit(item).unwrap();
    let module = declaration.agda().unwrap();
    let documentation = format!(
        "\nAgda declaration (requires an explicit checker run):\n\n```text\n{}```\n",
        module.as_str()
    );
    let literal = syn::LitStr::new(&documentation, proc_macro2::Span::call_site());
    assert_eq!(
        attribute.stream().to_string(),
        quote::quote!(doc = #literal).to_string()
    );
    let rest: TokenStream = tokens.collect();
    let check = "let _: ::core::primitive::bool = true;".repeat(3);
    let checked = item.replace(
        "{ x && y }",
        &format!("{{ const _: () = {{ {check} }}; x && y }}"),
    );
    assert_eq!(
        rest.to_string(),
        checked.parse::<TokenStream>().unwrap().to_string()
    );
}

#[test]
fn expansion_refusals_keep_their_boundary_and_render_compile_errors() {
    let item = function("x");
    for (attribute, boundary) in [
        ("module = \"Spec\"", "Belle syntax"),
        (ARGUMENTS, "Belle Vav admission"),
    ] {
        let body = if boundary == "Belle syntax" {
            item.clone()
        } else {
            "fn f(x: u64) -> u64 { x }".to_owned()
        };
        let error =
            contract::expand(attribute.parse().unwrap(), body.parse().unwrap()).unwrap_err();
        assert!(error.to_string().starts_with(boundary), "{error}");
        let rendered = error.to_compile_error().to_string();
        assert!(
            rendered.starts_with(":: core :: compile_error !"),
            "{rendered}"
        );
    }
}

#[derive(Clone, Debug)]
enum Formula {
    Value(bool),
    Parameter(usize),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
}

impl Formula {
    fn rust(&self) -> String {
        match self {
            Self::Value(value) => value.to_string(),
            Self::Parameter(index) => format!("a{index}"),
            Self::Not(value) => format!("(!{})", value.rust()),
            Self::And(left, right) => format!("({} && {})", left.rust(), right.rust()),
            Self::Or(left, right) => format!("({} || {})", left.rust(), right.rust()),
            Self::If(condition, yes, no) => format!(
                "(if {} {{ {} }} else {{ {} }})",
                condition.rust(),
                yes.rust(),
                no.rust()
            ),
        }
    }

    fn evaluate(&self, inputs: &[bool]) -> bool {
        match self {
            Self::Value(value) => *value,
            Self::Parameter(index) => inputs[*index],
            Self::Not(value) => !value.evaluate(inputs),
            Self::And(left, right) => left.evaluate(inputs) && right.evaluate(inputs),
            Self::Or(left, right) => left.evaluate(inputs) || right.evaluate(inputs),
            Self::If(condition, yes, no) => {
                if condition.evaluate(inputs) {
                    yes.evaluate(inputs)
                } else {
                    no.evaluate(inputs)
                }
            }
        }
    }
}

fn formula(arity: usize) -> impl Strategy<Value = Formula> {
    let leaf = any::<bool>().prop_map(Formula::Value).boxed();
    let leaf = if arity == 0 {
        leaf
    } else {
        prop_oneof![leaf, (0..arity).prop_map(Formula::Parameter)].boxed()
    };
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop_oneof![
            inner
                .clone()
                .prop_map(|value| Formula::Not(Box::new(value))),
            (inner.clone(), inner.clone())
                .prop_map(|(left, right)| Formula::And(Box::new(left), Box::new(right))),
            (inner.clone(), inner.clone())
                .prop_map(|(left, right)| Formula::Or(Box::new(left), Box::new(right))),
            (inner.clone(), inner.clone(), inner).prop_map(|(condition, yes, no)| Formula::If(
                Box::new(condition),
                Box::new(yes),
                Box::new(no)
            )),
        ]
    })
}

fn generated_index(tokens: &mut std::str::SplitWhitespace<'_>) -> usize {
    match tokens.next().expect("parameter index") {
        "fzero" => 0,
        "(" => {
            assert_eq!(tokens.next(), Some("fsuc"));
            let index = generated_index(tokens) + 1;
            assert_eq!(tokens.next(), Some(")"));
            index
        }
        other => panic!("unexpected generated token: {other}"),
    }
}

// Interpret the serialized constructors independently of the lowering tree.
fn generated_value(tokens: &mut std::str::SplitWhitespace<'_>, inputs: &[bool]) -> bool {
    assert_eq!(tokens.next(), Some("("));
    let result = match tokens.next().expect("term constructor") {
        "lit" => match tokens.next().expect("Boolean literal") {
            "true" => true,
            "false" => false,
            other => panic!("unexpected literal: {other}"),
        },
        "param" => inputs[generated_index(tokens)],
        "branch" => {
            let condition = generated_value(tokens, inputs);
            let yes = generated_value(tokens, inputs);
            let no = generated_value(tokens, inputs);
            if condition { yes } else { no }
        }
        other => panic!("unexpected generated constructor: {other}"),
    };
    assert_eq!(tokens.next(), Some(")"));
    result
}

fn generated_inputs(generated: &str, inputs: &[bool]) -> Vec<bool> {
    let binding = generated
        .lines()
        .find(|line| line.starts_with("implementation") && line.contains(" = "))
        .unwrap();
    let (parameters, body) = binding.split_once(" = eval term (").unwrap();
    assert_eq!(parameters.split_whitespace().count() - 1, inputs.len());
    let mut tokens = body.strip_suffix(')').unwrap().split_whitespace();
    let mut environment = Vec::new();
    loop {
        let token = tokens.next().expect("environment");
        if token == "[]" {
            assert_eq!(tokens.next(), None);
            assert_eq!(environment.len(), inputs.len());
            return environment;
        }
        let position = parameters
            .split_whitespace()
            .skip(1)
            .position(|name| name == token)
            .unwrap();
        environment.push(inputs[position]);
        assert_eq!(tokens.next(), Some("∷"));
    }
}

proptest! {
    #[test]
    fn changed_leaf_cannot_reuse_a_checked_declaration(
        (arity, expression) in (0usize..=8).prop_flat_map(|arity| (Just(arity), formula(arity))),
    ) {
        let parameters = (0..arity).map(|index| format!("a{index}: ::core::primitive::bool")).collect::<Vec<_>>().join(", ");
        let source = format!("fn f({parameters}) -> ::core::primitive::bool {{ {} }}", expression.rust());
        let declaration = admit(&source).unwrap();
        let generated = declaration.agda().unwrap();
        let generated = generated.as_str();
        let body = generated.lines().find_map(|line| line.strip_prefix("term = ")).unwrap();
        let altered_body = if body.contains("(lit true)") {
            body.replacen("(lit true)", "(lit false)", 1)
        } else if body.contains("(lit false)") {
            body.replacen("(lit false)", "(lit true)", 1)
        } else {
            body.replacen("fzero", "(fsuc fzero)", 1)
        };
        let altered = generated.replacen(&format!("term = {body}\n"), &format!("term = {altered_body}\n"), 1);
        prop_assert_ne!(&altered, &generated);
        prop_assert!(declaration.check_agda(&altered).is_err());
    }

    #[test]
    fn encoding_preserves_boolean_truth_tables(
        (arity, expression) in (0usize..=8).prop_flat_map(|arity| (Just(arity), formula(arity))),
    ) {
        let parameters = (0..arity).map(|index| format!("a{index}: ::core::primitive::bool")).collect::<Vec<_>>().join(", ");
        let source = format!("fn f({parameters}) -> ::core::primitive::bool {{ {} }}", expression.rust());
        let declaration = admit(&source).unwrap();
        let generated = declaration.agda().unwrap();
        let generated = generated.as_str();
        let body = generated.lines().find_map(|line| line.strip_prefix("term = ")).unwrap();
        let spaced = body.replace('(', " ( ").replace(')', " ) ");
        prop_assert!(generated.contains(&format!("term : Term {arity}\n")), "arity mismatch");
        for bits in 0..1usize << arity {
            let inputs = (0..arity).map(|index| bits & (1 << index) != 0).collect::<Vec<_>>();
            let environment = generated_inputs(generated, &inputs);
            let mut tokens = spaced.split_whitespace();
            prop_assert_eq!(generated_value(&mut tokens, &environment), expression.evaluate(&inputs));
            prop_assert_eq!(tokens.next(), None);
        }
    }

    #[test]
    fn contract_parser_is_total_on_bounded_text(text in ".{0,256}") {
        if let Ok(tokens) = text.parse() {
            let _ = Declaration::parse(tokens, function("true").parse().unwrap());
        }
    }
}
