//! Vav program admission and the postcondition frontend share one signature judgment.
#![cfg(feature = "frontend")]

use proptest::{prelude::*, sample::Index};
use vav::admission::MAX_INPUTS;

// Spellings with their binder identity class: raw prefixes and NFC/NFD forms collide.
const NAMES: [(&str, usize); 16] = [
    ("a", 0),
    ("r#a", 0),
    ("café", 1),
    ("cafe\u{301}", 1),
    ("r#café", 1),
    ("r#cafe\u{301}", 1),
    ("r#type", 2),
    ("b", 3),
    ("c", 4),
    ("d", 5),
    ("e", 6),
    ("f", 7),
    ("g", 8),
    ("h", 9),
    ("i", 10),
    ("j", 11),
];

// `mut` bindings and non-Boolean types are fragment policy, so they are not generated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Plain,
    Reference,
    Attribute,
    Tuple,
    Receiver,
}

fn parameter(shape: Shape, name: &str) -> String {
    match shape {
        Shape::Plain => format!("{name}: ::core::primitive::bool"),
        Shape::Reference => format!("ref {name}: ::core::primitive::bool"),
        Shape::Attribute => format!("#[allow(unused)] {name}: ::core::primitive::bool"),
        Shape::Tuple => format!("({name},): (::core::primitive::bool,)"),
        Shape::Receiver => "&self".to_owned(),
    }
}

// The admitted parameter index that `reference` denotes, or `None` on refusal.
fn expected(shaped: bool, parameters: &[(Shape, usize)], reference: usize) -> Option<usize> {
    let class = |name: usize| NAMES[name].1;
    let shaped = shaped
        && parameters.len() <= MAX_INPUTS
        && parameters.iter().all(|(shape, _)| *shape == Shape::Plain);
    let distinct = parameters.iter().enumerate().all(|(index, (_, name))| {
        parameters[..index]
            .iter()
            .all(|(_, previous)| class(*previous) != class(*name))
    });
    let position = parameters
        .iter()
        .position(|(_, name)| class(*name) == class(reference));
    position.filter(|_| shaped && distinct)
}

fn vav_position(source: &str) -> Option<usize> {
    let program = vav::boolean::Program::parse(source.parse().unwrap()).ok()?;
    let term = program.lower();
    let encoded = term.agda().unwrap();
    Some(encoded.as_str().matches("fsuc").count())
}

fn post_position(source: &str, reference: &str) -> Option<usize> {
    let property = format!("|returned| {reference}").parse().unwrap();
    let expanded = belle::frontend::expand_post(property, source.parse().unwrap()).ok()?;
    let function: syn::ItemFn = syn::parse2(expanded).unwrap();
    let syn::Stmt::Expr(syn::Expr::Block(block), _) = &function.block.stmts[0] else {
        panic!("annotation block")
    };
    let syn::Stmt::Item(syn::Item::Fn(predicate)) = &block.block.stmts[0] else {
        panic!("linked predicate")
    };
    let [syn::Stmt::Expr(syn::Expr::Path(path), None)] = predicate.block.stmts.as_slice() else {
        panic!("observation")
    };
    let entry = path.path.get_ident().unwrap().to_string();
    Some(
        entry
            .strip_prefix("__issy_entry_")
            .unwrap()
            .parse()
            .unwrap(),
    )
}

#[test]
fn raw_and_decomposed_spellings_share_one_binder() {
    let source =
        "fn f(r#café: ::core::primitive::bool) -> ::core::primitive::bool { r#cafe\u{301} }";
    assert_eq!(vav_position(source), Some(0));
    assert_eq!(post_position(source, "r#cafe\u{301}"), Some(0));
    let duplicate = "fn f(café: ::core::primitive::bool, cafe\u{301}: ::core::primitive::bool) -> ::core::primitive::bool { café }";
    assert_eq!(vav_position(duplicate), None);
    assert_eq!(post_position(duplicate, "café"), None);
}

fn shape() -> impl Strategy<Value = Shape> {
    prop_oneof![
        24 => Just(Shape::Plain),
        1 => Just(Shape::Reference),
        1 => Just(Shape::Attribute),
        1 => Just(Shape::Tuple),
        1 => Just(Shape::Receiver),
    ]
}

fn qualifier() -> impl Strategy<Value = &'static str> {
    prop_oneof![
        8 => Just(""),
        2 => Just("const "),
        1 => Just("async "),
        1 => Just("unsafe "),
        1 => Just("extern \"C\" "),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn both_frontends_agree_on_verdict_and_binder_identity(
        qualifier in qualifier(),
        generic in prop::bool::weighted(0.1),
        bounded in prop::bool::weighted(0.1),
        // Postconditions also require one input, so the domain starts at one.
        parameters in prop::collection::vec((shape(), 0..NAMES.len()), 1..=MAX_INPUTS + 2),
        // Usually respell a declared binder, so that most references resolve.
        declared in prop::bool::weighted(0.75),
        choice in any::<Index>(),
        spelling in any::<Index>(),
    ) {
        let reference = if declared {
            let class = NAMES[parameters[choice.index(parameters.len())].1].1;
            let spellings: Vec<_> = (0..NAMES.len()).filter(|name| NAMES[*name].1 == class).collect();
            spellings[spelling.index(spellings.len())]
        } else {
            choice.index(NAMES.len())
        };
        let list = parameters
            .iter()
            .map(|(shape, name)| parameter(*shape, NAMES[*name].0))
            .collect::<Vec<_>>()
            .join(", ");
        let generics = if generic { "<T>" } else { "" };
        let bound = if bounded { " where (): Sized" } else { "" };
        let reference_name = NAMES[reference].0;
        let source = format!(
            "{qualifier}fn f{generics}({list}) -> ::core::primitive::bool{bound} {{ {reference_name} }}"
        );
        let shaped = matches!(qualifier, "" | "const ") && !generic && !bounded;
        let expected = expected(shaped, &parameters, reference);
        prop_assert_eq!(vav_position(&source), expected, "vav: {}", source);
        prop_assert_eq!(post_position(&source, reference_name), expected, "post: {}", source);
    }
}

#[test]
fn shared_shape_admission_keeps_lifetimes_and_carriers_as_target_policy() {
    for function in [
        "fn f(cell: &'static mut bool) -> bool { *cell }",
        "fn f(left: &'static mut u32, right: &mut u32) -> Result<u32, u32> { Ok(*left) }",
        "fn f(owner: Option<&'static u32>) -> Decision { Decision::Stale }",
    ] {
        let syntax: syn::ItemFn = syn::parse_str(function).unwrap();
        // Vav admits only the shared function shape, with the original declared type.
        assert!(vav::admission::Signature::admit(&syntax.sig).is_ok());
        let attribute = syn::LitStr::new(r#"lemma x: "True""#, proc_macro2::Span::call_site());
        assert!(
            belle::frontend::expand_post(quote::quote!(#attribute), function.parse().unwrap())
                .is_err()
        );
    }
}
