use proptest::prelude::*;

use crate::boolean::{EncodingErrorKind, MAX_ENCODING_BYTES, Program, Term};

fn lower(arity: usize, body: &str) -> Term {
    let parameters = (0..arity)
        .map(|index| format!("a{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    Program::parse(
        format!("fn f({parameters}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
    .lower()
}

fn refusal(term: &Term, arity: usize, source: &str) -> super::EncodingError {
    match term.check_agda(arity, source.to_owned()) {
        Ok(_) => panic!("accepted altered encoding: {source}"),
        Err(error) => error,
    }
}

#[test]
fn encoding_retains_the_exact_lowered_term() {
    let term = lower(2, "a0 && a1");
    let encoding = term.agda().unwrap();
    assert!(std::ptr::eq(encoding.term(), &term));
    assert_eq!(encoding.term().arity(), 2);
    assert_eq!(
        encoding.as_str(),
        "(branch (param fzero) (param (fsuc fzero)) (lit false))"
    );
}

#[test]
fn every_scope_and_parameter_slot_is_checked() {
    for arity in 0..=8 {
        for body in ["false".to_owned(), "true".to_owned()]
            .into_iter()
            .chain((0..arity).map(|index| format!("a{index}")))
        {
            let term = lower(arity, &body);
            let encoding = term.agda().unwrap();
            assert_eq!(
                refusal(&term, arity + 1, encoding.as_str()).kind(),
                EncodingErrorKind::Arity
            );
            if body.starts_with('a') {
                let changed = encoding.as_str().replacen("fzero", "(fsuc fzero)", 1);
                assert_eq!(
                    refusal(&term, arity, &changed).kind(),
                    EncodingErrorKind::Parameter
                );
            }
        }
    }
}

#[test]
fn structural_binding_rejects_extensionally_equal_replacements() {
    for (body, replacement) in [
        ("if a0 { a1 } else { a1 }", "(param (fsuc fzero))"),
        ("a0 && false", "(lit false)"),
        ("a0 || true", "(lit true)"),
        (
            "a0 && a1",
            "(branch (param (fsuc fzero)) (param fzero) (lit false))",
        ),
    ] {
        let term = lower(2, body);
        refusal(&term, 2, replacement);
    }
}

#[test]
fn literal_and_child_mutations_are_refused_with_bounded_diagnostics() {
    let term = lower(2, "if a0 { a1 } else { false }");
    for candidate in [
        "(branch (param fzero) (lit false) (param (fsuc fzero)))",
        "(branch (param fzero) (param (fsuc fzero)) (lit true))",
        "(branch (param (fsuc fzero)) (param (fsuc fzero)) (lit false))",
    ] {
        let error = refusal(&term, 2, candidate);
        assert!(error.offset() < candidate.len());
        assert!(error.to_string().len() < 100);
        assert!(!error.to_string().contains(candidate));
    }
}

#[test]
fn syntax_and_trailing_input_never_extend_the_checked_language() {
    let term = lower(0, "true");
    for candidate in [
        "true",
        "(lit false)",
        "(littrue)",
        "(lit true",
        "(lit true))",
        "(lit true) (lit true)",
        "(lit true) -- comment",
        "(lit true)\npostulate secret : Set",
        "(lit true)\0",
        "(lit true)\u{200b}",
        "(lit {true})",
        "(lit True)",
    ] {
        refusal(&term, 0, candidate);
    }
    let encoding = term
        .check_agda(0, " \t( lit\r\n true ) \n".to_owned())
        .unwrap();
    assert_eq!(encoding.as_str(), " \t( lit\r\n true ) \n");

    let branch = lower(0, "if true { false } else { true }");
    refusal(&branch, 0, "(branch(lit true) (lit false) (lit true))");
    refusal(&branch, 0, "(branch (lit true)(lit false) (lit true))");
}

#[test]
fn candidate_size_and_depth_do_not_control_checker_resources() {
    let term = lower(0, "true");
    let prefix = "(lit true)";
    let at_limit = format!("{prefix}{}", " ".repeat(MAX_ENCODING_BYTES - prefix.len()));
    assert!(term.check_agda(0, at_limit.clone()).is_ok());
    assert_eq!(
        refusal(&term, 0, &format!("{at_limit} ")).kind(),
        EncodingErrorKind::ByteLimit
    );
    for candidate in ["(".repeat(MAX_ENCODING_BYTES), "(branch ".repeat(20_000)] {
        refusal(&term, 0, &candidate);
    }
    let parameter = lower(1, "a0");
    refusal(
        &parameter,
        1,
        &format!("(param {}fzero)", "(fsuc ".repeat(20_000)),
    );
}

#[test]
fn parameter_matching_is_iterative_and_retains_the_first_refusal() {
    let index = 20_000;
    let candidate = format!(
        "(param {}fzero{})",
        "(fsuc ".repeat(index),
        ")".repeat(index)
    );
    let term = crate::boolean::core::Term::Parameter(index);
    assert_eq!(
        super::check::validate(&term, index + 1, index + 1, candidate.as_bytes()),
        Ok(())
    );

    let term = lower(2, "a1");
    for (candidate, offset) in [
        ("(param true)", 7),
        ("(param (fsucz fzero))", 8),
        ("(param (fsuc true))", 13),
        ("(param (fsuc fzero false))", 19),
    ] {
        let error = refusal(&term, 2, candidate);
        assert_eq!(error.kind(), EncodingErrorKind::Parameter);
        assert_eq!(error.offset(), offset, "{candidate}");
    }
}

#[test]
fn admitted_depth_and_operator_extremes_still_encode() {
    for body in [
        format!("{}a7", "!".repeat(31)),
        format!("{}a7{}", "if a7 { a7 } else { ".repeat(15), " }".repeat(15)),
        (0..31).map(|_| "a7").collect::<Vec<_>>().join(" && "),
    ] {
        let term = lower(8, &body);
        assert!(term.agda().unwrap().as_str().len() < MAX_ENCODING_BYTES);
    }
}

proptest! {
    #[test]
    fn arbitrary_candidates_are_bounded_and_do_not_panic(candidate in ".{0,4096}") {
        let term = lower(2, "if a0 { a1 } else { false }");
        let _ = term.check_agda(2, candidate);
    }

    #[test]
    fn all_literal_flips_are_refused(value in any::<bool>(), whitespace in "[ \t\r\n]{0,24}") {
        let term = lower(0, if value { "true" } else { "false" });
        let same = format!("{whitespace}(lit {value}){whitespace}");
        prop_assert!(term.check_agda(0, same).is_ok());
        let changed = format!("{whitespace}(lit {}){whitespace}", !value);
        prop_assert_eq!(refusal(&term, 0, &changed).kind(), EncodingErrorKind::Literal);
    }
}
