//! Assignment admission retains source identity, scope, and static indices.

use proptest::prelude::*;
use vav::{
    assignment::{Declaration, Error, Lengths},
    boolean::{EncodingErrorKind, Program, Term},
};

fn condition(arity: usize) -> Term {
    let parameters = (0..arity)
        .map(|index| format!("a{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let body = if arity == 0 { "true" } else { "a0" };
    Program::parse(
        format!("fn condition({parameters}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
    .lower()
}

#[test]
fn a_closed_condition_has_no_witness_slot() {
    let term = condition(0);
    let text = term.agda().unwrap();
    assert!(matches!(
        Declaration::new(
            text.checked_bytes(),
            Lengths {
                when_false: 0,
                when_true: usize::MAX,
            },
        ),
        Err(Error::WitnessArity)
    ));
    let bytes = text.as_str().as_bytes().to_vec();
    let quotation = vav::boolean::Quotation::new(term, bytes).unwrap();
    assert!(matches!(
        vav::assignment::Quotation::new(
            quotation,
            Lengths {
                when_false: 0,
                when_true: usize::MAX,
            },
        ),
        Err(Error::WitnessArity)
    ));
}

#[test]
fn checked_views_retain_the_actual_bytes_and_term() {
    let term = condition(2);
    let bytes = b" \t(param fzero)\r\n";
    let checked = term.check_bytes(2, bytes).unwrap();
    let declaration = Declaration::new(
        checked,
        Lengths {
            when_false: 0,
            when_true: usize::MAX,
        },
    )
    .unwrap();
    assert!(std::ptr::eq(declaration.condition().term(), &term));
    assert!(std::ptr::eq(
        declaration.condition().as_bytes(),
        bytes.as_slice()
    ));
    assert_eq!(declaration.parameters(), 1);
    assert_eq!(declaration.lengths().when_false, 0);
    assert_eq!(declaration.lengths().when_true, usize::MAX);

    let text = term
        .check_agda(2, String::from_utf8(bytes.to_vec()).unwrap())
        .unwrap();
    let view = text.checked_bytes();
    assert!(std::ptr::eq(view.term(), text.term()));
    assert!(std::ptr::eq(view.as_bytes(), text.as_str().as_bytes()));
}

#[test]
fn unchecked_bytes_cannot_supply_a_different_witness_condition() {
    let term = condition(1);
    assert!(matches!(
        term.check_bytes(2, b"(param fzero)"),
        Err(error) if error.kind() == EncodingErrorKind::Arity
    ));
    assert!(term.check_bytes(1, b"(lit true)").is_err());
    assert!(term.check_bytes(1, b"(param (fsuc fzero))").is_err());
    assert!(term.check_bytes(1, b"(param fzero)\xff").is_err());
}

#[test]
fn the_last_parameter_keeps_its_resolved_slot() {
    let term = Program::parse(quote::quote! {
        fn condition(
            witness: ::core::primitive::bool,
            a1: ::core::primitive::bool,
            a2: ::core::primitive::bool,
            a3: ::core::primitive::bool,
            a4: ::core::primitive::bool,
            a5: ::core::primitive::bool,
            a6: ::core::primitive::bool,
            a7: ::core::primitive::bool,
        ) -> ::core::primitive::bool { a7 }
    })
    .unwrap()
    .lower();
    let index = (0..7).fold("fzero".to_owned(), |inner, _| format!("(fsuc {inner})"));
    let bytes = format!("(param {index})");
    let checked = term.check_bytes(8, bytes.as_bytes()).unwrap();
    let declaration = Declaration::new(
        checked,
        Lengths {
            when_false: 0,
            when_true: 1,
        },
    )
    .unwrap();
    assert_eq!(declaration.parameters(), 7);
    assert_eq!(declaration.condition().as_bytes(), bytes.as_bytes());

    let adjacent = bytes.replacen("(fsuc fzero)", "fzero", 1);
    assert!(matches!(
        term.check_bytes(8, adjacent.as_bytes()),
        Err(error) if error.kind() == EncodingErrorKind::Parameter
    ));
}

proptest! {
    #[test]
    fn admission_preserves_every_static_length(
        arity in 1usize..=8,
        when_false in any::<usize>(),
        when_true in any::<usize>(),
    ) {
        let term = condition(arity);
        let text = term.agda().unwrap();
        let lengths = Lengths { when_false, when_true };
        let declaration = Declaration::new(text.checked_bytes(), lengths).unwrap();
        prop_assert_eq!(declaration.parameters() + 1, arity);
        prop_assert_eq!(declaration.lengths(), lengths);
        prop_assert_eq!(declaration.condition().as_bytes(), text.as_str().as_bytes());
    }

    #[test]
    fn byte_and_text_admission_keep_the_same_refusal(
        arity in 0usize..=8,
        submitted in 0usize..=9,
        candidate in ".{0,256}",
    ) {
        let term = condition(arity);
        let byte_error = term.check_bytes(submitted, candidate.as_bytes()).err();
        let text_error = term.check_agda(submitted, candidate).err();
        prop_assert_eq!(byte_error, text_error);
    }
}
