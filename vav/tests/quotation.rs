//! Fresh quotation owns its checked subject and preserves exact target syntax.

use proptest::prelude::*;
use vav::{
    assignment::{Declaration, Lengths},
    boolean::{EncodingErrorKind, MAX_ENCODING_BYTES, Program, Quotation},
};

fn program(arity: usize, body: &str) -> Program {
    let parameters = (0..arity)
        .map(|slot| format!("a{slot}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    Program::parse(
        format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
}

fn quotation(arity: usize, body: &str) -> Quotation {
    let term = program(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    Quotation::new(term, bytes).unwrap()
}

#[test]
fn quoted_source_outlives_the_original_and_lowers_to_the_retained_target() {
    let quoted = quotation(2, "!a0 || a1");
    let checked = quoted.checked_bytes();
    let lowered = quoted.source().lower();
    assert_eq!(quoted.source().arity(), 2);
    assert_eq!(lowered.arity(), checked.term().arity());
    lowered.check_bytes(2, checked.as_bytes()).unwrap();
}

#[test]
fn accepted_bytes_are_owned_without_reprinting() {
    let bytes = b" \t(param fzero)\r\n".to_vec();
    let allocation = bytes.as_ptr();
    let quoted = Quotation::new(program(2, "a0").lower(), bytes).unwrap();
    let first = quoted.checked_bytes();
    let second = quoted.checked_bytes();
    assert_eq!(first.as_bytes(), b" \t(param fzero)\r\n");
    assert_eq!(first.as_bytes().as_ptr(), allocation);
    assert!(std::ptr::eq(first.term(), second.term()));
    assert!(std::ptr::eq(first.as_bytes(), second.as_bytes()));
    let declaration = Declaration::new(
        first,
        Lengths {
            when_false: 0,
            when_true: usize::MAX,
        },
    )
    .unwrap();
    assert!(std::ptr::eq(declaration.condition().term(), first.term()));
    assert_eq!(declaration.parameters(), 1);
    assert_eq!(declaration.lengths().when_true, usize::MAX);
}

#[test]
fn quotation_preserves_closed_scopes_and_every_parameter_slot() {
    for arity in 0..=8 {
        let closed = quotation(arity, "true");
        assert_eq!(closed.source().arity(), arity);
        closed
            .source()
            .lower()
            .check_bytes(arity, closed.checked_bytes().as_bytes())
            .unwrap();
        for slot in 0..arity {
            let quoted = quotation(arity, &format!("a{slot}"));
            let lowered = quoted.source().lower();
            lowered
                .check_bytes(arity, quoted.checked_bytes().as_bytes())
                .unwrap();
            assert_eq!(lowered.arity(), arity);
        }
    }
}

#[test]
fn quotation_retains_admitted_depth_and_operator_extremes() {
    for body in [
        format!("{}a7", "!".repeat(31)),
        format!("{}a7{}", "if a7 { a7 } else { ".repeat(15), " }".repeat(15)),
        (0..31).map(|_| "a7").collect::<Vec<_>>().join(" && "),
    ] {
        let quoted = quotation(8, &body);
        quoted
            .source()
            .lower()
            .check_bytes(8, quoted.checked_bytes().as_bytes())
            .unwrap();
    }
}

#[test]
fn exact_byte_limit_precedes_structural_refusals() {
    let mut bytes = b"(lit true)".to_vec();
    bytes.resize(MAX_ENCODING_BYTES, b' ');
    assert!(Quotation::new(program(0, "true").lower(), bytes.clone()).is_ok());
    bytes[5] = b'x';
    bytes.push(b' ');
    assert!(matches!(
        Quotation::new(program(0, "true").lower(), bytes),
        Err(error) if error.kind() == EncodingErrorKind::ByteLimit
    ));
    assert!(matches!(
        Quotation::new(program(1, "a0").lower(), b"(lit true)".to_vec()),
        Err(error) if error.kind() == EncodingErrorKind::Constructor
    ));
}

fn expression() -> impl Strategy<Value = String> {
    prop_oneof![
        any::<bool>().prop_map(|value| value.to_string()),
        (0..8usize).prop_map(|slot| format!("a{slot}")),
    ]
    .prop_recursive(3, 40, 3, |inner| {
        prop_oneof![
            inner.clone().prop_map(|value| format!("!({value})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("({a}) && ({b})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("({a}) || ({b})")),
            (inner.clone(), inner.clone(), inner)
                .prop_map(|(c, y, n)| format!("if {c} {{ {y} }} else {{ {n} }}")),
        ]
    })
}

proptest! {
    #[test]
    fn fresh_source_preserves_the_complete_lowering(body in expression()) {
        let quoted = quotation(8, &body);
        let checked = quoted.checked_bytes();
        let rebuilt = quoted.source().lower();
        prop_assert_eq!(rebuilt.arity(), checked.term().arity());
        prop_assert!(rebuilt.check_bytes(8, checked.as_bytes()).is_ok());
        let bytes = checked.as_bytes().to_vec();
        let requoted = Quotation::new(rebuilt, bytes).unwrap();
        prop_assert_eq!(requoted.checked_bytes().as_bytes(), checked.as_bytes());
    }

    #[test]
    fn quotation_retains_the_actual_checker_refusal(candidate in prop::collection::vec(any::<u8>(), 0..512)) {
        let term = program(1, "!a0").lower();
        let expected = term.check_bytes(1, &candidate).err();
        prop_assert_eq!(Quotation::new(term, candidate).err(), expected);
    }
}
