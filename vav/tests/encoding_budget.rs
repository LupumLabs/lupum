//! Canonical byte-cost fixtures shared with the substitution specification.

use proptest::prelude::*;
use vav::boolean::Program;

fn encoded_len(arity: usize, body: &str) -> usize {
    let parameters = (0..arity)
        .map(|slot| format!("p{slot}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}");
    let term = Program::parse(source.parse().unwrap()).unwrap().lower();
    term.agda().unwrap().as_str().len()
}

#[test]
fn canonical_lengths_match_the_lean_fixtures() {
    assert_eq!(encoded_len(0, "true"), 10);
    assert_eq!(encoded_len(0, "false"), 11);
    for slot in 0..8 {
        assert_eq!(encoded_len(8, &format!("p{slot}")), 13 + 7 * slot);
    }
    assert_eq!(encoded_len(2, "if p0 { p1 } else { p1 }"), 64);
    assert_eq!(encoded_len(1, "if p0 { true } else { false }"), 45);
    assert_eq!(
        encoded_len(
            2,
            "if p0 { if p1 { true } else { false } } else { if p1 { true } else { false } }",
        ),
        128,
    );
}

fn shifted_expression() -> impl Strategy<Value = (String, String, usize)> {
    prop_oneof![
        any::<bool>().prop_map(|value| (value.to_string(), value.to_string(), 0)),
        (0..7usize).prop_map(|slot| (format!("p{slot}"), format!("p{}", slot + 1), 1)),
    ]
    .prop_recursive(3, 40, 3, |inner| {
        prop_oneof![
            inner.clone().prop_map(|(source, shifted, count)| (
                format!("!({source})"),
                format!("!({shifted})"),
                count
            )),
            (inner.clone(), inner.clone(), any::<bool>()).prop_map(|(a, b, conjunction)| {
                let operator = if conjunction { "&&" } else { "||" };
                (
                    format!("({}) {operator} ({})", a.0, b.0),
                    format!("({}) {operator} ({})", a.1, b.1),
                    a.2 + b.2,
                )
            }),
            (inner.clone(), inner.clone(), inner).prop_map(|(c, y, n)| (
                format!("if {} {{ {} }} else {{ {} }}", c.0, y.0, n.0),
                format!("if {} {{ {} }} else {{ {} }}", c.1, y.1, n.1),
                c.2 + y.2 + n.2,
            )),
        ]
    })
}

proptest! {
    #[test]
    fn reserving_a_witness_slot_adds_seven_bytes_per_parameter_occurrence(
        (source, shifted, occurrences) in shifted_expression(),
    ) {
        prop_assert_eq!(encoded_len(8, &shifted), encoded_len(7, &source) + 7 * occurrences);
    }
}
