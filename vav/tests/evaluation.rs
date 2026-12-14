//! Exact input scope and declaration-order evaluation of admitted Boolean terms.

use vav::boolean::{ArityError, Program, Term};

fn term(arity: usize, body: &str) -> Term {
    let parameters = (0..arity)
        .map(|index| format!("p{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    Program::parse(
        format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
    .lower()
}

#[test]
fn empty_scope_evaluates_closed_terms() {
    for (body, expected) in [
        ("true", true),
        ("false", false),
        ("if false { true } else { !false }", true),
    ] {
        let term = term(0, body);
        assert_eq!(term.apply(&[]), Ok(expected));
        assert_eq!(
            term.apply(&[false]),
            Err(ArityError {
                expected: 0,
                actual: 1
            })
        );
    }
}

#[test]
fn every_slot_retains_declaration_order_for_every_valuation() {
    for arity in 1..=8 {
        for slot in 0..arity {
            let term = term(arity, &format!("p{slot}"));
            for mask in 0..(1 << arity) {
                let inputs = (0..arity)
                    .map(|index| mask & (1 << index) != 0)
                    .collect::<Vec<_>>();
                assert_eq!(
                    term.apply(&inputs),
                    Ok(inputs[slot]),
                    "arity {arity}, slot {slot}, mask {mask}"
                );
            }
        }
    }
}

#[test]
fn wrong_length_is_refused_even_when_inputs_are_unused() {
    for arity in 0..=8 {
        let term = term(arity, "true");
        for actual in 0..=9 {
            let result = term.apply(&vec![false; actual]);
            if actual == arity {
                assert_eq!(result, Ok(true));
            } else {
                assert_eq!(
                    result,
                    Err(ArityError {
                        expected: arity,
                        actual
                    })
                );
            }
        }
    }
}

#[test]
fn nested_conditionals_and_boolean_operators_use_actual_inputs() {
    let term = term(4, "if p0 && !p1 { p2 } else { p1 || p3 }");
    for mask in 0..16 {
        let inputs = [mask & 1 != 0, mask & 2 != 0, mask & 4 != 0, mask & 8 != 0];
        let [a, b, c, d] = inputs;
        assert_eq!(term.apply(&inputs), Ok(if a && !b { c } else { b || d }));
    }
}
