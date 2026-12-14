//! Owned assignment substitution preserves witness support and static indices.

use proptest::prelude::*;
use vav::{
    assignment::{Declaration, Lengths, Resource, SubstitutionError},
    boolean::{Program, Quotation, Term},
};

fn term(arity: usize, body: &str) -> Term {
    let parameters = (0..arity)
        .map(|slot| format!("p{slot}: ::core::primitive::bool"))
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

fn quoted(arity: usize, body: &str) -> Quotation {
    let lowered = term(arity, body);
    let bytes = lowered.agda().unwrap().as_str().as_bytes().to_vec();
    Quotation::new(lowered, bytes).unwrap()
}

const LENGTHS: Lengths = Lengths {
    when_false: 0,
    when_true: usize::MAX,
};

#[test]
fn duplicate_replacements_shift_every_occurrence_and_keep_the_owner() {
    let output = {
        let original = quoted(2, "if p0 { p1 } else { p1 }");
        let declaration = Declaration::new(original.checked_bytes(), LENGTHS).unwrap();
        declaration
            .substitute(1, &[term(1, "if p0 { true } else { false }")])
            .unwrap()
    };
    let view = output.declaration();
    let bytes = view.condition().as_bytes();
    assert_eq!(bytes.len(), 128);
    assert_eq!(view.parameters(), 1);
    assert_eq!(view.lengths(), LENGTHS);
    term(
        2,
        "if p0 { if p1 { true } else { false } } else { if p1 { true } else { false } }",
    )
    .check_bytes(2, bytes)
    .unwrap();
    output
        .condition()
        .source()
        .lower()
        .check_bytes(2, bytes)
        .unwrap();
    assert!(std::ptr::eq(
        view.condition().term(),
        output.condition().checked_bytes().term()
    ));
}

#[test]
fn validate_the_complete_context_before_expansion() {
    let original = quoted(3, "p0");
    let declaration = Declaration::new(original.checked_bytes(), LENGTHS).unwrap();
    assert_eq!(
        declaration.substitute(usize::MAX, &[]).err(),
        Some(SubstitutionError::ParameterArity)
    );
    assert_eq!(
        declaration.substitute(1, &[]).err(),
        Some(SubstitutionError::ReplacementCount)
    );
    assert_eq!(
        declaration
            .substitute(1, &[term(1, "p0"), term(0, "true")])
            .err(),
        Some(SubstitutionError::ReplacementArity(1))
    );
    assert_eq!(
        declaration
            .substitute(1, &[term(0, "true"), term(0, "false")])
            .err(),
        Some(SubstitutionError::ReplacementArity(0))
    );
}

#[test]
fn constants_zero_parameters_and_the_last_slot_preserve_the_witness() {
    let original = quoted(3, "if p0 { p1 } else { p2 }");
    let declaration = Declaration::new(original.checked_bytes(), LENGTHS).unwrap();
    let constant = declaration
        .substitute(0, &[term(0, "true"), term(0, "false")])
        .unwrap();
    term(1, "if p0 { true } else { false }")
        .check_bytes(1, constant.declaration().condition().as_bytes())
        .unwrap();
    let last = declaration
        .substitute(7, &[term(7, "p6"), term(7, "p6")])
        .unwrap();
    term(8, "if p0 { p7 } else { p7 }")
        .check_bytes(8, last.declaration().condition().as_bytes())
        .unwrap();
    let witness = quoted(1, "p0");
    let declaration = Declaration::new(witness.checked_bytes(), LENGTHS).unwrap();
    for arity in 0..=7 {
        let output = declaration.substitute(arity, &[]).unwrap();
        assert_eq!(
            output.declaration().condition().as_bytes(),
            b"(param fzero)"
        );
        assert_eq!(output.declaration().parameters(), arity);
        assert_eq!(output.declaration().lengths(), LENGTHS);
    }
}

#[test]
fn exact_output_depth_is_preserved_across_repeated_substitution() {
    let original = quoted(2, "p1");
    let declaration = Declaration::new(original.checked_bytes(), LENGTHS).unwrap();
    let deepest = declaration
        .substitute(1, &[term(1, &format!("{}p0", "!".repeat(31)))])
        .unwrap();
    assert!(
        deepest
            .declaration()
            .substitute(1, &[term(1, "p0")])
            .is_ok()
    );
    assert_eq!(
        deepest.declaration().substitute(1, &[term(1, "!p0")]).err(),
        Some(SubstitutionError::Limit(Resource::Depth))
    );
}

#[test]
fn duplicated_growth_has_an_exact_node_boundary() {
    fn balanced(depth: usize) -> String {
        if depth == 0 {
            return "p0".to_owned();
        }
        let child = balanced(depth - 1);
        format!("if p0 {{ {child} }} else {{ {child} }}")
    }
    // The 94 lowered nodes of `balanced(5)`, within the operator budget.
    let replacement = term(1, &format!("{}({})", "!".repeat(16), balanced(4)));
    let below = quoted(2, "if p0 { p1 } else { p1 }");
    let exact = quoted(2, "!(if p0 { p1 } else { p1 })");
    let excessive = quoted(2, "!!(if p0 { p1 } else { p1 })");
    for source in [&below, &exact] {
        let declaration = Declaration::new(source.checked_bytes(), LENGTHS).unwrap();
        assert!(
            declaration
                .substitute(1, std::slice::from_ref(&replacement))
                .is_ok()
        );
    }
    let declaration = Declaration::new(excessive.checked_bytes(), LENGTHS).unwrap();
    assert_eq!(
        declaration.substitute(1, &[replacement]).err(),
        Some(SubstitutionError::Limit(Resource::Nodes))
    );
}

#[derive(Clone, Debug)]
enum Expression {
    Literal(bool),
    Parameter(usize),
    Branch(Box<Self>, Box<Self>, Box<Self>),
}

impl Expression {
    fn source(&self) -> String {
        match self {
            Self::Literal(value) => value.to_string(),
            Self::Parameter(slot) => format!("p{slot}"),
            Self::Branch(c, y, n) => format!(
                "if {} {{ {} }} else {{ {} }}",
                c.source(),
                y.source(),
                n.source()
            ),
        }
    }

    fn eval(&self, inputs: &[bool]) -> bool {
        match self {
            Self::Literal(value) => *value,
            Self::Parameter(slot) => inputs[*slot],
            Self::Branch(c, y, n) => {
                if c.eval(inputs) {
                    y.eval(inputs)
                } else {
                    n.eval(inputs)
                }
            }
        }
    }
}

fn expression(arity: usize, depth: u32) -> impl Strategy<Value = Expression> {
    prop_oneof![
        any::<bool>().prop_map(Expression::Literal),
        (0..arity).prop_map(Expression::Parameter)
    ]
    .prop_recursive(depth, 20, 3, |inner| {
        (inner.clone(), inner.clone(), inner)
            .prop_map(|(c, y, n)| Expression::Branch(Box::new(c), Box::new(y), Box::new(n)))
    })
}

fn evaluate_checked(bytes: &[u8], inputs: &[bool]) -> bool {
    fn evaluate<'a>(tokens: &mut impl Iterator<Item = &'a str>, inputs: &[bool]) -> bool {
        match tokens.next().unwrap() {
            "lit" => tokens.next().unwrap() == "true",
            "param" => {
                let mut slot = 0;
                while tokens.next().unwrap() == "fsuc" {
                    slot += 1;
                }
                inputs[slot]
            }
            "branch" => {
                let c = evaluate(tokens, inputs);
                let y = evaluate(tokens, inputs);
                let n = evaluate(tokens, inputs);
                if c { y } else { n }
            }
            token => panic!("unexpected checked constructor {token}"),
        }
    }
    let source = std::str::from_utf8(bytes).unwrap().replace(['(', ')'], " ");
    let mut tokens = source.split_whitespace();
    let value = evaluate(&mut tokens, inputs);
    assert!(tokens.next().is_none());
    value
}

proptest! {
    #[test]
    fn identity_retains_canonical_bytes(original in expression(4, 2)) {
        let original = quoted(4, &original.source());
        let declaration = Declaration::new(original.checked_bytes(), LENGTHS).unwrap();
        let output = declaration.substitute(3, &[term(3, "p0"), term(3, "p1"), term(3, "p2")]).unwrap();
        prop_assert_eq!(output.declaration().condition().as_bytes(), original.checked_bytes().as_bytes());
        prop_assert_eq!(output.declaration().lengths(), LENGTHS);
    }

    #[test]
    fn substitution_and_composition_preserve_interpretation(
        original in expression(4, 2),
        replacements in prop::collection::vec(expression(2, 1), 3),
        again in prop::collection::vec(expression(2, 1), 2),
        inputs in any::<[bool; 2]>(), witness in any::<bool>(),
    ) {
        let source = quoted(4, &original.source());
        let declaration = Declaration::new(source.checked_bytes(), LENGTHS).unwrap();
        let terms = replacements.iter().map(|value| term(2, &value.source())).collect::<Vec<_>>();
        let first = declaration.substitute(2, &terms).unwrap();
        let printed = first.declaration().condition().term().agda().unwrap();
        prop_assert_eq!(first.declaration().condition().as_bytes(), printed.as_str().as_bytes());
        let mut original_inputs = vec![witness];
        original_inputs.extend(replacements.iter().map(|value| value.eval(&inputs)));
        prop_assert_eq!(evaluate_checked(first.declaration().condition().as_bytes(), &[witness, inputs[0], inputs[1]]),
            original.eval(&original_inputs));
        let terms = again.iter().map(|value| term(2, &value.source())).collect::<Vec<_>>();
        let second = first.declaration().substitute(2, &terms).unwrap();
        let printed = second.declaration().condition().term().agda().unwrap();
        prop_assert_eq!(second.declaration().condition().as_bytes(), printed.as_str().as_bytes());
        let intermediate = again.iter().map(|value| value.eval(&inputs)).collect::<Vec<_>>();
        let mut composed_inputs = vec![witness];
        composed_inputs.extend(replacements.iter().map(|value| value.eval(&intermediate)));
        prop_assert_eq!(evaluate_checked(second.declaration().condition().as_bytes(), &[witness, inputs[0], inputs[1]]),
            original.eval(&composed_inputs));
        prop_assert_eq!(second.declaration().lengths(), LENGTHS);
    }
}
