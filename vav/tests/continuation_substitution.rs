//! Whole-source substitution preserves the producer and every dependent record field.

use proptest::prelude::*;
use vav::{
    assignment, boolean,
    owned::{
        Operation, Pure,
        continuation::{Program, SubstitutionError},
    },
    record,
};

fn boolean(arity: usize, body: &str) -> boolean::Program {
    let inputs = (0..arity)
        .map(|i| format!("p{i}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({inputs}) -> ::core::primitive::bool {{ {body} }}");
    boolean::Program::parse(source.parse().unwrap()).unwrap()
}

fn quotation(arity: usize, body: &str) -> boolean::Quotation {
    let term = boolean(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn program(parameters: usize, argument: Pure, length: usize) -> Program {
    let condition = if parameters == 0 {
        "p0"
    } else {
        "if p0 { p1 } else { !p1 }"
    };
    let value = if parameters == 0 {
        "p0".to_owned()
    } else {
        format!("p{parameters}")
    };
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation(parameters + 1, condition),
            assignment::Lengths {
                when_false: length,
                when_true: length,
            },
        )
        .unwrap(),
        record::Body::branch(
            record::Body::value(boolean(parameters + 1, "p0")).unwrap(),
            record::Body::value(boolean(parameters + 1, &value)).unwrap(),
            record::Body::last(parameters + 1).unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    Program::new(
        Operation::Append,
        argument,
        template,
        record::continuation::Continuation::new(true, quotation(2, "p0 && !p1")).unwrap(),
        Operation::RefuseAfterAppend,
    )
    .unwrap()
}

fn term(arity: usize, atom: Pure) -> boolean::Term {
    let body = match atom {
        Pure::Constant(bit) => bit.to_string(),
        Pure::Parameter(index) => format!("p{index}"),
    };
    boolean(arity, &body).lower()
}

fn value(atom: Pure, values: &[bool]) -> bool {
    match atom {
        Pure::Constant(bit) => bit,
        Pure::Parameter(index) => values[usize::from(index)],
    }
}

fn coordinates(arity: u8, choices: &[u8]) -> Vec<Pure> {
    choices
        .iter()
        .map(|&choice| {
            if arity == 0 || choice % 3 == 0 {
                Pure::Constant(choice % 2 != 0)
            } else {
                Pure::Parameter(choice % arity)
            }
        })
        .collect()
}

fn observe(program: Program, captures: Vec<bool>, readout: bool) -> (bool, usize, Vec<bool>, bool) {
    let captured = program.capture(captures).unwrap();
    let witness = String::from("actual producer");
    let record = captured.bind(&witness, readout);
    assert!(std::ptr::eq(record.witness(), &witness));
    assert_eq!(record.get(record.len()), None);
    let entries = (0..record.len()).map(|i| record.get(i).unwrap()).collect();
    (
        captured.first().1,
        record.len(),
        entries,
        captured.select(&witness, readout),
    )
}

#[test]
fn record_validation_precedes_the_producer_grammar_check() {
    use assignment::SubstitutionError as Condition;
    let refused = |parameters, replacements: &[boolean::Term]| {
        program(2, Pure::Parameter(0), 3)
            .substitute(parameters, replacements)
            .err()
    };
    let condition = |error| {
        Some(SubstitutionError::Record(
            record::SubstitutionError::Condition(error),
        ))
    };
    assert_eq!(refused(8, &[]), condition(Condition::ParameterArity));
    assert_eq!(refused(1, &[]), condition(Condition::ReplacementCount));
    assert_eq!(
        refused(1, &[boolean(1, "!p0").lower(), boolean(0, "true").lower()]),
        condition(Condition::ReplacementArity(1)),
    );
    assert_eq!(
        refused(1, &[boolean(1, "!p0").lower(), boolean(1, "p0").lower()]),
        Some(SubstitutionError::Producer),
    );
    assert_eq!(
        refused(
            0,
            &[
                boolean(0, "if true { false } else { true }").lower(),
                boolean(0, "true").lower()
            ]
        ),
        Some(SubstitutionError::Producer),
    );
}

#[test]
fn compound_replacements_remain_available_to_record_captures() {
    let replacements = [boolean(1, "!p0").lower(), boolean(1, "p0").lower()];
    let original = program(2, Pure::Parameter(1), 3);
    let bytes = original
        .consumer()
        .nonempty()
        .checked_bytes()
        .as_bytes()
        .to_vec();
    let mapped = original.substitute(1, &replacements).unwrap();
    assert_eq!(mapped.first(), (Operation::Append, Pure::Parameter(0)));
    assert_eq!(mapped.then(), Operation::RefuseAfterAppend);
    assert!(mapped.consumer().empty());
    assert_eq!(
        mapped.consumer().nonempty().checked_bytes().as_bytes(),
        bytes
    );
    assert_eq!(
        mapped.capture(vec![false, true]).err(),
        Some(vav::owned::continuation::Error::Captures)
    );
    for input in [false, true] {
        for readout in [false, true] {
            assert_eq!(
                observe(
                    program(2, Pure::Parameter(1), 3)
                        .substitute(1, &replacements)
                        .unwrap(),
                    vec![input],
                    readout
                ),
                observe(
                    program(2, Pure::Parameter(1), 3),
                    vec![!input, input],
                    readout
                ),
            );
        }
    }
}

#[test]
fn a_constant_producer_does_not_restrict_the_record_capture_map() {
    let replacements = [boolean(1, "!p0").lower()];
    for input in [false, true] {
        for readout in [false, true] {
            assert_eq!(
                observe(
                    program(1, Pure::Constant(true), 3)
                        .substitute(1, &replacements)
                        .unwrap(),
                    vec![input],
                    readout,
                ),
                observe(program(1, Pure::Constant(true), 3), vec![!input], readout),
            );
        }
    }
}

#[test]
fn last_capture_and_empty_records_preserve_their_actual_subject() {
    let replacements: Vec<_> = (0..7).map(|i| term(7, Pure::Parameter(6 - i))).collect();
    for length in [0, usize::MAX] {
        let mapped = program(7, Pure::Parameter(6), length)
            .substitute(7, &replacements)
            .unwrap();
        assert_eq!(mapped.first().1, Pure::Parameter(0));
        let captured = mapped
            .capture(vec![true, false, false, false, false, false, false])
            .unwrap();
        assert!(captured.first().1);
        let witness = String::from("retained at empty and maximum length");
        let record = captured.bind(&witness, true);
        assert!(std::ptr::eq(record.witness(), &witness));
        assert_eq!(record.len(), length);
        assert_eq!(record.get(length), None);
        if length != 0 {
            assert_eq!(record.get(0), Some(false));
            assert_eq!(record.get(length - 1), Some(true));
        }
    }
}

#[test]
fn record_resource_refusals_are_preserved() {
    fn tree(depth: usize) -> String {
        if depth == 0 {
            "p0".to_owned()
        } else {
            let child = tree(depth - 1);
            format!("if p0 {{ {child} }} else {{ {child} }}")
        }
    }
    // 70 nodes within the operator budget; three copies exceed 193 target nodes.
    let replacement = boolean(
        1,
        &format!("if p0 {{ {} }} else {{ {} }}", tree(4), tree(3)),
    )
    .lower();
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation(2, "if p1 { p1 } else { p1 }"),
            assignment::Lengths {
                when_false: 0,
                when_true: 3,
            },
        )
        .unwrap(),
        record::Body::last(2).unwrap(),
    )
    .unwrap();
    let source = Program::new(
        Operation::Append,
        Pure::Parameter(0),
        template,
        record::continuation::Continuation::new(false, quotation(2, "p0")).unwrap(),
        Operation::Append,
    )
    .unwrap();
    let result = source.substitute(1, &[replacement]);
    assert_eq!(
        result.err(),
        Some(SubstitutionError::Record(
            record::SubstitutionError::Condition(assignment::SubstitutionError::Limit(
                assignment::Resource::Nodes
            ),)
        ))
    );
}

proptest! {
    #[test]
    fn identity_and_composition_preserve_the_complete_interpretation(
        target in 0u8..=7, middle in 0u8..=7, source in 0u8..=7,
        choices in any::<[u8; 7]>(), further in any::<[u8; 7]>(),
        values in any::<[bool; 7]>(), readout in any::<bool>(), length in 0usize..8,
    ) {
        let argument = if target == 0 { Pure::Constant(true) } else { Pure::Parameter(target - 1) };
        let sigma = coordinates(middle, &choices[..usize::from(target)]);
        let tau = coordinates(source, &further[..usize::from(middle)]);
        let composed: Vec<_> = sigma.iter().map(|&atom| match atom {
            Pure::Constant(_) => atom,
            Pure::Parameter(index) => tau[usize::from(index)],
        }).collect();
        let lowered = |arity, atoms: &[Pure]| atoms.iter().map(|&atom| term(arity, atom)).collect::<Vec<_>>();
        let values = &values[..usize::from(source)];
        let old_values = composed.iter().map(|&atom| value(atom, values)).collect::<Vec<_>>();
        let expected = observe(program(usize::from(target), argument, length), old_values.clone(), readout);
        let identity = (0..target).map(Pure::Parameter).collect::<Vec<_>>();
        let unchanged = program(usize::from(target), argument, length)
            .substitute(usize::from(target), &lowered(usize::from(target), &identity)).unwrap();
        prop_assert_eq!(observe(unchanged, old_values, readout), expected.clone());
        let direct = program(usize::from(target), argument, length)
            .substitute(usize::from(source), &lowered(usize::from(source), &composed)).unwrap();
        let sequential = program(usize::from(target), argument, length)
            .substitute(usize::from(middle), &lowered(usize::from(middle), &sigma)).unwrap()
            .substitute(usize::from(source), &lowered(usize::from(source), &tau)).unwrap();
        prop_assert_eq!(observe(direct, values.to_vec(), readout), expected.clone());
        prop_assert_eq!(observe(sequential, values.to_vec(), readout), expected);
    }
}
