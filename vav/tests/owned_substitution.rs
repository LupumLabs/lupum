//! Cartesian substitution preserves the dependent returned-support binder.

use proptest::prelude::*;
use vav::owned::{
    Argument, Body, Invocation, Operation, Owner, Program, Pure, ReindexError, Source,
};

fn program(arity: u8, dependent: bool) -> Program {
    Program::admit(Source {
        arity,
        first: Invocation {
            owner: Owner::Input,
            operation: Operation::Append,
            argument: if arity == 0 {
                Argument::Constant(false)
            } else {
                Argument::Parameter(0)
            },
        },
        then: Invocation {
            owner: Owner::AfterFirst,
            operation: Operation::RefuseAfterAppend,
            argument: if dependent {
                Argument::CursorParity(Owner::AfterFirst)
            } else if arity == 0 {
                Argument::Constant(true)
            } else {
                Argument::Parameter(arity - 1)
            },
        },
        result: Owner::AfterSecond,
        cursor: Owner::AfterSecond,
    })
    .unwrap()
}

fn value(term: Pure, inputs: &[bool]) -> bool {
    match term {
        Pure::Constant(bit) => bit,
        Pure::Parameter(index) => inputs[index as usize],
    }
}

fn body_value(body: Body, inputs: &[bool], cursor: usize) -> bool {
    match body {
        Body::Pure(term) => value(term, inputs),
        Body::CursorParity => cursor % 2 == 1,
    }
}

fn replacement(term: Pure, substitution: &[Pure]) -> Pure {
    match term {
        Pure::Constant(_) => term,
        Pure::Parameter(index) => substitution[index as usize],
    }
}

fn coordinates(arity: u8, choices: &[u8]) -> Vec<Pure> {
    choices
        .iter()
        .map(|&choice| {
            if arity == 0 || choice % 3 == 0 {
                Pure::Constant(choice % 2 == 1)
            } else {
                Pure::Parameter(choice % arity)
            }
        })
        .collect()
}

#[test]
fn diagonal_preserves_the_actual_returned_cursor() {
    let pulled = program(2, true)
        .reindex(2, &[Pure::Parameter(0), Pure::Parameter(0)])
        .unwrap();
    assert_eq!(pulled.first(), (Operation::Append, Pure::Parameter(0)));
    assert_eq!(
        pulled.then(),
        (Operation::RefuseAfterAppend, Body::CursorParity)
    );
    assert!(!body_value(pulled.then().1, &[true, true], 0));
    assert!(body_value(pulled.then().1, &[true, true], 1));
}

#[test]
fn endpoint_substitution_closes_cartesian_arguments() {
    let pulled = program(2, false)
        .reindex(0, &[Pure::Constant(true), Pure::Constant(false)])
        .unwrap();
    assert_eq!(pulled.arity(), 0);
    assert_eq!(pulled.first().1, Pure::Constant(true));
    assert_eq!(pulled.then().1, Body::Pure(Pure::Constant(false)));
}

#[test]
fn unused_replacements_are_checked_in_context_order() {
    let source = program(2, true);
    assert_eq!(source.reindex(9, &[]), Err(ReindexError::SourceArity));
    assert_eq!(source.reindex(1, &[]), Err(ReindexError::TargetArity));
    assert_eq!(
        source.reindex(1, &[Pure::Parameter(0), Pure::Parameter(1)]),
        Err(ReindexError::Parameter(1))
    );
    assert_eq!(
        source.reindex(0, &[Pure::Parameter(0), Pure::Parameter(0)]),
        Err(ReindexError::Parameter(0))
    );
}

proptest! {
    #[test]
    fn identity_and_composition_preserve_programs(
        target in 0u8..=8, middle in 0u8..=8, source in 0u8..=8,
        choices in any::<[u8; 8]>(), further in any::<[u8; 8]>(), dependent in any::<bool>(),
    ) {
        let original = program(target, dependent);
        let identity: Vec<_> = (0..target).map(Pure::Parameter).collect();
        prop_assert_eq!(original.reindex(target, &identity).unwrap(), original);
        let sigma = coordinates(middle, &choices[..target as usize]);
        let tau = coordinates(source, &further[..middle as usize]);
        let composed: Vec<_> = sigma.iter().map(|&term| replacement(term, &tau)).collect();
        let sequential = original.reindex(middle, &sigma).unwrap().reindex(source, &tau).unwrap();
        prop_assert_eq!(sequential, original.reindex(source, &composed).unwrap());
    }

    #[test]
    fn substitution_commutes_with_both_arguments_at_the_same_actual_cursor(
        target in 0u8..=8, source in 0u8..=8, choices in any::<[u8; 8]>(),
        inputs in any::<[bool; 8]>(), cursor in any::<usize>(), dependent in any::<bool>(),
    ) {
        let original = program(target, dependent);
        let sigma = coordinates(source, &choices[..target as usize]);
        let pulled = original.reindex(source, &sigma).unwrap();
        let inputs = &inputs[..source as usize];
        let image: Vec<_> = sigma.iter().map(|&term| value(term, inputs)).collect();
        prop_assert_eq!(value(pulled.first().1, inputs), value(original.first().1, &image));
        prop_assert_eq!(body_value(pulled.then().1, inputs, cursor),
            body_value(original.then().1, &image, cursor));
        prop_assert_eq!(pulled.first().0, original.first().0);
        prop_assert_eq!(pulled.then().0, original.then().0);
    }
}
