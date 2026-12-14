//! Formation and binding controls for the finite owned source grammar.

use proptest::prelude::*;
use vav::owned::{
    Argument, Body, Error, Invocation, Operation, Owner, Program, Pure, Site, Source,
};

fn source() -> Source {
    Source {
        arity: 1,
        first: Invocation {
            owner: Owner::Input,
            operation: Operation::Append,
            argument: Argument::Parameter(0),
        },
        then: Invocation {
            owner: Owner::AfterFirst,
            operation: Operation::Append,
            argument: Argument::CursorParity(Owner::AfterFirst),
        },
        result: Owner::AfterSecond,
        cursor: Owner::AfterSecond,
    }
}

#[test]
fn admission_binds_the_continuation_to_the_first_return() {
    let program = Program::admit(source()).unwrap();
    assert_eq!(program.arity(), 1);
    assert_eq!(program.first(), (Operation::Append, Pure::Parameter(0)));
    assert_eq!(program.then(), (Operation::Append, Body::CursorParity));
}

#[test]
fn a_consumed_owner_cannot_enter_the_continuation() {
    let mut raw = source();
    raw.then.owner = Owner::Input;
    assert_eq!(Program::admit(raw), Err(Error::Owner(Site::Then)));
}

#[test]
fn the_return_cannot_pair_an_owner_with_another_support() {
    let mut raw = source();
    raw.cursor = Owner::AfterFirst;
    assert_eq!(Program::admit(raw), Err(Error::Support(Site::Return)));
}

#[test]
fn returned_support_is_not_available_before_its_invocation() {
    let mut raw = source();
    raw.first.argument = Argument::CursorParity(Owner::Input);
    assert_eq!(Program::admit(raw), Err(Error::Support(Site::First)));
    raw = source();
    raw.then.argument = Argument::CursorParity(Owner::AfterSecond);
    assert_eq!(Program::admit(raw), Err(Error::Support(Site::Then)));
}

#[test]
fn scope_errors_precede_later_owner_errors() {
    let mut raw = source();
    raw.first.argument = Argument::Parameter(1);
    raw.then.owner = Owner::Input;
    assert_eq!(Program::admit(raw), Err(Error::Parameter(Site::First)));
}

fn owner() -> impl Strategy<Value = Owner> {
    prop_oneof![
        Just(Owner::Input),
        Just(Owner::AfterFirst),
        Just(Owner::AfterSecond)
    ]
}

fn operation() -> impl Strategy<Value = Operation> {
    prop_oneof![
        Just(Operation::Append),
        Just(Operation::RefuseAfterAppend),
        Just(Operation::FaultAfterAppend)
    ]
}

fn argument() -> impl Strategy<Value = Argument> {
    prop_oneof![
        any::<bool>().prop_map(Argument::Constant),
        any::<u8>().prop_map(Argument::Parameter),
        owner().prop_map(Argument::CursorParity)
    ]
}

fn invocation() -> impl Strategy<Value = Invocation> {
    (owner(), operation(), argument()).prop_map(|(owner, operation, argument)| Invocation {
        owner,
        operation,
        argument,
    })
}

fn in_context(argument: Argument, arity: u8, support: Option<Owner>) -> bool {
    match argument {
        Argument::Constant(_) => true,
        Argument::Parameter(index) => index < arity,
        Argument::CursorParity(owner) => support == Some(owner),
    }
}

proptest! {
    #[test]
    fn accepts_exactly_the_finite_formation_rules(
        arity in any::<u8>(), first in invocation(), then in invocation(),
        result in owner(), cursor in owner(),
    ) {
        let raw = Source { arity, first, then, result, cursor };
        let formed = arity <= 8
            && first.owner == Owner::Input
            && in_context(first.argument, arity, None)
            && then.owner == Owner::AfterFirst
            && in_context(then.argument, arity, Some(Owner::AfterFirst))
            && result == Owner::AfterSecond && cursor == result;
        prop_assert_eq!(Program::admit(raw).is_ok(), formed);
    }

    #[test]
    fn well_formed_programs_preserve_operations_and_cartesian_arguments(
        arity in 1u8..=8, bit in any::<bool>(), index in 0u8..8,
        first in operation(), then in operation(), dependent in any::<bool>(),
    ) {
        let index = index % arity;
        let raw = Source {
            arity,
            first: Invocation { owner: Owner::Input, operation: first, argument: Argument::Parameter(index) },
            then: Invocation { owner: Owner::AfterFirst, operation: then,
                argument: if dependent { Argument::CursorParity(Owner::AfterFirst) } else { Argument::Constant(bit) } },
            result: Owner::AfterSecond,
            cursor: Owner::AfterSecond,
        };
        let admitted = Program::admit(raw).unwrap();
        prop_assert_eq!(admitted.first(), (first, Pure::Parameter(index)));
        prop_assert_eq!(admitted.then(), (then,
            if dependent { Body::CursorParity } else { Body::Pure(Pure::Constant(bit)) }));
    }
}
