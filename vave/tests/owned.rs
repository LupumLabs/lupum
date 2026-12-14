//! Execution preserves source binding, actual support, and protocol outcomes.

use owned::{Argument, Invocation, Operation, Owner, Source};
use proptest::prelude::*;
use vave::{Execution, InputError, Prepared, Stage, desc, owned};

fn program(
    arity: u8,
    first: Operation,
    then: Operation,
    argument: Argument,
    body: Argument,
) -> owned::Program {
    owned::Program::admit(Source {
        arity,
        first: Invocation {
            owner: Owner::Input,
            operation: first,
            argument,
        },
        then: Invocation {
            owner: Owner::AfterFirst,
            operation: then,
            argument: body,
        },
        result: Owner::AfterSecond,
        cursor: Owner::AfterSecond,
    })
    .unwrap()
}

fn parity(first: Operation, then: Operation) -> owned::Program {
    program(
        0,
        first,
        then,
        Argument::Constant(true),
        Argument::CursorParity(Owner::AfterFirst),
    )
}

#[test]
fn every_primitive_pair_preserves_its_stopping_point() {
    let operations = [
        Operation::Append,
        Operation::RefuseAfterAppend,
        Operation::FaultAfterAppend,
    ];
    for first in operations {
        for then in operations {
            let prepared = Prepared::new(parity(first, then), &[]).unwrap();
            for allowance in 0..=2 {
                let mut store = desc::Store::new().unwrap();
                let owner = store.allocate(allowance);
                let result = prepared.run(&mut store, owner);
                let (stage, operation) = if allowance == 0 || first != Operation::Append {
                    (Stage::First, first)
                } else {
                    (Stage::Then, then)
                };
                let writes = if stage == Stage::First {
                    allowance.min(1)
                } else {
                    allowance
                };
                let exhausted = allowance == 0 || (stage == Stage::Then && allowance == 1);
                let endpoint = match result {
                    Execution::Returned(endpoint) => {
                        assert_eq!(
                            (stage, operation, exhausted),
                            (Stage::Then, Operation::Append, false)
                        );
                        Some(endpoint)
                    }
                    Execution::Refused {
                        stage: actual,
                        endpoint,
                    } => {
                        assert_eq!(actual, stage);
                        assert!(exhausted || operation == Operation::RefuseAfterAppend);
                        Some(endpoint)
                    }
                    Execution::Faulted {
                        stage: actual,
                        observation,
                    } => {
                        assert_eq!(
                            (actual, operation, exhausted),
                            (stage, Operation::FaultAfterAppend, false)
                        );
                        assert_eq!(observation.trace().last(), Some(&desc::Event::Fault));
                        None
                    }
                    other => panic!("unexpected startup rejection: {other:?}"),
                };
                let bits: Vec<_> = store
                    .trace()
                    .iter()
                    .filter_map(|event| match event {
                        desc::Event::Write { bit, .. } => Some(*bit),
                        _ => None,
                    })
                    .collect();
                assert_eq!(bits, vec![true; writes as usize]);
                assert_eq!(store.view(owner), Err(desc::Refusal::Stale));
                if let Some(endpoint) = endpoint {
                    assert_eq!(store.view(endpoint.owner()), Ok(endpoint.state()));
                    assert_eq!(endpoint.state().prefix, bits);
                    assert_eq!(endpoint.cursor(), bits.len());
                }
            }
        }
    }
}

#[test]
fn continuation_reads_the_actual_returned_support() {
    let prepared = Prepared::new(parity(Operation::Append, Operation::Append), &[]).unwrap();
    let mut store = desc::Store::new().unwrap();
    let seed = desc::Program::new(
        0,
        vec![desc::Step {
            kind: desc::Kind::Append,
            term: desc::Term::Constant(false),
            tag: false,
        }],
    )
    .unwrap();
    let owner = store.allocate(3);
    let (_, Some(owner)) = store.run(&seed, owner, &[]).unwrap() else {
        panic!()
    };
    let Execution::Returned(endpoint) = prepared.run(&mut store, owner) else {
        panic!()
    };
    assert_eq!(endpoint.state().prefix, [false, true, false]);
    assert_eq!(endpoint.cursor(), 3);
    assert_eq!(endpoint.observation().history().len(), 1);
    assert_eq!(endpoint.observation().history()[0].view, *endpoint.state());
}

#[test]
fn preparation_is_inert_and_rejects_wrong_input_counts() {
    let source = program(
        1,
        Operation::Append,
        Operation::Append,
        Argument::Parameter(0),
        Argument::Parameter(0),
    );
    assert!(matches!(Prepared::new(source, &[]), Err(InputError)));
    assert!(matches!(
        Prepared::new(source, &[true, false]),
        Err(InputError)
    ));
    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(2);
    let prepared = Prepared::new(source, &[false]).unwrap();
    assert!(store.trace().is_empty());
    assert!(store.view(owner).unwrap().prefix.is_empty());
    let Execution::Returned(endpoint) = prepared.run(&mut store, owner) else {
        panic!()
    };
    assert_eq!(endpoint.state().prefix, [false, false]);
}

#[test]
fn startup_rejection_returns_the_attempted_token_without_effects() {
    let prepared = Prepared::new(parity(Operation::Append, Operation::Append), &[]).unwrap();
    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(2);
    let mut foreign = desc::Store::new().unwrap();
    assert_eq!(
        prepared.run(&mut foreign, owner),
        Execution::NotStarted {
            reason: desc::Refusal::Foreign,
            attempted: owner,
        }
    );
    assert!(foreign.trace().is_empty());
    let renewed = store.advance(owner).unwrap();
    assert_eq!(
        prepared.run(&mut store, owner),
        Execution::NotStarted {
            reason: desc::Refusal::Stale,
            attempted: owner,
        }
    );
    assert!(store.trace().is_empty());
    assert!(store.view(renewed).is_ok());
    store.close(renewed).unwrap();
    let trace = store.trace().to_vec();
    let Execution::NotStarted { attempted, .. } = prepared.run(&mut store, renewed) else {
        panic!()
    };
    assert_eq!(attempted, renewed);
    assert_eq!(store.trace(), trace);
}

fn same_result(left: Execution, right: Execution) {
    let (left, right) = match (left, right) {
        (Execution::Returned(left), Execution::Returned(right)) => (left, right),
        (
            Execution::Refused {
                stage: ls,
                endpoint: left,
            },
            Execution::Refused {
                stage: rs,
                endpoint: right,
            },
        ) => {
            assert_eq!(ls, rs);
            (left, right)
        }
        (
            Execution::Faulted {
                stage: ls,
                observation: left,
            },
            Execution::Faulted {
                stage: rs,
                observation: right,
            },
        ) => {
            assert_eq!((ls, left), (rs, right));
            return;
        }
        pair => panic!("different execution branches: {pair:?}"),
    };
    assert_eq!(left.state(), right.state());
    assert_eq!(left.observation(), right.observation());
    assert_eq!(left.cursor(), right.cursor());
}

proptest! {
    #[test]
    fn cartesian_substitution_preserves_execution(
        inputs in any::<[bool; 3]>(),
        replacements in prop::array::uniform4((any::<bool>(), 0u8..3)),
        dependent in any::<bool>(), first in 0usize..3, then in 0usize..3, allowance in 0u64..4,
    ) {
        let operations = [Operation::Append, Operation::RefuseAfterAppend, Operation::FaultAfterAppend];
        let source = program(4, operations[first], operations[then], Argument::Parameter(0),
            if dependent { Argument::CursorParity(Owner::AfterFirst) } else { Argument::Parameter(3) });
        let substitution = replacements.map(|(constant, coordinate)| {
            if constant { owned::Pure::Constant(coordinate % 2 == 0) } else { owned::Pure::Parameter(coordinate) }
        });
        let image = substitution.map(|argument| match argument {
            owned::Pure::Constant(bit) => bit,
            owned::Pure::Parameter(coordinate) => inputs[usize::from(coordinate)],
        });
        let pulled = source.reindex(3, &substitution).unwrap();
        let mut left = desc::Store::new().unwrap();
        let mut right = desc::Store::new().unwrap();
        let lo = left.allocate(allowance);
        let ro = right.allocate(allowance);
        same_result(Prepared::new(source, &image).unwrap().run(&mut left, lo),
            Prepared::new(pulled, &inputs).unwrap().run(&mut right, ro));
        prop_assert_eq!(left.trace(), right.trace());
    }
}
