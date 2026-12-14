//! Compare two Vav write orders through the actual Affectio store.

use owned::{Argument, Invocation, Operation, Owner, Pure, Source};
use vave::{Execution, Prepared, desc, owned};

fn program(tail: Operation) -> owned::Program {
    owned::Program::admit(Source {
        arity: 2,
        first: Invocation {
            owner: Owner::Input,
            operation: Operation::Append,
            argument: Argument::Parameter(0),
        },
        then: Invocation {
            owner: Owner::AfterFirst,
            operation: tail,
            argument: Argument::Parameter(1),
        },
        result: Owner::AfterSecond,
        cursor: Owner::AfterSecond,
    })
    .unwrap()
}

fn run(source: owned::Program, inputs: &[bool], allowance: u64) -> (Execution, desc::Store) {
    let prepared = Prepared::new(source, inputs).unwrap();
    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(allowance);
    let execution = prepared.run(&mut store, owner);
    assert_eq!(store.view(owner), Err(desc::Refusal::Stale));
    match &execution {
        Execution::Returned(endpoint) | Execution::Refused { endpoint, .. } => {
            assert_eq!(store.view(endpoint.owner()), Ok(endpoint.state()));
        }
        Execution::Faulted { .. } => {}
        other => panic!("fresh bounded example did not enter: {other:?}"),
    }
    (execution, store)
}

fn main() {
    let forward = program(Operation::Append);
    let reverse = forward
        .reindex(2, &[Pure::Parameter(1), Pure::Parameter(0)])
        .unwrap();
    for inputs in [[false, true], [true, true]] {
        for (name, source) in [("forward", forward), ("reverse", reverse)] {
            let (Execution::Returned(endpoint), store) = run(source, &inputs, 2) else {
                panic!("two appends fit the fresh allowance");
            };
            println!(
                "{name} {inputs:?}: cursor={}, prefix={:?}, trace={:?}",
                endpoint.cursor(),
                endpoint.state().prefix,
                store.trace(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vave::Stage;

    // Separate stores mint distinct authority. Compare retained observations,
    // then validate each token only against the store that issued it.
    fn same_observation(left: &Execution, right: &Execution) {
        match (left, right) {
            (Execution::Returned(left), Execution::Returned(right)) => {
                assert_eq!(left.state(), right.state());
                assert_eq!(left.observation(), right.observation());
            }
            (
                Execution::Refused {
                    stage: a,
                    endpoint: left,
                },
                Execution::Refused {
                    stage: b,
                    endpoint: right,
                },
            ) => {
                assert_eq!(a, b);
                assert_eq!(left.state(), right.state());
                assert_eq!(left.observation(), right.observation());
            }
            (
                Execution::Faulted {
                    stage: a,
                    observation: left,
                },
                Execution::Faulted {
                    stage: b,
                    observation: right,
                },
            ) => {
                assert_eq!(a, b);
                assert_eq!(left, right);
            }
            pair => panic!("different stops: {pair:?}"),
        }
    }

    #[test]
    fn diagonal_preserves_observations_across_every_bounded_stop() {
        for tail in [
            Operation::Append,
            Operation::RefuseAfterAppend,
            Operation::FaultAfterAppend,
        ] {
            let forward = program(tail);
            let reverse = forward
                .reindex(2, &[Pure::Parameter(1), Pure::Parameter(0)])
                .unwrap();
            let diagonal = [Pure::Parameter(0), Pure::Parameter(0)];
            let forward_diagonal = forward.reindex(1, &diagonal).unwrap();
            let reverse_diagonal = reverse.reindex(1, &diagonal).unwrap();
            assert_eq!(forward_diagonal, reverse_diagonal);
            for x in [false, true] {
                for allowance in 0..=2 {
                    let (expected, expected_store) = run(forward, &[x, x], allowance);
                    for (source, inputs) in [
                        (reverse, vec![x, x]),
                        (forward_diagonal, vec![x]),
                        (reverse_diagonal, vec![x]),
                    ] {
                        let (actual, store) = run(source, &inputs, allowance);
                        same_observation(&expected, &actual);
                        assert_eq!(expected_store.trace(), store.trace());
                    }
                    let writes = (0..allowance).map(|_| desc::Event::Write { key: 0, bit: x });
                    let mut trace: Vec<_> = writes.collect();
                    match (allowance, tail, &expected) {
                        (
                            0,
                            _,
                            Execution::Refused {
                                stage: Stage::First,
                                ..
                            },
                        )
                        | (
                            1,
                            _,
                            Execution::Refused {
                                stage: Stage::Then, ..
                            },
                        ) => {
                            trace.push(desc::Event::RefuseAllowance);
                        }
                        (2, Operation::Append, Execution::Returned(_)) => {}
                        (
                            2,
                            Operation::RefuseAfterAppend,
                            Execution::Refused {
                                stage: Stage::Then, ..
                            },
                        ) => {
                            trace.push(desc::Event::RefuseDomain);
                        }
                        (
                            2,
                            Operation::FaultAfterAppend,
                            Execution::Faulted {
                                stage: Stage::Then, ..
                            },
                        ) => {
                            trace.push(desc::Event::Fault);
                        }
                        case => panic!("wrong bounded stop: {case:?}"),
                    }
                    assert_eq!(expected_store.trace(), trace);
                }
            }
        }
    }

    #[test]
    fn equal_cursors_do_not_erase_write_order() {
        let forward = program(Operation::Append);
        let reverse = forward
            .reindex(2, &[Pure::Parameter(1), Pure::Parameter(0)])
            .unwrap();
        let (Execution::Returned(left), left_store) = run(forward, &[false, true], 2) else {
            panic!()
        };
        let (Execution::Returned(right), right_store) = run(reverse, &[false, true], 2) else {
            panic!()
        };
        assert_eq!(left.cursor(), right.cursor());
        assert_eq!(left.cursor(), 2);
        assert_eq!(left.state().prefix, [false, true]);
        assert_eq!(right.state().prefix, [true, false]);
        assert_ne!(left_store.trace(), right_store.trace());
        assert_ne!(left.observation(), right.observation());
        assert_eq!(left_store.view(right.owner()), Err(desc::Refusal::Foreign));
        assert_eq!(right_store.view(left.owner()), Err(desc::Refusal::Foreign));
    }

    #[test]
    fn the_write_and_stop_projection_forgets_refused_arguments() {
        let forward = program(Operation::Append);
        let reverse = forward
            .reindex(2, &[Pure::Parameter(1), Pure::Parameter(0)])
            .unwrap();
        let (Execution::Refused { endpoint: left, .. }, left_store) =
            run(forward, &[false, true], 0)
        else {
            panic!()
        };
        let (
            Execution::Refused {
                endpoint: right, ..
            },
            right_store,
        ) = run(reverse, &[false, true], 0)
        else {
            panic!()
        };
        assert_eq!(left_store.trace(), [desc::Event::RefuseAllowance]);
        assert_eq!(left_store.trace(), right_store.trace());
        assert_eq!(left.state(), right.state());
        assert!(!left.observation().history()[0].witness.bit);
        assert!(right.observation().history()[0].witness.bit);
        assert_ne!(left.observation(), right.observation());
    }
}
