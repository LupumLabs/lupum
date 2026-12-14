use super::*;
use std::collections::BTreeSet;

const SEED: Endpoint = Endpoint {
    subject: 0,
    birth: Birth::Seed,
};

fn run(
    tables: Tables<'_>,
    word: &[usize],
    budget: usize,
) -> Result<(Vec<usize>, usize), ReplayError> {
    let (configuration, _) = tables.check(usize::MAX).unwrap();
    with_registry(configuration, |registry| {
        registry
            .replay(word, budget)
            .map(|(execution, remaining)| (execution.events().to_vec(), remaining))
    })
}

fn born(endpoint: Endpoint, done: &BTreeSet<usize>) -> bool {
    match endpoint.birth {
        Birth::Seed => true,
        Birth::Event(event) => done.contains(&event),
    }
}

fn legal(tables: Tables<'_>, word: &[usize]) -> bool {
    let mut done = BTreeSet::new();
    for event in word {
        let Some(selection) = tables.events.get(*event) else {
            return false;
        };
        if done.contains(event)
            || tables
                .prerequisites
                .iter()
                .any(|edge| edge.after == *event && !done.contains(&edge.before))
        {
            return false;
        }
        if let Selection::Pair { output, input } = *selection {
            let used = done.iter().any(|prior| match tables.events[*prior] {
                Selection::Silent => false,
                Selection::Pair {
                    output: o,
                    input: i,
                } => o == output || i == input,
            });
            if used || !born(tables.outputs[output], &done) || !born(tables.inputs[input], &done) {
                return false;
            }
        }
        done.insert(*event);
    }
    true
}

fn work(tables: Tables<'_>, word: &[usize]) -> usize {
    word.iter()
        .enumerate()
        .map(|(position, event)| {
            let incoming = tables
                .prerequisites
                .iter()
                .filter(|edge| edge.after == *event)
                .count();
            let births = match tables.events[*event] {
                Selection::Silent => 0,
                Selection::Pair { output, input } => {
                    2 + position
                        * (usize::from(matches!(tables.outputs[output].birth, Birth::Event(_)))
                            + usize::from(matches!(tables.inputs[input].birth, Birth::Event(_))))
                }
            };
            1 + position + tables.prerequisites.len() + position * incoming + births
        })
        .sum()
}

#[test]
fn exhaustive_prefixes_births_prerequisites_and_budgets() {
    let events = [
        Selection::Silent,
        Selection::Pair {
            output: 0,
            input: 0,
        },
    ];
    let births = [Birth::Seed, Birth::Event(0), Birth::Event(1)];
    let mut cases = 0;
    for output_birth in births {
        for input_birth in births {
            let outputs = [Endpoint {
                birth: output_birth,
                ..SEED
            }];
            let inputs = [Endpoint {
                birth: input_birth,
                ..SEED
            }];
            for mask in 0..16 {
                let prerequisites: Vec<_> = (0..4)
                    .filter(|edge| mask & (1 << edge) != 0)
                    .map(|edge| Prerequisite {
                        before: edge / 2,
                        after: edge % 2,
                    })
                    .collect();
                let tables = Tables {
                    outputs: &outputs,
                    inputs: &inputs,
                    events: &events,
                    prerequisites: &prerequisites,
                };
                for length in 0..=3 {
                    for mut code in 0..3usize.pow(length) {
                        let word: Vec<_> = (0..length)
                            .map(|_| {
                                let event = code % 3;
                                code /= 3;
                                event
                            })
                            .collect();
                        let expected = legal(tables, &word);
                        assert_eq!(run(tables, &word, 10_000).is_ok(), expected);
                        if expected {
                            let cost = work(tables, &word);
                            assert_eq!(run(tables, &word, cost), Ok((word.clone(), 0)));
                            assert_eq!(run(tables, &word, cost + 7), Ok((word.clone(), 7)));
                            for budget in 0..cost {
                                assert_eq!(
                                    run(tables, &word, budget),
                                    Err(ReplayError::WorkBudget)
                                );
                            }
                        }
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 5_760);
}

#[test]
fn replay_refusals_and_precedence() {
    let empty = Tables {
        outputs: &[],
        inputs: &[],
        events: &[],
        prerequisites: &[],
    };
    assert_eq!(run(empty, &[], 0), Ok((vec![], 0)));
    assert_eq!(run(empty, &[usize::MAX], 0), Err(ReplayError::WorkBudget));
    assert_eq!(
        run(empty, &[usize::MAX], 1),
        Err(ReplayError::Event {
            position: 0,
            event: usize::MAX
        })
    );

    let silent = Tables {
        events: &[Selection::Silent],
        ..empty
    };
    assert_eq!(run(silent, &[0, 0], 2), Err(ReplayError::WorkBudget));
    assert_eq!(
        run(silent, &[0, 0], 3),
        Err(ReplayError::Repeated {
            position: 1,
            event: 0
        })
    );
    let cycle = Tables {
        prerequisites: &[Prerequisite {
            before: 0,
            after: 0,
        }],
        ..silent
    };
    assert_eq!(run(cycle, &[0], 1), Err(ReplayError::WorkBudget));
    assert_eq!(
        run(cycle, &[0], 2),
        Err(ReplayError::Prerequisite {
            position: 0,
            edge: 0
        })
    );

    let unborn = [Endpoint {
        birth: Birth::Event(0),
        ..SEED
    }];
    let pair = Tables {
        outputs: &unborn,
        inputs: &unborn,
        events: &[Selection::Pair {
            output: 0,
            input: 0,
        }],
        prerequisites: &[],
    };
    assert_eq!(run(pair, &[0], 1), Err(ReplayError::WorkBudget));
    assert_eq!(
        run(pair, &[0], 2),
        Err(ReplayError::OutputBirth {
            position: 0,
            output: 0,
            event: 0
        })
    );
    let pair = Tables {
        outputs: &[SEED],
        ..pair
    };
    assert_eq!(run(pair, &[0], 2), Err(ReplayError::WorkBudget));
    assert_eq!(
        run(pair, &[0], 3),
        Err(ReplayError::InputBirth {
            position: 0,
            input: 0,
            event: 0
        })
    );
    let pair = Tables {
        prerequisites: &[Prerequisite {
            before: 0,
            after: 0,
        }],
        ..pair
    };
    assert_eq!(
        run(pair, &[0], 100),
        Err(ReplayError::Prerequisite {
            position: 0,
            edge: 0
        })
    );
}

#[test]
fn duplicate_edges_charge_and_disjoint_orders_survive() {
    let events = [
        Selection::Silent,
        Selection::Pair {
            output: 0,
            input: 0,
        },
    ];
    let edges = [Prerequisite {
        before: 0,
        after: 1,
    }; 2];
    let tables = Tables {
        outputs: &[SEED],
        inputs: &[SEED],
        events: &events,
        prerequisites: &edges,
    };
    assert_eq!(work(tables, &[0, 1]), 11);
    assert_eq!(run(tables, &[0, 1], 11), Ok((vec![0, 1], 0)));
    assert_eq!(
        run(tables, &[1, 0], 100),
        Err(ReplayError::Prerequisite {
            position: 0,
            edge: 0
        })
    );

    let tables = Tables {
        outputs: &[SEED; 2],
        inputs: &[SEED; 2],
        events: &[
            Selection::Pair {
                output: 0,
                input: 0,
            },
            Selection::Pair {
                output: 1,
                input: 1,
            },
        ],
        prerequisites: &[],
    };
    assert_eq!(run(tables, &[0, 1], 7), Ok((vec![0, 1], 0)));
    assert_eq!(run(tables, &[1, 0], 7), Ok((vec![1, 0], 0)));
}

#[test]
fn failed_attempts_leave_the_registry_reusable() {
    let (configuration, _) = Tables {
        outputs: &[],
        inputs: &[],
        events: &[Selection::Silent, Selection::Silent],
        prerequisites: &[],
    }
    .check(100)
    .unwrap();
    with_registry(configuration, |registry| {
        assert!(matches!(
            registry.replay(&[0, 1], 2),
            Err(ReplayError::WorkBudget)
        ));
        assert!(matches!(
            registry.replay(&[0, 0], 3),
            Err(ReplayError::Repeated { .. })
        ));
        let word = [0, 1];
        let (first, rest) = registry.replay(&word, 3).unwrap();
        let (retry, retry_rest) = registry.replay(&word, 5).unwrap();
        assert_eq!(first.events(), &word);
        assert_eq!(retry.events(), first.events());
        assert_eq!((rest, retry_rest), (0, 2));
    });
}
