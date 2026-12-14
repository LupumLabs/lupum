use super::*;
use std::collections::BTreeSet;

const SEED: Endpoint = Endpoint {
    subject: 0,
    birth: Birth::Seed,
};

fn work(tables: Tables<'_>) -> usize {
    let events = tables.events.len();
    tables.outputs.len()
        + tables.inputs.len()
        + tables.prerequisites.len()
        + events * (events + 1) / 2
}

fn valid(tables: Tables<'_>) -> bool {
    if !tables
        .outputs
        .iter()
        .chain(tables.inputs)
        .all(|endpoint| match endpoint.birth {
            Birth::Seed => true,
            Birth::Event(event) => event < tables.events.len(),
        })
    {
        return false;
    }
    let mut outputs = BTreeSet::new();
    let mut inputs = BTreeSet::new();
    for event in tables.events {
        if let Selection::Pair { output, input } = *event {
            let (Some(o), Some(i)) = (tables.outputs.get(output), tables.inputs.get(input)) else {
                return false;
            };
            if o.subject != i.subject || !outputs.insert(output) || !inputs.insert(input) {
                return false;
            }
        }
    }
    tables
        .prerequisites
        .iter()
        .all(|edge| edge.before < tables.events.len() && edge.after < tables.events.len())
}

#[test]
fn exhaustive_selected_matching_and_budget() {
    let mut selections = vec![Selection::Silent];
    for output in 0..=2 {
        for input in 0..=2 {
            selections.push(Selection::Pair { output, input });
        }
    }
    let mut checked = 0;
    for subjects in 0..16 {
        let outputs = [
            Endpoint {
                subject: subjects & 1,
                ..SEED
            },
            Endpoint {
                subject: (subjects >> 1) & 1,
                ..SEED
            },
        ];
        let inputs = [
            Endpoint {
                subject: (subjects >> 2) & 1,
                ..SEED
            },
            Endpoint {
                subject: (subjects >> 3) & 1,
                ..SEED
            },
        ];
        for length in 0..=3 {
            for mut code in 0..selections.len().pow(length) {
                let mut events = Vec::new();
                for _ in 0..length {
                    events.push(selections[code % selections.len()]);
                    code /= selections.len();
                }
                let tables = Tables {
                    outputs: &outputs,
                    inputs: &inputs,
                    events: &events,
                    prerequisites: &[],
                };
                let cost = work(tables);
                assert_eq!(tables.check(cost).is_ok(), valid(tables));
                if valid(tables) {
                    assert_eq!(tables.check(cost).unwrap().1, 0);
                    assert_eq!(tables.check(cost + 7).unwrap().1, 7);
                    for budget in 0..cost {
                        assert_eq!(tables.check(budget).unwrap_err(), TableError::WorkBudget);
                    }
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 17_776);
}

#[test]
fn precise_table_refusals_and_precedence() {
    let outputs = [SEED; 2];
    let inputs = [SEED; 2];
    let pair = Selection::Pair {
        output: 0,
        input: 0,
    };
    let cases = [
        (
            vec![Selection::Pair {
                output: usize::MAX,
                input: usize::MAX,
            }],
            TableError::SelectedOutput {
                event: 0,
                output: usize::MAX,
            },
        ),
        (
            vec![Selection::Pair {
                output: 0,
                input: usize::MAX,
            }],
            TableError::SelectedInput {
                event: 0,
                input: usize::MAX,
            },
        ),
        (
            vec![pair, pair],
            TableError::OutputReused {
                first: 0,
                second: 1,
            },
        ),
        (
            vec![
                pair,
                Selection::Silent,
                Selection::Pair {
                    output: 1,
                    input: 0,
                },
            ],
            TableError::InputReused {
                first: 0,
                second: 2,
            },
        ),
    ];
    for (events, expected) in cases {
        let tables = Tables {
            outputs: &outputs,
            inputs: &inputs,
            events: &events,
            prerequisites: &[],
        };
        assert_eq!(tables.check(4).unwrap_err(), TableError::WorkBudget);
        assert_eq!(tables.check(work(tables)).unwrap_err(), expected);
    }
    let other = [Endpoint {
        subject: usize::MAX,
        ..SEED
    }];
    let tables = Tables {
        outputs: &outputs,
        inputs: &other,
        events: &[pair],
        prerequisites: &[],
    };
    assert_eq!(
        tables.check(work(tables)).unwrap_err(),
        TableError::SubjectsDiffer { event: 0 }
    );

    let bad_birth = [Endpoint {
        birth: Birth::Event(usize::MAX),
        ..SEED
    }];
    let tables = Tables {
        outputs: &bad_birth,
        inputs: &inputs,
        events: &[pair],
        prerequisites: &[],
    };
    assert_eq!(tables.check(0).unwrap_err(), TableError::WorkBudget);
    assert_eq!(
        tables.check(1).unwrap_err(),
        TableError::OutputBirth {
            output: 0,
            event: usize::MAX
        }
    );
    let tables = Tables {
        outputs: &outputs,
        inputs: &bad_birth,
        ..tables
    };
    assert_eq!(
        tables.check(3).unwrap_err(),
        TableError::InputBirth {
            input: 0,
            event: usize::MAX
        }
    );

    for (edge, expected) in [
        (
            Prerequisite {
                before: 1,
                after: 1,
            },
            TableError::PrerequisiteBefore {
                position: 0,
                event: 1,
            },
        ),
        (
            Prerequisite {
                before: 0,
                after: usize::MAX,
            },
            TableError::PrerequisiteAfter {
                position: 0,
                event: usize::MAX,
            },
        ),
    ] {
        let tables = Tables {
            outputs: &outputs,
            inputs: &inputs,
            events: &[pair],
            prerequisites: &[edge],
        };
        assert_eq!(
            tables.check(work(tables) - 1).unwrap_err(),
            TableError::WorkBudget
        );
        assert_eq!(tables.check(work(tables)).unwrap_err(), expected);
    }
}

#[test]
fn table_validity_does_not_assert_execution() {
    let outputs = [Endpoint {
        birth: Birth::Event(0),
        ..SEED
    }];
    let inputs = [SEED];
    let events = [
        Selection::Pair {
            output: 0,
            input: 0,
        },
        Selection::Silent,
    ];
    let edges = [
        Prerequisite {
            before: 0,
            after: 0,
        },
        Prerequisite {
            before: 0,
            after: 1,
        },
        Prerequisite {
            before: 1,
            after: 0,
        },
        Prerequisite {
            before: 1,
            after: 0,
        },
    ];
    let tables = Tables {
        outputs: &outputs,
        inputs: &inputs,
        events: &events,
        prerequisites: &edges,
    };
    let (configuration, remaining) = tables.check(work(tables)).unwrap();
    assert_eq!(remaining, 0);
    with_registry(configuration, |registry| {
        assert!(registry.check(&[], 0).is_ok());
    });

    let tables = Tables {
        outputs: &[],
        inputs: &[],
        events: &[],
        prerequisites: &[],
    };
    assert_eq!(tables.check(0).unwrap().1, 0);
    let tables = Tables {
        outputs: &[SEED],
        inputs: &[SEED],
        ..tables
    };
    assert_eq!(tables.check(2).unwrap().1, 0);
}
