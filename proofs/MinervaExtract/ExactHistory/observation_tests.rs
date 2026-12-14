use super::*;

const FILL: Fact = Fact::Offer {
    opportunity: Opportunity::OutputSite { output: usize::MAX },
    boundary: OfferOrigin::Seed,
};

fn available(tables: Tables<'_>, outputs: &[bool], inputs: &[bool]) -> Vec<Opportunity> {
    let mut opportunities = Vec::new();
    for (output, active_output) in outputs.iter().enumerate() {
        for (input, active_input) in inputs.iter().enumerate() {
            if *active_output
                && *active_input
                && tables.outputs[output].subject == tables.inputs[input].subject
            {
                opportunities.push(Opportunity::Pair { output, input });
            }
        }
    }
    for output in 0..outputs.len() {
        if opportunities
            .iter()
            .any(|o| matches!(o, Opportunity::Pair { output: i, .. } if *i == output))
        {
            opportunities.push(Opportunity::OutputSite { output });
        }
    }
    for input in 0..inputs.len() {
        if opportunities
            .iter()
            .any(|o| matches!(o, Opportunity::Pair { input: i, .. } if *i == input))
        {
            opportunities.push(Opportunity::InputSite { input });
        }
    }
    opportunities
}

fn oracle(tables: Tables<'_>, word: &[usize]) -> Vec<Fact> {
    let mut outputs: Vec<_> = tables
        .outputs
        .iter()
        .map(|e| matches!(e.birth, Birth::Seed))
        .collect();
    let mut inputs: Vec<_> = tables
        .inputs
        .iter()
        .map(|e| matches!(e.birth, Birth::Seed))
        .collect();
    let mut before = available(tables, &outputs, &inputs);
    let mut facts: Vec<_> = before
        .iter()
        .map(|opportunity| Fact::Offer {
            opportunity: *opportunity,
            boundary: OfferOrigin::Seed,
        })
        .collect();
    for event in word {
        let consumed = match tables.events[*event] {
            Selection::Silent => vec![],
            Selection::Pair { output, input } => {
                outputs[output] = false;
                inputs[input] = false;
                vec![
                    Opportunity::Pair { output, input },
                    Opportunity::OutputSite { output },
                    Opportunity::InputSite { input },
                ]
            }
        };
        for (endpoint, active) in tables.outputs.iter().zip(&mut outputs) {
            if matches!(endpoint.birth, Birth::Event(birth) if birth == *event) {
                *active = true;
            }
        }
        for (endpoint, active) in tables.inputs.iter().zip(&mut inputs) {
            if matches!(endpoint.birth, Birth::Event(birth) if birth == *event) {
                *active = true;
            }
        }
        let after = available(tables, &outputs, &inputs);
        for opportunity in &after {
            if !before.contains(opportunity) {
                facts.push(Fact::Offer {
                    opportunity: *opportunity,
                    boundary: OfferOrigin::Event(*event),
                });
            }
        }
        for opportunity in &before {
            if !after.contains(opportunity) && !consumed.contains(opportunity) {
                facts.push(Fact::Lost {
                    opportunity: *opportunity,
                    boundary: *event,
                });
            }
        }
        before = after;
    }
    facts
}

fn work(tables: Tables<'_>) -> usize {
    let outputs = tables.outputs.len();
    let inputs = tables.inputs.len();
    let boundaries = tables.events.len() + 1;
    let opportunities = outputs * inputs + outputs + inputs;
    let endpoints = 4 * outputs * inputs + outputs + inputs;
    boundaries * (1 + outputs + opportunities) + endpoints * boundaries * boundaries
}

fn check(tables: Tables<'_>, word: &[usize], all_budgets: bool) -> bool {
    let (configuration, _) = tables.check(usize::MAX).unwrap();
    with_registry(configuration, |registry| {
        let Ok((prefix, _)) = registry.replay(word, usize::MAX) else {
            return false;
        };
        let expected = oracle(tables, word);
        let cost = work(tables);
        let mut storage = vec![FILL; expected.len() + 2];
        let complete = registry.complete(prefix).unwrap();
        let (produced, remaining) = registry.observe(&complete, &mut storage, cost + 7).unwrap();
        assert_eq!(remaining, 7);
        assert_eq!(produced.execution().events(), word);
        assert_eq!(produced.facts().len(), expected.len());
        assert!(expected.iter().all(|fact| produced.facts().contains(fact)));
        let (checked, _) = registry.check(produced.facts(), usize::MAX).unwrap();
        assert_eq!(
            produced
                .record()
                .same_record(&checked, usize::MAX)
                .map(|r| r.0),
            Ok(true)
        );
        assert_eq!(storage[expected.len()..], [FILL, FILL]);
        for capacity in 0..=expected.len() {
            let (prefix, _) = registry.replay(word, usize::MAX).unwrap();
            let complete = registry.complete(prefix).unwrap();
            let mut storage = vec![FILL; capacity];
            let result = registry.observe(&complete, &mut storage, cost);
            if capacity == expected.len() {
                assert_eq!(result.unwrap().1, 0);
            } else {
                assert_eq!(result.err(), Some(ObservationError::OutputCapacity));
            }
        }
        let budgets = if all_budgets { 0..cost } else { cost - 1..cost };
        for budget in budgets {
            let (prefix, _) = registry.replay(word, usize::MAX).unwrap();
            let complete = registry.complete(prefix).unwrap();
            let mut storage = vec![FILL; expected.len()];
            assert_eq!(
                registry.observe(&complete, &mut storage, budget).err(),
                Some(ObservationError::WorkBudget)
            );
        }
        true
    })
}

#[test]
fn exhaustive_complete_observations_preserve_atomic_facts() {
    let events = [
        Selection::Silent,
        Selection::Pair {
            output: 0,
            input: 0,
        },
        Selection::Pair {
            output: 1,
            input: 1,
        },
    ];
    let words = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let births = [
        Birth::Seed,
        Birth::Event(0),
        Birth::Event(1),
        Birth::Event(2),
    ];
    let mut legal = 0;
    for mut code in 0..256 {
        let endpoints: Vec<_> = (0..4)
            .map(|_| {
                let birth = births[code % 4];
                code /= 4;
                Endpoint { subject: 0, birth }
            })
            .collect();
        for same_subject in [false, true] {
            let mut outputs = [endpoints[0], endpoints[1]];
            let mut inputs = [endpoints[2], endpoints[3]];
            outputs[1].subject = usize::from(!same_subject);
            inputs[1].subject = usize::from(!same_subject);
            let tables = Tables {
                outputs: &outputs,
                inputs: &inputs,
                events: &events,
                prerequisites: &[],
            };
            for word in words {
                legal += usize::from(check(tables, &word, false));
            }
        }
    }
    assert_eq!(legal, 196);
}

#[test]
fn empty_and_orphan_sides_still_obey_work_limits() {
    let endpoints = [Endpoint {
        subject: 0,
        birth: Birth::Seed,
    }; 3];
    for outputs in [&[][..], &endpoints[..]] {
        for inputs in [&[][..], &endpoints[..]] {
            for events in [&[][..], &[Selection::Silent][..]] {
                let word: Vec<_> = (0..events.len()).collect();
                assert!(check(
                    Tables {
                        outputs,
                        inputs,
                        events,
                        prerequisites: &[]
                    },
                    &word,
                    true
                ));
            }
        }
    }
}

#[test]
fn restoration_preserves_boundaries_and_atomic_replacement_is_not_loss() {
    let outputs = [Endpoint {
        subject: 0,
        birth: Birth::Seed,
    }; 2];
    let events = [
        Selection::Pair {
            output: 0,
            input: 0,
        },
        Selection::Silent,
    ];
    let site = Opportunity::OutputSite { output: 1 };
    for replacement in [0, 1] {
        let inputs = [
            Endpoint {
                subject: 0,
                birth: Birth::Seed,
            },
            Endpoint {
                subject: 0,
                birth: Birth::Event(replacement),
            },
        ];
        let tables = Tables {
            outputs: &outputs,
            inputs: &inputs,
            events: &events,
            prerequisites: &[],
        };
        assert!(check(tables, &[0, 1], true));
        let expected = oracle(tables, &[0, 1]);
        assert!(expected.contains(&Fact::Offer {
            opportunity: site,
            boundary: OfferOrigin::Seed
        }));
        assert_eq!(
            expected.contains(&Fact::Lost {
                opportunity: site,
                boundary: 0
            }),
            replacement == 1
        );
        assert_eq!(
            expected.contains(&Fact::Offer {
                opportunity: site,
                boundary: OfferOrigin::Event(1)
            }),
            replacement == 1
        );
        assert!(!expected.contains(&Fact::Lost {
            opportunity: Opportunity::InputSite { input: 0 },
            boundary: 0
        }));
    }
}

#[test]
fn failed_observation_retains_the_execution_and_scratch_can_be_retried() {
    let endpoints = [Endpoint {
        subject: 0,
        birth: Birth::Seed,
    }];
    let tables = Tables {
        outputs: &endpoints,
        inputs: &endpoints,
        events: &[],
        prerequisites: &[],
    };
    let (configuration, _) = tables.check(usize::MAX).unwrap();
    with_registry(configuration, |registry| {
        let (prefix, _) = registry.replay(&[], 0).unwrap();
        let complete = registry.complete(prefix).unwrap();
        let mut storage = [FILL; 4];
        assert_eq!(
            registry.observe(&complete, &mut [], 0).err(),
            Some(ObservationError::WorkBudget)
        );
        assert_eq!(
            registry
                .observe(&complete, &mut storage[..1], work(tables))
                .err(),
            Some(ObservationError::OutputCapacity)
        );
        assert_eq!(
            storage[0],
            Fact::Offer {
                opportunity: Opportunity::Pair {
                    output: 0,
                    input: 0
                },
                boundary: OfferOrigin::Seed
            }
        );
        assert_eq!(storage[1..], [FILL; 3]);
        storage.fill(FILL);
        assert_eq!(
            registry.observe(&complete, &mut storage, 5).err(),
            Some(ObservationError::WorkBudget)
        );
        assert_eq!(
            storage[0],
            Fact::Offer {
                opportunity: Opportunity::Pair {
                    output: 0,
                    input: 0
                },
                boundary: OfferOrigin::Seed
            }
        );
        assert_eq!(storage[1..], [FILL; 3]);
        let (produced, remaining) = registry
            .observe(&complete, &mut storage, work(tables))
            .unwrap();
        assert_eq!(remaining, 0);
        assert_eq!(produced.facts(), oracle(tables, &[]));
        assert_eq!(storage[3], FILL);
    });
}

#[test]
fn mixed_subjects_and_births_preserve_both_site_orientations() {
    let outputs = [
        Endpoint {
            subject: 0,
            birth: Birth::Seed,
        },
        Endpoint {
            subject: 1,
            birth: Birth::Seed,
        },
        Endpoint {
            subject: 1,
            birth: Birth::Event(1),
        },
    ];
    let inputs = [
        Endpoint {
            subject: 1,
            birth: Birth::Seed,
        },
        Endpoint {
            subject: 0,
            birth: Birth::Seed,
        },
        Endpoint {
            subject: 0,
            birth: Birth::Event(1),
        },
    ];
    let events = [
        Selection::Pair {
            output: 0,
            input: 1,
        },
        Selection::Silent,
        Selection::Pair {
            output: 2,
            input: 0,
        },
    ];
    let prerequisites = [Prerequisite {
        before: 1,
        after: 2,
    }; 2];
    let tables = Tables {
        outputs: &outputs,
        inputs: &inputs,
        events: &events,
        prerequisites: &prerequisites,
    };
    for word in [[0, 1, 2], [1, 0, 2], [1, 2, 0]] {
        assert!(check(tables, &word, true));
    }
    let facts = oracle(tables, &[1, 2, 0]);
    assert!(facts.contains(&Fact::Lost {
        opportunity: Opportunity::OutputSite { output: 1 },
        boundary: 2
    }));
    assert!(facts.contains(&Fact::Lost {
        opportunity: Opportunity::InputSite { input: 2 },
        boundary: 0
    }));
}
