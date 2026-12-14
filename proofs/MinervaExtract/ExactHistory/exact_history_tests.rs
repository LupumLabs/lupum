use super::*;

const SPACE: IdentitySpace = IdentitySpace {
    outputs: 2,
    inputs: 2,
    events: 2,
};

const PAIR: Opportunity = Opportunity::Pair {
    output: 0,
    input: 0,
};
const FACTS: [Fact; 4] = [
    Fact::Offer {
        opportunity: PAIR,
        boundary: OfferOrigin::Seed,
    },
    Fact::Offer {
        opportunity: PAIR,
        boundary: OfferOrigin::Event(0),
    },
    Fact::Offer {
        opportunity: PAIR,
        boundary: OfferOrigin::Event(1),
    },
    Fact::Lost {
        opportunity: PAIR,
        boundary: 0,
    },
];

fn with_space<R>(
    space: IdentitySpace,
    body: impl for<'brand, 'tables> FnOnce(Registry<'brand, 'tables>) -> R,
) -> R {
    let endpoint = Endpoint {
        subject: 0,
        birth: Birth::Seed,
    };
    let outputs = vec![endpoint; space.outputs];
    let inputs = vec![endpoint; space.inputs];
    let events = vec![Selection::Silent; space.events];
    let tables = Tables {
        outputs: &outputs,
        inputs: &inputs,
        events: &events,
        prerequisites: &[],
    };
    let (configuration, _) = tables.check(usize::MAX).unwrap();
    with_registry(configuration, body)
}

fn equal(left: &[Fact], right: &[Fact]) -> bool {
    left.iter().all(|fact| right.contains(fact)) && right.iter().all(|fact| left.contains(fact))
}

#[test]
fn exact_boundary_effects_and_restoration() {
    assert_eq!(Fact::initial(PAIR, true), Some(FACTS[0]));
    assert_eq!(Fact::initial(PAIR, false), None);
    for before in [false, true] {
        for after in [false, true] {
            for consumed in [false, true] {
                let expected = if !before && after {
                    Some(FACTS[2])
                } else if before && !after && !consumed {
                    Some(Fact::Lost {
                        opportunity: PAIR,
                        boundary: 1,
                    })
                } else {
                    None
                };
                assert_eq!(Fact::between(PAIR, 1, before, after, consumed), expected);
            }
        }
    }
    let site = Opportunity::OutputSite { output: 0 };
    let lost = Fact::between(site, 0, true, false, false).unwrap();
    let restored = Fact::between(site, 1, false, true, false).unwrap();
    with_space(SPACE, |registry| {
        let complete = [Fact::initial(site, true).unwrap(), lost, restored];
        let (full, _) = registry.check(&complete, 3).unwrap();
        let without_loss = [complete[0], complete[2]];
        let (omitted_loss, _) = registry.check(&without_loss, 2).unwrap();
        assert_eq!(full.same_record(&omitted_loss, 17), Ok((false, 0)));
    });
}

#[test]
fn exhaustive_record_equality_and_work() {
    let mut words = vec![vec![]];
    for length in 1..=3 {
        for mut code in 0..4_usize.pow(length) {
            let mut word = Vec::new();
            for _ in 0..length {
                word.push(FACTS[code % 4]);
                code /= 4;
            }
            words.push(word);
        }
    }
    with_space(SPACE, |registry| {
        for left in &words {
            for right in &words {
                let (a, remaining) = registry.check(left, left.len() + 3).unwrap();
                assert_eq!(remaining, 3);
                let (b, _) = registry.check(right, right.len()).unwrap();
                let work = left.len() + right.len() + 2 * left.len() * right.len();
                assert_eq!(a.same_record(&b, work), Ok((equal(left, right), 0)));
                assert_eq!(a.same_record(&b, work + 3), Ok((equal(left, right), 3)));
                if work != 0 {
                    assert_eq!(a.same_record(&b, work - 1), Err(CompareError::WorkBudget));
                }
            }
        }
    });
}

#[test]
fn every_identity_and_constructor_matters() {
    let mut facts = Vec::new();
    for output in 0..2 {
        for input in 0..2 {
            let opportunity = Opportunity::Pair { output, input };
            facts.push(Fact::Offer {
                opportunity,
                boundary: OfferOrigin::Seed,
            });
            for boundary in 0..2 {
                facts.push(Fact::Offer {
                    opportunity,
                    boundary: OfferOrigin::Event(boundary),
                });
                facts.push(Fact::Lost {
                    opportunity,
                    boundary,
                });
            }
        }
    }
    for endpoint in 0..2 {
        for opportunity in [
            Opportunity::OutputSite { output: endpoint },
            Opportunity::InputSite { input: endpoint },
        ] {
            facts.push(Fact::Offer {
                opportunity,
                boundary: OfferOrigin::Seed,
            });
            for boundary in 0..2 {
                facts.push(Fact::Offer {
                    opportunity,
                    boundary: OfferOrigin::Event(boundary),
                });
                facts.push(Fact::Lost {
                    opportunity,
                    boundary,
                });
            }
        }
    }
    assert_eq!(facts.len(), 40);
    with_space(SPACE, |registry| {
        for (i, left) in facts.iter().enumerate() {
            for (j, right) in facts.iter().enumerate() {
                let (a, _) = registry.check(std::slice::from_ref(left), 1).unwrap();
                let (b, _) = registry.check(std::slice::from_ref(right), 1).unwrap();
                assert_eq!(a.same_record(&b, 4), Ok((i == j, 0)));
            }
        }
    });
}

#[test]
fn malformed_facts_and_budget_precedence() {
    let invalid = [
        (
            Fact::Offer {
                opportunity: Opportunity::Pair {
                    output: 2,
                    input: 0,
                },
                boundary: OfferOrigin::Seed,
            },
            FactError::Output { index: 2 },
        ),
        (
            Fact::Offer {
                opportunity: Opportunity::Pair {
                    output: 0,
                    input: 2,
                },
                boundary: OfferOrigin::Seed,
            },
            FactError::Input { index: 2 },
        ),
        (
            Fact::Offer {
                opportunity: Opportunity::OutputSite { output: 2 },
                boundary: OfferOrigin::Seed,
            },
            FactError::Output { index: 2 },
        ),
        (
            Fact::Offer {
                opportunity: Opportunity::InputSite { input: 2 },
                boundary: OfferOrigin::Seed,
            },
            FactError::Input { index: 2 },
        ),
        (
            Fact::Offer {
                opportunity: PAIR,
                boundary: OfferOrigin::Event(2),
            },
            FactError::Event { index: 2 },
        ),
        (
            Fact::Lost {
                opportunity: PAIR,
                boundary: usize::MAX,
            },
            FactError::Event { index: usize::MAX },
        ),
    ];
    with_space(SPACE, |registry| {
        for (fact, error) in invalid {
            let facts = [FACTS[0], FACTS[0], fact];
            assert!(matches!(
                registry.check(&facts, 2),
                Err(CheckError::WorkBudget)
            ));
            assert!(
                matches!(registry.check(&facts, 3), Err(CheckError::Fact { position: 2, error: e }) if e == error)
            );
        }
    });
}

#[test]
fn empty_domains_and_seed_without_events() {
    with_space(
        IdentitySpace {
            outputs: 0,
            inputs: 0,
            events: 0,
        },
        |registry| {
            let (a, _) = registry.check(&[], 0).unwrap();
            assert_eq!(a.same_record(&a, 0), Ok((true, 0)));
            assert!(matches!(
                registry.check(&FACTS[..1], 1),
                Err(CheckError::Fact { .. })
            ));
        },
    );
    with_space(
        IdentitySpace {
            outputs: 1,
            inputs: 1,
            events: 0,
        },
        |registry| {
            assert!(registry.check(&FACTS[..1], 1).is_ok());
            assert!(matches!(
                registry.check(&FACTS[1..2], 1),
                Err(CheckError::Fact {
                    error: FactError::Event { index: 0 },
                    ..
                })
            ));
        },
    );
}

#[test]
fn contextual_activation_records_preserve_first_partner() {
    fn record(order: [usize; 3], seeded: bool) -> Vec<Fact> {
        let receiver = Opportunity::InputSite { input: 0 };
        let mut facts = Vec::new();
        if seeded {
            for opportunity in [
                Opportunity::Pair {
                    output: 3,
                    input: 0,
                },
                Opportunity::OutputSite { output: 3 },
                receiver,
            ] {
                facts.push(Fact::initial(opportunity, true).unwrap());
            }
        }
        let mut available = seeded;
        for event in order {
            for opportunity in [
                Opportunity::Pair {
                    output: event,
                    input: 0,
                },
                Opportunity::OutputSite { output: event },
            ] {
                facts.push(Fact::between(opportunity, event, false, true, false).unwrap());
            }
            facts.extend(Fact::between(receiver, event, available, true, false));
            available = true;
        }
        facts
    }

    let outputs = [
        Endpoint {
            subject: 0,
            birth: Birth::Event(0),
        },
        Endpoint {
            subject: 0,
            birth: Birth::Event(1),
        },
        Endpoint {
            subject: 0,
            birth: Birth::Event(2),
        },
        Endpoint {
            subject: 0,
            birth: Birth::Seed,
        },
    ];
    let inputs = [Endpoint {
        subject: 0,
        birth: Birth::Seed,
    }];
    let orders = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for seeded in [false, true] {
        let tables = Tables {
            outputs: &outputs[..3 + usize::from(seeded)],
            inputs: &inputs,
            events: &[Selection::Silent; 3],
            prerequisites: &[],
        };
        let table_work = 10 + usize::from(seeded);
        let (configuration, remaining) = tables.check(table_work).unwrap();
        assert_eq!(remaining, 0);
        with_registry(configuration, |registry| {
            for left in orders {
                for right in orders {
                    let a = record(left, seeded);
                    let b = record(right, seeded);
                    assert_eq!(a.len(), if seeded { 9 } else { 7 });
                    let (a, _) = registry.check(&a, a.len()).unwrap();
                    let (b, _) = registry.check(&b, b.len()).unwrap();
                    let work = if seeded { 180 } else { 112 };
                    assert_eq!(
                        a.same_record(&b, work),
                        Ok((seeded || left[0] == right[0], 0))
                    );
                    assert_eq!(a.same_record(&b, work - 1), Err(CompareError::WorkBudget));
                }
            }
        });
    }
}
