use super::*;

const STRATEGIES: [Strategy; 3] = [
    Strategy::Reference,
    Strategy::Structural,
    Strategy::Counters,
];
const LIMIT: usize = 8 * 1024 * 1024;

fn region(clauses: &[&[usize]]) -> Region {
    Region {
        clauses: clauses
            .iter()
            .map(|atoms| Clause {
                atoms: atoms.to_vec(),
            })
            .collect(),
    }
}

fn inputs(
    lower: &[&[usize]],
    extension: &[&[usize]],
    input: &[&[usize]],
    empty: bool,
) -> (Index, Payload) {
    (
        Index {
            lower: region(lower),
            extension: region(extension),
        },
        Payload {
            input: region(input),
            bits: if empty { vec![] } else { vec![true, false] },
        },
    )
}

fn invariant(engine: &Engine<'_>) {
    let counters = match &engine.cache {
        Cache::Counters(CounterState::Ready(counters)) => counters,
        _ => return,
    };
    let mut total = 2;
    let mut preceding = 1;
    let mut first = None;
    for region in engine.syntax.regions() {
        for clause in &region.clauses {
            total += 1 + clause.atoms.len();
            preceding += 1;
            for &atom in &clause.atoms {
                if first.is_none() && atom >= engine.world.len() {
                    first = Some((preceding, atom));
                }
                preceding += 1;
            }
        }
    }
    if let Some((preceding, name)) = first {
        assert_eq!(
            counters.shape(),
            Shape::Blocked {
                preceding: Count::Small(preceding),
                name,
            }
        );
        return;
    }
    assert_eq!(counters.shape(), Shape::Clear(Count::Small(total)));
    let Counters::Clear { truth, .. } = counters else {
        panic!("valid syntax has a blocked cache");
    };
    let mut inverse = vec![vec![]; engine.world.len()];
    let mut false_counts = vec![];
    let mut regions = vec![];
    let mut true_counts = [0; 3];
    for (region_id, region) in engine.syntax.regions().iter().enumerate() {
        for clause in &region.clauses {
            let id = false_counts.len();
            for &atom in &clause.atoms {
                inverse[atom].push(id);
            }
            false_counts.push(
                clause
                    .atoms
                    .iter()
                    .filter(|&&atom| !engine.world[atom])
                    .count(),
            );
            regions.push(region_id);
            true_counts[region_id] +=
                usize::from(clause.atoms.iter().all(|&atom| engine.world[atom]));
        }
    }
    assert_eq!(truth.false_counts, false_counts);
    assert_eq!(truth.true_counts, true_counts);
    assert_eq!(
        truth
            .regions
            .iter()
            .map(|region| region.slot())
            .collect::<Vec<_>>(),
        regions
    );
    assert_eq!(truth.offsets.len(), engine.world.len() + 1);
    assert_eq!(truth.offsets[0], 0);
    assert_eq!(truth.offsets.last(), Some(&truth.occurrences.len()));
    for (atom, expected) in inverse.iter().enumerate() {
        let start = truth.offsets[atom];
        let end = truth.offsets[atom + 1];
        assert!(start <= end);
        assert_eq!(
            truth.occurrences[start..end]
                .iter()
                .map(|clause| clause.0)
                .collect::<Vec<_>>(),
            *expected,
        );
    }
    let bytes = buffer_bytes(&truth.offsets).unwrap()
        + buffer_bytes(&truth.occurrences).unwrap()
        + buffer_bytes(&truth.regions).unwrap()
        + buffer_bytes(&truth.false_counts).unwrap();
    assert_eq!(engine.cache_payload_bytes(), bytes);
    assert!(bytes <= engine.cache_limit);
}

fn check(engine: &mut Engine<'_>, world: &[bool], index: &Index, payload: &Payload, budget: usize) {
    assert_eq!(
        engine.pack(budget),
        reference_outcome(world, index, payload, budget)
    );
    invariant(engine);
}

#[test]
fn exact_name_and_completion_boundaries() {
    let cases = [
        (vec![], inputs(&[&[0]], &[], &[], false)),
        (vec![], inputs(&[&[65535]], &[], &[], false)),
        (vec![], inputs(&[&[usize::MAX]], &[], &[], false)),
        (vec![true], inputs(&[&[]], &[&[1]], &[], false)),
        (vec![true], inputs(&[&[]], &[&[1]], &[], true)),
        (vec![false], inputs(&[&[0, 1]], &[], &[], false)),
        (vec![false], inputs(&[&[0, 0]], &[], &[], false)),
        (vec![false], inputs(&[&[0]], &[&[]], &[&[]], false)),
        (vec![true], inputs(&[&[0]], &[&[]], &[&[]], false)),
        (vec![], inputs(&[], &[], &[], true)),
    ];
    for (world, (index, payload)) in cases {
        for strategy in STRATEGIES {
            for budget in (0..=12).chain([usize::MAX - 1, usize::MAX]) {
                let mut engine = Engine::new(world.to_vec(), &index, &payload, strategy, LIMIT);
                check(&mut engine, &world, &index, &payload, budget);
                check(&mut engine, &world, &index, &payload, budget);
            }
        }
    }
}

#[test]
fn finite_worlds_and_all_partial_boolean_deltas() {
    let mut comparisons = 0usize;
    for size in 0..=3usize {
        let fixtures = [
            inputs(&[], &[], &[], false),
            inputs(&[&[]], &[], &[], false),
            inputs(&[&[0]], &[&[]], &[&[]], false),
            inputs(&[&[0, 0]], &[], &[], false),
            inputs(&[&[0, 1]], &[&[1]], &[&[]], false),
            inputs(&[&[1], &[0]], &[&[]], &[&[0]], false),
            inputs(&[&[size]], &[], &[], false),
            inputs(&[&[0, size]], &[&[]], &[&[]], false),
            inputs(&[&[0], &[size]], &[], &[], false),
            inputs(&[&[]], &[&[size]], &[], true),
        ];
        for (index, payload) in &fixtures {
            let work = 2 + Syntax { index, payload }
                .regions()
                .iter()
                .map(|region| {
                    region
                        .clauses
                        .iter()
                        .map(|clause| 1 + clause.atoms.len())
                        .sum::<usize>()
                })
                .sum::<usize>();
            for mask in 0..(1 << size) {
                let world: Vec<_> = (0..size).map(|bit| mask & (1 << bit) != 0).collect();
                for code in 0..3usize.pow(size as u32) {
                    let mut code = code;
                    let mut changes = vec![];
                    let mut updated = world.clone();
                    for (index, value) in updated.iter_mut().enumerate() {
                        let digit = code % 3;
                        code /= 3;
                        if digit != 0 {
                            *value = digit == 2;
                            changes.push(Change {
                                index,
                                value: *value,
                            });
                        }
                    }
                    for budget in 0..=work + 1 {
                        for strategy in STRATEGIES {
                            let mut owned =
                                Engine::new(world.to_vec(), index, payload, strategy, LIMIT);
                            check(&mut owned, &world, index, payload, budget);
                            check(&mut owned, &world, index, payload, budget);
                            owned.apply(&changes).unwrap();
                            assert_eq!(owned.world(), updated);
                            invariant(&owned);
                            check(&mut owned, &updated, index, payload, budget);

                            let mut opaque =
                                Engine::new(world.to_vec(), index, payload, strategy, LIMIT);
                            check(&mut opaque, &world, index, payload, budget);
                            opaque.replace(updated.clone(), &changes);
                            invariant(&opaque);
                            check(&mut opaque, &updated, index, payload, budget);
                            comparisons += 5;
                        }
                    }
                }
            }
        }
    }
    println!("finite-domain complete-outcome comparisons: {comparisons}");
}

#[test]
fn rejected_owned_delta_is_atomic() {
    let (index, payload) = inputs(&[&[0, 0], &[1]], &[&[]], &[&[]], false);
    let world = [false, true];
    let invalid = [
        vec![
            Change {
                index: 0,
                value: true,
            },
            Change {
                index: 2,
                value: false,
            },
        ],
        vec![
            Change {
                index: 0,
                value: true,
            },
            Change {
                index: 0,
                value: false,
            },
        ],
        vec![
            Change {
                index: 1,
                value: false,
            },
            Change {
                index: 0,
                value: true,
            },
        ],
        vec![Change {
            index: usize::MAX,
            value: true,
        }],
    ];
    for strategy in STRATEGIES {
        let mut engine = Engine::new(world.to_vec(), &index, &payload, strategy, LIMIT);
        check(&mut engine, &world, &index, &payload, 12);
        for delta in &invalid {
            assert!(engine.apply(delta).is_err());
            assert_eq!(engine.world(), world);
            invariant(&engine);
            for budget in 0..=12 {
                check(&mut engine, &world, &index, &payload, budget);
            }
        }
    }
}

#[test]
fn opaque_endpoints_have_strategy_specific_acceptance() {
    let (index, payload) = inputs(&[&[0]], &[], &[], false);
    for strategy in STRATEGIES {
        let mut engine = Engine::new(vec![true, false], &index, &payload, strategy, LIMIT);
        let _ = engine.pack(4);
        let path = engine.replace(vec![true, true], &[]);
        if strategy == Strategy::Counters {
            assert_eq!(path, UpdatePath::Invalidated);
            assert_eq!(engine.cache_status(), CacheStatus::Cold);
        } else {
            assert_eq!(path, UpdatePath::Direct);
        }
        check(&mut engine, &[true, true], &index, &payload, 4);
        assert_eq!(
            engine.replace(vec![true, true], &[]),
            if strategy == Strategy::Counters {
                UpdatePath::Maintained
            } else {
                UpdatePath::Direct
            }
        );
        check(&mut engine, &[true, true], &index, &payload, 4);
    }
    for (name, limit, status) in [
        (1, LIMIT, CacheStatus::Ready),
        (0, 0, CacheStatus::Declined),
    ] {
        let (index, payload) = inputs(&[&[name]], &[], &[], false);
        let mut engine = Engine::new(vec![false], &index, &payload, Strategy::Counters, limit);
        check(&mut engine, &[false], &index, &payload, 4);
        assert_eq!(engine.cache_status(), status);
        let malformed = [Change {
            index: usize::MAX,
            value: false,
        }];
        assert_eq!(engine.replace(vec![true], &malformed), UpdatePath::Direct);
        assert_eq!(engine.cache_status(), status);
        check(&mut engine, &[true], &index, &payload, 4);
    }
}

#[test]
fn carrier_changes_rebuild_validity_and_first_invalid() {
    let (index, payload) = inputs(&[&[0]], &[], &[], false);
    for strategy in STRATEGIES {
        let mut engine = Engine::new(vec![true], &index, &payload, strategy, LIMIT);
        let _ = engine.pack(4);
        engine.replace(vec![], &[]);
        check(&mut engine, &[], &index, &payload, 3);
        check(&mut engine, &[], &index, &payload, 4);
        engine.replace(vec![true], &[]);
        check(&mut engine, &[true], &index, &payload, 4);
        check(&mut engine, &[true], &index, &payload, 4);
    }
}

#[test]
fn malformed_opaque_deltas_fall_back_at_the_actual_endpoint() {
    let (index, payload) = inputs(&[&[0, 0]], &[&[]], &[&[]], false);
    let claims = [
        vec![
            Change {
                index: 0,
                value: true,
            },
            Change {
                index: 0,
                value: true,
            },
        ],
        vec![Change {
            index: 2,
            value: true,
        }],
        vec![Change {
            index: 0,
            value: false,
        }],
    ];
    for claim in &claims {
        let mut engine = Engine::new(vec![false], &index, &payload, Strategy::Counters, LIMIT);
        let _ = engine.pack(7);
        assert_eq!(engine.replace(vec![true], claim), UpdatePath::Invalidated);
        check(&mut engine, &[true], &index, &payload, 7);
        check(&mut engine, &[true], &index, &payload, 7);
    }
}

#[test]
fn full_record_equality_does_not_collapse_equal_meanings() {
    let world = [true, true];
    let (index, payload) = inputs(&[&[0, 1]], &[&[0]], &[&[0]], false);
    let original = reference_outcome(&world, &index, &payload, 9).0.unwrap();
    let variants = [
        inputs(&[&[1, 0]], &[&[0]], &[&[0]], false),
        inputs(&[&[0, 1]], &[&[1]], &[&[0]], false),
        inputs(&[&[0, 1]], &[&[0]], &[&[1]], false),
    ];
    for (changed_index, changed_payload) in &variants {
        let changed = reference_outcome(&world, changed_index, changed_payload, 9)
            .0
            .unwrap();
        assert_eq!(original.tag(), changed.tag());
        assert_ne!(original, changed);
    }
    let (copy_index, mut copy_payload) = inputs(&[&[0, 1]], &[&[0]], &[&[0]], false);
    assert_eq!(
        original,
        reference_outcome(&world.to_vec(), &copy_index, &copy_payload, 9)
            .0
            .unwrap()
    );
    copy_payload.bits.reverse();
    assert_ne!(
        original,
        reference_outcome(&world, &copy_index, &copy_payload, 9)
            .0
            .unwrap()
    );
    let (simple_index, simple_payload) = inputs(&[&[0]], &[], &[], false);
    assert_ne!(
        reference_outcome(&[true, false], &simple_index, &simple_payload, 4),
        reference_outcome(&[true, true], &simple_index, &simple_payload, 4)
    );
}

#[test]
fn declined_cache_preserves_reference_outcomes() {
    let (index, payload) = inputs(&[&[0, 0], &[1]], &[&[]], &[&[1]], false);
    for limit in 0..=256 {
        let mut engine = Engine::new(
            vec![false, true],
            &index,
            &payload,
            Strategy::Counters,
            limit,
        );
        check(&mut engine, &[false, true], &index, &payload, 12);
        assert!(engine.cache_payload_bytes() <= limit);
        engine
            .apply(&[Change {
                index: 0,
                value: true,
            }])
            .unwrap();
        check(&mut engine, &[true, true], &index, &payload, 12);
        invariant(&engine);
    }
    let mut engine = Engine::new(vec![false, true], &index, &payload, Strategy::Counters, 0);
    let _ = engine.pack(12);
    assert_eq!(engine.cache_status(), CacheStatus::Declined);
    engine.replace(vec![true, true], &[]);
    assert_eq!(engine.cache_status(), CacheStatus::Declined);
    check(&mut engine, &[true, true], &index, &payload, 12);
}

#[test]
fn machine_horizon_does_not_wrap() {
    for amount in [0, 1, usize::MAX / 2, usize::MAX - 1, usize::MAX] {
        assert_eq!(
            Count::Small(amount).increment(),
            amount.checked_add(1).map_or(Count::Above, Count::Small)
        );
        for budget in [0, 1, usize::MAX / 2, usize::MAX - 1, usize::MAX] {
            assert_eq!(Count::Small(amount).pay(budget), budget.checked_sub(amount));
            assert_eq!(Count::Above.pay(budget), None);
        }
    }
    assert_eq!(Count::Above.increment(), Count::Above);
    let blocked = Shape::Blocked {
        preceding: Count::Small(usize::MAX),
        name: usize::MAX,
    };
    let refusal = blocked.dispatch(usize::MAX).unwrap_err();
    assert_eq!(refusal.error, PackError::WorkBudget);
    assert_eq!(refusal.remaining, 0);
}

#[test]
fn two_calls_use_the_first_actual_record_and_remainder() {
    let (index, payload) = inputs(&[&[0]], &[&[]], &[&[]], false);
    for strategy in STRATEGIES {
        for budget in 0..=14 {
            let mut engine = Engine::new(vec![false], &index, &payload, strategy, LIMIT);
            let (first, remaining) = reference_outcome(&[false], &index, &payload, budget);
            assert_eq!(engine.pack(budget), (first, remaining));
            if let Ok(record) = first {
                engine
                    .apply(&[Change {
                        index: 0,
                        value: true,
                    }])
                    .unwrap();
                assert_eq!(
                    engine.pack(remaining),
                    reference_outcome(&[true], record.index(), record.payload(), remaining)
                );
            } else {
                assert_eq!(engine.world(), [false]);
            }
        }
    }
}
