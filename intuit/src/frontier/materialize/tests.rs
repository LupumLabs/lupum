extern crate alloc;

use alloc::{vec, vec::Vec};
use proptest::prelude::*;

use crate::{Claim, Completion, Formula, Node, Presentation};

use super::*;

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 16,
    cells: 256,
    work: 100_000,
};

fn present<'r, 'm>(
    prefixes: &'r [RowPrefix],
    entries: &'r [Option<usize>],
    atoms: usize,
    values: &'m [bool],
    closure: &'m mut [bool],
) -> Presentation<'r, 'm> {
    Rows::new(prefixes, entries, LIMITS)
        .unwrap()
        .reachability(closure, LIMITS)
        .unwrap()
        .with_valuation(atoms, values, LIMITS)
        .unwrap()
}

#[test]
fn pending_insertion_preserves_empty_rows_disabled_slots_and_duplicates() {
    let observed = [
        RowPrefix {
            end: 0,
            exhausted: true,
        },
        RowPrefix {
            end: 0,
            exhausted: false,
        },
        RowPrefix {
            end: 3,
            exhausted: true,
        },
    ];
    let mut closure = [false; 9];
    let observation = present(&observed, &[Some(0), None, Some(0)], 0, &[], &mut closure);
    let formula = Formula::new(0, &[Node::Top], LIMITS).unwrap();
    let witness = observation
        .frontier_query(formula, 1)
        .unwrap()
        .check(1, &[], &mut [false], LIMITS)
        .unwrap()
        .unwrap();
    let layout = witness.layout().unwrap();
    assert_eq!(
        (
            layout.worlds(),
            layout.entries(),
            layout.valuation(),
            layout.embedding(),
            layout.work()
        ),
        (4, 4, 0, 3, 11)
    );
    let sentinel = RowPrefix {
        end: usize::MAX,
        exhausted: false,
    };
    let mut prefixes = [sentinel; 5];
    let mut entries = [Some(usize::MAX); 5];
    let mut values = [true];
    let mut embedding = [usize::MAX; 4];
    let tables = witness
        .materialize(
            &mut prefixes,
            &mut entries,
            &mut values,
            &mut embedding,
            Limits {
                work: layout.work(),
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(
        tables.rows().prefixes(),
        &[
            RowPrefix {
                end: 0,
                exhausted: true
            },
            RowPrefix {
                end: 1,
                exhausted: true
            },
            RowPrefix {
                end: 4,
                exhausted: true
            },
            RowPrefix {
                end: 4,
                exhausted: true
            },
        ]
    );
    assert_eq!(tables.rows().entries(), &[Some(3), Some(0), None, Some(0)]);
    assert_eq!(tables.valuation(), &[]);
    assert_eq!(tables.embedding(), &[0, 1, 2]);
    assert_eq!(tables.witness().subject().query().world(), 1);
    assert_eq!(tables.work(), layout.work());
    let mut access = [false; 16];
    let candidate = tables
        .rows()
        .reachability(&mut access, LIMITS)
        .unwrap()
        .with_valuation(0, tables.valuation(), LIMITS)
        .unwrap();
    let completion = Completion::new(observation, candidate, tables.embedding(), LIMITS).unwrap();
    assert!(
        completion
            .query(formula, 1)
            .unwrap()
            .refute(Claim::NegationForced, &mut [false; 4], LIMITS)
            .unwrap()
            .is_some()
    );
    assert_eq!(prefixes[4], sentinel);
    assert_eq!(entries[4], Some(usize::MAX));
    assert_eq!(values, [true]);
    assert_eq!(embedding[3], usize::MAX);
}

#[test]
fn sealed_cycle_adds_no_world_and_preserves_false_atoms() {
    let observed = [
        RowPrefix {
            end: 1,
            exhausted: true,
        },
        RowPrefix {
            end: 2,
            exhausted: true,
        },
    ];
    let mut closure = [false; 4];
    let observation = present(
        &observed,
        &[Some(1), Some(0)],
        2,
        &[false, true, false, true],
        &mut closure,
    );
    let formula = Formula::new(2, &[Node::Top], LIMITS).unwrap();
    let witness = observation
        .frontier_query(formula, 1)
        .unwrap()
        .check(0, &[false, true], &mut [false], LIMITS)
        .unwrap()
        .unwrap();
    let layout = witness.layout().unwrap();
    assert_eq!(
        (
            layout.worlds(),
            layout.entries(),
            layout.valuation(),
            layout.embedding(),
            layout.work()
        ),
        (2, 2, 4, 2, 10)
    );
    let sentinel = RowPrefix {
        end: 0,
        exhausted: false,
    };
    let mut prefixes = [sentinel; 2];
    let mut entries = [None; 2];
    let mut values = [true; 4];
    let mut embedding = [usize::MAX; 2];
    assert_eq!(
        witness
            .materialize(
                &mut prefixes,
                &mut entries,
                &mut values,
                &mut embedding,
                Limits {
                    work: layout.work() - 1,
                    ..LIMITS
                }
            )
            .unwrap_err(),
        MaterializationError::Refused(Refusal::Budget(LimitKind::Work)),
    );
    assert_eq!(prefixes, [sentinel; 2]);
    assert_eq!(entries, [None; 2]);
    assert_eq!(values, [true; 4]);
    assert_eq!(embedding, [usize::MAX; 2]);
    let tables = witness
        .materialize(
            &mut prefixes,
            &mut entries,
            &mut values,
            &mut embedding,
            Limits {
                work: layout.work(),
                nodes: 0,
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(tables.rows().prefixes(), &observed);
    assert_eq!(tables.rows().entries(), &[Some(1), Some(0)]);
    assert_eq!(tables.valuation(), &[false, true, false, true]);
    assert_eq!(tables.embedding(), &[0, 1]);
    let mut access = [false; 4];
    let candidate = tables
        .rows()
        .reachability(&mut access, LIMITS)
        .unwrap()
        .with_valuation(2, tables.valuation(), LIMITS)
        .unwrap();
    let completion = Completion::new(observation, candidate, tables.embedding(), LIMITS).unwrap();
    assert!(
        completion
            .query(formula, 1)
            .unwrap()
            .refute(Claim::NegationForced, &mut [false; 2], LIMITS)
            .unwrap()
            .is_some()
    );
}

#[test]
fn pending_first_and_last_rows_keep_their_original_slots() {
    for source in 0..2 {
        let observed = [
            RowPrefix {
                end: 3,
                exhausted: source != 0,
            },
            RowPrefix {
                end: 6,
                exhausted: source != 1,
            },
        ];
        let slots = [None, Some(1), Some(1), None, Some(0), Some(0)];
        let mut closure = [false; 4];
        let observation = present(&observed, &slots, 1, &[false; 2], &mut closure);
        let formula = Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap();
        let profile = [true];
        let witness = observation
            .frontier_query(formula, 1 - source)
            .unwrap()
            .check(source, &profile, &mut [false], LIMITS)
            .unwrap()
            .unwrap();
        let layout = witness.layout().unwrap();
        let mut prefixes = [RowPrefix {
            end: 0,
            exhausted: false,
        }; 3];
        let mut entries = [None; 7];
        let mut values = [false; 3];
        let mut embedding = [usize::MAX; 2];
        assert_eq!(
            witness
                .materialize(
                    &mut prefixes,
                    &mut entries,
                    &mut values,
                    &mut embedding,
                    Limits {
                        work: layout.work() - 1,
                        ..LIMITS
                    }
                )
                .unwrap_err(),
            MaterializationError::Refused(Refusal::Budget(LimitKind::Work))
        );
        let tables = witness
            .materialize(
                &mut prefixes,
                &mut entries,
                &mut values,
                &mut embedding,
                Limits {
                    work: layout.work(),
                    nodes: 0,
                    ..LIMITS
                },
            )
            .unwrap();
        let mut expected = slots.to_vec();
        expected.insert(observed[source].end, Some(2));
        assert_eq!(tables.rows().entries(), expected);
        assert_eq!(
            tables.rows().prefixes()[source].end,
            observed[source].end + 1
        );
        assert!(core::ptr::eq(tables.witness().values(), profile.as_slice()));
        assert_eq!(tables.witness().work(), witness.work());
        assert_eq!(tables.witness().source(), source);
        assert_eq!(tables.witness().subject().query().world(), 1 - source);
        let mut access = [false; 9];
        let candidate = tables
            .rows()
            .reachability(&mut access, LIMITS)
            .unwrap()
            .with_valuation(1, tables.valuation(), LIMITS)
            .unwrap();
        let completion =
            Completion::new(observation, candidate, tables.embedding(), LIMITS).unwrap();
        assert!(
            completion
                .query(formula, 1 - source)
                .unwrap()
                .refute(Claim::NegationForced, &mut [false; 3], LIMITS)
                .unwrap()
                .is_some()
        );
    }
}

#[test]
fn every_refusal_preserves_every_output() {
    let short = |buffer, required, available| MaterializationError::Storage {
        buffer,
        required,
        available,
    };
    let mut closure = [false];
    let observation = present(
        &[RowPrefix {
            end: 0,
            exhausted: false,
        }],
        &[],
        2,
        &[false; 2],
        &mut closure,
    );
    let formula = Formula::new(2, &[Node::Top], LIMITS).unwrap();
    let witness = observation
        .frontier_query(formula, 0)
        .unwrap()
        .check(0, &[true; 2], &mut [false], LIMITS)
        .unwrap()
        .unwrap();
    let sentinel = RowPrefix {
        end: usize::MAX,
        exhausted: false,
    };
    for (sizes, limits, expected) in [
        (
            [2, 1, 4, 1],
            Limits {
                worlds: 1,
                ..LIMITS
            },
            MaterializationError::Refused(Refusal::Budget(LimitKind::Worlds)),
        ),
        (
            [2, 1, 4, 1],
            Limits { atoms: 1, ..LIMITS },
            MaterializationError::Refused(Refusal::Budget(LimitKind::Atoms)),
        ),
        (
            [2, 1, 4, 1],
            Limits { cells: 0, ..LIMITS },
            MaterializationError::Refused(Refusal::Budget(LimitKind::Cells)),
        ),
        (
            [2, 1, 4, 1],
            Limits { cells: 3, ..LIMITS },
            MaterializationError::Refused(Refusal::Budget(LimitKind::Cells)),
        ),
        (
            [1, 0, 0, 0],
            Limits { work: 0, ..LIMITS },
            short(FrontierBuffer::Prefixes, 2, 1),
        ),
        ([2, 0, 0, 0], LIMITS, short(FrontierBuffer::Entries, 1, 0)),
        ([2, 1, 3, 0], LIMITS, short(FrontierBuffer::Valuation, 4, 3)),
        ([2, 1, 4, 0], LIMITS, short(FrontierBuffer::Embedding, 1, 0)),
        (
            [2, 1, 4, 1],
            Limits { work: 7, ..LIMITS },
            MaterializationError::Refused(Refusal::Budget(LimitKind::Work)),
        ),
    ] {
        let mut prefixes = [sentinel; 3];
        let mut entries = [Some(usize::MAX); 2];
        let mut values = [true; 5];
        let mut embedding = [usize::MAX; 2];
        let rejected = witness
            .materialize(
                &mut prefixes[..sizes[0]],
                &mut entries[..sizes[1]],
                &mut values[..sizes[2]],
                &mut embedding[..sizes[3]],
                limits,
            )
            .unwrap_err();
        assert_eq!(rejected, expected);
        assert_eq!(prefixes, [sentinel; 3]);
        assert_eq!(entries, [Some(usize::MAX); 2]);
        assert_eq!(values, [true; 5]);
        assert_eq!(embedding, [usize::MAX; 2]);
    }
}

#[test]
fn layout_checks_each_arithmetic_boundary() {
    for (known, slots, atoms, pending) in [
        (usize::MAX, 0, 0, true),
        (1, usize::MAX, 0, true),
        (2, 0, usize::MAX, false),
        (usize::MAX / 2 + 1, 0, 0, false),
    ] {
        assert_eq!(
            dimensions(known, slots, atoms, pending),
            Err(Refusal::Overflow)
        );
    }
    assert_eq!(dimensions(1, 0, 0, false).unwrap().work(), 2);
}

proptest! {
    #[test]
    fn dimensions_match_wide_arithmetic(known in any::<usize>(), slots in any::<usize>(), atoms in any::<usize>(), pending in any::<bool>()) {
        let worlds = known as u128 + u128::from(pending);
        let entries = slots as u128 + u128::from(pending);
        let values = worlds * atoms as u128;
        let maximum = usize::MAX as u128;
        let expected = if worlds <= maximum && entries <= maximum && values <= maximum {
            let work = worlds + entries + values + known as u128;
            (work <= maximum).then_some((worlds as usize, entries as usize, values as usize, work as usize))
        } else { None };
        let actual = dimensions(known, slots, atoms, pending);
        match expected {
            None => prop_assert_eq!(actual, Err(Refusal::Overflow)),
            Some((worlds, entries, valuation, work)) => {
                let layout = actual.unwrap();
                prop_assert_eq!((layout.worlds(), layout.entries(), layout.valuation(), layout.embedding(), layout.work()), (worlds, entries, valuation, known, work));
            }
        }
    }

    #[test]
    fn materialized_graphs_are_admissible_countercompletions(
        worlds in 1usize..5, edges in prop::collection::vec(any::<bool>(), 16),
        closed in prop::collection::vec(any::<bool>(), 4), seeds in prop::collection::vec(any::<bool>(), 8),
        selected in 0usize..4, proposed in 0usize..4,
    ) {
        let root = selected % worlds;
        let source = proposed % worlds;
        let mut reach = vec![vec![false; worlds]; worlds];
        for (start, reachable) in reach.iter_mut().enumerate() {
            let mut pending = vec![start];
            while let Some(world) = pending.pop() {
                if !reachable[world] {
                    reachable[world] = true;
                    pending.extend((0..worlds).filter(|&target| edges[world * 4 + target]));
                }
            }
        }
        let mut known = vec![false; worlds * 2];
        let mut headers = Vec::new();
        let mut slots = Vec::new();
        for world in 0..worlds {
            for atom in 0..2 {
                known[world * 2 + atom] = (0..worlds).any(|past| reach[past][world] && seeds[past * 2 + atom]);
            }
            slots.push(None);
            for target in 0..worlds {
                if edges[world * 4 + target] { slots.extend_from_slice(&[Some(target), Some(target)]); }
            }
            headers.push(RowPrefix { end: slots.len(), exhausted: closed[world] });
        }
        let mut closure = vec![false; worlds * worlds];
        let observation = present(&headers, &slots, 2, &known, &mut closure);
        let nodes = [Node::Atom(0), Node::Atom(1), Node::Imp(0, 1), Node::Imp(2, 0), Node::Or(3, 1)];
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let query = observation.frontier_query(formula, root).unwrap();
        if let Some(witness) = query.check(source, &[true; 2], &mut [false; 5], LIMITS).unwrap() {
            let layout = witness.layout().unwrap();
            let sentinel = RowPrefix { end: usize::MAX, exhausted: false };
            let mut prefixes = vec![sentinel; layout.worlds() + 1];
            let mut entries = vec![Some(usize::MAX); layout.entries() + 1];
            let mut values = vec![false; layout.valuation() + 1];
            let mut embedding = vec![usize::MAX; worlds + 1];
            let tables = witness.materialize(&mut prefixes, &mut entries, &mut values, &mut embedding,
                Limits { work: layout.work(), ..LIMITS }).unwrap();
            prop_assert_eq!(tables.rows().worlds(), worlds + usize::from(!closed[source]));
            let checked_rows = Rows::new(tables.rows().prefixes(), tables.rows().entries(), LIMITS).unwrap();
            for world in 0..worlds {
                let mut expected = observation.reachability().rows().row(world).unwrap().to_vec();
                if world == source && !closed[source] { expected.push(Some(worlds)); }
                prop_assert_eq!(tables.rows().row(world).unwrap(), expected.as_slice());
                prop_assert_eq!(tables.embedding()[world], world);
            }
            prop_assert_eq!(&tables.valuation()[..worlds * 2], known.as_slice());
            if !closed[source] {
                prop_assert!(tables.rows().row(worlds).unwrap().is_empty());
                prop_assert_eq!(&tables.valuation()[worlds * 2..], witness.values());
            }
            let mut candidate_access = vec![false; layout.worlds() * layout.worlds()];
            let candidate = checked_rows.reachability(&mut candidate_access, LIMITS).unwrap()
                .with_valuation(2, tables.valuation(), LIMITS).unwrap();
            let completion = Completion::new(observation, candidate, tables.embedding(), LIMITS).unwrap();
            let mut evaluation = vec![false; layout.worlds() * nodes.len()];
            prop_assert!(completion.query(formula, root).unwrap().refute(Claim::NegationForced, &mut evaluation, LIMITS).unwrap().is_some());
            prop_assert_eq!(tables.work(), layout.work());
            prop_assert_eq!(prefixes[layout.worlds()], sentinel);
            prop_assert_eq!(entries[layout.entries()], Some(usize::MAX));
            prop_assert!(!values[layout.valuation()]);
            prop_assert_eq!(embedding[worlds], usize::MAX);
        }
    }
}
