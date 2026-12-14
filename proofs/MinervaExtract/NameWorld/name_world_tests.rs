use super::{Atom, Clause, EvaluationError, Relation, World, WorldError};
use std::collections::HashSet;

fn coherent_tables(n: usize) -> HashSet<Vec<Relation>> {
    let mut tables = HashSet::new();
    for mut code in 0..n.max(1).pow(n as u32) {
        let mut classes = Vec::new();
        for _ in 0..n {
            classes.push(code % n);
            code /= n;
        }
        let pairs: Vec<_> = (0..n)
            .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
            .collect();
        for mask in 0..1 << pairs.len() {
            let mut table = Vec::new();
            for &a in &classes {
                for &b in &classes {
                    let pair = (a.min(b), a.max(b));
                    table.push(if a == b {
                        Relation::Equal
                    } else if pairs
                        .iter()
                        .position(|&p| p == pair)
                        .is_some_and(|i| mask & (1 << i) != 0)
                    {
                        Relation::Distinct
                    } else {
                        Relation::Undecided
                    });
                }
            }
            tables.insert(table);
        }
    }
    tables
}

#[test]
fn every_small_table_matches_partition_and_distinction_construction() {
    let cells = [Relation::Undecided, Relation::Equal, Relation::Distinct];
    for n in 0..=3 {
        let expected = coherent_tables(n);
        assert_eq!(expected.len(), [1, 1, 3, 15][n]);
        let mut accepted = HashSet::new();
        for mut code in 0usize..3usize.pow((n * n) as u32) {
            let mut flat = Vec::new();
            for _ in 0..n * n {
                flat.push(cells[code % 3]);
                code /= 3;
            }
            let rows: Vec<_> = if n == 0 {
                Vec::new()
            } else {
                flat.chunks(n).map(<[_]>::to_vec).collect()
            };
            let result = World::new(&rows, n);
            assert_eq!(result.is_ok(), expected.contains(&flat), "{rows:?}");
            if result.is_ok() {
                accepted.insert(flat);
            }
        }
        assert_eq!(accepted, expected);
    }
}

#[test]
fn guards_preserve_partial_forcing_and_charge_exact_work() {
    let equal = Relation::Equal;
    let apart = Relation::Distinct;
    let unknown = Relation::Undecided;
    let rows = [
        vec![equal, apart, unknown],
        vec![apart, equal, unknown],
        vec![unknown, unknown, equal],
    ];
    let world = World::new(&rows, 3).unwrap();
    let guard = [
        Clause {
            atoms: vec![Atom::Distinct { left: 0, right: 2 }],
        },
        Clause {
            atoms: vec![Atom::Distinct { left: 1, right: 2 }],
        },
    ];
    assert_eq!(world.evaluate(&guard, 4), Ok(false));
    assert_eq!(world.evaluate(&guard, 3), Err(EvaluationError::WorkBudget));
    assert_eq!(world.evaluate(&[], 0), Ok(false));
    assert_eq!(world.evaluate(&[Clause { atoms: vec![] }], 1), Ok(true));
    assert_eq!(
        world.evaluate(&[Clause { atoms: vec![] }], 0),
        Err(EvaluationError::WorkBudget)
    );
}

#[test]
fn redundant_branches_do_not_hide_invalid_names() {
    let rows = [
        vec![Relation::Equal, Relation::Undecided],
        vec![Relation::Undecided, Relation::Equal],
    ];
    let world = World::new(&rows, 2).unwrap();
    let invalid = Atom::Equal { left: 0, right: 2 };
    let disabled = Atom::Distinct { left: 0, right: 1 };
    assert_eq!(
        world.evaluate(
            &[
                Clause { atoms: vec![] },
                Clause {
                    atoms: vec![invalid]
                }
            ],
            3
        ),
        Err(EvaluationError::Name { index: 2 })
    );
    assert_eq!(
        world.evaluate(
            &[Clause {
                atoms: vec![disabled, invalid]
            }],
            3
        ),
        Err(EvaluationError::Name { index: 2 })
    );
    assert_eq!(
        world.evaluate(
            &[Clause {
                atoms: vec![Atom::Equal { left: 2, right: 0 }]
            }],
            2
        ),
        Err(EvaluationError::Name { index: 2 })
    );
}

#[test]
fn validation_errors_retain_the_failed_invariant() {
    use Relation::{Distinct as D, Equal as E, Undecided as U};
    assert_eq!(
        World::new(&[vec![E]], 0).unwrap_err(),
        WorldError::NameBudget
    );
    assert_eq!(
        World::new(&[vec![]], 1).unwrap_err(),
        WorldError::Shape { row: 0 }
    );
    assert_eq!(
        World::new(&[vec![U]], 1).unwrap_err(),
        WorldError::Reflexivity { name: 0 }
    );
    assert_eq!(
        World::new(&[vec![E, D], vec![U, E]], 2).unwrap_err(),
        WorldError::Symmetry { left: 0, right: 1 }
    );
    assert_eq!(
        World::new(&[vec![E, E, D], vec![E, E, U], vec![D, U, E]], 3).unwrap_err(),
        WorldError::Equality {
            left: 0,
            right: 1,
            column: 2
        }
    );
}

#[test]
fn every_small_valid_world_evaluates_all_two_atom_clauses() {
    for flat in coherent_tables(3) {
        let rows: Vec<_> = flat.chunks(3).map(<[_]>::to_vec).collect();
        let world = World::new(&rows, 3).unwrap();
        let atoms: Vec<_> = (0..3)
            .flat_map(|left| {
                (0..3).flat_map(move |right| {
                    [Atom::Equal { left, right }, Atom::Distinct { left, right }]
                })
            })
            .collect();
        let forced = |atom| match atom {
            Atom::Equal { left, right } => rows[left][right] == Relation::Equal,
            Atom::Distinct { left, right } => rows[left][right] == Relation::Distinct,
        };
        for &a in &atoms {
            for &b in &atoms {
                let conjunction = [Clause { atoms: vec![a, b] }];
                let disjunction = [Clause { atoms: vec![a] }, Clause { atoms: vec![b] }];
                assert_eq!(world.evaluate(&conjunction, 3), Ok(forced(a) && forced(b)));
                assert_eq!(
                    world.evaluate(&conjunction, 2),
                    Err(EvaluationError::WorkBudget)
                );
                assert_eq!(world.evaluate(&disjunction, 4), Ok(forced(a) || forced(b)));
                assert_eq!(
                    world.evaluate(&disjunction, 3),
                    Err(EvaluationError::WorkBudget)
                );
            }
        }
    }
}
