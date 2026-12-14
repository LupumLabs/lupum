//! Mapping admission against independent finite-set coverage.

extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use super::*;
use crate::{RowPrefix, Rows};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 4,
    nodes: 0,
    cells: 256,
    work: 100_000,
};

fn star(
    worlds: usize,
    atoms: usize,
    positives: &[bool],
    exhausted: &[bool],
    test: impl FnOnce(Presentation<'_, '_>),
) {
    let entries: Vec<_> = (1..worlds).map(Some).collect();
    let prefixes: Vec<_> = exhausted
        .iter()
        .map(|&exhausted| RowPrefix {
            end: entries.len(),
            exhausted,
        })
        .collect();
    let mut access = vec![false; worlds * worlds];
    let observation = Rows::new(&prefixes, &entries, LIMITS)
        .unwrap()
        .reachability(&mut access, LIMITS)
        .unwrap()
        .with_valuation(atoms, positives, LIMITS)
        .unwrap();
    test(observation);
}

#[test]
fn later_representative_and_exact_work() {
    star(3, 1, &[false, true, false], &[true, false, false], |p| {
        let mapping = [None, Some(2), Some(2)];
        for work in 0..5 {
            assert_eq!(
                p.check_cover(0, &mapping, Limits { work, ..LIMITS })
                    .unwrap_err(),
                CoverError::Refused(Refusal::Budget(LimitKind::Work))
            );
        }
        let cover = p
            .check_cover(0, &mapping, Limits { work: 5, ..LIMITS })
            .unwrap();
        assert_eq!(cover.work(), 5);
        assert_eq!(cover.world(), 0);
        assert!(core::ptr::eq(cover.mapping(), mapping.as_slice()));
        assert!(core::ptr::eq(
            cover.observation().model().valuation(),
            p.model().valuation()
        ));
        assert_eq!(
            p.check_cover(0, &[None, Some(1), Some(1)], LIMITS)
                .unwrap_err(),
            CoverError::Rejected(CoverRejection::Positives {
                source: 2,
                representative: 1,
            })
        );
    });
}

#[test]
fn pending_root_covers_reachable_sources() {
    star(3, 1, &[false, true, false], &[false; 3], |p| {
        assert_eq!(p.check_cover(0, &[Some(0); 3], LIMITS).unwrap().work(), 6);
        assert_eq!(
            p.check_cover(1, &[None, Some(1), None], LIMITS)
                .unwrap()
                .work(),
            4
        );
    });
}

#[test]
fn reject_missing_extra_invalid_and_cyclic_entries() {
    star(3, 0, &[], &[true, false, false], |p| {
        for (mapping, rejection) in [
            ([None, None, Some(2)], CoverRejection::Missing { source: 1 }),
            (
                [Some(0), Some(1), Some(2)],
                CoverRejection::Unexpected { source: 0 },
            ),
            (
                [None, Some(usize::MAX), Some(2)],
                CoverRejection::Representative {
                    source: 1,
                    representative: usize::MAX,
                },
            ),
            (
                [None, Some(0), Some(2)],
                CoverRejection::Representative {
                    source: 1,
                    representative: 0,
                },
            ),
            (
                [None, Some(2), Some(1)],
                CoverRejection::NotFixed {
                    source: 1,
                    representative: 2,
                },
            ),
        ] {
            assert_eq!(
                p.check_cover(0, &mapping, LIMITS).unwrap_err(),
                CoverError::Rejected(rejection)
            );
        }
        assert_eq!(
            p.check_cover(1, &[None, Some(2), None], LIMITS)
                .unwrap_err(),
            CoverError::Rejected(CoverRejection::Representative {
                source: 1,
                representative: 2,
            })
        );
    });
}

#[test]
fn shape_and_resource_preflight() {
    star(3, 1, &[false; 3], &[false; 3], |p| {
        assert_eq!(
            p.check_cover(3, &[], LIMITS).unwrap_err(),
            CoverError::Rejected(CoverRejection::World { world: 3 })
        );
        for actual in [0, 2, 4] {
            assert_eq!(
                p.check_cover(0, &vec![None; actual], LIMITS).unwrap_err(),
                CoverError::Rejected(CoverRejection::Length {
                    expected: 3,
                    actual,
                })
            );
        }
        for (limits, kind) in [
            (
                Limits {
                    worlds: 2,
                    ..LIMITS
                },
                LimitKind::Worlds,
            ),
            (Limits { atoms: 0, ..LIMITS }, LimitKind::Atoms),
            (Limits { cells: 8, ..LIMITS }, LimitKind::Cells),
        ] {
            assert_eq!(
                p.check_cover(0, &[Some(0); 3], limits).unwrap_err(),
                CoverError::Refused(Refusal::Budget(kind))
            );
        }
    });
    star(1, 0, &[], &[true], |p| {
        let cover = p.check_cover(0, &[None], LIMITS).unwrap();
        assert_eq!(cover.work(), 1);
    });
    let empty = Rows::new(&[], &[], LIMITS)
        .unwrap()
        .reachability(&mut [], LIMITS)
        .unwrap()
        .with_valuation(0, &[], LIMITS)
        .unwrap();
    assert_eq!(
        empty.check_cover(0, &[], LIMITS).unwrap_err(),
        CoverError::Rejected(CoverRejection::World { world: 0 })
    );
}

fn graph(
    worlds: usize,
    atoms: usize,
    edges: &[bool],
    seeds: &[bool],
    exhausted: &[bool],
    test: impl FnOnce(Presentation<'_, '_>, &[bool], &[bool]),
) {
    let mut entries = Vec::new();
    let mut prefixes = Vec::new();
    for source in 0..worlds {
        for target in 0..worlds {
            if edges[source * worlds + target] {
                entries.push(Some(target));
            }
        }
        prefixes.push(RowPrefix {
            end: entries.len(),
            exhausted: exhausted[source],
        });
    }
    let mut expected = vec![false; worlds * worlds];
    for source in 0..worlds {
        let mut stack = vec![source];
        while let Some(next) = stack.pop() {
            if expected[source * worlds + next] {
                continue;
            }
            expected[source * worlds + next] = true;
            for target in 0..worlds {
                if edges[next * worlds + target] {
                    stack.push(target);
                }
            }
        }
    }
    let mut values = vec![false; worlds * atoms];
    for source in 0..worlds {
        for target in 0..worlds {
            if expected[source * worlds + target] {
                for atom in 0..atoms {
                    values[target * atoms + atom] |= seeds[source * atoms + atom];
                }
            }
        }
    }
    let mut access = vec![false; worlds * worlds];
    let p = Rows::new(&prefixes, &entries, LIMITS)
        .unwrap()
        .reachability(&mut access, LIMITS)
        .unwrap()
        .with_valuation(atoms, &values, LIMITS)
        .unwrap();
    test(p, &expected, &values);
}

#[test]
fn nonzero_root_with_a_cycle_and_descendant() {
    let edges = [
        false, false, false, false, false, false, true, false, false, true, false, true, false,
        false, false, false,
    ];
    graph(
        4,
        1,
        &edges,
        &[false; 4],
        &[false, false, false, true],
        |p, _, _| {
            let mapping = [None, Some(2), Some(2), None];
            let cover = p.check_cover(1, &mapping, LIMITS).unwrap();
            assert_eq!(cover.world(), 1);
            assert_eq!(cover.work(), 6);
            assert_eq!(
                p.check_cover(0, &mapping, LIMITS).unwrap_err(),
                CoverError::Rejected(CoverRejection::Missing { source: 0 })
            );
        },
    );
}

proptest! {
    #[test]
    fn admission_matches_finite_set_contract(
        worlds in 1usize..7,
        atoms in 0usize..5,
        edges in prop::collection::vec(any::<bool>(), 36),
        seeds in prop::collection::vec(any::<bool>(), 24),
        exhausted in prop::collection::vec(any::<bool>(), 6),
        proposed in prop::collection::vec(prop::option::of(0usize..8), 6),
        root in 0usize..6,
    ) {
        let root = root % worlds;
        graph(worlds, atoms, &edges, &seeds, &exhausted, |p, reachable, values| {
            let pending: Vec<_> = (0..worlds)
                .filter(|&source| reachable[root * worlds + source] && !exhausted[source])
                .collect();
            let positives = |source: usize| -> Vec<_> {
                (0..atoms).filter(|&atom| values[source * atoms + atom]).collect()
            };
            let mapping = &proposed[..worlds];
            let expected = (0..worlds).all(|source| {
                if pending.contains(&source) {
                    mapping[source].is_some_and(|representative| {
                        pending.contains(&representative)
                            && mapping[representative] == Some(representative)
                            && positives(representative).iter().all(|a| positives(source).contains(a))
                    })
                } else {
                    mapping[source].is_none()
                }
            });
            let result = p.check_cover(root, mapping, LIMITS);
            assert_eq!(result.is_ok(), expected);
            if let Ok(cover) = result {
                assert_eq!(cover.work(), worlds + pending.len() * atoms);
            }
            let identity: Vec<_> = (0..worlds)
                .map(|source| pending.contains(&source).then_some(source))
                .collect();
            let work = worlds + pending.len() * atoms;
            assert_eq!(p.check_cover(root, &identity, Limits { work, ..LIMITS }).unwrap().work(), work);
            assert_eq!(
                p.check_cover(root, &identity, Limits { work: work - 1, ..LIMITS }).unwrap_err(),
                CoverError::Refused(Refusal::Budget(LimitKind::Work))
            );
        });
    }
}
