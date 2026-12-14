extern crate std;

use std::{vec, vec::Vec};

use proptest::prelude::*;

use crate::{Error, Frame, LimitKind, Limits, Refusal, Rejection, RowPrefix, Rows};

const LIMITS: Limits = Limits {
    worlds: 16,
    atoms: 0,
    nodes: 0,
    cells: 256,
    work: 10_000,
};

fn work(worlds: usize, slots: usize) -> usize {
    worlds * worlds * worlds + 2 * worlds * worlds + 2 * worlds + slots
}

fn reachable(rows: &[Vec<Option<usize>>], source: usize) -> Vec<bool> {
    let mut visited = vec![false; rows.len()];
    let mut pending = vec![source];
    while let Some(world) = pending.pop() {
        if !visited[world] {
            visited[world] = true;
            pending.extend(rows[world].iter().flatten().copied());
        }
    }
    visited
}

#[test]
fn cycles_keep_their_worlds_and_pending_cones_stay_local() {
    let prefixes = [
        RowPrefix {
            end: 3,
            exhausted: true,
        },
        RowPrefix {
            end: 4,
            exhausted: true,
        },
        RowPrefix {
            end: 4,
            exhausted: false,
        },
    ];
    let entries = [None, Some(1), Some(1), Some(0)];
    let rows = Rows::new(&prefixes, &entries, LIMITS).unwrap();
    let mut storage = [false; 11];
    storage[9..].fill(true);
    let closure = rows.reachability(&mut storage, LIMITS).unwrap();
    assert_eq!(closure.frame().worlds(), 3);
    assert_eq!(
        closure.frame().accessibility(),
        [true, true, false, true, true, false, false, false, true]
    );
    assert!(core::ptr::eq(closure.rows().entries(), entries.as_slice()));
    let cone = closure.closed_cone(0, LIMITS).unwrap().unwrap();
    assert_eq!(cone.world(), 0);
    assert!(core::ptr::eq(
        cone.reachability().rows().prefixes(),
        prefixes.as_slice()
    ));
    assert!(closure.closed_cone(1, LIMITS).unwrap().is_some());
    assert!(closure.closed_cone(2, LIMITS).unwrap().is_none());
    assert_eq!(storage[9..], [true, true]);
}

#[test]
fn root_exhaustion_alone_does_not_close_its_future() {
    let prefixes = [
        RowPrefix {
            end: 1,
            exhausted: true,
        },
        RowPrefix {
            end: 1,
            exhausted: false,
        },
    ];
    let rows = Rows::new(&prefixes, &[Some(1)], LIMITS).unwrap();
    let mut storage = [true; 4];
    let closure = rows.reachability(&mut storage, LIMITS).unwrap();
    assert_eq!(closure.frame().accessibility(), [true, true, false, true]);
    assert!(closure.closed_cone(0, LIMITS).unwrap().is_none());
    for used in 0..2 {
        assert_eq!(
            closure
                .closed_cone(
                    0,
                    Limits {
                        work: used,
                        ..LIMITS
                    }
                )
                .unwrap_err(),
            Error::Refused(Refusal::Budget(LimitKind::Work))
        );
    }
    assert!(
        closure
            .closed_cone(0, Limits { work: 2, ..LIMITS })
            .unwrap()
            .is_none()
    );
    assert_eq!(
        closure
            .closed_cone(
                usize::MAX,
                Limits {
                    worlds: 0,
                    work: 0,
                    ..LIMITS
                }
            )
            .unwrap_err(),
        Error::Rejected(Rejection::World { world: usize::MAX })
    );
}

#[test]
fn empty_rows_construct_an_empty_unpointed_frame_without_work() {
    let rows = Rows::new(&[], &[], LIMITS).unwrap();
    assert_eq!(rows.required_cells(), Ok(0));
    let mut storage = [true; 2];
    let closure = rows
        .reachability(
            &mut storage,
            Limits {
                worlds: 0,
                cells: 0,
                work: 0,
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(closure.frame().worlds(), 0);
    assert_eq!(closure.frame().accessibility(), []);
    assert_eq!(
        closure.closed_cone(0, LIMITS).unwrap_err(),
        Error::Rejected(Rejection::World { world: 0 })
    );
    assert_eq!(storage, [true; 2]);
}

#[test]
fn every_operation_checks_its_own_row_and_matrix_capacity() {
    let prefixes = [RowPrefix {
        end: 3,
        exhausted: true,
    }];
    let rows = Rows::new(&prefixes, &[None, Some(0), Some(0)], LIMITS).unwrap();
    assert_eq!(rows.required_cells(), Ok(1));
    let mut storage = [false; 2];
    assert_eq!(
        rows.reachability(&mut storage, Limits { cells: 1, ..LIMITS })
            .unwrap_err(),
        Refusal::Budget(LimitKind::Cells)
    );
    assert_eq!(storage, [false; 2]);
    let closure = rows.reachability(&mut storage, LIMITS).unwrap();
    for (limits, kind) in [
        (
            Limits {
                worlds: 0,
                ..LIMITS
            },
            LimitKind::Worlds,
        ),
        (Limits { cells: 1, ..LIMITS }, LimitKind::Cells),
    ] {
        assert_eq!(
            closure.closed_cone(0, limits).unwrap_err(),
            Error::Refused(Refusal::Budget(kind))
        );
    }
    assert!(
        closure
            .closed_cone(
                0,
                Limits {
                    worlds: 1,
                    cells: 3,
                    work: 1,
                    ..LIMITS
                }
            )
            .unwrap()
            .is_some()
    );

    let prefixes = [RowPrefix {
        end: 0,
        exhausted: true,
    }; 2];
    let rows = Rows::new(&prefixes, &[], LIMITS).unwrap();
    let mut short = [true; 3];
    assert_eq!(
        rows.reachability(&mut short, LIMITS).unwrap_err(),
        Refusal::Storage {
            required: 4,
            available: 3
        }
    );
    assert_eq!(short, [true; 3]);
    let mut storage = [false; 4];
    let closure = rows.reachability(&mut storage, LIMITS).unwrap();
    assert_eq!(
        closure
            .closed_cone(0, Limits { cells: 3, ..LIMITS })
            .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Cells))
    );
}

#[test]
fn refusals_preserve_excess_storage_and_retry_reinitializes_the_prefix() {
    let prefixes = [
        RowPrefix {
            end: 2,
            exhausted: true,
        },
        RowPrefix {
            end: 3,
            exhausted: true,
        },
    ];
    let rows = Rows::new(&prefixes, &[None, Some(1), Some(0)], LIMITS).unwrap();
    let required_work = work(2, 3);
    let mut storage = [true; 6];
    for available in 0..required_work {
        assert_eq!(
            rows.reachability(
                &mut storage,
                Limits {
                    work: available,
                    ..LIMITS
                }
            )
            .unwrap_err(),
            Refusal::Budget(LimitKind::Work)
        );
        assert_eq!(storage[4..], [true; 2]);
    }
    let closure = rows
        .reachability(
            &mut storage,
            Limits {
                worlds: 2,
                cells: 4,
                work: required_work,
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(closure.frame().accessibility(), [true; 4]);
    for (limits, expected) in [
        (
            Limits {
                worlds: 1,
                ..LIMITS
            },
            Refusal::Budget(LimitKind::Worlds),
        ),
        (
            Limits { cells: 3, ..LIMITS },
            Refusal::Budget(LimitKind::Cells),
        ),
    ] {
        storage = [true, false, true, false, true, false];
        let before = storage;
        assert_eq!(
            rows.reachability(&mut storage, limits).unwrap_err(),
            expected
        );
        assert_eq!(storage, before);
    }
    assert_eq!(
        rows.reachability(&mut [true; 3], LIMITS).unwrap_err(),
        Refusal::Storage {
            required: 4,
            available: 3
        }
    );
}

proptest! {
    #[test]
    fn closure_and_cones_match_independent_graph_traversal(
        raw in prop::collection::vec(
            (prop::collection::vec(prop::option::of(any::<usize>()), 0..8), any::<bool>()), 1..8,
        ),
        initial in any::<bool>(),
        available in 0usize..600,
    ) {
        let worlds = raw.len();
        let original: Vec<Vec<_>> = raw.iter().map(|(row, _)| row.iter().map(|slot| slot.map(|target| target % worlds)).collect()).collect();
        let entries: Vec<_> = original.iter().flatten().copied().collect();
        let mut end = 0;
        let prefixes: Vec<_> = original.iter().zip(&raw).map(|(row, (_, exhausted))| {
            end += row.len();
            RowPrefix { end, exhausted: *exhausted }
        }).collect();
        let rows = Rows::new(&prefixes, &entries, LIMITS).unwrap();
        let cells = rows.required_cells().unwrap();
        prop_assert_eq!(cells, worlds * worlds);
        let mut storage = vec![initial; cells + 3];
        let result = rows.reachability(&mut storage, Limits { work: available, ..LIMITS });
        prop_assert_eq!(result.is_ok(), available >= work(worlds, entries.len()));
        if let Ok(closure) = result {
            prop_assert!(Frame::new(worlds, closure.frame().accessibility(), LIMITS).is_ok());
            for source in 0..worlds {
                let expected = reachable(&original, source);
                for (target, value) in expected.iter().enumerate() {
                    prop_assert_eq!(closure.frame().accessible(source, target), Some(*value));
                }
                let closed = expected.iter().zip(&prefixes).all(|(&seen, row)| !seen || row.exhausted);
                prop_assert_eq!(closure.closed_cone(source, Limits { work: worlds, ..LIMITS }).unwrap().is_some(), closed);
                prop_assert_eq!(closure.closed_cone(source, Limits { work: worlds - 1, ..LIMITS }).unwrap_err(), Error::Refused(Refusal::Budget(LimitKind::Work)));
            }
        }
        prop_assert_eq!(&storage[cells..], &[initial; 3]);
    }
}
