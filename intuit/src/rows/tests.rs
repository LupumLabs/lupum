extern crate std;

use std::vec::Vec;

use proptest::prelude::*;

use super::{RowPrefix, Rows};
use crate::{Error, LimitKind, Limits, Refusal, Rejection};

const LIMITS: Limits = Limits {
    worlds: 64,
    atoms: 0,
    nodes: 0,
    cells: 256,
    work: 320,
};

#[test]
fn preserves_disabled_duplicates_cycles_and_exhaustion_claims() {
    let prefixes = [
        RowPrefix {
            end: 3,
            exhausted: true,
        },
        RowPrefix {
            end: 4,
            exhausted: false,
        },
        RowPrefix {
            end: 4,
            exhausted: true,
        },
    ];
    let entries = [None, Some(1), Some(1), Some(0)];
    let rows = Rows::new(&prefixes, &entries, LIMITS).unwrap();
    assert_eq!(rows.worlds(), 3);
    assert_eq!(rows.prefixes(), prefixes);
    assert_eq!(rows.entries(), entries);
    assert_eq!(rows.row(0), Some(&entries[..3]));
    assert_eq!(rows.row(1), Some(&entries[3..]));
    assert_eq!(rows.row(2), Some(&entries[4..]));
    assert_eq!(rows.row(3), None);
    assert_eq!(rows.row(usize::MAX), None);
}

#[test]
fn empty_carrier_requires_empty_slots() {
    let rows = Rows::new(&[], &[], Limits { work: 0, ..LIMITS }).unwrap();
    assert_eq!(rows.worlds(), 0);
    assert_eq!(rows.row(0), None);
    assert_eq!(
        Rows::new(&[], &[None], LIMITS).unwrap_err(),
        Error::Rejected(Rejection::RowTail { end: 0, slots: 1 }),
    );
}

#[test]
fn rejects_invalid_partitions_and_targets() {
    let entries = [None, Some(0)];
    let cases = [
        (
            [
                RowPrefix {
                    end: 2,
                    exhausted: false,
                },
                RowPrefix {
                    end: 1,
                    exhausted: true,
                },
            ],
            Rejection::RowEnd {
                world: 1,
                start: 2,
                end: 1,
                slots: 2,
            },
        ),
        (
            [
                RowPrefix {
                    end: usize::MAX,
                    exhausted: false,
                },
                RowPrefix {
                    end: 2,
                    exhausted: true,
                },
            ],
            Rejection::RowEnd {
                world: 0,
                start: 0,
                end: usize::MAX,
                slots: 2,
            },
        ),
        (
            [
                RowPrefix {
                    end: 0,
                    exhausted: false,
                },
                RowPrefix {
                    end: 1,
                    exhausted: true,
                },
            ],
            Rejection::RowTail { end: 1, slots: 2 },
        ),
    ];
    for (prefixes, rejection) in cases {
        assert_eq!(
            Rows::new(&prefixes, &entries, LIMITS).unwrap_err(),
            Error::Rejected(rejection)
        );
    }
    assert_eq!(
        Rows::new(
            &[RowPrefix {
                end: 1,
                exhausted: false
            }],
            &[Some(1)],
            LIMITS
        )
        .unwrap_err(),
        Error::Rejected(Rejection::SlotTarget { slot: 0, target: 1 }),
    );
}

#[test]
fn charges_disabled_slots_and_enforces_inclusive_limits() {
    let prefixes = [RowPrefix {
        end: 3,
        exhausted: false,
    }];
    let entries = [None; 3];
    assert!(
        Rows::new(
            &prefixes,
            &entries,
            Limits {
                worlds: 1,
                cells: 3,
                work: 4,
                ..LIMITS
            }
        )
        .is_ok()
    );
    for work in 0..4 {
        assert_eq!(
            Rows::new(&prefixes, &entries, Limits { work, ..LIMITS }).unwrap_err(),
            Error::Refused(Refusal::Budget(LimitKind::Work)),
        );
    }
    for (limits, kind) in [
        (
            Limits {
                worlds: 0,
                ..LIMITS
            },
            LimitKind::Worlds,
        ),
        (Limits { cells: 2, ..LIMITS }, LimitKind::Cells),
    ] {
        assert_eq!(
            Rows::new(&prefixes, &entries, limits).unwrap_err(),
            Error::Refused(Refusal::Budget(kind))
        );
    }
}

proptest! {
    #[test]
    fn acceptance_is_exact(
        raw in prop::collection::vec((0usize..12, any::<bool>()), 0..8),
        entries in prop::collection::vec(prop::option::of(0usize..9), 0..12),
        work in 0usize..24,
    ) {
        let prefixes: Vec<_> = raw.iter().map(|&(end, exhausted)| RowPrefix { end, exhausted }).collect();
        let ends: Vec<_> = core::iter::once(0).chain(raw.iter().map(|&(end, _)| end)).collect();
        let partition = ends.windows(2).all(|pair| pair[0] <= pair[1])
            && ends.last() == Some(&entries.len());
        let targets = entries.iter().flatten().all(|&world| world < prefixes.len());
        let expected = partition && targets && prefixes.len() + entries.len() <= work;
        prop_assert_eq!(Rows::new(&prefixes, &entries, Limits { work, ..LIMITS }).is_ok(), expected);
    }

    #[test]
    fn valid_rows_recover_every_original_prefix(
        raw in prop::collection::vec(
            (prop::collection::vec(prop::option::of(any::<usize>()), 0..10), any::<bool>()), 1..8,
        ),
    ) {
        let worlds = raw.len();
        let original: Vec<Vec<_>> = raw.iter().map(|(row, _)| row.iter().map(|slot| slot.map(|target| target % worlds)).collect()).collect();
        let entries: Vec<_> = original.iter().flatten().copied().collect();
        let mut end = 0;
        let prefixes: Vec<_> = original.iter().zip(&raw).map(|(row, (_, exhausted))| {
            end += row.len();
            RowPrefix { end, exhausted: *exhausted }
        }).collect();
        let work = worlds + entries.len();
        let rows = Rows::new(&prefixes, &entries, Limits { work, ..LIMITS }).unwrap();
        for (world, row) in original.iter().enumerate() {
            prop_assert_eq!(rows.row(world), Some(row.as_slice()));
            prop_assert_eq!(rows.prefixes()[world].exhausted, raw[world].1);
        }
        prop_assert_eq!(Rows::new(&prefixes, &entries, Limits { work: work - 1, ..LIMITS }).unwrap_err(), Error::Refused(Refusal::Budget(LimitKind::Work)));
    }
}
