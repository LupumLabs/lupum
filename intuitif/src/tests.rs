extern crate alloc;

use alloc::vec::Vec;
use intuit::{
    Error, Formula, FrontierQuery, LimitKind, Limits, Node, Refusal, Rejection, RowPrefix, Rows,
};
use proptest::prelude::*;

use crate::{Catalog, CatalogError, CatalogLimits, Probe, SelectionError, StepOutcome};

const LIMITS: Limits = Limits {
    worlds: 4,
    atoms: 4,
    nodes: 16,
    cells: 64,
    work: 1024,
};
const HEADERS: CatalogLimits = CatalogLimits {
    probes: 16,
    work: 16,
};
const PENDING: [RowPrefix; 1] = [RowPrefix {
    end: 0,
    exhausted: false,
}];

fn subject<'m, 'f>(
    closure: &'m mut [bool],
    values: &'m [bool],
    formula: Formula<'f>,
) -> FrontierQuery<'static, 'm, 'f> {
    Rows::new(&PENDING, &[], LIMITS)
        .unwrap()
        .reachability(closure, LIMITS)
        .unwrap()
        .with_valuation(formula.atoms(), values, LIMITS)
        .unwrap()
        .frontier_query(formula, 0)
        .unwrap()
}

fn finish<'r, 'm, 'f, 'c, 'v>(
    catalog: Catalog<'r, 'm, 'f, 'c, 'v>,
    scratch: &mut [bool],
    check_limits: Limits,
    work: usize,
) -> Result<StepOutcome<'r, 'm, 'f, 'c, 'v>, SelectionError> {
    let mut search = catalog.search(check_limits, work);
    loop {
        match search.step(scratch)? {
            StepOutcome::Continue(next) => search = next,
            completed => return Ok(completed),
        }
    }
}

#[test]
fn admission_bounds_the_whole_scan_and_validates_late_entries() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 1,
            offset: 0,
        },
    ];
    assert!(matches!(
        Catalog::new(
            query,
            &probes,
            &[true],
            CatalogLimits { probes: 1, work: 0 }
        ),
        Err(CatalogError::ProbeLimit {
            offered: 2,
            maximum: 1
        })
    ));
    assert!(matches!(
        Catalog::new(
            query,
            &probes,
            &[true],
            CatalogLimits { probes: 2, work: 1 }
        ),
        Err(CatalogError::Refused(Refusal::Budget(LimitKind::Work)))
    ));
    assert!(matches!(
        Catalog::new(query, &probes, &[true], HEADERS),
        Err(CatalogError::InvalidProbe {
            index: 1,
            rejection: Rejection::World { world: 1 }
        })
    ));
    let bad_range = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 1,
        },
    ];
    assert!(matches!(
        Catalog::new(query, &bad_range, &[true], HEADERS),
        Err(CatalogError::ProfileRange {
            index: 1,
            offset: 1,
            width: 1,
            available: 1
        })
    ));
}

#[test]
fn profile_geometry_checks_overflow_and_zero_width_ranges() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: usize::MAX,
    }];
    assert!(matches!(
        Catalog::new(query, &probes, &[], HEADERS),
        Err(CatalogError::Refused(Refusal::Overflow))
    ));
    let mut closure = [false];
    let empty_vocabulary = subject(
        &mut closure,
        &[],
        Formula::new(0, &[Node::Top], LIMITS).unwrap(),
    );
    assert!(matches!(
        Catalog::new(empty_vocabulary, &probes, &[], HEADERS),
        Err(CatalogError::ProfileRange {
            index: 0,
            offset: usize::MAX,
            width: 0,
            available: 0
        })
    ));
    let probes = [Probe {
        source: 0,
        offset: 0,
    }];
    let catalog = Catalog::new(empty_vocabulary, &probes, &[], HEADERS).unwrap();
    let result = catalog
        .search(Limits { work: 2, ..LIMITS }, 3)
        .step(&mut [false])
        .unwrap();
    assert!(matches!(result, StepOutcome::Selected(_)));
}

#[test]
fn overlapping_profiles_preserve_exact_flat_storage() {
    let mut closure = [false];
    let nodes = [Node::Atom(0)];
    let query = subject(
        &mut closure,
        &[true, false],
        Formula::new(2, &nodes, LIMITS).unwrap(),
    );
    let profiles = [false, true, false, true];
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 1,
        },
    ];
    let catalog = Catalog::new(query, &probes, &profiles, HEADERS).unwrap();
    let result = finish(catalog, &mut [false], Limits { work: 4, ..LIMITS }, 10).unwrap();
    let StepOutcome::Selected(selected) = result else {
        panic!("second overlapping range");
    };
    assert_eq!(selected.index(), 1);
    assert!(core::ptr::eq(
        selected.witness().values(),
        &raw const profiles[1..3]
    ));
    assert!(core::ptr::eq(
        selected.catalog().profiles(),
        profiles.as_slice()
    ));
}

#[test]
fn full_scan_reservation_empty_catalog_ignores_max_checker_work() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let catalog = Catalog::new(query, &[], &[], CatalogLimits { probes: 0, work: 0 }).unwrap();
    assert_eq!(catalog.admission_work(), 0);
    let check_limits = Limits {
        work: usize::MAX,
        ..LIMITS
    };
    let work = catalog.full_scan_reservation(check_limits).unwrap();
    assert_eq!(work, 0);
    let outcome = catalog.search(check_limits, work).step(&mut []).unwrap();
    let StepOutcome::NoMatch(usage) = outcome else {
        panic!("empty catalog");
    };
    assert_eq!((usage.attempts(), usage.reserved_work()), (0, 0));
}

#[test]
fn full_scan_reservation_covers_two_entries_with_four_checker_work() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 1,
        },
    ];
    let catalog = Catalog::new(query, &probes, &[false, true], HEADERS).unwrap();
    let check_limits = Limits { work: 4, ..LIMITS };
    let work = catalog.full_scan_reservation(check_limits).unwrap();
    assert_eq!(work, 10);
    let mut scratch = [true];
    let StepOutcome::Continue(next) = catalog
        .search(check_limits, work)
        .step(&mut scratch)
        .unwrap()
    else {
        panic!("the first false profile leaves the second entry");
    };
    assert_eq!((next.usage().attempts(), next.remaining_work()), (1, 5));
    let StepOutcome::Selected(selected) = next.step(&mut scratch).unwrap() else {
        panic!("the second entry supplies a witness within the full reservation");
    };
    assert_eq!((selected.index(), selected.usage().attempts()), (1, 2));
    assert_eq!(selected.usage().reserved_work(), work);
    assert_eq!(selected.witness().work(), 3);
}

#[test]
fn full_scan_reservation_reports_addition_overflow() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }];
    let catalog = Catalog::new(query, &probes, &[true], HEADERS).unwrap();
    assert_eq!(
        catalog.full_scan_reservation(Limits {
            work: usize::MAX,
            ..LIMITS
        }),
        Err(Refusal::Overflow)
    );
    assert_eq!(
        catalog.full_scan_reservation(Limits {
            work: usize::MAX - 1,
            ..LIMITS
        }),
        Ok(usize::MAX)
    );
}

#[test]
fn full_scan_reservation_reports_multiplication_overflow() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }; 2];
    let catalog = Catalog::new(query, &probes, &[true], HEADERS).unwrap();
    assert_eq!(
        catalog.full_scan_reservation(Limits {
            work: usize::MAX / 2,
            ..LIMITS
        }),
        Err(Refusal::Overflow)
    );
    assert_eq!(
        catalog.full_scan_reservation(Limits {
            work: usize::MAX / 2 - 1,
            ..LIMITS
        }),
        Ok(usize::MAX - 1)
    );
}

#[test]
fn continuations_retain_exact_catalog_progress_and_remaining_reservations() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let profiles = [false, false, true];
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 1,
        },
        Probe {
            source: 0,
            offset: 2,
        },
    ];
    let catalog = Catalog::new(query, &probes, &profiles, HEADERS).unwrap();
    let search = catalog.search(Limits { work: 4, ..LIMITS }, 15);
    assert_eq!(
        (search.usage().attempts(), search.remaining_work()),
        (0, 15)
    );
    assert!(core::ptr::eq(search.catalog().probes(), probes.as_slice()));
    assert!(core::ptr::eq(
        search.catalog().profiles(),
        profiles.as_slice()
    ));

    let mut first_scratch = [true, true];
    let StepOutcome::Continue(next) = search.step(&mut first_scratch).unwrap() else {
        panic!("the first false profile leaves another entry");
    };
    assert_eq!(first_scratch, [false, true]);
    assert_eq!(
        (
            next.usage().attempts(),
            next.usage().reserved_work(),
            next.remaining_work()
        ),
        (1, 5, 10)
    );
    assert!(core::ptr::eq(
        next.catalog().profiles(),
        profiles.as_slice()
    ));

    // Scratch is local to each step and can be replaced or changed at a boundary.
    first_scratch[0] = true;
    let mut second_scratch = [true, false];
    let StepOutcome::Continue(next) = next.step(&mut second_scratch).unwrap() else {
        panic!("the second false profile leaves the final entry");
    };
    assert_eq!(second_scratch, [false, false]);
    assert_eq!(
        (
            next.usage().attempts(),
            next.usage().reserved_work(),
            next.remaining_work()
        ),
        (2, 10, 5)
    );
    let StepOutcome::Selected(selected) = next.step(&mut first_scratch).unwrap() else {
        panic!("the final true profile supplies the first witness");
    };
    assert_eq!((selected.index(), selected.usage().attempts()), (2, 3));
    assert_eq!(selected.usage().reserved_work(), 15);
    assert_eq!(first_scratch, [true, true]);
    assert!(core::ptr::eq(selected.probe(), &raw const probes[2]));
}

#[test]
fn rejected_attempts_reserve_full_checker_allowance_before_cutoff() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[true],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 1,
        },
    ];
    let catalog = Catalog::new(query, &probes, &[false, true], HEADERS).unwrap();
    let check = Limits { work: 3, ..LIMITS };
    for work in 0..8 {
        let mut scratch = [false, true];
        let error = finish(catalog, &mut scratch, check, work).unwrap_err();
        let SelectionError::Refused { next, cause, usage } = error else {
            panic!("outer cutoff");
        };
        let attempts = usize::from(work >= 4);
        assert_eq!(next, attempts);
        assert_eq!(cause, Refusal::Budget(LimitKind::Work));
        assert_eq!(
            (usage.attempts(), usage.reserved_work()),
            (attempts, attempts * 4)
        );
        assert_eq!(scratch, [false, true]);
    }
    let outcome = finish(catalog, &mut [false], check, 8).unwrap();
    let StepOutcome::Selected(selected) = outcome else {
        panic!("second profile");
    };
    assert_eq!(
        (
            selected.index(),
            selected.usage().attempts(),
            selected.usage().reserved_work()
        ),
        (1, 2, 8)
    );
    assert_eq!(selected.witness().work(), 3);
}

#[test]
fn classically_false_attempts_do_not_supply_negation_or_exhaustion() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }; 2];
    let catalog = Catalog::new(query, &probes, &[false], HEADERS).unwrap();
    let mut scratch = [true, true];
    let StepOutcome::Continue(next) = catalog
        .search(Limits { work: 4, ..LIMITS }, 10)
        .step(&mut scratch)
        .unwrap()
    else {
        panic!("one false profile checked and one remains");
    };
    assert_eq!((next.usage().attempts(), next.remaining_work()), (1, 5));
    let StepOutcome::NoMatch(usage) = next.step(&mut scratch).unwrap() else {
        panic!("the final false profile completes the catalog immediately");
    };
    assert_eq!((usage.attempts(), usage.reserved_work()), (2, 10));
    assert_eq!(scratch, [false, true]);
    assert!(
        !catalog
            .subject()
            .observation()
            .reachability()
            .rows()
            .prefixes()[0]
            .exhausted
    );
    assert!(matches!(
        Catalog::new(query, &probes[..1], &[true], HEADERS)
            .unwrap()
            .search(Limits { work: 3, ..LIMITS }, 4)
            .step(&mut scratch),
        Ok(StepOutcome::Selected(_))
    ));
}

#[test]
fn unreachable_zero_work_checks_still_reserve_step_overhead() {
    let prefixes = [RowPrefix {
        end: 0,
        exhausted: false,
    }; 2];
    let mut closure = [false; 4];
    let query = Rows::new(&prefixes, &[], LIMITS)
        .unwrap()
        .reachability(&mut closure, LIMITS)
        .unwrap()
        .with_valuation(1, &[false, false], LIMITS)
        .unwrap()
        .frontier_query(Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(), 0)
        .unwrap();
    let probes = [
        Probe {
            source: 1,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 0,
        },
    ];
    let catalog = Catalog::new(query, &probes, &[true], HEADERS).unwrap();
    let mut scratch = [false, true];
    let check_limits = Limits { work: 0, ..LIMITS };
    let work = catalog.full_scan_reservation(check_limits).unwrap();
    let error = finish(catalog, &mut scratch, check_limits, work).unwrap_err();
    let SelectionError::Checker {
        index,
        error,
        usage,
    } = error
    else {
        panic!("reachable second attempt refuses");
    };
    assert_eq!(index, 1);
    assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
    assert_eq!((usage.attempts(), usage.reserved_work()), (2, 2));
    assert_eq!(scratch, [false, true]);
}

#[test]
fn checker_refusal_retains_partial_scratch_for_intentional_retry() {
    let mut closure = [false];
    let nodes = [Node::Atom(0), Node::Atom(1), Node::Or(0, 1)];
    let query = subject(
        &mut closure,
        &[false, false],
        Formula::new(2, &nodes, LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }];
    let catalog = Catalog::new(query, &probes, &[true, false], HEADERS).unwrap();
    let mut scratch = [false, true, false, true];
    let pointer = scratch.as_ptr();
    let error = catalog
        .search(Limits { work: 4, ..LIMITS }, 5)
        .step(&mut scratch)
        .unwrap_err();
    let SelectionError::Checker {
        index,
        error,
        usage,
    } = error
    else {
        panic!("checker work refusal");
    };
    assert_eq!(index, 0);
    assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
    assert_eq!((usage.attempts(), usage.reserved_work()), (1, 5));
    assert_eq!(scratch, [true, true, false, true]);

    let outcome = catalog
        .search(Limits { work: 8, ..LIMITS }, 9)
        .step(&mut scratch)
        .unwrap();
    let StepOutcome::Selected(selected) = outcome else {
        panic!("same-buffer retry");
    };
    assert_eq!(scratch.as_ptr(), pointer);
    assert_eq!(scratch, [true, false, true, true]);
    assert_eq!(selected.witness().work(), 8);
    scratch[..3].fill(false);
    assert_eq!(selected.witness().values(), &[true, false]);
    assert!(core::ptr::eq(selected.probe(), &raw const probes[0]));
}

#[test]
fn checker_preflight_error_keeps_its_reserved_attempt_and_preserves_scratch() {
    let mut closure = [false];
    let nodes = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &nodes, LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }];
    let catalog = Catalog::new(query, &probes, &[false], HEADERS).unwrap();
    let mut scratch = [true, false];
    let error = catalog
        .search(Limits { work: 0, ..LIMITS }, 1)
        .step(&mut scratch)
        .unwrap_err();
    let SelectionError::Checker {
        index,
        error,
        usage,
    } = error
    else {
        panic!("short storage");
    };
    assert_eq!(index, 0);
    assert_eq!(
        error,
        Error::Refused(Refusal::Storage {
            required: 3,
            available: 2
        })
    );
    assert_eq!((usage.attempts(), usage.reserved_work()), (1, 1));
    assert_eq!(scratch, [true, false]);
}

#[test]
fn reservation_overflow_precedes_any_checker_or_scratch_write() {
    let mut closure = [false];
    let query = subject(
        &mut closure,
        &[false],
        Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap(),
    );
    let probes = [Probe {
        source: 0,
        offset: 0,
    }];
    let catalog = Catalog::new(query, &probes, &[true], HEADERS).unwrap();
    let mut scratch = [false, true];
    let error = catalog
        .search(
            Limits {
                work: usize::MAX,
                ..LIMITS
            },
            usize::MAX,
        )
        .step(&mut scratch)
        .unwrap_err();
    let SelectionError::Refused { next, cause, usage } = error else {
        panic!("overflow refusal");
    };
    assert_eq!(next, 0);
    assert_eq!(cause, Refusal::Overflow);
    assert_eq!((usage.attempts(), usage.reserved_work()), (0, 0));
    assert_eq!(scratch, [false, true]);
}

#[test]
fn selection_retains_exact_catalog_subject_entry_and_profile() {
    let prefixes = [RowPrefix {
        end: 0,
        exhausted: false,
    }; 2];
    let valuation = [false, true];
    let mut closure = [false; 4];
    let nodes = [Node::Atom(0)];
    let query = Rows::new(&prefixes, &[], LIMITS)
        .unwrap()
        .reachability(&mut closure, LIMITS)
        .unwrap()
        .with_valuation(1, &valuation, LIMITS)
        .unwrap()
        .frontier_query(Formula::new(1, &nodes, LIMITS).unwrap(), 1)
        .unwrap();
    let profiles = [false, true, false];
    let probes = [
        Probe {
            source: 1,
            offset: 1,
        },
        Probe {
            source: 0,
            offset: 2,
        },
    ];
    let catalog = Catalog::new(query, &probes, &profiles, HEADERS).unwrap();
    let check_limits = Limits { work: 3, ..LIMITS };
    let work = catalog.full_scan_reservation(check_limits).unwrap();
    let outcome = catalog
        .search(check_limits, work)
        .step(&mut [false])
        .unwrap();
    let StepOutcome::Selected(selected) = outcome else {
        panic!("first entry");
    };
    assert_eq!(work, 8);
    assert_eq!((selected.index(), selected.usage().attempts()), (0, 1));
    assert_eq!(selected.usage().reserved_work(), 4);
    assert_eq!(catalog.admission_work(), 2);
    assert!(core::ptr::eq(
        selected.catalog().probes(),
        probes.as_slice()
    ));
    assert!(core::ptr::eq(
        selected.catalog().profiles(),
        profiles.as_slice()
    ));
    assert!(core::ptr::eq(selected.probe(), &raw const probes[0]));
    assert_eq!(selected.witness().source(), selected.probe().source);
    assert!(core::ptr::eq(
        selected.witness().values(),
        &raw const profiles[1..2]
    ));
    let retained = selected.witness().subject();
    assert_eq!(retained.query().world(), 1);
    assert!(core::ptr::eq(retained.query().formula().nodes(), &nodes));
    assert!(core::ptr::eq(
        retained.query().model().valuation(),
        &valuation
    ));
    assert!(core::ptr::eq(
        retained.observation().reachability().rows().prefixes(),
        &prefixes
    ));
}

proptest! {
    #[test]
    fn caller_order_and_budget_determine_the_first_available_witness(
        offered in prop::collection::vec(any::<bool>(), 0..16),
        work in 0_usize..90,
        initial in any::<bool>(),
    ) {
        let mut closure = [false];
        let query = subject(&mut closure, &[false], Formula::new(1, &[Node::Atom(0)], LIMITS).unwrap());
        let probes: Vec<_> = (0..offered.len()).map(|offset| Probe { source: 0, offset }).collect();
        let catalog = Catalog::new(query, &probes, &offered, HEADERS).unwrap();
        let check = Limits { work: 4, ..LIMITS };
        let maximum_attempts = work / 5;
        let first = offered.iter().position(|value| *value);
        for contents in [initial, !initial] {
            let mut scratch = [contents, true];
            let mut search = catalog.search(check, work);
            let result = loop {
                match search.step(&mut scratch) {
                    Ok(StepOutcome::Continue(next)) => {
                        let attempts = next.usage().attempts();
                        prop_assert!(attempts < offered.len());
                        prop_assert!(attempts <= maximum_attempts);
                        prop_assert!(offered[..attempts].iter().all(|value| !*value));
                        prop_assert_eq!(next.usage().reserved_work(), attempts * 5);
                        prop_assert_eq!(next.remaining_work(), work - attempts * 5);
                        prop_assert!(core::ptr::eq(next.catalog().probes(), probes.as_slice()));
                        prop_assert!(core::ptr::eq(next.catalog().profiles(), offered.as_slice()));
                        search = next;
                    }
                    completed => break completed,
                }
            };
            match result {
                Ok(StepOutcome::Selected(selected)) => {
                    prop_assert_eq!(Some(selected.index()), first);
                    prop_assert!(selected.index() < maximum_attempts);
                    prop_assert_eq!(selected.usage().attempts(), selected.index() + 1);
                    prop_assert_eq!(selected.usage().reserved_work(), (selected.index() + 1) * 5);
                    prop_assert!(core::ptr::eq(selected.probe(), &raw const probes[selected.index()]));
                }
                Ok(StepOutcome::NoMatch(usage)) => {
                    prop_assert!(first.is_none());
                    prop_assert!(offered.len() <= maximum_attempts);
                    prop_assert_eq!(usage.attempts(), offered.len());
                    prop_assert_eq!(usage.reserved_work(), offered.len() * 5);
                }
                Ok(StepOutcome::Continue(_)) => prop_assert!(false, "driver runs through all continuations"),
                Err(SelectionError::Refused { next, cause, usage }) => {
                    prop_assert_eq!(cause, Refusal::Budget(LimitKind::Work));
                    prop_assert_eq!(next, maximum_attempts);
                    prop_assert!(next < offered.len());
                    prop_assert!(first.is_none_or(|position| position >= next));
                    prop_assert_eq!(usage.attempts(), next);
                    prop_assert_eq!(usage.reserved_work(), next * 5);
                }
                Err(SelectionError::Checker { .. }) => prop_assert!(false, "four work units finish each check"),
            }
            prop_assert!(scratch[1]);
        }
    }
}
