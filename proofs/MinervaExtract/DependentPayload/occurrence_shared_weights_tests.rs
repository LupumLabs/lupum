use super::*;
use crate::{
    Address, Capture, Decl, Layout, Plan, PlanKind, Route, RouteKind, SiteTag, Source, Tag, Term,
    admit, initialize_scratch, select, shared_seed,
};

fn seed() -> shared_seed::Seed {
    shared_seed::Seed {
        root: shared_seed::Tri::Two,
        ordinal: shared_seed::Ordinal {
            descriptor: shared_seed::Tri::Two,
            child: 3,
        },
    }
}

fn source(level: Level) -> Source {
    Source {
        scope: 19,
        seed: seed(),
        levels: vec![level],
        plans: vec![
            Plan {
                level: 0,
                kind: PlanKind::Call {
                    menu: crate::Menu::Original,
                    routes: vec![0],
                },
            },
            Plan {
                level: 1,
                kind: PlanKind::Done,
            },
        ],
        routes: vec![Route {
            owner_call: 0,
            kind: RouteKind::Closed(1),
        }],
        root_plan: 0,
    }
}

fn shared_level() -> Level {
    Level {
        declaration: Decl::OrdinalRoot,
        emissions: vec![Term::OrdinalZero],
        nodes: vec![
            Node::Emit {
                release: 0,
                slot: 0,
            },
            Node::Choice { left: 0, right: 0 },
            Node::Gate {
                release: 3,
                child: 1,
            },
            Node::Empty,
            Node::Captured {
                entries: vec![0, 1, 0, 2],
            },
            Node::Choice { left: 4, right: 3 },
            Node::Choice { left: 5, right: 3 },
        ],
        captures: vec![
            Capture {
                release: 0,
                child: 2,
            },
            Capture {
                release: 7,
                child: 0,
            },
            Capture {
                release: 0,
                child: 3,
            },
        ],
        base: 6,
    }
}

fn checked(raw: Source) -> CheckedSource {
    admit(raw, 1_000_000)
        .expect("all actual stored records admit")
        .checked
}

fn accounted(work: WeightWork, remaining: usize, allowance: usize) {
    assert_eq!(work.spent + remaining, allowance);
    assert_eq!(
        work.spent,
        work.nodes + work.captures + work.reads + work.additions + work.writes
    );
}

#[test]
fn shared_uses_capture_positions_empty_children_and_thresholds() {
    let raw = source(shared_level());
    let checked = checked(raw);
    for (mode, expected) in [
        (CountMode::Full, 5),
        (CountMode::At(0), 0),
        (CountMode::At(2), 0),
        (CountMode::At(3), 4),
        (CountMode::At(6), 4),
        (CountMode::At(7), 5),
        (CountMode::At(usize::MAX), 5),
    ] {
        let index = build_local(&checked, 0, mode, vec![usize::MAX; 10], 1000).unwrap();
        assert_eq!(total(&index), expected);
        let (level, actual_mode, committed, work, remaining) = details(&index);
        assert_eq!((level, actual_mode, committed), (0, mode, 7));
        assert_eq!((work.nodes, work.captures, work.writes), (7, 4, 7));
        assert_eq!(weight_at(&index, 3), Some(0));
        assert_eq!(weight_at(&index, 7), None);
        assert_eq!(&index.cells[7..], &[usize::MAX; 3]);
        accounted(work, remaining, 1000);
    }
}

#[test]
fn every_fuel_prefix_returns_owned_cells_and_can_retry_stale_storage() {
    let checked = checked(source(shared_level()));
    let complete = build_local(&checked, 0, CountMode::Full, vec![91; 7], 1000).unwrap();
    let required = complete.work.spent;
    for allowance in 0..required {
        let buffer = vec![91; 7];
        let backing = buffer.as_ptr();
        let refused = build_local(&checked, 0, CountMode::Full, buffer, allowance).unwrap_err();
        assert_eq!(refused.error, WeightError::Resource);
        assert_eq!(refused.remaining, 0);
        assert_eq!(refused.cells.as_ptr(), backing);
        assert_eq!(
            &refused.cells[..refused.committed],
            &complete.cells[..refused.committed]
        );
        assert!(
            refused.cells[refused.committed..]
                .iter()
                .all(|value| *value == 91)
        );
        accounted(refused.work, refused.remaining, allowance);
        let retried = build_local(&checked, 0, CountMode::Full, refused.cells, required).unwrap();
        assert_eq!((total(&retried), retried.remaining), (5, 0));
        assert_eq!(retried.cells.as_ptr(), backing);
    }
}

#[test]
fn exact_overflow_and_resource_precedence_never_publish_saturation() {
    let mut level = shared_level();
    level.nodes = vec![Node::Emit {
        release: 1,
        slot: 0,
    }];
    level.captures.clear();
    for _ in 0..usize::BITS {
        let prior = level.nodes.len() - 1;
        level.nodes.push(Node::Choice {
            left: prior,
            right: prior,
        });
    }
    let doubled = level.nodes.len() - 1;
    let empty = level.nodes.len();
    level.nodes.push(Node::Empty);
    level.nodes.push(Node::Choice {
        left: doubled,
        right: empty,
    });
    level.base = level.nodes.len();
    level.nodes.push(Node::Choice {
        left: level.base - 1,
        right: empty,
    });
    let count = level.nodes.len();
    let checked = checked(source(level));
    let refused = build_local(&checked, 0, CountMode::Full, vec![91; count], 10_000).unwrap_err();
    assert_eq!(refused.error, WeightError::Overflow);
    assert_eq!(refused.committed, usize::BITS as usize);
    assert_eq!(refused.cells[refused.committed - 1], 1 << (usize::BITS - 1));
    assert_eq!(refused.cells[refused.committed], 91);
    accounted(refused.work, refused.remaining, 10_000);
    let at_last_add = refused.work.spent;
    let earlier =
        build_local(&checked, 0, CountMode::Full, refused.cells, at_last_add - 1).unwrap_err();
    assert_eq!(
        (earlier.error, earlier.remaining),
        (WeightError::Resource, 0)
    );
    let exact = build_local(&checked, 0, CountMode::Full, earlier.cells, at_last_add).unwrap_err();
    assert_eq!((exact.error, exact.remaining), (WeightError::Overflow, 0));
    let masked = build_local(&checked, 0, CountMode::At(0), exact.cells, 10_000).unwrap();
    assert_eq!(total(&masked), 0);
}

#[test]
fn exact_admitted_source_borrow_is_not_a_scope_or_payload_key() {
    let raw = source(shared_level());
    let first = checked(raw.clone());
    let second = checked(raw);
    let index = build_local(&first, 0, CountMode::Full, vec![0; 7], 1000).unwrap();
    assert!(std::ptr::eq(retained_source(&index), &first));
    assert!(!std::ptr::eq(retained_source(&index), &second));
    assert_eq!(crate::raw_source(&first), crate::raw_source(&second));
}

#[test]
fn validation_keeps_invalid_unused_records_and_count_refusal_order() {
    let mut invalid = source(shared_level());
    invalid.levels[0].captures.push(Capture {
        release: 0,
        child: usize::MAX,
    });
    assert!(matches!(
        admit(invalid, 10_000).unwrap_err().error,
        crate::AdmissionError::Capture {
            level: 0,
            capture: 3
        }
    ));
    let mut invalid = source(shared_level());
    invalid.levels[0]
        .emissions
        .push(Term::OrdinalField { level: 99 });
    invalid.plans[0].kind = PlanKind::Call {
        menu: crate::Menu::Original,
        routes: vec![0, 0],
    };
    assert!(matches!(
        admit(invalid, 10_000).unwrap_err().error,
        crate::AdmissionError::Term { level: 0, slot: 1 }
    ));
    let checked = checked(source(shared_level()));
    let no_fuel = build_local(&checked, 99, CountMode::Full, vec![], 0).unwrap_err();
    assert_eq!(no_fuel.error, WeightError::Resource);
    let no_level = build_local(&checked, 99, CountMode::Full, vec![], 1).unwrap_err();
    assert_eq!(no_level.error, WeightError::Level);
    let no_cells = build_local(&checked, 0, CountMode::Full, vec![0; 6], 1).unwrap_err();
    assert_eq!(no_cells.error, WeightError::Capacity);
    assert_eq!((no_cells.committed, no_cells.remaining), (0, 0));
}

#[test]
fn all_empty_local_row_publishes_exact_zero() {
    let mut level = shared_level();
    level.nodes = vec![
        Node::Empty,
        Node::Choice { left: 0, right: 0 },
        Node::Choice { left: 1, right: 0 },
    ];
    level.captures.clear();
    level.base = 2;
    let checked = checked(source(level));
    for mode in [CountMode::Full, CountMode::At(0)] {
        let index = build_local(&checked, 0, mode, vec![91; 3], 100).unwrap();
        assert_eq!(total(&index), 0);
        assert_eq!(
            (0..3)
                .map(|node| weight_at(&index, node))
                .collect::<Vec<_>>(),
            vec![Some(0); 3]
        );
    }
}

#[test]
fn valid_nodes_after_the_root_are_built_even_when_unused_or_empty() {
    let mut level = shared_level();
    level.nodes.push(Node::Choice { left: 0, right: 0 });
    level.nodes.push(Node::Captured { entries: vec![] });
    let checked = checked(source(level));
    let index = build_local(&checked, 0, CountMode::Full, vec![91; 9], 1000).unwrap();
    assert_eq!(total(&index), 5);
    assert_eq!(
        (weight_at(&index, 7), weight_at(&index, 8)),
        (Some(2), Some(0))
    );
    assert_eq!(
        (index.committed, index.work.nodes, index.work.writes),
        (9, 9, 9)
    );

    let mut level = shared_level();
    let mut prior = 0;
    for _ in 0..usize::BITS {
        level.nodes.push(Node::Choice {
            left: prior,
            right: prior,
        });
        prior = level.nodes.len() - 1;
    }
    let count = level.nodes.len();
    let checked = crate::admit(source(level), 10_000).unwrap().checked;
    let refused = build_local(&checked, 0, CountMode::Full, vec![91; count], 10_000).unwrap_err();
    assert_eq!(refused.error, WeightError::Overflow);
    assert!(refused.committed > 7);
    assert_eq!(refused.cells[6], 5);
}

#[test]
fn opposite_actual_menu_order_has_equal_counts_and_distinct_first_packets() {
    let mut first_packets = vec![];
    for menu in [crate::Menu::Original, crate::Menu::SwapCapturedPair] {
        let root = Level {
            declaration: Decl::OrdinalRoot,
            emissions: vec![Term::OrdinalZero],
            nodes: vec![
                Node::Emit {
                    release: 0,
                    slot: 0,
                },
                Node::Empty,
                Node::Choice { left: 0, right: 1 },
                Node::Choice { left: 2, right: 1 },
            ],
            captures: vec![],
            base: 3,
        };
        let mut raw = source(root);
        raw.levels.push(Level {
            declaration: Decl::OrdinalRoot,
            emissions: vec![Term::OrdinalZero, Term::OrdinalLast],
            nodes: vec![
                Node::Emit {
                    release: 7,
                    slot: 0,
                },
                Node::Emit {
                    release: 0,
                    slot: 1,
                },
                Node::Captured {
                    entries: vec![0, 1],
                },
            ],
            captures: vec![
                Capture {
                    release: 0,
                    child: 0,
                },
                Capture {
                    release: 0,
                    child: 1,
                },
            ],
            base: 2,
        });
        raw.plans[1].kind = PlanKind::Call {
            menu,
            routes: vec![1, 1],
        };
        raw.plans.push(Plan {
            level: 2,
            kind: PlanKind::Done,
        });
        raw.routes.push(Route {
            owner_call: 1,
            kind: RouteKind::Closed(2),
        });
        let checked = checked(raw);
        let full = build_local(&checked, 1, CountMode::Full, vec![0; 3], 100).unwrap();
        let active = build_local(&checked, 1, CountMode::At(0), vec![0; 3], 100).unwrap();
        assert_eq!((total(&full), total(&active)), (2, 1));
        let (scratch, _) = initialize_scratch(2, 10, 100).unwrap();
        let address = Address {
            scope: 19,
            cut: 2,
            tags: vec![
                Tag::Site(SiteTag::Left),
                Tag::Site(SiteTag::Left),
                Tag::Site(SiteTag::Emit),
                Tag::Site(SiteTag::Capture(0)),
                Tag::Site(SiteTag::Emit),
                Tag::Stop,
            ],
        };
        let run = select(&checked, Layout::Source, &address, scratch, 1000).unwrap();
        first_packets.push(
            crate::frame(&crate::view(&run, Layout::Source), 1)
                .unwrap()
                .packet,
        );
        assert_eq!(crate::run_sizes(&run), (2, 5));
    }
    assert_ne!(first_packets[0], first_packets[1]);
}
