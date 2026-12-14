use minerva::metis::{
    PetriArcSide, PetriAssembly, PetriAssemblyError as Error, PetriAssemblyLimits, PetriComponent,
    PetriEvent, PetriLimits, PetriNet, PetriSelectionError, PetriTransition,
};
use proptest::prelude::*;

const DIMENSIONS: PetriLimits = PetriLimits {
    places: 8,
    transitions: 8,
};
const LIMITS: PetriAssemblyLimits = PetriAssemblyLimits {
    components: 8,
    bindings: 32,
    weights: 128,
    net: DIMENSIONS,
};

fn net<'a>(initial: &'a [u64], rows: &'a [PetriTransition<'a>]) -> PetriNet<'a> {
    PetriNet::check(initial, rows, DIMENSIONS).unwrap()
}

fn error(result: Result<PetriAssembly, Error>) -> Error {
    result.unwrap_err()
}

#[test]
fn joint_consumers_cannot_duplicate_a_shared_token() {
    let rows = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let local = net(&[1], &rows);
    let parts = [PetriComponent {
        net: local,
        places: &[0],
    }; 2];
    let events = [PetriEvent {
        actions: &[Some(0), Some(0)],
    }];
    let assembled = PetriAssembly::assemble(&parts, &events, 1, LIMITS).unwrap();
    assert_eq!(assembled.initial(), &[1]);
    let table = assembled.transitions().unwrap();
    assert_eq!(table[0].pre, &[2]);
    let joint = net(assembled.initial(), &table);
    let mut execution = joint.start(17, 4).unwrap();
    assert!(matches!(
        execution.prepare(0),
        Err(PetriSelectionError::Disabled)
    ));
    assert_eq!(execution.marking(), &[1]);
    assert_eq!(*execution.local(), 17);
    assert_eq!(execution.remaining(), 4);
}

#[test]
fn synchronized_event_spends_one_firing_and_the_total_demand() {
    let rows = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let local = net(&[2], &rows);
    let parts = [PetriComponent {
        net: local,
        places: &[0],
    }; 2];
    let events = [PetriEvent {
        actions: &[Some(0), Some(0)],
    }];
    let assembled = PetriAssembly::assemble(&parts, &events, 1, LIMITS).unwrap();
    let table = assembled.transitions().unwrap();
    let joint = net(assembled.initial(), &table);
    let mut execution = joint.start(17, 4).unwrap();
    let old = execution
        .prepare(0)
        .unwrap()
        .apply(|marking, local, action| {
            assert_eq!(marking, &[2]);
            assert_eq!(*local, 17);
            assert_eq!(action, 0);
            Ok::<_, ()>(18)
        })
        .unwrap();
    assert_eq!(old, 17);
    assert_eq!(execution.marking(), &[0]);
    assert_eq!(*execution.local(), 18);
    assert_eq!(execution.remaining(), 3);
}

#[test]
fn outputs_do_not_fund_inputs_in_the_same_event() {
    let producer = [PetriTransition {
        pre: &[0],
        post: &[1],
    }];
    let consumer = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let parts = [
        PetriComponent {
            net: net(&[0], &producer),
            places: &[0],
        },
        PetriComponent {
            net: net(&[0], &consumer),
            places: &[0],
        },
    ];
    let events = [PetriEvent {
        actions: &[Some(0), Some(0)],
    }];
    let assembled = PetriAssembly::assemble(&parts, &events, 1, LIMITS).unwrap();
    let table = assembled.transitions().unwrap();
    assert_eq!(table[0].pre, &[1]);
    assert_eq!(table[0].post, &[1]);
    let joint = net(assembled.initial(), &table);
    assert!(matches!(
        joint.start((), 1).unwrap().prepare(0),
        Err(PetriSelectionError::Disabled)
    ));
}

#[test]
fn independent_events_communicate_through_one_shared_place() {
    let grant = [PetriTransition {
        pre: &[1, 0],
        post: &[0, 1],
    }];
    let consume = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let parts = [
        PetriComponent {
            net: net(&[1, 0], &grant),
            places: &[1, 0],
        },
        PetriComponent {
            net: net(&[0], &consume),
            places: &[0],
        },
    ];
    let events = [
        PetriEvent {
            actions: &[None, Some(0)],
        },
        PetriEvent {
            actions: &[Some(0), None],
        },
    ];
    let assembled = PetriAssembly::assemble(&parts, &events, 2, LIMITS).unwrap();
    assert_eq!(assembled.initial(), &[0, 1]);
    let table = assembled.transitions().unwrap();
    let joint = net(assembled.initial(), &table);
    let mut execution = joint.start((), 2).unwrap();
    assert!(matches!(
        execution.prepare(0),
        Err(PetriSelectionError::Disabled)
    ));
    execution
        .prepare(1)
        .unwrap()
        .apply(|_, _, _| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(execution.marking(), &[1, 0]);
    execution
        .prepare(0)
        .unwrap()
        .apply(|_, _, _| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(execution.marking(), &[0, 0]);
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn initial_overlap_requires_equality() {
    let parts = [
        PetriComponent {
            net: net(&[1], &[]),
            places: &[0],
        },
        PetriComponent {
            net: net(&[2], &[]),
            places: &[0],
        },
    ];
    assert_eq!(
        error(PetriAssembly::assemble(&parts, &[], 1, LIMITS)),
        Error::Initial { place: 0 }
    );
}

#[test]
fn maps_are_total_injective_and_cover_the_global_places() {
    let local = net(&[1, 1], &[]);
    for (places, expected) in [
        (&[0][..], Error::PlaceMap { component: 0 }),
        (
            &[0, 2][..],
            Error::Place {
                component: 0,
                local: 1,
            },
        ),
        (
            &[0, 0][..],
            Error::DuplicatePlace {
                component: 0,
                place: 0,
            },
        ),
    ] {
        let parts = [PetriComponent { net: local, places }];
        assert_eq!(
            error(PetriAssembly::assemble(&parts, &[], 2, LIMITS)),
            expected
        );
    }
    let parts = [PetriComponent {
        net: net(&[1], &[]),
        places: &[1],
    }];
    assert_eq!(
        error(PetriAssembly::assemble(&parts, &[], 2, LIMITS)),
        Error::UnboundPlace { place: 0 }
    );
}

#[test]
fn selections_are_explicit_and_checked() {
    let rows = [PetriTransition {
        pre: &[0],
        post: &[0],
    }];
    let parts = [PetriComponent {
        net: net(&[0], &rows),
        places: &[0],
    }];
    for (actions, expected) in [
        (&[][..], Error::SelectionWidth { event: 0 }),
        (&[None][..], Error::EmptyEvent { event: 0 }),
        (
            &[Some(1)][..],
            Error::Action {
                event: 0,
                component: 0,
            },
        ),
    ] {
        let events = [PetriEvent { actions }];
        assert_eq!(
            error(PetriAssembly::assemble(&parts, &events, 1, LIMITS)),
            expected
        );
    }
}

#[test]
fn pre_and_post_overflow_are_independent_and_checked() {
    for (pre, post, side) in [
        (u64::MAX, 0, PetriArcSide::Pre),
        (0, u64::MAX, PetriArcSide::Post),
    ] {
        let pre_row = [pre];
        let post_row = [post];
        let huge = [PetriTransition {
            pre: &pre_row,
            post: &post_row,
        }];
        let small = [PetriTransition {
            pre: &[1],
            post: &[1],
        }];
        let parts = [
            PetriComponent {
                net: net(&[0], &huge),
                places: &[0],
            },
            PetriComponent {
                net: net(&[0], &small),
                places: &[0],
            },
        ];
        let events = [PetriEvent {
            actions: &[Some(0), Some(0)],
        }];
        assert_eq!(
            error(PetriAssembly::assemble(&parts, &events, 1, LIMITS)),
            Error::WeightOverflow {
                event: 0,
                place: 0,
                side
            }
        );
    }
}

#[test]
fn zero_width_actions_and_empty_assemblies_are_valid() {
    let empty = PetriAssembly::assemble(&[], &[], 0, LIMITS).unwrap();
    assert!(empty.initial().is_empty());
    assert!(empty.transitions().unwrap().is_empty());
    let rows = [PetriTransition {
        pre: &[],
        post: &[],
    }];
    let parts = [PetriComponent {
        net: net(&[], &rows),
        places: &[],
    }];
    let events = [PetriEvent {
        actions: &[Some(0)],
    }; 2];
    let assembled = PetriAssembly::assemble(&parts, &events, 0, LIMITS).unwrap();
    let table = assembled.transitions().unwrap();
    assert_eq!(table.len(), 2);
    assert!(
        table
            .iter()
            .all(|row| row.pre.is_empty() && row.post.is_empty())
    );
    let joint = net(assembled.initial(), &table);
    let mut execution = joint.start((), 1).unwrap();
    execution
        .prepare(1)
        .unwrap()
        .apply(|_, _, _| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn maximum_weight_is_admitted_without_saturation() {
    let rows = [PetriTransition {
        pre: &[u64::MAX],
        post: &[u64::MAX],
    }];
    let parts = [PetriComponent {
        net: net(&[u64::MAX], &rows),
        places: &[0],
    }];
    let events = [PetriEvent {
        actions: &[Some(0)],
    }];
    let assembled = PetriAssembly::assemble(&parts, &events, 1, LIMITS).unwrap();
    let table = assembled.transitions().unwrap();
    assert_eq!(table[0].pre, &[u64::MAX]);
    assert_eq!(table[0].post, &[u64::MAX]);
    let joint = net(assembled.initial(), &table);
    let mut execution = joint.start((), 1).unwrap();
    execution
        .prepare(0)
        .unwrap()
        .apply(|_, _, _| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(execution.marking(), &[u64::MAX]);
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn construction_limits_precede_allocation() {
    let parts = [PetriComponent {
        net: net(&[0], &[]),
        places: &[0],
    }];
    assert_eq!(
        error(PetriAssembly::assemble(
            &parts,
            &[],
            1,
            PetriAssemblyLimits {
                components: 0,
                ..LIMITS
            }
        )),
        Error::Components
    );
    assert_eq!(
        error(PetriAssembly::assemble(
            &parts,
            &[],
            1,
            PetriAssemblyLimits {
                bindings: 0,
                ..LIMITS
            }
        )),
        Error::Bindings
    );
    assert_eq!(
        error(PetriAssembly::assemble(&parts, &[], 9, LIMITS)),
        Error::Places
    );
    let events = [PetriEvent { actions: &[] }];
    assert_eq!(
        error(PetriAssembly::assemble(
            &[],
            &events,
            1,
            PetriAssemblyLimits {
                weights: 1,
                ..LIMITS
            }
        )),
        Error::Weights
    );
    assert_eq!(
        error(PetriAssembly::assemble(
            &[],
            &events,
            0,
            PetriAssemblyLimits {
                net: PetriLimits {
                    places: 0,
                    transitions: 0
                },
                ..LIMITS
            }
        )),
        Error::Transitions
    );
    let limits = PetriAssemblyLimits {
        weights: usize::MAX,
        net: PetriLimits {
            places: usize::MAX,
            transitions: 1,
        },
        ..LIMITS
    };
    assert_eq!(
        error(PetriAssembly::assemble(&[], &events, usize::MAX, limits)),
        Error::SizeOverflow
    );
}

#[test]
fn selection_validation_precedes_initial_agreement() {
    let rows = [PetriTransition {
        pre: &[0],
        post: &[0],
    }];
    let parts = [
        PetriComponent {
            net: net(&[1], &rows),
            places: &[0],
        },
        PetriComponent {
            net: net(&[2], &rows),
            places: &[0],
        },
    ];
    let events = [PetriEvent {
        actions: &[Some(0), Some(1)],
    }];
    assert_eq!(
        error(PetriAssembly::assemble(&parts, &events, 1, LIMITS)),
        Error::Action {
            event: 0,
            component: 1
        }
    );
}

#[test]
fn overflow_preserves_event_component_place_and_side_order() {
    let huge = [PetriTransition {
        pre: &[u64::MAX, u64::MAX],
        post: &[u64::MAX, u64::MAX],
    }];
    let small = [PetriTransition {
        pre: &[1, 1],
        post: &[1, 1],
    }];
    let parts = [
        PetriComponent {
            net: net(&[0, 0], &huge),
            places: &[0, 1],
        },
        PetriComponent {
            net: net(&[0, 0], &small),
            places: &[1, 0],
        },
    ];
    let events = [
        PetriEvent {
            actions: &[Some(0), None],
        },
        PetriEvent {
            actions: &[Some(0), Some(0)],
        },
    ];
    // Both columns and both sides would overflow. Report the first event and
    // the first contributing local place, with input overflow checked first.
    assert_eq!(
        error(PetriAssembly::assemble(&parts, &events, 2, LIMITS)),
        Error::WeightOverflow {
            event: 1,
            place: 1,
            side: PetriArcSide::Pre
        }
    );
}

proptest! {
    #[test]
    fn assembled_execution_matches_joint_weighted_firing(
        initial in 0_u64..50, pre_a in 0_u64..16, pre_b in 0_u64..16,
        post_a in 0_u64..16, post_b in 0_u64..16,
    ) {
        let marking = [initial];
        let a_pre = [pre_a]; let a_post = [post_a];
        let b_pre = [pre_b]; let b_post = [post_b];
        let a = [PetriTransition { pre: &a_pre, post: &a_post }];
        let b = [PetriTransition { pre: &b_pre, post: &b_post }];
        let parts = [
            PetriComponent { net: net(&marking, &a), places: &[0] },
            PetriComponent { net: net(&marking, &b), places: &[0] },
        ];
        let events = [PetriEvent { actions: &[Some(0), Some(0)] }];
        let assembly = PetriAssembly::assemble(&parts, &events, 1, LIMITS).unwrap();
        let table = assembly.transitions().unwrap();
        let compiled = net(assembly.initial(), &table);
        let mut execution = compiled.start((), 1).unwrap();
        if pre_a + pre_b <= initial {
            execution.prepare(0).unwrap().apply(|_, _, _| Ok::<_, ()>(())).unwrap();
            prop_assert_eq!(execution.marking(), &[initial - pre_a - pre_b + post_a + post_b]);
            prop_assert_eq!(execution.remaining(), 0);
        } else {
            let disabled = matches!(execution.prepare(0), Err(PetriSelectionError::Disabled));
            prop_assert!(disabled);
            prop_assert_eq!(execution.marking(), &[initial]);
            prop_assert_eq!(execution.remaining(), 1);
        }
    }
}
