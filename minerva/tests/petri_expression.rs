use minerva::metis::{
    PetriActionRef as Ref, PetriArcSide, PetriAssembly, PetriAssemblyError, PetriAssemblyLimits,
    PetriComponent, PetriEvent, PetriExpression as Expr, PetriExpressionBound as Bound,
    PetriExpressionError as Error, PetriExpressionLimits as Limits, PetriLimits, PetriLink as Link,
    PetriNamedComponent as Component, PetriNamedEvent as Event, PetriNet, PetriPort as Port,
    PetriScope as Scope, PetriSelectionError, PetriTransition as Row,
};
use proptest::prelude::*;

const LIMITS: Limits = Limits {
    scopes: 8,
    actions: 16,
    selections: 64,
    name_bytes: 1024,
    assembly: PetriAssemblyLimits {
        components: 8,
        bindings: 32,
        weights: 128,
        net: PetriLimits {
            places: 8,
            transitions: 8,
        },
    },
};
const LINKS: &[Link<'_>] = &[Link {
    name: "wire",
    sort: 7,
}];
const ROOT: &[Scope<'_>] = &[Scope {
    parent: None,
    links: LINKS,
}];
const PORTS: &[Port<'_>] = &[Port {
    link: "wire",
    sort: 7,
}];
const TAKE: &[Row<'_>] = &[Row {
    pre: &[1],
    post: &[0],
}];
const ONE_EVENT: &[Event<'_>] = &[Event {
    name: "step",
    actions: &[Ref {
        component: "one",
        action: "take",
    }],
}];

fn net<'a>(initial: &'a [u64], rows: &'a [Row<'a>]) -> PetriNet<'a> {
    PetriNet::check(initial, rows, LIMITS.assembly.net).unwrap()
}
fn one() -> Component<'static> {
    Component {
        name: "one",
        scope: 0,
        net: net(&[1], TAKE),
        ports: PORTS,
        actions: &["take"],
    }
}
fn refused(source: Expr<'_>) -> Error {
    source.compile(LIMITS).unwrap_err()
}

#[test]
fn private_sender_receiver_uses_one_resource_and_actual_named_events() {
    let scopes = [
        Scope {
            parent: None,
            links: &[],
        },
        Scope {
            parent: Some(0),
            links: LINKS,
        },
    ];
    let parts = [
        Component {
            name: "sender",
            scope: 1,
            net: net(
                &[0],
                &[Row {
                    pre: &[0],
                    post: &[1],
                }],
            ),
            ports: PORTS,
            actions: &["send"],
        },
        Component {
            name: "receiver",
            scope: 1,
            net: net(&[0], TAKE),
            ports: PORTS,
            actions: &["take"],
        },
    ];
    let events = [
        Event {
            name: "deliver",
            actions: &[Ref {
                component: "sender",
                action: "send",
            }],
        },
        Event {
            name: "receive",
            actions: &[Ref {
                component: "receiver",
                action: "take",
            }],
        },
        Event {
            name: "joint",
            actions: &[
                Ref {
                    component: "receiver",
                    action: "take",
                },
                Ref {
                    component: "sender",
                    action: "send",
                },
            ],
        },
    ];
    let compiled = Expr {
        scopes: &scopes,
        components: &parts,
        events: &events,
    }
    .compile(LIMITS)
    .unwrap();
    assert!(compiled.exports().is_empty());
    assert_eq!(compiled.exported_place("wire"), None);
    assert_eq!(compiled.component_index("receiver"), Some(1));
    assert_eq!(compiled.component_places(0), Some(&[0][..]));
    assert_eq!(compiled.component_places(1), Some(&[0][..]));
    assert_eq!(compiled.selected_actions(2), Some(&[Some(0), Some(0)][..]));
    assert_eq!(compiled.event_name(1), Some("receive"));
    let rows = compiled.assembly().transitions().unwrap();
    let mut execution = net(compiled.assembly().initial(), &rows)
        .start(0, 3)
        .unwrap();
    assert!(matches!(
        execution.prepare(compiled.event_index("joint").unwrap()),
        Err(PetriSelectionError::Disabled)
    ));
    for name in ["deliver", "receive"] {
        execution
            .prepare(compiled.event_index(name).unwrap())
            .unwrap()
            .apply(|_, value, _| Ok::<_, core::convert::Infallible>(value + 1))
            .unwrap();
    }
    assert_eq!(execution.marking(), &[0]);
    assert_eq!(execution.remaining(), 1);
    assert_eq!(*execution.local(), 2);
}

#[test]
fn sibling_private_names_do_not_connect() {
    let scopes = [
        Scope {
            parent: None,
            links: &[],
        },
        Scope {
            parent: Some(0),
            links: LINKS,
        },
        Scope {
            parent: Some(0),
            links: LINKS,
        },
    ];
    let parts = [
        Component { scope: 1, ..one() },
        Component {
            name: "two",
            scope: 2,
            ..one()
        },
    ];
    let compiled = Expr {
        scopes: &scopes,
        components: &parts,
        events: ONE_EVENT,
    }
    .compile(LIMITS)
    .unwrap();
    assert_eq!(compiled.assembly().initial(), &[1, 1]);
    assert_eq!(compiled.component_places(0), Some(&[0][..]));
    assert_eq!(compiled.component_places(1), Some(&[1][..]));
    let rows = compiled.assembly().transitions().unwrap();
    let mut execution = net(compiled.assembly().initial(), &rows)
        .start((), 1)
        .unwrap();
    execution
        .prepare(0)
        .unwrap()
        .apply(|_, _, _| Ok::<_, core::convert::Infallible>(()))
        .unwrap();
    assert_eq!(execution.marking(), &[0, 1]);
}

#[test]
fn nearest_scope_shadows_even_when_its_sort_is_wrong() {
    let scopes = [
        ROOT[0],
        Scope {
            parent: Some(0),
            links: &[Link {
                name: "wire",
                sort: 9,
            }],
        },
        Scope {
            parent: Some(1),
            links: &[],
        },
    ];
    let mut parts = [
        one(),
        Component {
            name: "two",
            scope: 2,
            ..one()
        },
    ];
    assert_eq!(
        refused(Expr {
            scopes: &scopes,
            components: &parts,
            events: ONE_EVENT
        }),
        Error::Sort(1, 0)
    );
    parts[1].ports = &[Port {
        link: "wire",
        sort: 9,
    }];
    let compiled = Expr {
        scopes: &scopes,
        components: &parts,
        events: ONE_EVENT,
    }
    .compile(LIMITS)
    .unwrap();
    assert_eq!(compiled.exported_place("wire"), Some(0));
    assert_eq!(compiled.component_places(1), Some(&[1][..]));
}

#[test]
fn private_links_are_inaccessible_to_ancestors_and_siblings() {
    let scopes = [
        Scope {
            parent: None,
            links: &[],
        },
        Scope {
            parent: Some(0),
            links: LINKS,
        },
        Scope {
            parent: Some(0),
            links: &[],
        },
    ];
    for scope in [0, 2] {
        let parts = [Component { scope, ..one() }];
        assert_eq!(
            refused(Expr {
                scopes: &scopes,
                components: &parts,
                events: ONE_EVENT
            }),
            Error::MissingLink(0, 0)
        );
    }
}

#[test]
fn scope_tree_is_checked_before_name_resolution() {
    for (scopes, expected) in [
        (&[][..], 0),
        (
            &[Scope {
                parent: Some(0),
                links: LINKS,
            }][..],
            0,
        ),
        (
            &[
                ROOT[0],
                Scope {
                    parent: None,
                    links: &[],
                },
            ][..],
            1,
        ),
        (
            &[
                ROOT[0],
                Scope {
                    parent: Some(1),
                    links: &[],
                },
            ][..],
            1,
        ),
        (
            &[
                ROOT[0],
                Scope {
                    parent: Some(99),
                    links: &[],
                },
            ][..],
            1,
        ),
    ] {
        assert_eq!(
            refused(Expr {
                scopes,
                components: &[one()],
                events: ONE_EVENT
            }),
            Error::Scope(expected)
        );
    }
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[Component { scope: 9, ..one() }],
            events: ONE_EVENT
        }),
        Error::Scope(9)
    );
}

#[test]
fn duplicate_names_and_aliases_are_rejected_in_their_own_domains() {
    let links = [LINKS[0], LINKS[0]];
    assert_eq!(
        refused(Expr {
            scopes: &[Scope {
                parent: None,
                links: &links
            }],
            components: &[one()],
            events: ONE_EVENT
        }),
        Error::DuplicateLink(0, 1)
    );
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[one(), one()],
            events: ONE_EVENT
        }),
        Error::ComponentName(1)
    );
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[one()],
            events: &[ONE_EVENT[0], ONE_EVENT[0]]
        }),
        Error::EventName(1)
    );
    let repeated_rows = [TAKE[0], TAKE[0]];
    let two_actions = [Component {
        net: net(&[1], &repeated_rows),
        actions: &["take", "take"],
        ..one()
    }];
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &two_actions,
            events: ONE_EVENT
        }),
        Error::ActionName(0, 1)
    );
    let aliased = [Component {
        net: net(&[1, 1], &[]),
        ports: &[PORTS[0], PORTS[0]],
        actions: &[],
        ..one()
    }];
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &aliased,
            events: &[]
        }),
        Error::AliasedPorts(0, 1)
    );
}

#[test]
fn interface_widths_and_event_references_are_checked() {
    let parts = [one()];
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[Component {
                ports: &[],
                ..one()
            }],
            events: ONE_EVENT
        }),
        Error::PortWidth(0)
    );
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[Component {
                actions: &[],
                ..one()
            }],
            events: ONE_EVENT
        }),
        Error::ActionWidth(0)
    );
    for (actions, expected) in [
        (&[][..], Error::EmptyEvent(0)),
        (
            &[Ref {
                component: "absent",
                action: "take",
            }][..],
            Error::MissingComponent(0, 0),
        ),
        (
            &[Ref {
                component: "one",
                action: "absent",
            }][..],
            Error::MissingAction(0, 0),
        ),
        (
            &[
                Ref {
                    component: "one",
                    action: "take",
                },
                Ref {
                    component: "one",
                    action: "take",
                },
            ][..],
            Error::RepeatedComponent(0, 1),
        ),
    ] {
        assert_eq!(
            refused(Expr {
                scopes: ROOT,
                components: &parts,
                events: &[Event {
                    name: "event",
                    actions
                }]
            }),
            expected
        );
    }
}

#[test]
fn assembly_errors_remain_visible_after_symbolic_validation() {
    let parts = [
        one(),
        Component {
            name: "two",
            net: net(&[2], TAKE),
            ..one()
        },
    ];
    let source = Expr {
        scopes: ROOT,
        components: &parts,
        events: ONE_EVENT,
    };
    assert_eq!(
        refused(source),
        Error::Assembly(PetriAssemblyError::Initial { place: 0 })
    );
    let bad = [Event {
        name: "bad",
        actions: &[Ref {
            component: "one",
            action: "absent",
        }],
    }];
    assert_eq!(
        refused(Expr {
            events: &bad,
            ..source
        }),
        Error::MissingAction(0, 0)
    );
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &[],
            events: &[]
        }),
        Error::Assembly(PetriAssemblyError::UnboundPlace { place: 0 })
    );
    let overflow = [
        Component {
            net: net(
                &[1],
                &[Row {
                    pre: &[u64::MAX],
                    post: &[0],
                }],
            ),
            ..one()
        },
        Component {
            name: "two",
            ..one()
        },
    ];
    let joint = [Event {
        name: "joint",
        actions: &[
            Ref {
                component: "two",
                action: "take",
            },
            Ref {
                component: "one",
                action: "take",
            },
        ],
    }];
    assert_eq!(
        refused(Expr {
            scopes: ROOT,
            components: &overflow,
            events: &joint
        }),
        Error::Assembly(PetriAssemblyError::WeightOverflow {
            event: 0,
            place: 0,
            side: PetriArcSide::Pre
        })
    );
}

#[test]
fn limits_cover_names_sparse_references_and_the_dense_selection_matrix() {
    let parts = [one()];
    let source = Expr {
        scopes: ROOT,
        components: &parts,
        events: ONE_EVENT,
    };
    for (mut limits, expected) in [
        (
            Limits {
                scopes: 0,
                ..LIMITS
            },
            Bound::Scopes,
        ),
        (
            Limits {
                actions: 0,
                ..LIMITS
            },
            Bound::Actions,
        ),
        (
            Limits {
                selections: 0,
                ..LIMITS
            },
            Bound::Selections,
        ),
        (
            Limits {
                name_bytes: 0,
                ..LIMITS
            },
            Bound::NameBytes,
        ),
    ] {
        assert_eq!(source.compile(limits).unwrap_err(), Error::Limit(expected));
        limits.assembly.components = 0;
        assert!(source.compile(limits).is_err());
    }
    for (limits, expected) in [
        (
            PetriAssemblyLimits {
                components: 0,
                ..LIMITS.assembly
            },
            Bound::Components,
        ),
        (
            PetriAssemblyLimits {
                bindings: 0,
                ..LIMITS.assembly
            },
            Bound::Bindings,
        ),
        (
            PetriAssemblyLimits {
                weights: 0,
                ..LIMITS.assembly
            },
            Bound::Weights,
        ),
        (
            PetriAssemblyLimits {
                net: PetriLimits {
                    places: 0,
                    ..LIMITS.assembly.net
                },
                ..LIMITS.assembly
            },
            Bound::Places,
        ),
        (
            PetriAssemblyLimits {
                net: PetriLimits {
                    transitions: 0,
                    ..LIMITS.assembly.net
                },
                ..LIMITS.assembly
            },
            Bound::Events,
        ),
    ] {
        assert_eq!(
            source
                .compile(Limits {
                    assembly: limits,
                    ..LIMITS
                })
                .unwrap_err(),
            Error::Limit(expected)
        );
    }
    let parts = [
        one(),
        Component {
            name: "two",
            ..one()
        },
    ];
    let events = [
        ONE_EVENT[0],
        Event {
            name: "other",
            actions: &[Ref {
                component: "two",
                action: "take",
            }],
        },
    ];
    assert_eq!(
        Expr {
            scopes: ROOT,
            components: &parts,
            events: &events
        }
        .compile(Limits {
            selections: 3,
            ..LIMITS
        })
        .unwrap_err(),
        Error::Limit(Bound::Selections)
    );
    let repeated = [Event {
        name: "bad",
        actions: &[Ref {
            component: "one",
            action: "take",
        }; 2],
    }];
    assert_eq!(
        Expr {
            scopes: ROOT,
            components: &[one()],
            events: &repeated
        }
        .compile(Limits {
            selections: 1,
            ..LIMITS
        })
        .unwrap_err(),
        Error::Limit(Bound::Selections)
    );
}

#[test]
fn name_budget_counts_utf8_bytes_and_every_occurrence() {
    let links = [Link {
        name: "雪",
        sort: 7,
    }];
    let scopes = [Scope {
        parent: None,
        links: &links,
    }];
    let parts = [Component {
        ports: &[Port {
            link: "雪",
            sort: 7,
        }],
        ..one()
    }];
    let source = Expr {
        scopes: &scopes,
        components: &parts,
        events: ONE_EVENT,
    };
    // declaration, component, port, local action, event, referenced component/action
    let bytes = 3 + 3 + 3 + 4 + 4 + 3 + 4;
    assert!(
        source
            .compile(Limits {
                name_bytes: bytes,
                ..LIMITS
            })
            .is_ok()
    );
    assert_eq!(
        source
            .compile(Limits {
                name_bytes: bytes - 1,
                ..LIMITS
            })
            .unwrap_err(),
        Error::Limit(Bound::NameBytes)
    );
}

#[test]
fn empty_expression_has_no_exports_or_events_and_accepts_zero_dimensions() {
    let scopes = [Scope {
        parent: None,
        links: &[],
    }];
    let limits = Limits {
        scopes: 1,
        actions: 0,
        selections: 0,
        name_bytes: 0,
        assembly: PetriAssemblyLimits {
            components: 0,
            bindings: 0,
            weights: 0,
            net: PetriLimits {
                places: 0,
                transitions: 0,
            },
        },
    };
    let compiled = Expr {
        scopes: &scopes,
        components: &[],
        events: &[],
    }
    .compile(limits)
    .unwrap();
    assert!(compiled.assembly().initial().is_empty());
    assert!(compiled.assembly().transitions().unwrap().is_empty());
    assert_eq!(compiled.component_places(usize::MAX), None);
    assert_eq!(compiled.selected_actions(usize::MAX), None);
    assert_eq!(compiled.event_name(usize::MAX), None);
    assert_eq!(compiled.event_index("none"), None);
    assert_eq!(compiled.exported_place("none"), None);
}

proptest! {
    #[test]
    fn named_join_and_consistent_private_renaming_match_flat_assembly(
        initial in 0_u16..1000, p1 in 0_u16..100, p2 in 0_u16..100,
        o1 in 0_u16..100, o2 in 0_u16..100,
    ) {
        let initial = [u64::from(initial)];
        let p1 = [u64::from(p1)]; let p2 = [u64::from(p2)];
        let o1 = [u64::from(o1)]; let o2 = [u64::from(o2)];
        let rows1 = [Row { pre: &p1, post: &o1 }]; let rows2 = [Row { pre: &p2, post: &o2 }];
        let net1 = net(&initial, &rows1); let net2 = net(&initial, &rows2);
        let expected = PetriAssembly::assemble(&[PetriComponent { net: net1, places: &[0] }, PetriComponent { net: net2, places: &[0] }], &[PetriEvent { actions: &[Some(0), Some(0)] }], 1, LIMITS.assembly).unwrap();
        let expected_rows = expected.transitions().unwrap();
        for spelling in ["wire", "private-renamed", "λ"] {
            let links = [Link { name: spelling, sort: 7 }];
            let scopes = [Scope { parent: None, links: &[] }, Scope { parent: Some(0), links: &links }];
            let ports = [Port { link: spelling, sort: 7 }];
            let parts = [Component { name: "one", scope: 1, net: net1, ports: &ports, actions: &["act"] }, Component { name: "two", scope: 1, net: net2, ports: &ports, actions: &["act"] }];
            let events = [Event { name: "join", actions: &[Ref { component: "two", action: "act" }, Ref { component: "one", action: "act" }] }];
            let compiled = Expr { scopes: &scopes, components: &parts, events: &events }.compile(LIMITS).unwrap();
            let rows = compiled.assembly().transitions().unwrap();
            prop_assert_eq!(compiled.assembly().initial(), expected.initial());
            prop_assert_eq!(rows[0].pre, expected_rows[0].pre);
            prop_assert_eq!(rows[0].post, expected_rows[0].post);
            let mut execution = net(compiled.assembly().initial(), &rows).start((), 1).unwrap();
            let ready = initial[0] >= p1[0] + p2[0];
            if ready {
                execution.prepare(0).unwrap().apply(|_, _, _| Ok::<_, core::convert::Infallible>(())).unwrap();
                prop_assert_eq!(execution.marking(), &[initial[0] - p1[0] - p2[0] + o1[0] + o2[0]]);
                prop_assert_eq!(execution.remaining(), 0);
            } else { prop_assert!(matches!(execution.prepare(0), Err(PetriSelectionError::Disabled))); }
        }
    }
}
