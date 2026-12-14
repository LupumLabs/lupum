//! Named shared permits with private completion places in sibling scopes.
use minerva::metis::{
    PetriActionRef, PetriAssemblyLimits, PetriExpression, PetriExpressionLimits, PetriLimits,
    PetriLink, PetriNamedComponent, PetriNamedEvent, PetriNet, PetriPort, PetriScope,
    PetriTransition,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dimensions = PetriLimits {
        places: 3,
        transitions: 2,
    };
    let left_rows = [PetriTransition {
        pre: &[1, 0],
        post: &[0, 1],
    }];
    // The right component orders its private completion before the shared permit.
    let right_rows = [PetriTransition {
        pre: &[0, 1],
        post: &[1, 0],
    }];
    let left = PetriNet::check(&[2, 0], &left_rows, dimensions)?;
    let right = PetriNet::check(&[0, 2], &right_rows, dimensions)?;
    let scopes = [
        PetriScope {
            parent: None,
            links: &[PetriLink {
                name: "permits",
                sort: 1,
            }],
        },
        PetriScope {
            parent: Some(0),
            links: &[PetriLink {
                name: "done",
                sort: 2,
            }],
        },
        PetriScope {
            parent: Some(0),
            links: &[PetriLink {
                name: "done",
                sort: 2,
            }],
        },
    ];
    let components = [
        PetriNamedComponent {
            name: "left",
            scope: 1,
            net: left,
            ports: &[
                PetriPort {
                    link: "permits",
                    sort: 1,
                },
                PetriPort {
                    link: "done",
                    sort: 2,
                },
            ],
            actions: &["finish"],
        },
        PetriNamedComponent {
            name: "right",
            scope: 2,
            net: right,
            ports: &[
                PetriPort {
                    link: "done",
                    sort: 2,
                },
                PetriPort {
                    link: "permits",
                    sort: 1,
                },
            ],
            actions: &["finish"],
        },
    ];
    let events = [PetriNamedEvent {
        name: "join",
        actions: &[
            PetriActionRef {
                component: "left",
                action: "finish",
            },
            PetriActionRef {
                component: "right",
                action: "finish",
            },
        ],
    }];
    let compiled = PetriExpression {
        scopes: &scopes,
        components: &components,
        events: &events,
    }
    .compile(PetriExpressionLimits {
        scopes: 3,
        actions: 2,
        selections: 2,
        name_bytes: 128,
        assembly: PetriAssemblyLimits {
            components: 2,
            bindings: 4,
            weights: 6,
            net: dimensions,
        },
    })?;
    assert_eq!(compiled.exported_place("permits"), Some(0));
    assert_eq!(compiled.exported_place("done"), None);
    assert_eq!(compiled.component_places(0), Some(&[0, 1][..]));
    assert_eq!(compiled.component_places(1), Some(&[2, 0][..]));
    assert_eq!(compiled.assembly().initial(), &[2, 0, 0]);
    let rows = compiled.assembly().transitions()?;
    let net = PetriNet::check(compiled.assembly().initial(), &rows, dimensions)?;
    let mut execution = net.start((), 1)?;
    let join = compiled.event_index("join").ok_or("missing join event")?;
    execution
        .prepare(join)?
        .apply(|_, _, _| Ok::<_, core::convert::Infallible>(()))?;
    assert_eq!(execution.marking(), &[0, 1, 1]);
    assert_eq!(execution.remaining(), 0);
    println!(
        "join: {:?}; credits: {}",
        execution.marking(),
        execution.remaining()
    );
    Ok(())
}
