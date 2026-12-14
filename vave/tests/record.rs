//! Returned snapshots determine record readouts independently of later authority.

use vav::{assignment, boolean, record};
use vave::{Execution, Prepared, desc, owned};

fn quotation(arity: usize, body: &str) -> boolean::Quotation {
    let inputs = (0..arity)
        .map(|index| format!("p{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({inputs}) -> ::core::primitive::bool {{ {body} }}");
    let term = boolean::Program::parse(source.parse().unwrap())
        .unwrap()
        .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn producer() -> Prepared {
    let source = owned::Source {
        arity: 0,
        first: owned::Invocation {
            owner: owned::Owner::Input,
            operation: owned::Operation::Append,
            argument: owned::Argument::Constant(false),
        },
        then: owned::Invocation {
            owner: owned::Owner::AfterFirst,
            operation: owned::Operation::Append,
            argument: owned::Argument::Constant(true),
        },
        result: owned::Owner::AfterSecond,
        cursor: owned::Owner::AfterSecond,
    };
    Prepared::new(owned::Program::admit(source).unwrap(), &[]).unwrap()
}

#[test]
fn record_binding_uses_the_returned_snapshot_after_its_lease_is_consumed() {
    let program = record::Program::new(
        assignment::Quotation::new(
            quotation(2, "if p0 { p1 } else { !p1 }"),
            assignment::Lengths {
                when_false: 0,
                when_true: usize::MAX,
            },
        )
        .unwrap(),
        record::Body::last(2).unwrap(),
    )
    .unwrap();
    let continuation =
        record::continuation::Continuation::new(false, quotation(2, "!p0 && p1")).unwrap();
    let seed = desc::Program::new(
        0,
        vec![desc::Step {
            kind: desc::Kind::Append,
            term: desc::Term::Constant(true),
            tag: false,
        }],
    )
    .unwrap();
    for seed_length in 0..4usize {
        let mut store = desc::Store::new().unwrap();
        let mut owner = store.allocate(8);
        for _ in 0..seed_length {
            let (_, Some(next)) = store.run(&seed, owner, &[]).unwrap() else {
                panic!("seed must return its renewed owner")
            };
            owner = next;
        }
        let Execution::Returned(endpoint) = producer().run(&mut store, owner) else {
            panic!("producer must return its endpoint")
        };
        assert_eq!(endpoint.cursor(), seed_length + 2);
        assert_eq!(endpoint.cursor_is_odd(), seed_length % 2 == 1);
        assert!(matches!(
            endpoint.bind_cursor_record(&program, &[]),
            Err(record::Error::Captures)
        ));
        let (_, Some(next)) = store.run(&seed, endpoint.owner(), &[]).unwrap() else {
            panic!("later invocation must renew the owner")
        };
        assert_eq!(store.view(endpoint.owner()), Err(desc::Refusal::Stale));
        assert_eq!(store.view(next).unwrap().prefix.len(), seed_length + 3);
        for captured in [false, true] {
            let captures = [captured];
            let bound = endpoint.bind_cursor_record(&program, &captures).unwrap();
            let label = captured == (seed_length % 2 == 1);
            let trace_length = store.trace().len();
            assert!(matches!(
                store.run(&seed, endpoint.owner(), &[]),
                Err(desc::Refusal::Stale)
            ));
            assert_eq!(store.trace().len(), trace_length);
            assert_eq!(store.view(next).unwrap().prefix.len(), seed_length + 3);
            assert!(std::ptr::eq(bound.witness(), &endpoint));
            assert_eq!(bound.len(), if label { usize::MAX } else { 0 });
            assert_eq!(continuation.apply(&bound), label);
            assert_eq!(bound.get(bound.len()), None);
        }
    }
}

#[test]
fn selected_invocation_preserves_the_record_through_every_protocol_outcome() {
    let program = record::Program::new(
        assignment::Quotation::new(
            quotation(2, "if p0 { p1 } else { !p1 }"),
            assignment::Lengths {
                when_false: 0,
                when_true: 3,
            },
        )
        .unwrap(),
        record::Body::last(2).unwrap(),
    )
    .unwrap();
    let continuation =
        record::continuation::Continuation::new(false, quotation(2, "!p0 && p1")).unwrap();
    for kind in [
        desc::Kind::Append,
        desc::Kind::RefuseAfterAppend,
        desc::Kind::FaultAfterAppend,
    ] {
        for remaining in 0..=1 {
            for captured in [false, true] {
                let mut store = desc::Store::new().unwrap();
                let owner = store.allocate(2 + remaining);
                let frame = store.allocate(0);
                let frame_state = store.view(frame).unwrap().clone();
                let Execution::Returned(endpoint) = producer().run(&mut store, owner) else {
                    panic!("producer must return its endpoint")
                };
                let captures = [captured];
                let bound = endpoint.bind_cursor_record(&program, &captures).unwrap();
                let selected = continuation.apply(&bound);
                assert_eq!(selected, !captured);
                let next = desc::Program::new(
                    0,
                    vec![desc::Step {
                        kind,
                        term: desc::Term::Constant(selected),
                        tag: false,
                    }],
                )
                .unwrap();
                let (outcome, renewed) = store.run(&next, endpoint.owner(), &[]).unwrap();
                let expected = if remaining == 0 {
                    desc::Tag::Refusal
                } else {
                    match kind {
                        desc::Kind::Append => desc::Tag::Ok,
                        desc::Kind::RefuseAfterAppend => desc::Tag::Refusal,
                        desc::Kind::FaultAfterAppend => desc::Tag::Fault,
                    }
                };
                assert_eq!(outcome.tag, expected);
                assert_eq!(renewed.is_none(), expected == desc::Tag::Fault);
                if let Some(renewed) = renewed {
                    assert_eq!(
                        store.view(renewed).unwrap(),
                        outcome.resource.as_ref().unwrap()
                    );
                }
                assert_eq!(store.view(endpoint.owner()), Err(desc::Refusal::Stale));
                assert_eq!(store.view(frame).unwrap(), &frame_state);
                assert!(std::ptr::eq(bound.witness(), &endpoint));
                assert_eq!(endpoint.state().prefix, [false, true]);
                assert_eq!(bound.len(), if selected { 3 } else { 0 });
                assert_eq!(continuation.apply(&bound), selected);
                for index in 0..bound.len() {
                    assert_eq!(bound.get(index), Some(index == 2));
                }
                let writes = store.trace().iter().filter_map(|event| match event {
                    desc::Event::Write { bit, .. } => Some(*bit),
                    _ => None,
                });
                let expected_writes = if remaining == 0 {
                    vec![false, true]
                } else {
                    vec![false, true, selected]
                };
                assert_eq!(writes.collect::<Vec<_>>(), expected_writes);
            }
        }
    }
}
