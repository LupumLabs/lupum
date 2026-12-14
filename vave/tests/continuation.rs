//! Complete retained interpretations survive dispatch and protocol stops.

use proptest::prelude::*;
use vav::{assignment, boolean, owned, record};
use vave::{
    Stage,
    continuation::{Outcome, Prepared},
    desc,
};

fn boolean_source(arity: usize, body: &str) -> boolean::Program {
    let inputs = (0..arity)
        .map(|i| format!("p{i}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({inputs}) -> ::core::primitive::bool {{ {body} }}");
    boolean::Program::parse(source.parse().unwrap()).unwrap()
}

fn quotation(arity: usize, body: &str) -> boolean::Quotation {
    let term = boolean_source(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn source(
    first: owned::Operation,
    then: owned::Operation,
    lengths: assignment::Lengths,
) -> owned::continuation::Program {
    let template = record::Program::new(
        assignment::Quotation::new(quotation(2, "if p0 { p1 } else { !p1 }"), lengths).unwrap(),
        record::Body::value(boolean_source(2, "p0")).unwrap(),
    )
    .unwrap();
    owned::continuation::Program::new(
        first,
        owned::Pure::Parameter(0),
        template,
        record::continuation::Continuation::new(false, quotation(2, "p0 && p1")).unwrap(),
        then,
    )
    .unwrap()
}

fn prepared(
    first: owned::Operation,
    then: owned::Operation,
    captured: bool,
    length: usize,
) -> Prepared {
    Prepared::new(
        source(
            first,
            then,
            assignment::Lengths {
                when_false: length,
                when_true: length,
            },
        )
        .capture(vec![captured])
        .unwrap(),
    )
}

#[test]
fn every_operation_pair_preserves_the_actual_producer_and_terminal_observation() {
    use owned::Operation::{Append, FaultAfterAppend, RefuseAfterAppend};
    for first in [Append, RefuseAfterAppend, FaultAfterAppend] {
        for then in [Append, RefuseAfterAppend, FaultAfterAppend] {
            for allowance in 0..=2 {
                for captured in [false, true] {
                    for length in [0, 1, 3, usize::MAX] {
                        let plan = prepared(first, then, captured, length);
                        let mut store = desc::Store::new().unwrap();
                        let owner = store.allocate(allowance);
                        let frame = store.allocate(0);
                        let frame_state = store.view(frame).unwrap().clone();
                        let execution = plan.run(&mut store, owner);
                        let continued = allowance > 0 && first == Append;
                        assert_eq!(
                            execution.stage(),
                            if continued { Stage::Then } else { Stage::First }
                        );
                        assert_eq!(execution.retained().is_some(), continued);
                        let mut writes = Vec::new();
                        if allowance > 0 {
                            writes.push(captured);
                        }
                        if let Some(retained) = execution.retained() {
                            let bound = retained.record();
                            assert!(std::ptr::eq(bound.witness(), retained.endpoint()));
                            assert_eq!(bound.witness().state().prefix, [captured]);
                            assert_eq!(bound.len(), length);
                            assert_eq!(bound.get(length), None);
                            if length > 0 {
                                assert_eq!(bound.get(0), Some(captured));
                                assert_eq!(bound.get(length - 1), Some(captured));
                            }
                            assert_eq!(
                                store.view(retained.endpoint().owner()),
                                Err(desc::Refusal::Stale)
                            );
                            if allowance > 1 {
                                writes.push(length > 0 && captured);
                            }
                        }
                        let operation = if continued { then } else { first };
                        let room = allowance > u64::from(continued);
                        match execution.outcome() {
                            Outcome::Returned(endpoint) => {
                                assert!(continued && room && operation == Append);
                                assert_eq!(store.view(endpoint.owner()).unwrap(), endpoint.state());
                                assert_eq!(endpoint.state().prefix, writes);
                            }
                            Outcome::Refused(endpoint) => {
                                assert!(!room || operation == RefuseAfterAppend);
                                assert_eq!(store.view(endpoint.owner()).unwrap(), endpoint.state());
                                assert_eq!(endpoint.state().prefix, writes);
                            }
                            Outcome::Faulted(observation) => {
                                assert!(room && operation == FaultAfterAppend);
                                assert!(!observation.trace().is_empty());
                            }
                            Outcome::NotStarted { .. } => panic!("fresh lease must start"),
                        }
                        assert_eq!(store.view(frame).unwrap(), &frame_state);
                        let actual_writes = store
                            .trace()
                            .iter()
                            .filter_map(|event| match event {
                                desc::Event::Write { bit, .. } => Some(*bit),
                                _ => None,
                            })
                            .collect::<Vec<_>>();
                        assert_eq!(actual_writes, writes);
                    }
                }
            }
        }
    }
}

#[test]
fn startup_rejection_and_later_calls_preserve_historical_records() {
    let plan = prepared(
        owned::Operation::Append,
        owned::Operation::Append,
        true,
        usize::MAX,
    );
    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(8);
    let first = plan.run(&mut store, owner);
    let Outcome::Returned(endpoint) = first.outcome() else {
        panic!("first return")
    };
    let second = plan.run(&mut store, endpoint.owner());
    assert!(matches!(second.outcome(), Outcome::Returned(_)));
    let retained = first.retained().unwrap();
    assert_eq!(retained.record().witness().state().prefix, [true]);
    assert_eq!(retained.record().get(usize::MAX - 1), Some(true));
    let trace = store.trace().to_vec();
    let stale = plan.run(&mut store, owner);
    assert!(stale.retained().is_none());
    assert!(matches!(stale.outcome(), Outcome::NotStarted {
        reason: desc::Refusal::Stale, attempted,
    } if attempted == owner));
    assert_eq!(store.trace(), trace);
}

#[test]
fn constant_producers_and_true_empty_cases_keep_the_selected_length() {
    for captured in [false, true] {
        let template = record::Program::new(
            assignment::Quotation::new(
                quotation(2, "p1"),
                assignment::Lengths {
                    when_false: 0,
                    when_true: 3,
                },
            )
            .unwrap(),
            record::Body::last(2).unwrap(),
        )
        .unwrap();
        let source = owned::continuation::Program::new(
            owned::Operation::Append,
            owned::Pure::Constant(true),
            template,
            record::continuation::Continuation::new(true, quotation(2, "p0 && p1")).unwrap(),
            owned::Operation::Append,
        )
        .unwrap();
        let plan = Prepared::new(source.capture(vec![captured]).unwrap());
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(2);
        let execution = plan.run(&mut store, owner);
        let retained = execution.retained().unwrap();
        let record = retained.record();
        assert_eq!(record.len(), if captured { 3 } else { 0 });
        assert_eq!(record.witness().state().prefix, [true]);
        let Outcome::Returned(endpoint) = execution.outcome() else {
            panic!("tail return")
        };
        assert_eq!(endpoint.state().prefix, [true, !captured]);
        if captured {
            assert_eq!(record.get(0), Some(false));
            assert_eq!(record.get(2), Some(true));
        }
    }
}

#[test]
fn each_admitted_producer_coordinate_reads_its_retained_capture() {
    for index in 0..7u8 {
        let template = record::Program::new(
            assignment::Quotation::new(
                quotation(8, "p0"),
                assignment::Lengths {
                    when_false: 1,
                    when_true: 1,
                },
            )
            .unwrap(),
            record::Body::first(8).unwrap(),
        )
        .unwrap();
        let source = owned::continuation::Program::new(
            owned::Operation::Append,
            owned::Pure::Parameter(index),
            template,
            record::continuation::Continuation::new(false, quotation(2, "p0")).unwrap(),
            owned::Operation::Append,
        )
        .unwrap();
        let mut captures = vec![false; 7];
        captures[usize::from(index)] = true;
        let source = source.capture(captures).unwrap();
        assert_eq!(source.first(), (owned::Operation::Append, true));
        let plan = Prepared::new(source);
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(2);
        let execution = plan.run(&mut store, owner);
        assert_eq!(
            execution.retained().unwrap().endpoint().state().prefix,
            [true]
        );
    }
}

#[test]
fn whole_source_substitution_preserves_compiled_stops_and_complete_retained_records() {
    for first in [
        owned::Operation::Append,
        owned::Operation::RefuseAfterAppend,
        owned::Operation::FaultAfterAppend,
    ] {
        for diagonal in [false, true] {
            for bit in [false, true] {
                for tail in [
                    owned::Operation::Append,
                    owned::Operation::RefuseAfterAppend,
                    owned::Operation::FaultAfterAppend,
                ] {
                    let make = || {
                        let template = record::Program::new(
                            assignment::Quotation::new(
                                quotation(3, "(p0 || p1) && p2"),
                                assignment::Lengths {
                                    when_false: 0,
                                    when_true: 3,
                                },
                            )
                            .unwrap(),
                            record::Body::value(boolean_source(3, "if p0 { p1 } else { p2 }"))
                                .unwrap(),
                        )
                        .unwrap();
                        owned::continuation::Program::new(
                            first,
                            owned::Pure::Parameter(1),
                            template,
                            record::continuation::Continuation::new(true, quotation(2, "p0 && p1"))
                                .unwrap(),
                            tail,
                        )
                        .unwrap()
                    };
                    let (parameters, replacements, captures, original_captures) = if diagonal {
                        (
                            1,
                            vec![
                                boolean_source(1, "p0").lower(),
                                boolean_source(1, "p0").lower(),
                            ],
                            vec![bit],
                            vec![bit, bit],
                        )
                    } else {
                        (
                            0,
                            vec![
                                boolean_source(0, "false").lower(),
                                boolean_source(0, "true").lower(),
                            ],
                            vec![],
                            vec![false, true],
                        )
                    };
                    let mapped = make().substitute(parameters, &replacements).unwrap();
                    let original = Prepared::new(make().capture(original_captures).unwrap());
                    let mapped = Prepared::new(mapped.capture(captures).unwrap());
                    for allowance in 0..=2 {
                        let mut left = desc::Store::new().unwrap();
                        let mut right = desc::Store::new().unwrap();
                        let left_owner = left.allocate(allowance);
                        let right_owner = right.allocate(allowance);
                        let left_result = original.run(&mut left, left_owner);
                        let right_result = mapped.run(&mut right, right_owner);
                        assert_eq!(left_result.stage(), right_result.stage());
                        match (left_result.retained(), right_result.retained()) {
                            (Some(left), Some(right)) => {
                                let left = left.record();
                                let right = right.record();
                                assert_eq!(left.witness().state(), right.witness().state());
                                assert_eq!(left.len(), right.len());
                                for index in 0..=left.len() {
                                    assert_eq!(left.get(index), right.get(index));
                                }
                            }
                            (None, None) => {}
                            _ => panic!("substitution changed producer success"),
                        }
                        match (left_result.outcome(), right_result.outcome()) {
                            (Outcome::Returned(left), Outcome::Returned(right))
                            | (Outcome::Refused(left), Outcome::Refused(right)) => {
                                assert_eq!(left.state(), right.state())
                            }
                            (Outcome::Faulted(left), Outcome::Faulted(right)) => {
                                assert_eq!(left.history(), right.history());
                            }
                            _ => panic!("substitution changed the stopping outcome"),
                        }
                        let writes = |store: &desc::Store| {
                            store
                                .trace()
                                .iter()
                                .filter_map(|event| match event {
                                    desc::Event::Write { bit, .. } => Some(*bit),
                                    _ => None,
                                })
                                .collect::<Vec<_>>()
                        };
                        assert_eq!(writes(&left), writes(&right));
                    }
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn selection_reads_the_actual_prefix(captured in any::<bool>(), seed in 0..8usize, length in 0..16usize) {
        let plan = prepared(owned::Operation::Append, owned::Operation::Append, captured, length);
        let mut store = desc::Store::new().unwrap();
        let mut owner = store.allocate((seed + 2).try_into().unwrap());
        let append = desc::Program::new(0, vec![desc::Step {
            kind: desc::Kind::Append, term: desc::Term::Constant(false), tag: false,
        }]).unwrap();
        for _ in 0..seed {
            owner = store.run(&append, owner, &[]).unwrap().1.unwrap();
        }
        let execution = plan.run(&mut store, owner);
        let retained = execution.retained().unwrap();
        let record = retained.record();
        let label = captured == ((seed + 1) % 2 == 1);
        prop_assert_eq!(record.witness().cursor(), seed + 1);
        for index in 0..length { prop_assert_eq!(record.get(index), Some(label)); }
        let Outcome::Returned(endpoint) = execution.outcome() else { panic!("tail return") };
        prop_assert_eq!(endpoint.state().prefix.last(), Some(&(length > 0 && label)));
    }
}
