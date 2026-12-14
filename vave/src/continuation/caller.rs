//! An extracted public-API caller retaining its prepared source in caller-owned storage.

use vav::{boolean, owned, record};

use super::{Execution, Prepared};
use crate::desc;

struct Request {
    template: record::Program,
    empty: bool,
    nonempty: boolean::Quotation,
    first: owned::Operation,
    argument: owned::Pure,
    then: owned::Operation,
    captures: Vec<bool>,
}

#[derive(Debug, PartialEq, Eq)]
enum Error {
    Consumer(record::continuation::ScopeError),
    Source(owned::continuation::Error),
}

fn run<'p>(
    request: Request,
    slot: &'p mut Option<Prepared>,
    store: &mut desc::Store,
    owner: desc::Handle,
) -> Result<Execution<'p>, Error> {
    let consumer = match record::continuation::Continuation::new(request.empty, request.nonempty) {
        Ok(consumer) => consumer,
        Err(error) => return Err(Error::Consumer(error)),
    };
    let program = match owned::continuation::Program::new(
        request.first,
        request.argument,
        request.template,
        consumer,
        request.then,
    ) {
        Ok(program) => program,
        Err(error) => return Err(Error::Source(error)),
    };
    let source = match program.capture(request.captures) {
        Ok(source) => source,
        Err(error) => return Err(Error::Source(error)),
    };
    *slot = Some(Prepared::new(source));
    match slot {
        Some(prepared) => Ok(prepared.run(store, owner)),
        None => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Stage, continuation::Outcome};
    use vav::assignment;

    fn quotation(arity: usize, body: &str) -> boolean::Quotation {
        let inputs = (0..arity)
            .map(|i| format!("p{i}: ::core::primitive::bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!("fn subject({inputs}) -> ::core::primitive::bool {{ {body} }}");
        let program = boolean::Program::parse(source.parse().unwrap()).unwrap();
        let term = program.lower();
        let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
        boolean::Quotation::new(term, bytes).unwrap()
    }

    fn request(captured: bool, first: owned::Operation, then: owned::Operation) -> Request {
        Request {
            template: record::Program::new(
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
            .unwrap(),
            empty: true,
            nonempty: quotation(2, "p0 && p1"),
            first,
            argument: owned::Pure::Parameter(0),
            then,
            captures: vec![captured],
        }
    }

    #[test]
    fn actual_producer_survives_every_tail_outcome() {
        use owned::Operation::{Append, FaultAfterAppend, RefuseAfterAppend};
        for captured in [false, true] {
            for first in [Append, RefuseAfterAppend, FaultAfterAppend] {
                for then in [Append, RefuseAfterAppend, FaultAfterAppend] {
                    for allowance in 0..=2 {
                        let mut slot = None;
                        let mut store = desc::Store::new().unwrap();
                        let owner = store.allocate(allowance);
                        let frame = store.allocate(0);
                        let frame_before = store.view(frame).unwrap().clone();
                        let execution =
                            run(request(captured, first, then), &mut slot, &mut store, owner)
                                .unwrap();
                        let continued = allowance > 0 && first == Append;
                        assert_eq!(execution.retained().is_some(), continued);
                        assert_eq!(
                            execution.stage(),
                            if continued { Stage::Then } else { Stage::First }
                        );
                        if let Some(retained) = execution.retained() {
                            let record = retained.record();
                            assert!(std::ptr::eq(record.witness(), retained.endpoint()));
                            assert_eq!(record.witness().state().prefix, [captured]);
                            assert_eq!(record.len(), if captured { 3 } else { 0 });
                            assert_eq!(record.get(record.len()), None);
                            if captured {
                                assert_eq!(record.get(0), Some(false));
                                assert_eq!(record.get(2), Some(true));
                            }
                        }
                        let operation = if continued { then } else { first };
                        let room = allowance > u64::from(continued);
                        match execution.outcome() {
                            Outcome::Returned(endpoint) => {
                                assert!(continued && room && operation == Append);
                                assert_eq!(endpoint.state().prefix, [captured, !captured]);
                            }
                            Outcome::Refused(_) => {
                                assert!(!room || operation == RefuseAfterAppend);
                            }
                            Outcome::Faulted(_) => {
                                assert!(room && operation == FaultAfterAppend);
                            }
                            Outcome::NotStarted { .. } => panic!("fresh owner must start"),
                        }
                        let writes: Vec<_> = store
                            .trace()
                            .iter()
                            .filter_map(|event| match event {
                                desc::Event::Write { bit, .. } => Some(*bit),
                                _ => None,
                            })
                            .collect();
                        let mut expected = Vec::new();
                        if allowance > 0 {
                            expected.push(captured);
                        }
                        if continued && allowance > 1 {
                            expected.push(!captured);
                        }
                        assert_eq!(writes, expected);
                        assert_eq!(store.view(frame).unwrap(), &frame_before);
                    }
                }
            }
        }
    }

    #[test]
    fn admission_errors_preserve_an_existing_slot_and_store() {
        use owned::Operation::Append;
        let mut slot = None;
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(4);
        let owner = {
            let execution =
                run(request(false, Append, Append), &mut slot, &mut store, owner).unwrap();
            let Outcome::Returned(endpoint) = execution.outcome() else {
                panic!("initial caller must return");
            };
            endpoint.owner()
        };
        let before = store.view(owner).unwrap().clone();
        let trace = store.trace().to_vec();
        for case in 0..3 {
            let mut invalid = request(true, Append, Append);
            let expected = match case {
                0 => {
                    invalid.nonempty = quotation(1, "p0");
                    Error::Consumer(record::continuation::ScopeError)
                }
                1 => {
                    invalid.argument = owned::Pure::Parameter(1);
                    Error::Source(owned::continuation::Error::Parameter)
                }
                _ => {
                    invalid.captures.clear();
                    Error::Source(owned::continuation::Error::Captures)
                }
            };
            assert!(
                matches!(run(invalid, &mut slot, &mut store, owner), Err(error) if error == expected)
            );
            assert_eq!(slot.as_ref().unwrap().source().captures(), [false]);
            assert_eq!(store.view(owner).unwrap(), &before);
            assert_eq!(store.trace(), trace);
        }
    }
}
