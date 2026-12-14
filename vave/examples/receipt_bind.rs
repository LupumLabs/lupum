//! Check a two-world source and bind its display to an actual paused receipt.

use vav::{
    assignment, boolean,
    owned::{self, sequence},
    record,
};
use vave::{
    continuation::sequence::{
        Prepared, Progress, Residual,
        receipt_bind::{Continuation, Kind, Producer, Row, Source, admit},
    },
    desc::{self, prepared::Limits},
};

const COALESCING: Producer = Producer {
    left: true,
    right: true,
    other: false,
};

fn source(producer: Producer) -> Source {
    let short = Row {
        short: true,
        long: false,
    };
    let long = Row {
        short: false,
        long: true,
    };
    Source {
        producer,
        continuation: Continuation {
            left: short,
            right: short,
            other: long,
            short,
            long,
        },
    }
}

fn boolean(body: &str) -> boolean::Program {
    boolean::Program::parse(
        format!(
            "fn value(p0: ::core::primitive::bool, p1: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}"
        )
        .parse()
        .unwrap(),
    )
    .unwrap()
}

fn quotation(program: &boolean::Program) -> boolean::Quotation {
    let term = program.lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn append_tail(kind: Kind, wrong_last_entry: bool, use_last: bool) -> sequence::Tail {
    let opposite = "if p0 { false } else { true }";
    let (width, first, remaining) = match kind {
        Kind::Short => (2, "p0", if wrong_last_entry { "p0" } else { opposite }),
        Kind::Long => (3, opposite, "p0"),
    };
    let body = record::Body::branch(
        record::Body::first(2).unwrap(),
        record::Body::value(boolean(first)).unwrap(),
        record::Body::value(boolean(remaining)).unwrap(),
    )
    .unwrap();
    let body = if kind == Kind::Long && wrong_last_entry {
        record::Body::branch(
            record::Body::last(2).unwrap(),
            record::Body::value(boolean(opposite)).unwrap(),
            body,
        )
        .unwrap()
    } else {
        body
    };
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation(&boolean("p1")),
            assignment::Lengths {
                when_false: width,
                when_true: width,
            },
        )
        .unwrap(),
        body,
    )
    .unwrap();
    let selected = if use_last { "p1" } else { "p0" };
    let consumer =
        record::continuation::Continuation::new(false, quotation(&boolean(selected))).unwrap();
    sequence::Tail::new(owned::Operation::Append, template, consumer)
}

fn plan(
    kind: Kind,
    capture: bool,
    first_argument: owned::Pure,
    wrong_last_entry: bool,
    tail_count: usize,
) -> Prepared {
    let tails = (0..tail_count)
        .map(|_| append_tail(kind, wrong_last_entry, kind == Kind::Long))
        .collect();
    prepare(capture, first_argument, tails)
}

fn prepare(capture: bool, first_argument: owned::Pure, tails: Vec<sequence::Tail>) -> Prepared {
    let limit = tails.len() + 1;
    let source = sequence::Source {
        parameters: 1,
        first: sequence::First {
            operation: owned::Operation::Append,
            argument: first_argument,
        },
        tails,
    };
    let program = sequence::Program::admit(source, limit).unwrap();
    Prepared::new(program.capture(vec![capture]).unwrap()).unwrap()
}

fn at_cut(kind: Kind, bit: bool, wrong_last_entry: bool, observe: impl FnOnce(&Residual<'_>)) {
    let prepared = plan(kind, bit, owned::Pure::Parameter(0), wrong_last_entry, 1);
    let mut store = desc::Store::new().unwrap();
    let owner = store.allocate(2);
    let tail_bit = if kind == Kind::Long && wrong_last_entry {
        !bit
    } else {
        bit
    };
    pause_then_resume(&prepared, &mut store, owner, &[bit], tail_bit, observe);
}

fn pause_then_resume(
    prepared: &Prepared,
    store: &mut desc::Store,
    owner: desc::Handle,
    prefix: &[bool],
    tail_bit: bool,
    observe: impl FnOnce(&Residual<'_>),
) {
    let limits = Limits {
        prefix: prefix.len(),
        trace: prefix.len() + 1,
    };
    let Progress::Paused { error, residual } = prepared.start(store, owner, limits).unwrap() else {
        panic!("the second append must pause at the prefix limit");
    };
    assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
    assert_eq!(residual.stage(), 1);
    let stage = residual.successful_for_tail(0).unwrap();
    assert_eq!(stage.snapshot().prefix, prefix);
    observe(&residual);

    let Progress::Stopped(execution) = residual.resume(
        store,
        Limits {
            prefix: prefix.len() + 1,
            ..limits
        },
    ) else {
        panic!("the selected second append fits the renewed limit");
    };
    assert_eq!(execution.receipt_count(), 2);
    let mut expected = prefix.to_vec();
    expected.push(tail_bit);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        expected
    );
}

fn main() {
    let source = source(COALESCING);
    let admitted = admit(source).unwrap();
    at_cut(Kind::Short, true, false, |residual| {
        let bound = admitted.bind_at_cut(residual, 0, Kind::Short).unwrap();
        assert_eq!(
            (bound.source().source(), bound.display(), bound.tail()),
            (source, Kind::Short, 0)
        );
        assert!(std::ptr::eq(
            bound.record().witness(),
            residual.receipt(0).unwrap()
        ));
        assert_eq!(
            (bound.record().get(0), bound.record().get(1)),
            (Some(true), Some(false))
        );
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use vave::continuation::sequence::{
        Stop,
        receipt_bind::{AdmissionError, BindError},
    };

    const SHORT_LAST_SOURCE: &str = r"
        fn run(input: ::vav::owned::Owner, seed: ::core::primitive::bool) -> ::vav::owned::Owner {
            let producer = input.append(seed);
            let consumer = producer.append({
                let label = seed;
                match [
                    if is_first() { label } else if label { false } else { true };
                    if label { 2 } else { 2 }
                ] {
                    [] => false,
                    [first, .., last] => last,
                }
            });
            consumer
        }
    ";

    fn named_short_last(bit: bool) -> Prepared {
        let parsed = vav::surface::Sequence::parse(SHORT_LAST_SOURCE.parse().unwrap()).unwrap();
        assert_eq!(parsed.input().as_str(), "input");
        assert_eq!(parsed.inputs().len(), 1);
        assert_eq!(parsed.inputs()[0].as_str(), "seed");
        assert_eq!(parsed.bound(0).unwrap().as_str(), "producer");
        assert_eq!(parsed.bound(1).unwrap().as_str(), "consumer");

        // Check the complete finite projection of ReceiptIndexedBindExamples.source false bit true.
        let source = parsed.source();
        assert_eq!(source.parameters, 1);
        assert_eq!(source.first.operation, owned::Operation::Append);
        assert_eq!(source.first.argument, owned::Pure::Parameter(0));
        let [tail] = source.tails.as_slice() else {
            panic!("the named source must have exactly one tail");
        };
        assert_eq!(tail.operation(), owned::Operation::Append);
        let template = tail.template();
        let declaration = template.assignment().declaration();
        let consumer = tail.consumer();
        assert_eq!(declaration.parameters(), 1);
        assert_eq!(template.body().arity(), 2);
        assert_eq!(
            declaration.lengths(),
            assignment::Lengths {
                when_false: 2,
                when_true: 2,
            }
        );
        assert!(!consumer.empty());
        for quotation in [declaration.condition(), consumer.nonempty().checked_bytes()] {
            assert_eq!(quotation.term().arity(), 2);
            assert_eq!(quotation.as_bytes(), b"(param (fsuc fzero))");
        }
        for seed in [false, true] {
            for readout in [false, true] {
                let captures = [seed];
                let record = template.bind_boolean(&readout, &captures).unwrap();
                assert_eq!(record.len(), 2);
                assert_eq!([record.get(0), record.get(1)], [Some(seed), Some(!seed)]);
                assert_eq!(consumer.apply(&record), !seed);
            }
        }

        let captured = parsed.admit(2).unwrap().capture(vec![bit]).unwrap();
        assert_eq!(captured.first(), (owned::Operation::Append, bit));
        Prepared::new(captured).unwrap()
    }

    #[test]
    fn coalescing_parents_retain_the_exact_ordered_record() {
        main();
        let admitted = admit(source(COALESCING)).unwrap();
        at_cut(Kind::Short, false, false, |residual| {
            let bound = admitted.bind_at_cut(residual, 0, Kind::Short).unwrap();
            assert_eq!(
                (bound.record().get(0), bound.record().get(1)),
                (Some(false), Some(true))
            );
        });
    }

    #[test]
    fn short_last_field_survives_two_denied_retries() {
        for bit in [false, true] {
            let prepared = named_short_last(bit);
            let mut store = desc::Store::new().unwrap();
            let owner = store.allocate(2);
            let small = Limits {
                prefix: 1,
                trace: 2,
            };
            let Progress::Paused {
                error,
                mut residual,
            } = prepared.start(&mut store, owner, small).unwrap()
            else {
                panic!("the last-field append must pause at the prefix limit");
            };
            assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
            let attempted = residual.attempted();
            let key = store.view(attempted).unwrap().key;
            let pending = residual.pending();
            assert_eq!(pending.arity(), 0);
            let first_write = desc::Event::Write { key, bit };
            let check_cut = |cut: &Residual<'_>, store: &desc::Store| {
                assert!(std::ptr::eq(cut.prepared(), &prepared));
                assert_eq!(cut.pending(), pending);
                assert_eq!(cut.attempted(), attempted);
                assert_eq!(cut.stage(), 1);
                assert_eq!(cut.receipt_count(), 1);
                assert!(cut.receipt(1).is_none());
                assert_eq!(store.trace(), [first_write]);
                assert_eq!(store.view(attempted).unwrap().prefix, [bit]);
                let receipt = cut.receipt(0).unwrap();
                let first = cut.successful_for_tail(0).unwrap();
                assert_eq!(first.producer(), 0);
                assert!(std::ptr::eq(first.source(), prepared.source()));
                assert!(std::ptr::eq(first.receipt(), receipt));
                assert_eq!(receipt.owner(), Some(attempted));
                assert_eq!(first.snapshot().prefix, [bit]);
                let record = cut.record_for_tail(0).unwrap();
                assert!(std::ptr::eq(record.witness(), receipt));
                let last = record.get(1);
                assert_eq!([record.get(0), last], [Some(bit), Some(!bit)]);
                assert_eq!(
                    pending.steps(),
                    [desc::Step::append(desc::Term::Constant(last.unwrap()))]
                );
            };
            check_cut(&residual, &store);
            for _ in 0..2 {
                let Progress::Paused {
                    error,
                    residual: same_cut,
                } = residual.resume(&mut store, small)
                else {
                    panic!("retry at the same prefix limit must pause again");
                };
                assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
                check_cut(&same_cut, &store);
                residual = same_cut;
            }

            let Progress::Stopped(execution) =
                residual.resume(&mut store, Limits { prefix: 2, ..small })
            else {
                panic!("the same pending append fits the increased prefix limit");
            };
            assert_eq!(
                pending.steps(),
                [desc::Step::append(desc::Term::Constant(!bit))]
            );
            assert_eq!(execution.stop(), Stop::Completed);
            assert_eq!(execution.stage(), 1);
            assert!(std::ptr::eq(execution.prepared(), &prepared));
            assert_eq!(execution.receipt_count(), 2);
            let receipt = execution.receipt(0).unwrap();
            let first = execution.successful_for_tail(0).unwrap();
            assert_eq!(first.producer(), 0);
            assert!(std::ptr::eq(first.source(), prepared.source()));
            assert!(std::ptr::eq(first.receipt(), receipt));
            assert_eq!(receipt.owner(), Some(attempted));
            assert_eq!(first.snapshot().prefix, [bit]);
            let record = execution.record_for_tail(0).unwrap();
            assert!(std::ptr::eq(record.witness(), receipt));
            assert_eq!([record.get(0), record.get(1)], [Some(bit), Some(!bit)]);
            let second = execution.receipt(1).unwrap();
            assert!(std::ptr::eq(execution.last(), second));
            assert!(!std::ptr::eq(record.witness(), second));
            assert_eq!(
                second.outcome().resource.as_ref().unwrap().prefix,
                [bit, !bit]
            );
            let owner = execution.owner().unwrap();
            assert_eq!(second.owner(), Some(owner));
            assert_eq!(store.view(owner).unwrap().prefix, [bit, !bit]);
            assert_eq!(
                store.trace(),
                [first_write, desc::Event::Write { key, bit: !bit }]
            );
        }
    }

    #[test]
    fn copied_short_receipt_field_outlives_the_prepared_run() {
        for bit in [false, true] {
            let copied_before_resume = {
                let prepared = named_short_last(bit);
                let mut store = desc::Store::new().unwrap();
                let owner = store.allocate(2);
                let small = Limits {
                    prefix: 1,
                    trace: 2,
                };
                let Progress::Paused { error, residual } =
                    prepared.start(&mut store, owner, small).unwrap()
                else {
                    panic!("the second append must pause at the prefix limit");
                };
                assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
                let pending_record = residual.record_for_tail(0).unwrap();
                assert!(std::ptr::eq(
                    pending_record.witness(),
                    residual.receipt(0).unwrap()
                ));
                assert!(residual.receipt(1).is_none());
                let historical_first = pending_record.get(0).unwrap();
                let [
                    desc::Step {
                        kind: desc::Kind::Append,
                        term: desc::Term::Constant(pending_operand),
                        ..
                    },
                ] = residual.pending().steps()
                else {
                    panic!("the pending append must have its selected literal operand");
                };
                assert_eq!(!*pending_operand, historical_first);

                let Progress::Stopped(execution) =
                    residual.resume(&mut store, Limits { prefix: 2, ..small })
                else {
                    panic!("the pending append must complete at the increased limit");
                };
                assert_eq!(execution.stop(), Stop::Completed);
                let completed_record = execution.record_for_tail(0).unwrap();
                assert!(std::ptr::eq(
                    completed_record.witness(),
                    execution.receipt(0).unwrap()
                ));
                assert!(!std::ptr::eq(
                    completed_record.witness(),
                    execution.receipt(1).unwrap()
                ));
                assert_eq!(completed_record.get(0), Some(historical_first));
                historical_first
            };
            assert_eq!(copied_before_resume, bit);
        }
    }

    #[test]
    fn matching_cuts_borrow_their_own_receipts() {
        let source = source(COALESCING);
        let admitted = admit(source).unwrap();
        let prepared = plan(Kind::Short, true, owned::Pure::Parameter(0), false, 1);
        let mut first_store = desc::Store::new().unwrap();
        let mut second_store = desc::Store::new().unwrap();
        let limits = Limits {
            prefix: 1,
            trace: 2,
        };
        let [first, second] = [&mut first_store, &mut second_store].map(|store| {
            let owner = store.allocate(2);
            let Progress::Paused { error, residual } =
                prepared.start(store, owner, limits).unwrap()
            else {
                panic!("the second append must pause at the prefix limit");
            };
            assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
            assert_eq!(residual.stage(), 1);
            assert_eq!(residual.receipt_count(), 1);
            assert_eq!(
                residual.successful_for_tail(0).unwrap().snapshot().prefix,
                [true]
            );
            residual
        });

        let first_bound = admitted.bind_at_cut(&first, 0, Kind::Short).unwrap();
        let second_bound = admitted.bind_at_cut(&second, 0, Kind::Short).unwrap();
        for (cut, bound) in [(&first, &first_bound), (&second, &second_bound)] {
            assert_eq!(
                (bound.source().source(), bound.display(), bound.tail()),
                (source, Kind::Short, 0)
            );
            let record = bound.record();
            assert_eq!(record.len(), 2);
            assert_eq!([record.get(0), record.get(1)], [Some(true), Some(false)]);
            assert!(std::ptr::eq(record.witness(), cut.receipt(0).unwrap()));
        }
        // The borrows are compared only while both journals are live.
        assert!(!std::ptr::eq(
            first_bound.record().witness(),
            second_bound.record().witness()
        ));
    }

    #[test]
    fn tail_zero_keeps_its_singleton_snapshot_after_a_second_commit() {
        let admitted = admit(source(COALESCING)).unwrap();
        let prepared = plan(Kind::Short, true, owned::Pure::Parameter(0), false, 2);
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(3);
        let limits = Limits {
            prefix: 2,
            trace: 3,
        };
        let Progress::Paused { error, residual } =
            prepared.start(&mut store, owner, limits).unwrap()
        else {
            panic!("the third append must pause at the prefix limit");
        };
        assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
        assert_eq!(residual.stage(), 2);
        assert_eq!(residual.receipt_count(), 2);

        let first = residual.successful_for_tail(0).unwrap();
        assert_eq!(first.snapshot().prefix, [true]);
        let bound = admitted.bind_at_cut(&residual, 0, Kind::Short).unwrap();
        assert_eq!(bound.tail(), 0);
        assert!(std::ptr::eq(bound.record().witness(), first.receipt()));
        assert_eq!(bound.record().len(), 2);
        assert_eq!(
            [bound.record().get(0), bound.record().get(1)],
            [Some(true), Some(false)]
        );

        let second = residual.successful_for_tail(1).unwrap();
        assert_eq!(second.snapshot().prefix, [true, true]);
        let newer = residual.record_for_tail(1).unwrap();
        assert!(std::ptr::eq(newer.witness(), second.receipt()));
        assert_eq!(newer.len(), 2);
        assert_eq!([newer.get(0), newer.get(1)], [Some(true), Some(false)]);
        assert!(matches!(
            admitted.bind_at_cut(&residual, 1, Kind::Short),
            Err(BindError::Receipt)
        ));
    }

    #[test]
    fn the_continuation_selects_long_after_short_parents_coalesce() {
        let mut source = source(COALESCING);
        let returns_short = source.continuation.short;
        let returns_long = source.continuation.long;
        source.continuation = Continuation {
            left: returns_long,
            right: returns_long,
            other: returns_short,
            short: returns_long,
            long: returns_short,
        };

        let admitted = admit(source).unwrap();
        at_cut(Kind::Long, true, false, |residual| {
            let bound = admitted.bind_at_cut(residual, 0, Kind::Long).unwrap();
            assert_eq!(bound.display(), Kind::Long);
            let record = bound.record();
            assert_eq!(record.len(), 3);
            assert_eq!(
                [record.get(0), record.get(1), record.get(2)],
                [Some(false), Some(true), Some(true)]
            );
            assert!(matches!(
                admitted.bind_at_cut(residual, 0, Kind::Short),
                Err(BindError::Display)
            ));
        });
    }

    #[test]
    fn malformed_rows_fail_even_when_no_parent_is_available() {
        let empty = Producer {
            left: false,
            right: false,
            other: false,
        };
        let mut source = source(empty);
        assert!(admit(source).is_ok());
        source.continuation.other = Row {
            short: true,
            long: false,
        };
        assert_eq!(admit(source), Err(AdmissionError::Continuation));

        source.continuation.other.long = true;
        source.continuation.long = source.continuation.other;
        assert_eq!(admit(source), Err(AdmissionError::Continuation));
    }

    #[test]
    fn wrong_visible_entry_fails_at_the_correct_length() {
        let admitted = admit(source(COALESCING)).unwrap();
        at_cut(Kind::Short, true, true, |residual| {
            let record = residual.record_for_tail(0).unwrap();
            assert_eq!(record.len(), 2);
            assert_eq!((record.get(0), record.get(1)), (Some(true), Some(true)));
            assert!(matches!(
                admitted.bind_at_cut(residual, 0, Kind::Short),
                Err(BindError::Entry)
            ));
        });
    }

    #[test]
    fn a_reordered_short_record_is_refused_against_its_own_snapshot() {
        let admitted = admit(source(COALESCING)).unwrap();
        let prepared = plan(Kind::Short, true, owned::Pure::Constant(false), false, 1);
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(2);

        pause_then_resume(&prepared, &mut store, owner, &[false], true, |residual| {
            assert_eq!(residual.prepared().source().captures(), &[true]);
            let record = residual.record_for_tail(0).unwrap();
            assert!(std::ptr::eq(record.witness(), residual.receipt(0).unwrap()));
            assert_eq!(record.len(), 2);
            assert_eq!([record.get(0), record.get(1)], [Some(true), Some(false)]);
            assert!(matches!(
                admitted.bind_at_cut(residual, 0, Kind::Short),
                Err(BindError::Entry)
            ));
        });
    }

    #[test]
    fn a_matching_record_with_a_two_bit_snapshot_is_refused() {
        let admitted = admit(source(COALESCING)).unwrap();
        let prepared = plan(Kind::Short, true, owned::Pure::Parameter(0), false, 1);
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(3);
        let seed =
            desc::Program::new(0, vec![desc::Step::append(desc::Term::Constant(true))]).unwrap();
        let (outcome, renewed) = store.run(&seed, owner, &[]).unwrap();
        assert_eq!(outcome.tag, desc::Tag::Ok);

        pause_then_resume(
            &prepared,
            &mut store,
            renewed.unwrap(),
            &[true, true],
            true,
            |residual| {
                let actual = residual.receipt(0).unwrap();
                let record = residual.record_for_tail(0).unwrap();
                assert!(std::ptr::eq(record.witness(), actual));
                assert_eq!(record.len(), 2);
                assert_eq!([record.get(0), record.get(1)], [Some(true), Some(false)]);
                assert!(matches!(
                    admitted.bind_at_cut(residual, 0, Kind::Short),
                    Err(BindError::Receipt)
                ));
            },
        );
    }

    #[test]
    fn a_wrong_third_long_entry_is_refused() {
        let admitted = admit(source(Producer {
            left: false,
            right: false,
            other: true,
        }))
        .unwrap();
        at_cut(Kind::Long, true, true, |residual| {
            let record = residual.record_for_tail(0).unwrap();
            assert_eq!(record.len(), 3);
            assert_eq!(
                [record.get(0), record.get(1), record.get(2)],
                [Some(false), Some(true), Some(false)]
            );
            assert!(matches!(
                admitted.bind_at_cut(residual, 0, Kind::Long),
                Err(BindError::Entry)
            ));
        });
    }

    #[test]
    fn disjoint_other_parent_binds_the_three_entry_fiber() {
        let source = source(Producer {
            left: false,
            right: false,
            other: true,
        });
        let admitted = admit(source).unwrap();
        let short = admit(super::source(COALESCING)).unwrap();
        at_cut(Kind::Long, true, false, |residual| {
            let bound = admitted.bind_at_cut(residual, 0, Kind::Long).unwrap();
            assert_eq!(
                (bound.source().source(), bound.display(), bound.tail()),
                (source, Kind::Long, 0)
            );
            assert!(std::ptr::eq(
                bound.record().witness(),
                residual.receipt(0).unwrap()
            ));
            assert_eq!(bound.record().len(), 3);
            assert_eq!(
                (
                    bound.record().get(0),
                    bound.record().get(1),
                    bound.record().get(2)
                ),
                (Some(false), Some(true), Some(true))
            );
            assert!(matches!(
                admitted.bind_at_cut(residual, 0, Kind::Short),
                Err(BindError::Display)
            ));
            assert!(matches!(
                admitted.bind_at_cut(residual, 1, Kind::Long),
                Err(BindError::Receipt)
            ));
            assert!(matches!(
                short.bind_at_cut(residual, 0, Kind::Short),
                Err(BindError::Length)
            ));
        });
    }

    #[test]
    fn distinct_gate_parents_are_refused_during_formation() {
        let producer = Producer {
            other: true,
            ..COALESCING
        };
        assert_eq!(admit(source(producer)), Err(AdmissionError::Producer));
    }
}
