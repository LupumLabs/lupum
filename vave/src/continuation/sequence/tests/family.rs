use super::*;
use vav::finite::{Budget, Code, Error, Value};

fn fin(width: usize) -> Code {
    Code::fin(width, Budget::MAX).unwrap()
}

#[test]
fn stage_errors_distinguish_absence_from_entered_stops() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 3);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 0, ..ROOM })
            .unwrap(),
    );
    assert!(matches!(
        residual.successful_for_tail(0),
        Err(StageError::Missing)
    ));
    assert!(matches!(
        residual.successful_for_tail(2),
        Err(StageError::Tail)
    ));
    assert!(matches!(
        residual.successful_for_tail(usize::MAX),
        Err(StageError::Tail)
    ));
    for (operation, tag) in [
        (owned::Operation::RefuseAfterAppend, desc::Tag::Refusal),
        (owned::Operation::FaultAfterAppend, desc::Tag::Fault),
    ] {
        for at in [0, 1] {
            let mut operations = [owned::Operation::Append; 3];
            operations[at] = operation;
            let plan = super::plan(&operations, vec![], 1);
            let (mut store, owner) = seeded(&[], 3);
            let execution = stopped(plan.start(&mut store, owner, ROOM).unwrap());
            assert!(matches!(execution.successful_for_tail(at),
                Err(StageError::NonSuccessful(actual)) if actual == tag));
            if at == 0 {
                assert!(matches!(
                    execution.successful_for_tail(1),
                    Err(StageError::Missing)
                ));
            } else {
                let family = execution
                    .successful_for_tail(0)
                    .unwrap()
                    .family(fin(2), fin(3), 4)
                    .unwrap();
                assert_eq!(family.normalize(&Value::Index(2)).unwrap().count(), 1);
            }
        }
    }
}

#[test]
fn exact_captures_and_all_tails_supply_rows_after_an_early_stop() {
    let tail = |condition, body| {
        source::Tail::new(
            owned::Operation::Append,
            record::Program::new(
                assignment::Quotation::new(
                    quotation(3, condition),
                    assignment::Lengths {
                        when_false: 1,
                        when_true: 2,
                    },
                )
                .unwrap(),
                record::Body::value(boolean(3, body)).unwrap(),
            )
            .unwrap(),
            record::continuation::Continuation::new(false, quotation(2, "p0 && p1")).unwrap(),
        )
    };
    for captures in [[true, false], [false, true]] {
        let plan = Prepared::new(
            source::Program::admit(
                source::Source {
                    parameters: 2,
                    first: source::First {
                        operation: owned::Operation::Append,
                        argument: owned::Pure::Constant(false),
                    },
                    tails: vec![tail("p1", "p2"), tail("p2", "p1")],
                },
                3,
            )
            .unwrap()
            .capture(captures.to_vec())
            .unwrap(),
        )
        .unwrap();
        let (mut store, owner) = seeded(&[], 3);
        let (_, residual) = paused(
            plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
                .unwrap(),
        );
        let stage = residual.successful_for_tail(0).unwrap();
        assert!(std::ptr::eq(stage.source(), plan.source()));
        assert_eq!(stage.source().captures(), captures);
        let family = stage.family(fin(2), fin(2), 4).unwrap();
        assert_eq!(
            family.rows(),
            (
                &[captures[1], captures[0]][..],
                &[captures[1], captures[0]][..]
            )
        );
        assert!(matches!(
            residual.successful_for_tail(1),
            Err(StageError::Missing)
        ));
    }
}

#[test]
fn construction_keeps_operands_and_payload_refusals_keep_finite_semantics() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 3);
    let execution = stopped(plan.start(&mut store, owner, ROOM).unwrap());
    let refusal = match execution
        .successful_for_tail(0)
        .unwrap()
        .family(fin(2), fin(3), 3)
    {
        Ok(_) => panic!("both complete rows require four entries"),
        Err(refusal) => refusal,
    };
    let (error, even, odd) = refusal.into_parts();
    assert_eq!(
        error,
        vav::sequence_family::Error::ProfileEntries {
            required: 4,
            limit: 3
        }
    );
    assert_eq!(even.width(), 2);
    assert_eq!(odd.width(), 3);
    let family = execution
        .successful_for_tail(0)
        .unwrap()
        .family(even, odd, 4)
        .unwrap();
    assert!(matches!(
        family.normalize(&Value::Index(3)),
        Err(Error::Index)
    ));
    assert!(matches!(
        family.normalize(&Value::Left(Box::new(Value::Index(0)))),
        Err(Error::Shape)
    ));
    let zero = execution
        .successful_for_tail(0)
        .unwrap()
        .family(fin(0), fin(0), 4)
        .unwrap();
    assert!(matches!(
        zero.normalize(&Value::Index(0)),
        Err(Error::Index)
    ));

    let collapsed = super::plan(&[owned::Operation::Append; 2], vec![], 0);
    let (mut store, owner) = seeded(&[], 2);
    let execution = stopped(collapsed.start(&mut store, owner, ROOM).unwrap());
    let refusal = match execution
        .successful_for_tail(0)
        .unwrap()
        .family(fin(7), fin(9), 2)
    {
        Ok(_) => panic!("equal rows require equal widths"),
        Err(refusal) => refusal,
    };
    let (error, even, odd) = refusal.into_parts();
    assert_eq!(
        error,
        vav::sequence_family::Error::IncompatibleWidths { even: 7, odd: 9 }
    );
    assert_eq!((even.width(), odd.width()), (7, 9));
}

proptest! {
    #[test]
    fn actual_occurrence_counts_survive_resume_and_interleaved_store_changes(
        prefix in prop::collection::vec(any::<bool>(), 0..9),
        captures in prop::collection::vec(any::<bool>(), 0..4),
    ) {
        let plan = plan(&[owned::Operation::Append; 4], captures, usize::MAX);
        let (mut store, owner) = seeded(&prefix, 5);
        let first_count = prefix.len() + 1;
        let (_, residual) = paused(plan.start(&mut store, owner, Limits { prefix: first_count, ..ROOM }).unwrap());
        let original_owner = residual.attempted();
        {
            let family = residual.successful_for_tail(0).unwrap().family(fin(2), fin(3), 6).unwrap();
            let width = if first_count.is_multiple_of(2) { 2 } else { 3 };
            let value = Value::Index(width - 1);
            let normal = family.normalize(&value).unwrap();
            let other = store.allocate(1);
            let _ = store.run(&primitive(owned::Operation::Append, true), other, &[]).unwrap();
            prop_assert_eq!(normal.count(), first_count);
            prop_assert_eq!(normal.normal().width(), width);
            prop_assert_eq!(normal.decode(), Ok(value));
            prop_assert_eq!(normal.producer(), 0);
            prop_assert!(std::ptr::eq(normal.receipt(), residual.receipt(0).unwrap()));
            prop_assert_eq!(residual.record_for_tail(0).unwrap().len(),
                if first_count.is_multiple_of(2) { 0 } else { usize::MAX });
            prop_assert_eq!(residual.receipt_count(), 1);
        }
        let execution = stopped(residual.resume(&mut store, ROOM));
        prop_assert_eq!(execution.stop(), Stop::Completed);
        prop_assert_eq!(execution.receipt_count(), 4);
        prop_assert_eq!(store.view(original_owner), Err(desc::Refusal::Stale));
        let final_owner = execution.owner().unwrap();
        prop_assert_eq!(store.view(final_owner).unwrap().prefix.len(), first_count + 3);
        for index in 0..3 {
            let family = execution.successful_for_tail(index).unwrap().family(fin(2), fin(3), 6).unwrap();
            let count = first_count + index;
            let normal = family.normalize(&Value::Index(0)).unwrap();
            prop_assert_eq!(family.stage().producer(), index);
            prop_assert!(std::ptr::eq(family.stage().receipt(), execution.receipt(index).unwrap()));
            prop_assert_eq!(normal.count(), count);
            prop_assert_eq!(normal.producer(), index);
            prop_assert!(std::ptr::eq(normal.family().source(), plan.source()));
            prop_assert_eq!(normal.normal().width(), if count.is_multiple_of(2) { 2 } else { 3 });
            prop_assert_eq!(family.stage().snapshot().prefix.len(), count);
        }
        let family = execution.successful_for_tail(2).unwrap().family(fin(2), fin(3), 6).unwrap();
        let normal = family.normalize(&Value::Index(0)).unwrap();
        let (_, renewed) = store.run(&primitive(owned::Operation::Append, true), final_owner, &[]).unwrap();
        prop_assert_eq!(store.view(final_owner), Err(desc::Refusal::Stale));
        prop_assert_eq!(store.view(renewed.unwrap()).unwrap().prefix.len(), first_count + 4);
        prop_assert_eq!(normal.count(), first_count + 2);
        prop_assert!(matches!(execution.successful_for_tail(3), Err(StageError::Tail)));
    }
}
