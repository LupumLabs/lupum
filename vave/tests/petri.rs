//! Source selection preserves actual Petri returns and complete borrowed captures.

use minerva::metis::{
    AffineContent, AffineDuration, AffinePreparationError,
    petri_fusion::{ControllerAction, Execution, Outcome, Request},
};
use proptest::prelude::*;
use vav::{
    boolean,
    telescope::{
        Context, Environment, Field, Value,
        substitution::{Substitution, Term},
    },
    vector,
};
use vave::{Stage, petri};

fn program(body: &str) -> vector::Program {
    let source =
        format!("fn select(p0: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}");
    let term = boolean::Program::parse(source.parse().unwrap())
        .unwrap()
        .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    vector::Program::new(boolean::Quotation::new(term, bytes).unwrap()).unwrap()
}

fn choice(request: Request) -> petri::Choice {
    petri::Choice {
        when_false: request,
        when_true: request,
    }
}

fn grant() -> Request {
    Request::Controller(ControllerAction::Grant)
}

fn acknowledge() -> Request {
    Request::Controller(ControllerAction::Acknowledge)
}

fn delay() -> Request {
    Request::Delay(AffineDuration::new(1, 1).unwrap())
}

fn at_contact() -> Execution<'static> {
    let (owner, granted) = Execution::start(3).unwrap().execute(grant(), true);
    assert!(matches!(granted.outcome(), Outcome::Committed(_)));
    let (owner, advanced) = owner.execute(delay(), true);
    assert!(matches!(advanced.outcome(), Outcome::Committed(_)));
    owner
}

#[test]
fn selected_cycle_retains_complete_captures_and_reads_retired_content() {
    let context = Context::new(vec![Field::Boolean, Field::Length, Field::Vector(1)]).unwrap();
    let input = Environment::new(
        &context,
        vec![
            Value::Boolean(true),
            Value::Length(2),
            Value::Vector(vec![false, true]),
        ],
    )
    .unwrap();
    let map = Substitution::identity(&context);
    let first = petri::Choice {
        when_false: grant(),
        when_true: Request::Reset,
    };
    let then = petri::Choice {
        when_false: delay(),
        when_true: acknowledge(),
    };
    let acquire = petri::Prepared::new(
        program("p0")
            .capture_view(map.view(&input).unwrap(), 2)
            .unwrap(),
        0,
        first,
        then,
    );
    let finish = petri::Prepared::new(
        program("p0")
            .capture_view(map.view(&input).unwrap(), 2)
            .unwrap(),
        1,
        first,
        then,
    );
    let (owner, prefix) = acquire.run(Execution::start(3).unwrap(), true, true);
    assert_eq!(owner.marking(), &[0, 1, 0]);
    assert_eq!(owner.remaining(), 2);
    assert_eq!(prefix.first().unwrap().request(), grant());
    assert_eq!(prefix.then().unwrap().request(), delay());
    let (owner, report) = finish.run(owner, true, true);
    assert_eq!(owner.marking(), &[1, 0, 0]);
    assert_eq!(*owner.local(), AffineContent::new(0, 1).unwrap());
    assert_eq!(owner.remaining(), 0);
    assert!(
        matches!(report.first().unwrap().outcome(), Outcome::Committed(retired)
        if retired.numerator() == retired.denominator())
    );
    assert_eq!(report.then().unwrap().request(), acknowledge());
    assert_eq!(report.selection(Stage::Then).unwrap().index(), 1);
    for stage in [Stage::First, Stage::Then] {
        let application = report.selection(stage).unwrap();
        assert!(std::ptr::eq(application.captured(), finish.source()));
        for field in 0..context.fields().len() {
            assert!(std::ptr::eq(
                application.captured().environment().get(field).unwrap(),
                &input.values()[field],
            ));
        }
    }
    assert!(std::ptr::eq(report.source(), &finish));
    assert!(matches!(
        report.outcome(),
        petri::Outcome::Returned {
            stage: Stage::Then,
            ..
        }
    ));
}

#[test]
fn empty_selection_preserves_the_original_owner_without_a_request() {
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let input = Environment::new(&context, vec![Value::Length(0), Value::Vector(vec![])]).unwrap();
    let map = Substitution::identity(&context);
    let prepared = petri::Prepared::new(
        program("true")
            .capture_view(map.view(&input).unwrap(), 1)
            .unwrap(),
        0,
        choice(grant()),
        choice(delay()),
    );
    let owner = Execution::start(0).unwrap();
    let storage = owner.marking().as_ptr();
    let (owner, report) = prepared.run(owner, false, true);
    assert_eq!(storage, owner.marking().as_ptr());
    assert_eq!(owner.marking(), &[1, 0, 0]);
    assert_eq!(owner.remaining(), 0);
    assert!(!report.commit());
    assert!(report.next_commit());
    assert!(report.first().is_none());
    assert!(report.then().is_none());
    assert!(matches!(
        report.outcome(),
        petri::Outcome::NotSelected {
            stage: Stage::First,
            index: 0
        }
    ));
}

#[test]
fn producer_refusal_and_cancellation_never_select_the_continuation() {
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let input =
        Environment::new(&context, vec![Value::Length(1), Value::Vector(vec![true])]).unwrap();
    let map = Substitution::identity(&context);
    for (request, commit) in [(Request::Reset, true), (grant(), false)] {
        let prepared = petri::Prepared::new(
            program("p0")
                .capture_view(map.view(&input).unwrap(), 1)
                .unwrap(),
            0,
            choice(request),
            choice(delay()),
        );
        let (owner, report) = prepared.run(Execution::start(3).unwrap(), commit, true);
        assert_eq!(owner.marking(), &[1, 0, 0]);
        assert_eq!(owner.remaining(), 3);
        assert_eq!(*owner.local(), AffineContent::new(0, 1).unwrap());
        assert!(report.selection(Stage::Then).is_none());
        assert!(report.then().is_none());
        let outcome = report.first().unwrap().outcome();
        if commit {
            assert!(matches!(
                outcome,
                Outcome::Refused(AffinePreparationError::Selection(_))
            ));
        } else {
            assert_eq!(outcome, &Outcome::Cancelled);
        }
    }
}

#[test]
fn continuation_selection_refusal_retains_the_committed_reset() {
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let input =
        Environment::new(&context, vec![Value::Length(1), Value::Vector(vec![true])]).unwrap();
    let map = Substitution::identity(&context);
    let prepared = petri::Prepared::new(
        program("p0")
            .capture_view(map.view(&input).unwrap(), 1)
            .unwrap(),
        0,
        choice(Request::Reset),
        choice(acknowledge()),
    );
    let (owner, report) = prepared.run(at_contact(), true, true);
    assert_eq!(owner.marking(), &[0, 0, 1]);
    assert_eq!(*owner.local(), AffineContent::new(0, 1).unwrap());
    assert_eq!(owner.remaining(), 1);
    assert!(matches!(
        report.first().unwrap().outcome(),
        Outcome::Committed(_)
    ));
    assert!(report.then().is_none());
    assert!(matches!(
        report.outcome(),
        petri::Outcome::NotSelected {
            stage: Stage::Then,
            index: 1
        }
    ));
    let (owner, acknowledgement) = owner.execute(acknowledge(), true);
    assert!(matches!(acknowledgement.outcome(), Outcome::Committed(_)));
    assert_eq!(owner.marking(), &[1, 0, 0]);
}

#[test]
fn a_tail_stop_keeps_the_producer_and_its_current_owner() {
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let input =
        Environment::new(&context, vec![Value::Length(1), Value::Vector(vec![true])]).unwrap();
    let map = Substitution::identity(&context);
    for (tail, next_commit) in [(Request::Reset, true), (delay(), false)] {
        let prepared = petri::Prepared::new(
            program("p0")
                .capture_view(map.view(&input).unwrap(), 1)
                .unwrap(),
            0,
            choice(grant()),
            choice(tail),
        );
        let (owner, report) = prepared.run(Execution::start(3).unwrap(), true, next_commit);
        assert!(matches!(
            report.first().unwrap().outcome(),
            Outcome::Committed(_)
        ));
        assert_eq!(owner.marking(), &[0, 1, 0]);
        assert_eq!(*owner.local(), AffineContent::new(0, 1).unwrap());
        assert_eq!(owner.remaining(), 2);
        if next_commit {
            assert_eq!(
                report.then().unwrap().outcome(),
                &Outcome::Refused(AffinePreparationError::Guard)
            );
        } else {
            assert_eq!(report.then().unwrap().outcome(), &Outcome::Cancelled);
        }
    }
}

proptest! {
    #[test]
    fn capture_composition_preserves_client_observations(
        values in prop::collection::vec(any::<bool>(), 0..16),
        flag in any::<bool>(),
        discarded in any::<bool>(),
        index in 0usize..20,
        body in prop::sample::select(vec!["p0", "!p0", "true", "false"]),
        commit in any::<bool>(),
        next_commit in any::<bool>(),
        contact in any::<bool>(),
    ) {
        let source = Context::new(vec![Field::Boolean, Field::Boolean, Field::Length, Field::Vector(2)]).unwrap();
        let middle_context = Context::new(vec![Field::Boolean, Field::Boolean, Field::Length,
            Field::Vector(2), Field::Vector(2)]).unwrap();
        let target = Context::new(vec![Field::Boolean, Field::Length, Field::Vector(1),
            Field::Boolean, Field::Vector(1)]).unwrap();
        let copied_entries = values.len() * 2;
        let input = Environment::new(&source, vec![Value::Boolean(flag), Value::Boolean(discarded),
            Value::Length(values.len()), Value::Vector(values)]).unwrap();
        let before = Substitution::new(&source, &middle_context, vec![Term::Parameter(0),
            Term::Parameter(0), Term::Parameter(2), Term::Parameter(3), Term::Parameter(3)]).unwrap();
        let after = Substitution::new(&middle_context, &target, vec![Term::Parameter(1),
            Term::Parameter(2), Term::Parameter(4), Term::Literal(Value::Boolean(true)),
            Term::Parameter(3)]).unwrap();
        let composed = after.compose(&before, 0).unwrap();
        let middle = before.apply(&input, copied_entries).unwrap();
        let first = petri::Choice { when_false: grant(), when_true: Request::Reset };
        let tail = petri::Choice { when_false: delay(), when_true: acknowledge() };
        let direct = petri::Prepared::new(program(body).capture_view(composed.view(&input).unwrap(), 2).unwrap(),
            index, first, tail);
        let sequential = petri::Prepared::new(program(body).capture_view(after.view(&middle).unwrap(), 2).unwrap(),
            index, first, tail);
        let owner = || if contact { at_contact() } else { Execution::start(3).unwrap() };
        let (left_owner, left) = direct.run(owner(), commit, next_commit);
        let (right_owner, right) = sequential.run(owner(), commit, next_commit);
        prop_assert_eq!(left_owner.marking(), right_owner.marking());
        prop_assert_eq!(left_owner.local(), right_owner.local());
        prop_assert_eq!(left_owner.remaining(), right_owner.remaining());
        prop_assert_eq!(left.first(), right.first());
        prop_assert_eq!(left.then(), right.then());
        prop_assert_eq!(left.commit(), right.commit());
        prop_assert_eq!(left.next_commit(), right.next_commit());
        prop_assert!(std::ptr::eq(left.source(), &direct));
        prop_assert!(std::ptr::eq(right.source(), &sequential));
        prop_assert!(std::ptr::eq(left.source().source().environment().context(), &target));
        prop_assert!(std::ptr::eq(right.source().source().environment().context(), &target));
        prop_assert_eq!(left.source().source().field(), 2);
        prop_assert_eq!(right.source().source().field(), 2);
        prop_assert_eq!(left.source().source().source().body().checked_bytes().as_bytes(),
            right.source().source().source().body().checked_bytes().as_bytes());
        for field in 0..target.fields().len() {
            match (left.source().source().environment().get(field), right.source().source().environment().get(field)) {
                (Some(Value::Boolean(a)), Some(Value::Boolean(b))) => prop_assert_eq!(a, b),
                (Some(Value::Length(a)), Some(Value::Length(b))) => prop_assert_eq!(a, b),
                (Some(Value::Vector(a)), Some(Value::Vector(b))) => prop_assert_eq!(a, b),
                _ => prop_assert!(false, "capture field {field} differs"),
            }
        }
        for stage in [Stage::First, Stage::Then] {
            for report in [&left, &right] {
                if let Some(selection) = report.selection(stage) {
                    prop_assert!(std::ptr::eq(selection.captured(), report.source().source()));
                }
            }
            let readout = |report: &petri::Report<'_, '_, '_>| report.selection(stage).map(|selection|
                (selection.index(), selection.value()));
            prop_assert_eq!(readout(&left), readout(&right));
        }
        match (left.outcome(), right.outcome()) {
            (petri::Outcome::NotSelected { stage: a, index: i }, petri::Outcome::NotSelected { stage: b, index: j }) => {
                prop_assert_eq!(a, b);
                prop_assert_eq!(i, j);
            }
            (petri::Outcome::Returned { stage: a, record: x }, petri::Outcome::Returned { stage: b, record: y }) => {
                prop_assert_eq!(a, b);
                prop_assert_eq!(x, y);
            }
            _ => prop_assert!(false, "client outcomes differ"),
        }
    }

    #[test]
    fn returned_records_account_for_the_actual_owner(
        values in prop::collection::vec(any::<bool>(), 0..16),
        index in 0usize..20,
        invert in any::<bool>(),
        commit in any::<bool>(),
        next_commit in any::<bool>(),
        budget in 0u64..5,
    ) {
        let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
        let input = Environment::new(&context, vec![Value::Length(values.len()), Value::Vector(values.clone())]).unwrap();
        let map = Substitution::identity(&context);
        let prepared = petri::Prepared::new(
            program(if invert { "!p0" } else { "p0" }).capture_view(map.view(&input).unwrap(), 1).unwrap(),
            index,
            petri::Choice { when_false: grant(), when_true: Request::Reset },
            petri::Choice { when_false: delay(), when_true: acknowledge() },
        );
        let (owner, report) = prepared.run(Execution::start(budget).unwrap(), commit, next_commit);
        let mut spent = 0;
        for record in [report.first(), report.then()].into_iter().flatten() {
            if matches!(record.outcome(), Outcome::Committed(_)) && !matches!(record.request(), Request::Delay(_)) {
                spent += 1;
            }
        }
        prop_assert_eq!(owner.remaining() + spent, budget);
        prop_assert_eq!(owner.marking().iter().sum::<u64>(), 1);
        prop_assert!(owner.local().numerator() <= owner.local().denominator());
        prop_assert_eq!(report.first().is_some(), index < values.len());
        if let Some(selection) = report.selection(Stage::First) {
            prop_assert_eq!(selection.value(), values[index] ^ invert);
            prop_assert!(std::ptr::eq(selection.captured(), prepared.source()));
        }
        if let Some(first) = report.first()
            && !matches!(first.outcome(), Outcome::Committed(_)) {
            prop_assert!(report.then().is_none());
            prop_assert!(report.selection(Stage::Then).is_none());
        }
    }
}
