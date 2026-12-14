//! The public facade retains occurrence identity, source binding and typed refusals.

use minerva::presentation::{
    AdmissionError, ClosedView, Endpoint, Final, Incidence, InterpretationError, InterpretedPath,
    InterpretedWord, PathError, RootError, Successor, SurfaceModel, Terminal, WordError,
};

#[derive(Debug, PartialEq, Eq)]
struct Action;

#[derive(Debug, PartialEq, Eq)]
enum Failure {
    Unavailable,
}

struct Model {
    refused_slot: Option<usize>,
}

impl SurfaceModel for Model {
    type State = u8;
    type Action = Action;
    type Error = Failure;

    fn initial(&self, index: usize) -> Result<Option<u8>, Failure> {
        Ok((index == 0).then_some(0))
    }

    fn successor(&self, state: &u8, slot: usize) -> Result<Successor<u8, Action>, Failure> {
        if self.refused_slot == Some(slot) {
            return Err(Failure::Unavailable);
        }
        Ok(if slot >= 2 {
            Successor::End
        } else if *state == 0 {
            Successor::Step {
                action: Action,
                state: 1,
            }
        } else {
            Successor::Disabled
        })
    }
}

struct FinalOne;

impl Final<u8> for FinalOne {
    type Refusal = u8;

    fn accepts(&self, state: &u8) -> Result<(), u8> {
        if *state == 1 { Ok(()) } else { Err(*state) }
    }
}

fn view(model: &Model) -> ClosedView<'_, Model, 2, 2> {
    ClosedView::new(
        model,
        [0, 1],
        [Incidence::new(0, 1), Incidence::new(0, 1)],
        [0, 1],
        3,
    )
    .unwrap()
}

#[test]
fn public_occurrences_retain_non_clone_actions_and_potentia_identity() {
    let model = Model { refused_slot: None };
    let view = view(&model);
    let root = view.root(0, 0, 1).unwrap();
    let unit: InterpretedPath<'_, Model, 2, 2, 2> = view.interpret(root.identity::<2>());
    assert!(unit.unwrap().actions().is_empty());
    let first: InterpretedWord<'_, Model, 2, 2, 2> = view.interpret_word(0, &[0]);
    let first = first.unwrap();
    let alternate = view.interpret_word::<2>(0, &[1]).unwrap();
    let original: potentia::Path<'_, u8, 2, 2, 2> = first.path();
    assert_eq!(original.arrow_indices(), &[0]);
    assert_eq!(alternate.path().arrow_indices(), &[1]);
    assert_eq!(first.actions(), alternate.actions());
    assert_eq!(view.terminal_at(0, &FinalOne), Some(Terminal::Live));
    assert_eq!(
        view.terminal(first.path().target(), &FinalOne).unwrap(),
        Terminal::Final
    );
}

#[test]
fn public_admission_errors_retain_row_budget_and_model_failure() {
    let arrows = [Incidence::new(0, 1), Incidence::new(0, 1)];
    let model = Model { refused_slot: None };
    assert!(matches!(
        ClosedView::new(&model, [0, 1], arrows, [0, 1], 2),
        Err(AdmissionError::RowBudget {
            vertex: 0,
            inspections: 2
        })
    ));
    let refusing = Model {
        refused_slot: Some(1),
    };
    assert!(matches!(
        ClosedView::new(&refusing, [0, 1], arrows, [0, 1], 3),
        Err(AdmissionError::Model {
            vertex: 0,
            slot: 1,
            error: Failure::Unavailable
        })
    ));
}

#[test]
fn public_incidence_error_exposes_the_failed_endpoint() {
    let model = Model { refused_slot: None };
    let Err(AdmissionError::Incidence(error)) =
        ClosedView::new(&model, [0, 1], [Incidence::new(0, 2)], [0], 3)
    else {
        panic!("the invalid target must refuse before model enumeration");
    };
    assert_eq!(error.arrow, 0);
    assert_eq!(error.endpoint, Endpoint::Target);
    assert_eq!(error.vertex, 2);
    assert_eq!(error.vertices, 2);
}

#[test]
fn public_path_admission_does_not_supply_initiality() {
    let model = Model { refused_slot: None };
    let view = view(&model);
    assert!(
        view.interpret_word::<0>(1, &[])
            .unwrap()
            .actions()
            .is_empty()
    );
    assert!(matches!(
        view.root(1, 0, 1),
        Err(RootError::WrongState { vertex: 1, slot: 0 })
    ));
}

#[test]
fn public_words_refuse_capacity_and_equal_foreign_carriers() {
    let model = Model { refused_slot: None };
    let first = view(&model);
    let other = view(&model);
    assert!(matches!(
        first.interpret_word::<0>(0, &[0]),
        Err(WordError::Path(PathError::Capacity {
            needed: 1,
            capacity: 0
        }))
    ));
    assert!(matches!(
        first.interpret(other.path::<2>(0, &[0]).unwrap()),
        Err(InterpretationError::WrongQuiver)
    ));
}
