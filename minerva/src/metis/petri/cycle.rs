//! Fixed permit/obligation application of the shared firing kernel.

use crate::kripke::{Invariant, Limits, Model, NoTerminal, Outcome, Successor, Terminated};

use super::{PetriSelectionError, firing};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Marking {
    available: u64,
    active: u64,
    obligation: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Acquire,
    Finish,
    Discharge,
}

struct Cycle;

impl Model for Cycle {
    type State = Marking;
    type Action = Action;
    type Error = PetriSelectionError;

    fn initial(&self, index: usize) -> Result<Option<Marking>, PetriSelectionError> {
        if index == 0 {
            Ok(Some(Marking {
                available: 1,
                active: 0,
                obligation: 0,
            }))
        } else {
            Ok(None)
        }
    }

    fn successor(
        &self,
        marking: &Marking,
        index: usize,
    ) -> Result<Successor<Marking, Action>, PetriSelectionError> {
        let (action, pre, post) = match index {
            0 => (Action::Acquire, [1, 0, 0], [0, 1, 0]),
            1 => (Action::Finish, [0, 1, 0], [0, 0, 1]),
            2 => (Action::Discharge, [0, 0, 1], [1, 0, 0]),
            _ => return Ok(Successor::End),
        };
        let source = [marking.available, marking.active, marking.obligation];
        let mut target = [0; 3];
        match firing::prepare(&source, &pre, &post, 1, &mut target) {
            Ok(()) => Ok(Successor::Step {
                action,
                state: Marking {
                    available: target[0],
                    active: target[1],
                    obligation: target[2],
                },
            }),
            Err(PetriSelectionError::Disabled) => Ok(Successor::Disabled),
            Err(error) => Err(error),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CapacityViolation;

struct OneToken;

impl Invariant<Marking> for OneToken {
    type Violation = CapacityViolation;

    fn holds(&self, marking: &Marking) -> Result<(), CapacityViolation> {
        if matches!(
            *marking,
            Marking {
                available: 1,
                active: 0,
                obligation: 0
            } | Marking {
                available: 0,
                active: 1,
                obligation: 0
            } | Marking {
                available: 0,
                active: 0,
                obligation: 1
            }
        ) {
            Ok(())
        } else {
            Err(CapacityViolation)
        }
    }
}

// The cycle never stops: every reachable marking must have a step.
fn check_cycle(
    limits: Limits,
) -> Outcome<Marking, Action, CapacityViolation, Terminated, PetriSelectionError> {
    crate::kripke::check(&Cycle, &OneToken, &NoTerminal, limits)
}

#[cfg(test)]
mod tests;
