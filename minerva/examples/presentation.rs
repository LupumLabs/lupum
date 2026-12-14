//! Admit and execute two parallel occurrences from an independent marking model.

use core::convert::Infallible;

use minerva::{
    metis::{
        PetriAllocationError, PetriLimits, PetriNet, PetriSelectionError, PetriTransition,
        PetriValidationError,
    },
    presentation::{ClosedView, Final, Incidence, Successor, SurfaceModel, Terminal},
};

#[derive(Debug, thiserror::Error)]
enum ModelError {
    #[error(transparent)]
    Validation(#[from] PetriValidationError),
    #[error(transparent)]
    Allocation(#[from] PetriAllocationError),
    #[error(transparent)]
    Selection(#[from] PetriSelectionError),
}

// Actions are retained without requiring Clone, even for equal parallel firings.
#[derive(Debug, PartialEq, Eq)]
struct Transfer;

struct NetModel<'net> {
    transitions: &'net [PetriTransition<'net>],
}

impl SurfaceModel for NetModel<'_> {
    type State = [u64; 2];
    type Action = Transfer;
    type Error = ModelError;

    fn initial(&self, index: usize) -> Result<Option<Self::State>, ModelError> {
        Ok((index == 0).then_some([1, 0]))
    }

    fn successor(
        &self,
        marking: &Self::State,
        slot: usize,
    ) -> Result<Successor<Self::State, Transfer>, ModelError> {
        if slot >= self.transitions.len() {
            return Ok(Successor::End);
        }
        let net = PetriNet::check(
            marking,
            self.transitions,
            PetriLimits {
                places: 2,
                transitions: 2,
            },
        )?;
        let mut execution = net.start((), 1)?;
        let firing = match execution.prepare(slot) {
            Ok(firing) => firing,
            Err(PetriSelectionError::Disabled) => return Ok(Successor::Disabled),
            Err(error) => return Err(error.into()),
        };
        firing
            .apply(|_, _, _| Ok::<(), Infallible>(()))
            .expect("the unit provider cannot refuse");
        let state = execution
            .marking()
            .try_into()
            .expect("the checked net retains exactly two places");
        Ok(Successor::Step {
            action: Transfer,
            state,
        })
    }
}

struct Finished;

impl Final<[u64; 2]> for Finished {
    type Refusal = [u64; 2];

    fn accepts(&self, marking: &[u64; 2]) -> Result<(), Self::Refusal> {
        if *marking == [0, 1] {
            Ok(())
        } else {
            Err(*marking)
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let transitions = [
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        },
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        },
    ];
    let model = NetModel {
        transitions: &transitions,
    };
    let view = ClosedView::<_, 2, 2>::new(
        &model,
        [[1, 0], [0, 1]],
        [Incidence::new(0, 1), Incidence::new(0, 1)],
        [0, 1],
        3,
    )
    .map_err(|error| format!("admitting the complete marking presentation: {error:?}"))?;
    let root = view
        .root(0, 0, 1)
        .map_err(|error| format!("admitting the initial marking: {error:?}"))?;
    let first = view
        .interpret_word::<2>(root.index(), &[0])
        .map_err(|error| format!("interpreting the first occurrence: {error:?}"))?;
    let alternate = view
        .path::<2>(root.index(), &[1])
        .map_err(|error| format!("admitting the parallel word: {error}"))?;
    let alternate = view
        .interpret(alternate)
        .map_err(|error| format!("interpreting the parallel occurrence: {error:?}"))?;
    assert_ne!(
        first.path().arrow_indices(),
        alternate.path().arrow_indices()
    );
    assert_eq!(first.actions(), alternate.actions());
    assert_eq!(*first.path().target().label(), [0, 1]);
    assert_eq!(view.terminal_at(0, &Finished), Some(Terminal::Live));
    assert_eq!(view.terminal_at(1, &Finished), Some(Terminal::Final));
    assert_eq!(
        view.terminal(first.path().target(), &Finished)
            .map_err(|error| format!("classifying the returned endpoint: {error:?}"))?,
        Terminal::Final
    );
    println!(
        "parallel words: {:?}, {:?}; marking: {:?}",
        first.path().arrow_indices(),
        alternate.path().arrow_indices(),
        first.path().target().label()
    );
    Ok(())
}
