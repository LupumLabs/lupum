//! Cross-crate calls and public data access against the canonical Desc model.

use affectio::desc::{
    Handle, Kind, Outcome, Program, Refusal, ScopeError, State, Step, Store, Tag, Term,
};

pub fn primitive(kind: Kind, bit: bool) -> Result<Program, ScopeError> {
    Program::new(
        0,
        vec![Step {
            kind,
            term: Term::Constant(bit),
            tag: false,
        }],
    )
}

pub fn cursor(outcome: &Outcome) -> Option<usize> {
    match (outcome.tag, &outcome.resource) {
        (Tag::Ok, Some(state)) => Some(state.prefix.len()),
        _ => None,
    }
}

pub fn run(
    store: &mut Store,
    program: &Program,
    owner: Handle,
    inputs: &[bool],
) -> Result<(Outcome, Option<Handle>), Refusal> {
    store.run(program, owner, inputs)
}

pub fn view(store: &Store, owner: Handle) -> Result<&State, Refusal> {
    store.view(owner)
}

pub fn advance(store: &mut Store, owner: Handle) -> Result<Handle, Refusal> {
    store.advance(owner)
}

pub fn allocate(store: &mut Store, allowance: u64) -> Handle {
    store.allocate(allowance)
}

pub fn close(store: &mut Store, owner: Handle) -> Result<(), Refusal> {
    store.close(owner)
}
