#![no_std]
#![allow(dead_code)]
extern crate alloc;

#[path = "../../../belle/src/formula.rs"]
mod formula;
#[path = "../../../belle/src/kernel.rs"]
mod kernel;
// The module keeps its probe name, so generated Lean names stay stable.
#[path = "../../../belle/src/term.rs"]
mod scoped;

use formula::{Formula, FormulaLimit};

pub use scoped::Term;

pub fn select_variable(scope: &[formula::Formula], slot: usize) -> Result<Term, scoped::Error> {
    Term::variable(scope, slot)
}

pub fn introduce(body: &Term) -> Result<Term, scoped::Error> {
    body.introduce()
}

pub fn eliminate(function: &Term, argument: &Term) -> Result<Term, scoped::Error> {
    function.eliminate(argument)
}

pub fn instantiate(body: &Term, argument: &Term) -> Result<Term, scoped::Error> {
    body.instantiate(argument)
}

pub fn read_conclusion(term: &Term) -> &formula::Formula {
    term.conclusion()
}

pub fn read_scope(term: &Term) -> &[formula::Formula] {
    term.scope()
}
