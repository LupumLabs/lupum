//! Direct-source extraction boundary for Issy's formula and inference operations.
#![allow(dead_code)]
extern crate alloc;
#[path = "../../belle/src/formula.rs"]
mod formula;
#[path = "../../belle/src/kernel.rs"]
mod kernel;
use formula::{Formula, FormulaLimit};
use kernel::{RuleError, Theorem};

fn imply(premise: &Formula, consequent: &Formula) -> Result<Formula, FormulaLimit> {
    premise.implies(consequent)
}
fn assume(proposition: Formula) -> Theorem { Theorem::assume(proposition) }
fn introduce(theorem: &Theorem, premise: &Formula) -> Result<Theorem, RuleError> {
    theorem.introduce(premise)
}
fn eliminate(function: &Theorem, argument: &Theorem) -> Result<Theorem, RuleError> {
    function.eliminate(argument)
}
fn conclusion(theorem: &Theorem) -> &Formula { theorem.conclusion() }
fn hypotheses(theorem: &Theorem) -> &[Formula] { theorem.hypotheses() }
