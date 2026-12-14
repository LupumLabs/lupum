//! Wiring-only root for the actual Belle named-formula lowering.
#![no_std]

use belle::{
    Formula,
    interpretation::{Error, Interpretation, Limits, Node, Subject, Vocabulary},
};

pub fn named_formula<'a>(
    source: &'a Formula,
    vocabulary: Vocabulary<'a>,
    storage: &'a mut [Node],
    limits: Limits,
) -> Result<Interpretation<'a>, Error> {
    Subject::Formula(source).interpret(vocabulary, storage, limits)
}
