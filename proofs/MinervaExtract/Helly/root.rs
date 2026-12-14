//! Wiring-only extraction of the production assignment checker.
#![allow(dead_code)]
#[path = "../../../helly/src/assignment.rs"]
mod assignment;

fn check(bindings: &[assignment::Binding<u64, u64>], budget: usize) -> assignment::Report<'_, u64, u64> {
    assignment::check(bindings, budget)
}
