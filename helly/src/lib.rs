//! Bounded agreement checks for immutable partial assignments.
//!
//! The checked family is one flattened slice of bindings. Agreement means that
//! equal keys have equal values. It does not establish causal validity, capacity,
//! authorization, or acceptance by a consumer.
#![no_std]

mod assignment;

pub use assignment::{Agreement, Binding, Conflict, Outcome, Report, check};
