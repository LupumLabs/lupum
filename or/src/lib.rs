//! Bounded classical modal logic over finite labelled transition systems.
//!
//! A [`Frame`] supplies one arbitrary relation per action. A [`Model`] adds
//! atomic truth values. A [`Formula`] can share earlier subformulas. Bind
//! them with [`Model::query`] to size scratch and evaluate without allocation.
//! The optional `issy` feature adds strong bisimulation search and checked
//! distinguishing formulas over Issy's packed tables.
#![cfg_attr(doc, doc = include_str!("../README.md"))]
#![no_std]

mod error;
mod formula;
mod frame;
mod query;

#[cfg(feature = "issy")]
pub mod bisimulation;

pub use error::{Error, Limits, Resource};
pub use formula::{Formula, Node};
pub use frame::{Frame, Model};
pub use query::Query;
