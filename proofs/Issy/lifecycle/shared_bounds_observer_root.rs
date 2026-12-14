//! Root joining the closed shared policy and Intuit observation.
//!
//! Shared-policy capture and native checks use this root. This crate reuses the
//! actual policy, canonical Bounds and crate-private client without adding an
//! issuer, refill or raw owner access. Sibling modules remain inside the issuance
//! trust boundary. Native examples and compiler controls do not prove general
//! compiler adequacy, unique external authority or external effect completion.
#![no_std]
#![allow(dead_code)]

pub mod bounds;
#[path = "../contract/try_bounds_u32.rs"]
pub mod bounds_contract;
pub mod protocol;
pub mod release;
pub mod shared_bounds;
pub mod shared_bounds_client;
pub mod shared_bounds_intuit;
