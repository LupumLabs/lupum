//! Standalone `no_std` root for the shared-bounds policy.
//!
//! This root reuses the lifecycle's canonical `Bounds`, protocol and release
//! modules. It enrolls only the shared-policy owner and its crate-private
//! client; Intuit/formula observers are intentionally not part of this root.
//!
//! The crate-private issuer is an internal policy boundary, not an enforced
//! sibling-module capability boundary. Integrations must preserve its intended
//! use, and Rust ownership does not prove unique external authority or effect
//! completion.
#![no_std]
#![allow(dead_code)]

pub mod bounds;
#[path = "../contract/try_bounds_u32.rs"]
pub mod bounds_contract;
pub mod protocol;
pub mod release;
pub mod shared_bounds;
pub mod shared_bounds_client;
