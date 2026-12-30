//! A [`Service`] answers every choice of a test body, and four drivers decide how.
//!
//! - [`sweep`]: every set of faults up to a depth, the smallest sets first.
//! - [`explore`]: seeded luck, over the workload and the world.
//! - [`replay`]: the one path of a [`Ticket`].
//! - [`fuzz`]: the bytes of a fuzzer.
//!
//! A body is a function of its answers alone: no clock, no ambient randomness,
//! no memory of former runs. It bounds its own loops, because way 0 may be the
//! answer for ever. It returns `Err` when a promise is broken. A panic passes
//! through the driver and takes the ticket with it, so a body that may panic
//! catches it and returns `Err`.
//!
//! Every driver runs a break once more to confirm it, and [`explore`] and [`fuzz`]
//! first shrink it. These runs come on top of those asked for, and no [`Survey`]
//! counts them. The error of the break is held meanwhile, so it must hold nothing
//! that the body needs again, such as a lock.
//!
//! Ticket text and the stream of [`Seed`] are kept from version 0.1.0 on. Which
//! runs a seed gives to [`explore`] is not: keep the ticket, not the seed.
#![cfg_attr(not(feature = "alloc"), allow(rustdoc::broken_intra_doc_links))]

#[cfg(feature = "alloc")]
mod choice;
#[cfg(feature = "alloc")]
mod drive;
#[cfg(feature = "alloc")]
mod report;
mod seed;
#[cfg(feature = "alloc")]
mod shrink;
#[cfg(feature = "alloc")]
mod ticket;

#[cfg(feature = "alloc")]
pub use choice::{STEP_LIMIT, Service};
#[cfg(feature = "alloc")]
pub use drive::{explore, fuzz, replay, sweep};
#[cfg(feature = "alloc")]
pub use report::{Failure, Survey};
pub use seed::Seed;
#[cfg(feature = "alloc")]
pub use ticket::{Mark, Ticket, TicketError};
