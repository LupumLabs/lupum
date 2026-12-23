//! Deterministic causal messaging: mailboxes, threads, labels, and retrieval.
//!
//! `fora` represents a replicated message board as a pure value over [`minerva`](https://docs.rs/minerva).
//! It performs no clock reads, randomness, networking, or filesystem I/O: timestamps are passed as
//! arguments, local mutations return a [`Delta`] (or [`Sent`], which carries one) to encode with
//! [`Journal::entry`] or [`Delta::frames`], and after a successful [`Station::absorb`] the host
//! persists the input [`Delta`] or a fresh [`Board::snapshot`].
//!
//! ```
//! use core::num::NonZeroU32;
//! use fora::{Address, Draft, Frame, Limits, Query, Station, Topic};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! let limits = Limits::default();
//! let mut worker = Station::new(NonZeroU32::new(1).ok_or("station")?, limits)?;
//! let mut owner = Station::new(NonZeroU32::new(2).ok_or("station")?, limits)?;
//! let inbox = Address::new("owner")?;
//!
//! let sent = worker.send(1_000, Draft {
//!     to: inbox.clone(),
//!     from: Address::new("worker")?,
//!     topic: Topic::new("thread:1")?,
//!     reply: None,
//!     body: b"ready for review".to_vec(),
//! })?;
//!
//! // Even if every initial datagram was lost, one beacon round trip repairs it.
//! let beacon = owner.board().beacon().encode();
//! let Frame::Beacon(beacon) = Frame::decode(&beacon, &limits)? else { return Err("beacon".into()) };
//! for bytes in worker.board().owed(&beacon).frames(&limits) {
//!     if let Frame::Delta(delta) = Frame::decode(&bytes, &limits)? {
//!         owner.absorb(1_001, &delta)?;
//!     }
//! }
//!
//! let page = owner.board().query(&Query::mailbox(inbox.clone()).unread_by(inbox.clone()));
//! assert_eq!(page.entries[0].id, sent.id);
//!
//! // Retired messages stay gone even if the original delta arrives again.
//! owner.retire([sent.id])?;
//! owner.absorb(1_002, &sent.delta)?;
//! assert!(owner.board().is_empty());
//! # Ok(())
//! # }
//! ```
//!
//! # Model
//!
//! Every write has a causal identity that moves monotonically from *unseen* to *live* to *gone*.
//! Joining boards takes the later state for each identity, so replicas that absorb the same deltas
//! converge regardless of delivery order, duplication, or batching.
//!
//! - [`Station`] owns one writer identity. [`Board`] provides the read-only view of replicated state.
//! - [`Delta`] is the single unit of change across sends, retirements, anti-entropy repairs,
//!   snapshots, and [`Journal`] entries replayed by [`Station::recover`].
//! - [`Beacon`] summarizes a board so a peer can compute what is [owed](Board::owed).
//! - [`Query`] filters and paginates live messages in canonical order (timestamp, then identity).
//! - [`Glance`] lets a short-lived process inspect unread messages directly from a snapshot and
//!   journal without constructing a [`Board`].
//!
//! # Trust
//!
//! `fora` guarantees causal convergence, not message authenticity. Any peer whose frames are
//! absorbed can send under any [`Address`] and retire any message, so hosts must authenticate
//! frames before calling [`Station::absorb`].
//!
//! # Host responsibilities
//!
//! Persistence, transport, clocks, and authentication belong to the host. To avoid losing mail or
//! minting colliding identities, run at most one [`Station`] per ID, persist each change before
//! publishing frames, and enroll under a fresh ID if local state is lost. See the README for the
//! full checklist of [host duties](https://crates.io/crates/fora#host-duties).

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

extern crate alloc;

mod beacon;
mod board;
mod causal;
mod delta;
mod id;
mod index;
mod journal;
mod limits;
mod name;
mod query;
mod record;
mod runs;
mod station;
mod unread;
mod wire;

/// Types of the causal substrate that appear in this API.
pub use minerva::kairos::Kairos;
pub use minerva::metis::{Dot, DotSet};

pub use beacon::Beacon;
pub use board::{Board, RestoreError};
pub use delta::Delta;
pub use id::{Cursor, MessageId, ParseError, ThreadId};
pub use journal::Journal;
pub use limits::{Limit, Limits, LimitsError, Refusal};
pub use name::{Address, Label, MAX_NAME_BYTES, NameError, Topic};
pub use query::{Entry, Page, Query};
pub use record::{Draft, Message, Reply, Subject};
pub use station::{Absorbed, Sent, Station};
pub use unread::{Glance, Preview, Unread};
pub use wire::{DecodeError, Frame};
