//! Deterministic causal messaging for offline-capable systems and agent networks: mailboxes, threads,
//! labels, read marks, and crash-safe persistence.
//!
//! `fora` is a message board without a server. Each program keeps a full copy, and the copies swap
//! changes over any network, however lossy, until they agree. Use it for a small group of programs that
//! trust each other and must keep working while cut off. It is not for strangers, job queues, or archives.
//!
//! Any peer can write under any name, and remove any message for all. Two workers can both take the
//! same message, since nobody decides who was first. Every copy needs room for all mail that nobody has
//! removed yet, and refuses what is past its limits: by default 4,096 messages of 4 KB, and 512 in one
//! mailbox.
//!
//! The crate does no I/O and reads no clock. Your program is the *host*: it passes in the time, writes
//! to disk the bytes that a [`Saving`] lends it, carries frames between peers, and checks who sent
//! them. It is built on [`minerva`](https://docs.rs/minerva) and
//! [`rhapsody`](https://docs.rs/rhapsody).
//!
//! ```
//! use fora::{Address, BoardId, Delta, Draft, Limits, Query, Save, Station, Topic};
//!
//! /// Saves what is new, and returns the news to ship. A host writes and syncs the `bytes` before `done`.
//! fn save(station: &mut Station) -> Delta {
//!     match station.save() {
//!         Save::Nothing => Delta::empty(station.board_id()),
//!         Save::Entry(entry) => entry.done(),
//!         Save::Snapshot(whole) => whole.done(),
//!     }
//! }
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! // A station is one program's copy of one board, under a number that no other has.
//! let board = BoardId::from_bytes(*b"example-board-01");
//! let limits = Limits::default();
//! let mut worker = Station::new(board, 1.try_into()?, &limits)?;
//! let mut owner = Station::new(board, 2.try_into()?, &limits)?;
//! // It says nothing until it is saved, new or not.
//! let _ = save(&mut worker);
//! let _ = save(&mut owner);
//!
//! // Send a message at time 1,000, and save it.
//! let inbox = Address::new("owner")?;
//! let draft = Draft {
//!     to: inbox.clone(),
//!     from: Address::new("worker")?,
//!     topic: Topic::new("review")?,
//!     kind: 0,
//!     reply: None,
//!     body: b"ready for review".to_vec(),
//! };
//! let sent = worker.send(1_000, draft)?;
//! let news = save(&mut worker);
//!
//! // Say the network lost it. The owner tells what it has, and gets what it lacks.
//! let beacon = owner.saved().ok_or("unsaved")?.beacon();
//! let owed = worker.saved().ok_or("unsaved")?.owed(&beacon)?;
//! owner.absorb(1_001, &owed)?;
//! let unread = Query::mailbox(&inbox).unread_by(&inbox);
//! let first = owner.board().query(unread).next();
//! assert_eq!(first.map(|entry| entry.id), Some(sent.id));
//!
//! // Retire it. It goes for all, and stays gone even if the lost news arrives after all.
//! owner.retire([sent.id])?;
//! let gone = save(&mut owner);
//! worker.absorb(1_002, &gone)?;
//! owner.absorb(1_002, &news)?;
//! assert!(worker.board().is_empty() && owner.board().is_empty());
//! # Ok(())
//! # }
//! ```
//!
//! On a network, a beacon travels as [`Beacon::encode`] and a delta as [`Delta::frames`].
//! [`Frame::decode`] reads both.
//!
//! # Model
//!
//! Every write has a causal identity that moves monotonically from *unseen* to *live* to *gone*.
//! Joining boards takes the later state for each identity, so replicas that absorb the same deltas
//! converge regardless of delivery order, duplication, or batching.
//!
//! - [`BoardId`] isolates frames, snapshots, journals, and in-memory operations per board.
//! - [`Station`] owns one writer identity (including atomic [`supersede`](Station::supersede) and
//!   [`sweep`](Station::sweep)). [`Board`] provides the read-only view of replicated state
//!   (including [`reply_to`](Board::reply_to), [`mailbox_len`](Board::mailbox_len), and
//!   [`topic_len`](Board::topic_len)).
//! - [`Absorbed`] reports incremental effects (`arrived`, `retired`, `mailboxes`, `topics`,
//!   `readers`) from [`Station::absorb`] so live UIs update without rescanning.
//! - [`Draft`] and [`Message`] keep `body` opaque while carrying an immutable `kind: u16` tag and
//!   optional causal [`Reply`] ([`Message::in_reply_to`]).
//! - [`Delta`] is the single unit of change across sends, retirements, anti-entropy repairs,
//!   snapshots, and [`Journal`] entries replayed by [`Station::recover`].
//! - [`Batch`] makes several writes stand together or not at all.
//! - [`Save`] is what the disk lacks, and [`Saving`] its way there, and from there to peers. [`Saved`]
//!   speaks for a board that is all on disk.
//! - [`Beacon`] summarizes a board with an O(1) whole-board digest shortcut so a peer can compute
//!   what is [owed](Saved::owed).
//! - [`Query`] filters live messages in canonical order (timestamp, then identity), and a [`Page`] is a
//!   part of what it lists.
//! - [`Glance`] lets a short-lived or polling process inspect unread mail
//!   ([`unread`](Glance::unread), [`unread_newest`](Glance::unread_newest),
//!   [`unread_counts`](Glance::unread_counts), [`unread_in_topic`](Glance::unread_in_topic),
//!   [`unread_in_thread`](Glance::unread_in_thread)) or bounded reverse topic windows
//!   ([`topic_tail`](Glance::topic_tail)) directly from a snapshot and journal without constructing
//!   a [`Board`].
//!
//! # Types from other crates
//!
//! [`Kairos`] and [`Dot`] are from `minerva` 0.3, and [`DotRuns`] and [`Run`] from `rhapsody` 0.3. Take them
//! from here. The next minor version of either makes them other types, so `fora` moves to it only in a
//! minor version of its own.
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
//! minting colliding identities, run at most one [`Station`] per ID, call [`Saving::done`] only for
//! bytes that would outlast a power cut, send every peer a [`Beacon`] now and then, and enroll under a
//! fresh ID if local state is lost. See the README for the full checklist of
//! [host responsibilities](https://crates.io/crates/fora#host-responsibilities).

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

extern crate alloc;

// Runs the examples of the README as tests. No other build has it.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;

mod batch;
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
mod save;
mod station;
mod unread;
mod wire;

// The types of the causal substrate that appear in this API.
pub use minerva::kairos::Kairos;
pub use rhapsody::domain::{Dot, DotRuns, Run};

pub use batch::Batch;
pub use beacon::Beacon;
pub use board::{Board, RestoreError};
pub use delta::Delta;
pub use id::{BoardId, Cursor, MessageId, ParseError, ThreadId};
pub use journal::Journal;
pub use limits::{Limit, Limits, LimitsError, Refusal};
pub use name::{Address, Label, MAX_NAME_BYTES, NameError, Topic};
pub use query::{Entry, Page, Query};
pub use record::{Draft, Message, Reply, Subject};
pub use save::{Save, Saved, Saving};
pub use station::{Absorbed, Sent, Station};
pub use unread::{Glance, Unread};
pub use wire::{DecodeError, Frame};
