//! Replicated plain text, multi-value registers, observed sets, and causal application records.
//!
//! - [`Text`] replicates plain Unicode text by incremental [`Change`] or complete [`Snapshot`].
//! - [`DurableText`] pairs fixed-quota text editing with atomic compare-and-commit checkpoints
//!   and an idempotent retry journal.
//! - The default `collections` feature re-exports `MultiValueRegister`, `ObservedSet`, and
//!   portable `collections::wire` codecs from [`rhapsody`](https://docs.rs/rhapsody).
//! - [`domain`] provides a causal store for immutable application-defined records with
//!   transactional [`domain::Preview`] commits and derived retirements.
//!
//! Each active writer requires an exclusive station ID for its history. Station assignment,
//! peer authentication, transport, and storage durability remain host responsibilities.

#![no_std]

extern crate alloc;

#[cfg(any(feature = "std", test))]
extern crate std;

pub mod domain;
pub mod durable;

/// Identity, admission, snapshot and synchronization types for [Text].
pub mod text {
    pub use crate::{
        Change, Claim, DocumentId, Error, FrameError, Limits, Received, Snapshot, Text, Update,
        Writer,
    };
}

/// Scoped register and observed-set operations, synchronization and recovery.
///
/// A collection writer is exclusive to an object, domain and generation.
/// Local receipts identify applied operations without implying durability.
#[cfg(feature = "collections")]
pub mod collections {
    /// The register and set frames that the Python and Node.js packages exchange.
    pub use rhapsody::wire;
    pub use rhapsody::{
        Applied, ElementId, Error, Identity, Limits, MultiValueRegister, ObservedSet,
        ReceiveReceipt, RegisterChange, RegisterClaim, RegisterEdit, RegisterRead,
        RegisterSnapshot, Resource, SetChange, SetClaim, SetEdit, SetSnapshot, SyncLimits,
        SyncMode, SyncResponse, Writer,
    };
}

#[doc(inline)]
pub use Rhapsode as Text;
#[cfg(feature = "collections")]
#[doc(inline)]
pub use collections::{MultiValueRegister, ObservedSet};
#[doc(inline)]
pub use durable::DurableWriter as DurableText;

mod dots;
mod error;
mod run;
mod snapshot;
mod sync;
mod wire;

use alloc::string::String;
use core::num::NonZeroU32;
use core::ops::Range;

use minerva::metis::{Anchor, Dot};

use dots::DotRuns;
use run::InsertionRun;
use snapshot::Caret;
use sync::{Admission, ChangeRun};

pub use error::Error;
pub use snapshot::Snapshot;
pub use sync::{Change, Claim, Received};
pub use wire::{FrameError, Update};

/// Caller-assigned identifier unique to one document generation.
///
/// Use a fresh identifier when starting a new causal history. It is routing
/// data and carries no authentication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DocumentId(pub u128);

/// The caller's exclusive assignment of a station within a document or a
/// [`domain`].
///
/// Starting a writer requires either a fresh station or the latest durable
/// state for a previously used station. Exclusivity spans processes.
#[derive(Debug)]
pub struct Writer(u32);

impl Writer {
    /// Asserts exclusive use of this station within the document or domain.
    #[must_use]
    pub const fn assume_exclusive(station: u32) -> Self {
        Self(station)
    }
}

/// Resource policy for retained elements, including order tombstones.
///
/// The default is the hard maximum. Servers and browsers should choose a smaller
/// one with [`Self::at_most`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    max_retained: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_retained: Self::MAX_RETAINED,
        }
    }
}

impl Limits {
    /// The replica ceiling for full-state synchronization, below Minerva's
    /// identity-plane capacity.
    pub const MAX_RETAINED: usize = 1_000_000;

    /// Caps retained loci at the smaller of `max_retained` and the replica ceiling.
    #[must_use]
    pub const fn at_most(max_retained: usize) -> Self {
        Self {
            max_retained: if max_retained < Self::MAX_RETAINED {
                max_retained
            } else {
                Self::MAX_RETAINED
            },
        }
    }

    // A count past `usize` saturates, which leaves a lower bound.
    fn check(self, required: impl TryInto<usize>) -> Result<(), Error> {
        let limit = self.max_retained;
        let required = required.try_into().unwrap_or(usize::MAX);
        if required <= limit {
            Ok(())
        } else {
            Err(Error::Capacity { limit, required })
        }
    }
}

/// An active document writer. A successful edit is applied before it returns.
#[derive(Debug)]
pub struct Rhapsode {
    writer: Writer,
    limits: Limits,
    snapshot: Snapshot,
}

impl Rhapsode {
    /// Starts an empty replica under a station fresh for this document.
    #[must_use]
    pub fn new(document: DocumentId, writer: Writer, limits: Limits) -> Self {
        Self {
            writer,
            limits,
            snapshot: Snapshot::empty(document),
        }
    }

    /// Resumes from complete durable state or joins it under a fresh station.
    ///
    /// # Errors
    ///
    /// Refuses a snapshot over the writer's retained-state cap. The caller
    /// warrants that state for a reused station covers all its prior writes.
    pub fn restore(writer: Writer, snapshot: Snapshot, limits: Limits) -> Result<Self, Error> {
        limits.check(snapshot.sequence().skeleton_len())?;
        Ok(Self {
            writer,
            limits,
            snapshot,
        })
    }

    /// Borrows the state to send, persist, or clone for a later restore.
    #[must_use]
    pub const fn snapshot(&self) -> &Snapshot {
        &self.snapshot
    }

    /// Consumes the active writer and returns its state.
    #[must_use]
    pub fn into_snapshot(self) -> Snapshot {
        self.snapshot
    }

    /// The number of visible Unicode scalars.
    #[must_use]
    pub fn len(&self) -> usize {
        self.snapshot.sequence().order_len()
    }

    /// Whether there are any visible scalars.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Reads the visible text in document order through the visible position index.
    #[must_use]
    pub fn text(&self) -> String {
        let sequence = self.snapshot.sequence();
        (0..sequence.order_len())
            .map(|offset| {
                let dot = sequence
                    .order_at(offset)
                    .expect("visible offset is in bounds");
                self.snapshot.characters[&dot]
            })
            .collect()
    }

    /// Inserts at the given scalar offset. See [`Self::replace`] for errors.
    pub fn insert(&mut self, offset: usize, text: &str) -> Result<Change, Error> {
        self.replace(offset..offset, text)
    }

    /// Deletes a scalar range. See [`Self::replace`] for errors.
    pub fn delete(&mut self, range: Range<usize>) -> Result<Change, Error> {
        self.replace(range, "")
    }

    /// Replaces a half-open range in the current text in one operation.
    ///
    /// Offsets count Unicode scalars. Concurrent insertions survive removal
    /// of the dots currently present in the range. No normalization is applied.
    ///
    /// The edit is already applied here. Deliver the returned change to peers,
    /// or drop it and let them ask through [`Self::changes_since`].
    ///
    /// # Errors
    ///
    /// An invalid range or capacity limit leaves the replica unchanged.
    pub fn replace(&mut self, range: Range<usize>, replacement: &str) -> Result<Change, Error> {
        replace_snapshot(
            &mut self.snapshot,
            self.writer.0,
            self.limits,
            range,
            replacement,
        )
    }

    /// Joins a peer's full snapshot. Truthful snapshots with compatible
    /// bindings converge in any delivery order among correctly restored writers
    /// when the union of retained histories fits every replica's cap. Duplicate
    /// delivery is harmless.
    ///
    /// Independently admitted edits can exceed the cap after a partition.
    /// Removal retains tombstones, so freeing visible text cannot make that
    /// union fit. Applications can coordinate a shared history budget, restore
    /// with higher limits, or reconcile into a new document generation.
    ///
    /// # Errors
    ///
    /// Refuses a different document, conflicting bindings, state ahead of the
    /// local writer, or a limit violation. A refusal leaves the replica unchanged.
    pub fn receive(&mut self, incoming: &Snapshot) -> Result<Received, Error> {
        let changed = receive_changes(&self.snapshot, self.writer.0, self.limits, incoming)?;
        if changed {
            merge_snapshot(&mut self.snapshot, incoming);
        }
        Ok(Received { changed })
    }

    /// Describes the held history. See [`Snapshot::claim`].
    #[must_use]
    pub fn claim(&self) -> Claim {
        self.snapshot.claim()
    }

    /// Computes every edit that a peer's claim lacks. See [`Snapshot::changes_since`].
    ///
    /// # Errors
    ///
    /// Refuses a claim for another document. [`Error::WriterAhead`] indicates that the peer
    /// reports a counter past this local writer's history: if the claim is authentic, the local
    /// writer resumed from stale state and must stop editing until recovered from its latest
    /// authoritative state.
    pub fn changes_since(&self, claim: &Claim) -> Result<Change, Error> {
        if claim.document() == self.snapshot.document() {
            let station = self.writer.0;
            self.snapshot
                .check_writer(station, claim.held_by(station))?;
        }
        self.snapshot.changes_since(claim)
    }

    /// Applies a peer's edits. Replicas that have admitted the same truthful
    /// changes and snapshots converge regardless of delivery order, subject to the capacity
    /// contract of [`Self::receive`]. A refused change is not buffered internally and must be
    /// redelivered (or fetched via [`Self::claim`] / [`Self::changes_since`]). Duplicate and
    /// overlapping delivery is idempotent.
    ///
    /// # Errors
    ///
    /// Refuses a change that builds on history this replica lacks with
    /// [`Error::Premature`]. Send [`Self::claim`] to a peer and apply its
    /// answer instead of buffering. Also refuses a different document,
    /// conflicting bindings, impossible ranks, state ahead of the local
    /// writer, or a limit violation. A refusal leaves the replica unchanged.
    pub fn receive_change(&mut self, change: &Change) -> Result<Received, Error> {
        let admission = Admission::check(&self.snapshot, self.writer.0, self.limits, change)?;
        let changed = !admission.is_empty();
        if changed {
            admission.apply(&mut self.snapshot);
        }
        Ok(Received { changed })
    }
}

fn replace_snapshot(
    snapshot: &mut Snapshot,
    station: u32,
    limits: Limits,
    range: Range<usize>,
    replacement: &str,
) -> Result<Change, Error> {
    check_range(snapshot.sequence().order_len(), &range)?;
    if range.is_empty() && replacement.is_empty() {
        return Ok(Change::from_edit(
            snapshot.document,
            None,
            DotRuns::default(),
        ));
    }

    let sequence = snapshot.sequence();
    let available = limits.max_retained - sequence.skeleton_len();
    let inserted = replacement.chars().take(available + 1).count();
    limits.check(sequence.skeleton_len() + inserted)?;

    let removed = range
        .clone()
        .map(|offset| sequence.order_at(offset).expect("range is in bounds"))
        .collect();

    let mut caret = snapshot.caret;
    let mut inserted_run = None;
    if let Some(len) = NonZeroU32::new(inserted as u32) {
        let predecessor = range
            .start
            .checked_sub(1)
            .and_then(|i| sequence.order_at(i));
        let anchor = match caret.first_after(predecessor) {
            Some(next) => Anchor::Before(next.into()),
            None => sequence.anchor_for_visual_insert(predecessor.map(Into::into)),
        };
        // Complete station prefixes and the retained cap bound every counter.
        let counter = snapshot.end_of(station) + 1;
        let first = Dot::from_parts(station, counter).expect("one-based counter");
        caret = Caret::new(predecessor, first);
        let span = InsertionRun {
            first,
            anchor,
            len,
            first_tick: snapshot.last_rank + 1,
        };
        inserted_run = Some(ChangeRun {
            span,
            text: Some(String::from(replacement)),
        });
    }
    let change = Change::from_edit(snapshot.document, inserted_run, removed);
    Admission::of_edit(snapshot, &change).apply(snapshot);
    // An edit weaves only at its own caret, and a removal weaves nothing.
    snapshot.caret = caret;
    Ok(change)
}

fn check_range(len: usize, range: &Range<usize>) -> Result<(), Error> {
    if range.start > range.end || range.end > len {
        return Err(Error::InvalidRange {
            start: range.start,
            end: range.end,
            len,
        });
    }
    Ok(())
}

fn receive_changes(
    snapshot: &Snapshot,
    station: u32,
    limits: Limits,
    incoming: &Snapshot,
) -> Result<bool, Error> {
    if snapshot.document != incoming.document {
        return Err(Error::DocumentMismatch {
            expected: snapshot.document,
            received: incoming.document,
        });
    }
    if incoming.sequence().skeleton_len() == 0 {
        return Ok(false);
    }
    snapshot.check_writer(station, incoming.end_of(station))?;

    let sequence = snapshot.sequence();
    let peer_sequence = incoming.sequence();
    limits.check(peer_sequence.skeleton_len())?;
    let mut retained = sequence.skeleton_len();
    let mut removes_visible = false;
    for dot in peer_sequence.woven().dots() {
        if let Some(locus) = sequence.locus(dot) {
            if peer_sequence.locus(dot) != Some(locus) {
                return Err(Error::BindingConflict { dot });
            }
            removes_visible =
                removes_visible || (sequence.is_visible(dot) && !peer_sequence.is_visible(dot));
        } else {
            retained += 1;
            limits.check(retained)?;
        }
    }
    for (&dot, &glyph) in &incoming.characters {
        if snapshot
            .characters
            .get(&dot)
            .is_some_and(|held| *held != glyph)
        {
            return Err(Error::BindingConflict { dot });
        }
    }
    Ok(retained != sequence.skeleton_len() || removes_visible)
}

fn merge_snapshot(snapshot: &mut Snapshot, incoming: &Snapshot) {
    // A full snapshot can enumerate descendants before their anchors.
    // Join the skeletons before building the placement index.
    snapshot.join(&incoming.sequence);
    let sequence = &snapshot.sequence;
    snapshot
        .characters
        .retain(|&dot, _| sequence.is_visible(dot));
    snapshot.characters.extend(
        incoming
            .characters
            .iter()
            .filter_map(|(&dot, &glyph)| sequence.is_visible(dot).then_some((dot, glyph))),
    );
    snapshot.removed.extend(&incoming.removed);
    snapshot.last_rank = snapshot.last_rank.max(incoming.last_rank);
}

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
