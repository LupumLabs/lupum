//! Fixed-quota admission with durable edit receipts.
//!
//! Each generation has one manifest and one authoritative store per station.
//! A successful operation publishes the edit and its replay decision together.

mod admission;
mod codec;
mod error;
#[cfg(all(feature = "std", unix))]
mod file;
mod journal;
mod manifest;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::mem;
use core::num::NonZeroU32;
use core::ops::Range;

use minerva::metis::Dot;

use crate::text::sync::Admission;
use crate::text::{
    Anchor, Bias, Change, Claim, DocumentId, Snapshot, TextDelta, TextError, TextLimits,
};
use crate::{FrameError, Text, Writer};
use journal::Record;

pub use error::{DurableError, HistoryError, ManifestError, StartError};
#[cfg(all(feature = "std", unix))]
pub use file::FileStore;
pub use manifest::Manifest;

/// Result of a durable compare-and-commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommitStatus {
    /// The comparison matched and the complete replacement is durable.
    Committed,
    /// The comparison failed against a confirmed durable head or absence.
    Changed,
}

/// Authoritative storage for one document generation and station.
///
/// Serialize comparisons and replacements as one operation, across all handles
/// to the same store. After a crash, a replacement must be absent or complete.
/// A successful commit survives the declared storage failure model. Preserve
/// acknowledged state across recovery and prevent independent copies of the
/// store from being used as separate authorities. Restoring a backup of the
/// authority itself requires an external recovery or fencing procedure.
pub trait Store {
    /// A storage or recovery failure.
    type Error: core::error::Error + 'static;

    /// Loads a confirmed durable head, or confirmed absence for a fresh slot.
    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error>;

    /// Replaces the entire head after an exact byte comparison.
    ///
    /// `None` requires an empty slot. Return `Changed` only after confirming
    /// the mismatching durable state under the same serialization boundary.
    /// An error leaves the outcome unknown to the caller. A subsequent load
    /// must resolve the durable head before the caller can publish its new
    /// state or attempt another edit.
    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8])
    -> Result<CommitStatus, Self::Error>;

    /// Adds `tail` to the end of the head if it still equals `expected`, and
    /// returns whether it did.
    ///
    /// `Ok(true)` promises what [`CommitStatus::Committed`] does. `Ok(false)`
    /// promises that nothing was written. A store may decline for any reason,
    /// a changed head included, and the caller then replaces the whole head
    /// with [`Self::commit`]. One that cannot append always answers `Ok(false)`.
    ///
    /// Unlike a replacement, an append need not be atomic. After an error or a
    /// crash the head may end in any part of `tail`, or in damaged bytes of up
    /// to its length. A writer ignores a tail that was cut short. It refuses a
    /// damaged one, because that one may have been acknowledged.
    fn append(&mut self, expected: &[u8], tail: &[u8]) -> Result<bool, Self::Error>;
}

/// A station-local operation number. Allocate them consecutively from one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OperationId(NonZeroU32);

impl fmt::Display for OperationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl OperationId {
    /// Forms an operation ID from a positive number.
    #[must_use]
    pub const fn new(number: NonZeroU32) -> Self {
        Self(number)
    }

    /// Returns the one-based operation number.
    #[must_use]
    pub const fn get(self) -> u32 {
        self.0.get()
    }
}

/// The durable writer view against which scalar offsets were selected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ViewVersion {
    /// Document generation whose view was observed.
    pub document: DocumentId,
    /// Writer station whose local view was observed.
    pub station: u32,
    /// Revision of that view's authoritative checkpoint.
    pub revision: u64,
}

/// A durable decision for one station-local edit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    operation: OperationId,
    station: u32,
    before: u32,
    after: u32,
}

impl Receipt {
    /// The operation this receipt decides.
    #[must_use]
    pub const fn operation(self) -> OperationId {
        self.operation
    }

    /// The station that owns the receipt and any allocated dots.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.station
    }

    /// The first allocated dot, if this operation inserted any scalars.
    #[must_use]
    pub fn first_dot(self) -> Option<Dot> {
        (self.before < self.after)
            .then(|| Dot::from_parts(self.station, u64::from(self.before) + 1).unwrap())
    }

    /// The number of consecutively allocated dots and charged quota units.
    #[must_use]
    pub const fn debit(self) -> u32 {
        self.after - self.before
    }
}

#[derive(PartialEq, Eq)]
struct Decision {
    base_revision: u64,
    range: Range<usize>,
    replacement: String,
    receipt: Receipt,
}

struct Checkpoint {
    revision: u64,
    snapshot: Snapshot,
    decisions: Vec<Decision>,
}

// A journal may grow to this share of its checkpoint, or to the floor. That
// bounds what it adds to recovery and memory, and spreads the cost of the next
// whole checkpoint over the edits before it.
const JOURNAL_SHARE: usize = 4;
const JOURNAL_FLOOR: usize = 64 * 1024;

/// Replicated plain text with an active writer, backed by one authoritative
/// checkpoint slot.
///
/// The store only sees whole checkpoints and, if it appends, the records that
/// extend them. A handle extends only a checkpoint that it wrote, so its first
/// commit after [`Self::open`] or [`Self::reload`] replaces the whole head. The
/// replica and decisions become visible to the application after the same
/// durable commit succeeds.
///
/// A panic during a commit leaves the handle inactive until [`Self::reload`].
/// Reads then show the state before that commit, or an empty document if its
/// record had already been stored.
pub struct DurableText<S: Store> {
    manifest: Manifest,
    replica: Text,
    decisions: Vec<Decision>,
    store: S,
    head: Vec<u8>,
    // How many bytes of records end the head, if this handle wrote all of it.
    journal: Option<usize>,
    revision: u64,
    witnessed_end: u64,
    active: bool,
}

impl<S: Store> AsRef<Snapshot> for DurableText<S> {
    fn as_ref(&self) -> &Snapshot {
        self.snapshot()
    }
}

impl<S: Store> fmt::Debug for DurableText<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DurableText")
            .field("document", &self.document())
            .field("station", &self.station())
            .field("revision", &self.revision)
            .field("decisions", &self.decisions.len())
            .field("active", &self.active)
            .finish()
    }
}

impl<S: Store> DurableText<S> {
    /// Initializes an empty store slot from the manifest's common base.
    ///
    /// The caller provisions this slot for the station once. After
    /// [`DurableError::OutcomeUnknown`], take back the arguments with
    /// [`StartError::into_parts`] and use [`Self::open`] to resolve the outcome.
    /// If opening reports [`DurableError::MissingCheckpoint`], initialize again
    /// with what that returns.
    ///
    /// # Errors
    /// Refuses an unenrolled station, an occupied slot, or a storage failure.
    /// Every error returns the arguments. Validation failures occur before
    /// attempting a commit. [`DurableError::AlreadyInitialized`]
    /// leaves the existing head in place.
    pub fn create(manifest: Manifest, writer: Writer, mut store: S) -> Result<Self, StartError<S>> {
        let station = writer.station();
        let prepared = (|| {
            require_writer(&manifest, station)?;
            let snapshot = manifest.base.clone();
            manifest.limits.check(snapshot.sequence().skeleton_len())?;
            let head = codec::encode(&manifest, station, 0, &snapshot, &[], None)?;
            let checkpoint = Checkpoint {
                revision: 0,
                snapshot,
                decisions: Vec::new(),
            };
            Ok((head, checkpoint))
        })();
        let (head, checkpoint) = match prepared {
            Ok(prepared) => prepared,
            Err(cause) => return Err(StartError::new(cause, manifest, writer, store)),
        };
        let cause = match store.commit(None, &head) {
            Ok(CommitStatus::Committed) => {
                let mut created =
                    Self::from_validated_checkpoint(manifest, writer, store, head, checkpoint);
                created.journal = Some(0);
                return Ok(created);
            }
            Ok(CommitStatus::Changed) => DurableError::AlreadyInitialized,
            Err(error) => DurableError::OutcomeUnknown(error),
        };
        Err(StartError::new(cause, manifest, writer, store))
    }

    /// Resumes from the authoritative store's latest durable checkpoint.
    ///
    /// # Errors
    /// Refuses a storage failure, missing checkpoint, mismatched authority, or
    /// invalid history. Every error returns the arguments. After a transient load
    /// failure, take them back with [`StartError::into_parts`] and open again.
    ///
    /// Open a checkpoint with the minor version of this crate that wrote it. That is for
    /// the caller to see to: until 1.0 all of them write the same version byte. Of a
    /// checkpoint with another one, [`FrameError::UnknownVersion`] is all that can be
    /// told, and damage in that byte looks the same. Any other damage is
    /// [`FrameError::ChecksumMismatch`], but can be [`FrameError::InvalidFormat`] if
    /// the bytes no longer start as a checkpoint does. No refusal changes the store.
    pub fn open(manifest: Manifest, writer: Writer, mut store: S) -> Result<Self, StartError<S>> {
        let station = writer.station();
        let prepared = (|| {
            require_writer(&manifest, station)?;
            let (head, checkpoint) = read_head(&manifest, station, &mut store)?;
            manifest
                .limits
                .check(checkpoint.snapshot.sequence().skeleton_len())?;
            Ok((head, checkpoint))
        })();
        match prepared {
            Ok((head, checkpoint)) => Ok(Self::from_validated_checkpoint(
                manifest, writer, store, head, checkpoint,
            )),
            Err(cause) => Err(StartError::new(cause, manifest, writer, store)),
        }
    }

    // Both constructors check the retained limit before consuming the assignment.
    fn from_validated_checkpoint(
        manifest: Manifest,
        writer: Writer,
        store: S,
        head: Vec<u8>,
        checkpoint: Checkpoint,
    ) -> Self {
        let witnessed_end = counter(&checkpoint.snapshot, writer.station());
        Self {
            replica: Text {
                writer,
                limits: manifest.limits,
                snapshot: checkpoint.snapshot,
            },
            manifest,
            decisions: checkpoint.decisions,
            store,
            head,
            journal: None,
            revision: checkpoint.revision,
            witnessed_end,
            active: true,
        }
    }

    /// Resolves a stale handle or an unknown commit by loading the current head.
    ///
    /// # Errors
    /// A failed load or validation leaves the handle inactive. A checkpoint
    /// must cover all decisions and local births this handle has witnessed.
    pub fn reload(&mut self) -> Result<(), DurableError<S::Error>> {
        self.active = false;
        let station = self.station();
        let (head, checkpoint) = read_head(&self.manifest, station, &mut self.store)?;
        let end = counter(&checkpoint.snapshot, station);
        // One revision is one state. Its bytes can differ by a cut append.
        let diverged = checkpoint.revision == self.revision
            && (checkpoint.snapshot != self.replica.snapshot
                || checkpoint.decisions.len() != self.decisions.len());
        if end < self.witnessed_end
            || checkpoint.revision < self.revision
            || diverged
            || !checkpoint.decisions.starts_with(&self.decisions)
        {
            return Err(DurableError::CheckpointBehind);
        }
        self.replica.snapshot = checkpoint.snapshot;
        self.decisions = checkpoint.decisions;
        self.head = head;
        self.journal = None;
        self.revision = checkpoint.revision;
        self.witnessed_end = end;
        self.active = true;
        Ok(())
    }

    /// The document that this is a replica of.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.replica.document()
    }

    /// The station that edits of this replica bear.
    #[must_use]
    pub const fn station(&self) -> u32 {
        self.replica.station()
    }

    /// The limits of the manifest, which every edit and received change is held to.
    #[must_use]
    pub const fn limits(&self) -> TextLimits {
        self.replica.limits()
    }

    /// Reads the last confirmed durable snapshot, including after an error.
    #[must_use]
    pub const fn snapshot(&self) -> &Snapshot {
        self.replica.snapshot()
    }

    /// Builds a clean, zero-tombstone [`Snapshot`] of the last confirmed text
    /// under `next_document` and `seed_station`.
    ///
    /// Because this reads the handle's last confirmed snapshot, resolve any
    /// pending recovery with [`Self::reload`] and complete the host-driven
    /// freeze and drain/acknowledgement barrier documented on
    /// [`Snapshot::compact_into`] before using the result as an authoritative
    /// cutover base for a new [`Manifest`].
    ///
    /// # Errors
    ///
    /// Same refusals as [`Snapshot::compact_into`].
    pub fn compact_snapshot(
        &self,
        next_document: DocumentId,
        seed_station: u32,
        limits: TextLimits,
    ) -> Result<Snapshot, TextError> {
        self.snapshot()
            .compact_into(next_document, seed_station, limits)
    }

    /// Returns the version of the last confirmed durable snapshot.
    #[must_use]
    pub const fn view_version(&self) -> ViewVersion {
        ViewVersion {
            document: self.document(),
            station: self.station(),
            revision: self.revision,
        }
    }

    /// The only undecided ID that the confirmed journal would accept, or `None`
    /// if it is full. After an unknown commit, reload first.
    #[must_use]
    pub fn next_operation(&self) -> Option<OperationId> {
        let decided = self.decisions.len() as u32;
        let next = OperationId(NonZeroU32::MIN.saturating_add(decided));
        (decided < self.manifest.operation_limit).then_some(next)
    }

    /// Resolves an exact request in the confirmed journal without editing.
    ///
    /// After an unknown commit, reload before resolving the operation. An
    /// absent receipt leaves the caller to choose offsets for the current view.
    /// # Errors
    /// Refuses lookup while recovery is required, a view from another writer,
    /// or a previously decided ID that contains a different request.
    pub fn receipt(
        &self,
        id: OperationId,
        view: ViewVersion,
        range: &Range<usize>,
        replacement: &str,
    ) -> Result<Option<Receipt>, DurableError<S::Error>> {
        self.ensure_active()?;
        let current = self.view_version();
        if view.document != current.document || view.station != current.station {
            return Err(DurableError::ViewMismatch);
        }
        let Some(prior) = self.decisions.get((id.get() - 1) as usize) else {
            return Ok(None);
        };
        if prior.base_revision == view.revision
            && prior.range == *range
            && prior.replacement == replacement
        {
            Ok(Some(prior.receipt))
        } else {
            Err(DurableError::OperationReused(id.get()))
        }
    }

    /// The number of visible Unicode scalars in the last confirmed snapshot.
    #[must_use]
    pub fn len(&self) -> usize {
        self.replica.len()
    }

    /// Returns true if no scalar of the last confirmed snapshot is visible.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.replica.is_empty()
    }

    /// Renders the last confirmed durable snapshot in scalar order.
    #[must_use]
    pub fn text(&self) -> String {
        self.replica.text()
    }

    /// Reads a half-open Unicode scalar range of the last confirmed snapshot.
    ///
    /// # Errors
    ///
    /// Refuses an out-of-bounds or inverted range with [`TextError::InvalidRange`].
    pub fn slice(&self, range: Range<usize>) -> Result<String, TextError> {
        self.replica.slice(range)
    }

    /// Captures a sticky [`Anchor`] against the last confirmed snapshot.
    ///
    /// # Errors
    ///
    /// Refuses an offset past [`Self::len`] with [`TextError::InvalidRange`].
    pub fn anchor_at(&self, offset: usize, bias: Bias) -> Result<Anchor, TextError> {
        self.replica.anchor_at(offset, bias)
    }

    /// Resolves a sticky [`Anchor`] against the last confirmed snapshot.
    ///
    /// # Errors
    ///
    /// Refuses an anchor from another document generation with
    /// [`TextError::DocumentMismatch`].
    pub fn resolve_anchor(&self, anchor: Anchor) -> Result<Option<usize>, TextError> {
        self.replica.resolve_anchor(anchor)
    }

    /// Consumes the writer and returns its storage capability.
    pub fn into_store(self) -> S {
        self.store
    }

    /// Inserts text at the given Unicode scalar offset.
    ///
    /// See [`Self::replace`] for retry semantics and errors.
    pub fn insert(
        &mut self,
        id: OperationId,
        view: ViewVersion,
        offset: usize,
        text: &str,
    ) -> Result<Receipt, DurableError<S::Error>> {
        self.replace(id, view, offset..offset, text)
    }

    /// Removes the visible dots in a Unicode scalar range.
    ///
    /// See [`Self::replace`] for retry semantics and errors.
    pub fn delete(
        &mut self,
        id: OperationId,
        view: ViewVersion,
        range: Range<usize>,
    ) -> Result<Receipt, DurableError<S::Error>> {
        self.replace(id, view, range, "")
    }

    /// Atomically replaces a Unicode scalar range and records the decision.
    ///
    /// Select the offsets against `view`. An exact replay of an accepted ID
    /// returns its earlier receipt even after the view changes. A new decision
    /// requires the current view and the next consecutive ID. Each accepted
    /// decision uses one journal slot. Deletion keeps the identity charge.
    /// # Errors
    /// Refuses conflicting or skipped IDs, a different view for an undecided
    /// edit, over-quota edits, invalid ranges and a full journal. After a stale
    /// or unknown commit, reload and look up the same ID with [`Self::receipt`].
    /// If it is undecided and the view advanced, choose offsets again.
    pub fn replace(
        &mut self,
        id: OperationId,
        view: ViewVersion,
        range: Range<usize>,
        replacement: &str,
    ) -> Result<Receipt, DurableError<S::Error>> {
        if let Some(receipt) = self.receipt(id, view, &range, replacement)? {
            return Ok(receipt);
        }
        let index = (id.get() - 1) as usize;
        if index != self.decisions.len() {
            return Err(DurableError::OutOfOrder {
                expected: self.decisions.len() as u32 + 1,
                provided: id.get(),
            });
        }
        if view.revision != self.revision {
            return Err(DurableError::ViewChanged {
                provided: view.revision,
                current: self.revision,
            });
        }
        if index >= self.manifest.operation_limit as usize {
            return Err(DurableError::JournalFull);
        }
        crate::text::check_range(self.replica.len(), &range)?;

        let station = self.station();
        let ceiling = self.manifest.ceiling(station).expect("writer was enrolled");
        let held = self.snapshot();
        let before =
            u32::try_from(counter(held, station)).expect("confirmed prefix fits its quota");
        let remaining = ceiling - before;
        let added = replacement.chars().take(remaining as usize + 1).count() as u32;
        let after = admission::checked_end(before, ceiling, added)
            .ok_or(DurableError::QuotaExhausted { remaining })?;
        let change = crate::text::plan_edit(
            held,
            station,
            self.manifest.limits,
            range.clone(),
            replacement,
        )?;
        let admission = Admission::of_edit(held, &change);

        let receipt = Receipt {
            operation: id,
            station,
            before,
            after,
        };
        let decision = Decision {
            base_revision: view.revision,
            range,
            replacement: String::from(replacement),
            receipt,
        };
        self.commit(admission, Some(decision))?;
        Ok(receipt)
    }

    /// Describes the last confirmed durable history. See [`Snapshot::claim`].
    #[must_use]
    pub fn claim(&self) -> Claim {
        self.snapshot().claim()
    }

    /// Collects the confirmed edits an authentic peer's claim lacks. See
    /// [`Snapshot::changes_since`]. An inactive handle can still answer.
    /// # Errors
    /// Refuses a claim outside the manifest. A peer ahead of the local station
    /// disables the writer, as in [`Self::receive`].
    pub fn changes_since(&mut self, claim: &Claim) -> Result<Change, DurableError<S::Error>> {
        self.manifest.validate_claim(claim)?;
        self.witness(claim.held_by(self.station()))?;
        Ok(self.snapshot().changes_since(claim)?)
    }

    /// Durably applies a peer's edits, or its whole snapshot as a change. Returns
    /// whether the writer learned any history.
    ///
    /// The caller supplies authentic peer history from the same generation
    /// and allocation. Receipt and debit state remains local to its station.
    /// # Errors
    /// Refuses incompatible history, a change that builds on history this writer
    /// lacks, or a checkpoint that cannot be committed. An authentic peer ahead of
    /// the local station disables the writer until the store recovers at least
    /// that witnessed prefix.
    pub fn receive(&mut self, change: &Change) -> Result<bool, DurableError<S::Error>> {
        self.manifest.validate_change(change)?;
        self.witness(change.named_by(self.station()))?;
        self.ensure_active()?;
        let admission = Admission::check(
            self.snapshot(),
            self.station(),
            self.manifest.limits,
            change,
        )?;
        let changed = !admission.is_empty();
        if changed {
            self.commit(admission, None)?;
        }
        Ok(changed)
    }

    /// Durably applies a peer's edits, or its whole snapshot as a change, and
    /// returns the sequential visible [`TextDelta`] ops from the pre-merge
    /// snapshot to the newly committed snapshot.
    ///
    /// Returns an empty vector when the change is already known or only admits
    /// tombstones with no visible effect.
    ///
    /// # Errors
    ///
    /// Same validation, writer-behind, and storage rules as [`Self::receive`].
    /// A failed commit leaves the confirmed snapshot unchanged.
    pub fn receive_delta(
        &mut self,
        change: &Change,
    ) -> Result<Vec<TextDelta>, DurableError<S::Error>> {
        self.manifest.validate_change(change)?;
        self.witness(change.named_by(self.station()))?;
        self.ensure_active()?;
        let admission = Admission::check(
            self.snapshot(),
            self.station(),
            self.manifest.limits,
            change,
        )?;
        if admission.is_empty() {
            return Ok(Vec::new());
        }
        let pending = admission.prepare_deltas(self.snapshot());
        self.commit(admission, None)?;
        Ok(pending.finish(self.snapshot()))
    }

    // A peer that has seen later local births proves that this checkpoint is
    // behind. Inactive handles still take note, so recovery must cover them.
    fn witness(&mut self, seen: u64) -> Result<(), DurableError<S::Error>> {
        let checked = self.snapshot().check_writer(self.station(), seen);
        if checked.is_err() {
            self.witnessed_end = self.witnessed_end.max(seen);
            self.active = false;
        }
        Ok(checked?)
    }

    fn ensure_active(&self) -> Result<(), DurableError<S::Error>> {
        if self.active {
            Ok(())
        } else {
            Err(DurableError::Inactive)
        }
    }

    // Publishes an admitted change as a record behind the head, or a whole
    // checkpoint if there is no such record or the store declines it.
    fn commit(
        &mut self,
        admission: Admission<'_>,
        decision: Option<Decision>,
    ) -> Result<(), DurableError<S::Error>> {
        let revision = self
            .revision
            .checked_add(1)
            .ok_or(DurableError::RevisionExhausted)?;
        // Reserve this slot first. After an append only `apply` can still fail to
        // allocate. If it unwinds, the writer stays inactive, and `reload`
        // recovers the published commit.
        self.decisions
            .try_reserve(usize::from(decision.is_some()))
            .map_err(|_| FrameError::BufferUnavailable)?;
        if let Some(record) = self.next_record(revision, decision.as_ref(), &admission) {
            // If the store unwinds or returns an unknown outcome, keep the last
            // confirmed state and require recovery before another edit.
            self.active = false;
            let appended = self.store.append(&self.head, &record);
            if appended.map_err(DurableError::OutcomeUnknown)? {
                // Should this unwind, the view is empty rather than half an edit,
                // which could tell a peer that new text was removed.
                let empty = Snapshot::empty(self.document());
                let mut snapshot = mem::replace(&mut self.replica.snapshot, empty);
                admission.apply(&mut snapshot);
                self.replica.snapshot = snapshot;
                self.head.extend_from_slice(&record);
                self.journal = self.journal.map(|len| len + record.len());
                self.confirm(revision, decision);
                return Ok(());
            }
            self.active = true;
        }

        let mut snapshot = self.snapshot().clone();
        admission.apply(&mut snapshot);
        let encoded = codec::encode(
            &self.manifest,
            self.station(),
            revision,
            &snapshot,
            &self.decisions,
            decision.as_ref(),
        )?;
        self.active = false;
        match self.store.commit(Some(&self.head), &encoded) {
            Ok(CommitStatus::Changed) => return Err(DurableError::Stale),
            Err(error) => return Err(DurableError::OutcomeUnknown(error)),
            Ok(CommitStatus::Committed) => {}
        }
        self.replica.snapshot = snapshot;
        self.head = encoded;
        self.journal = Some(0);
        self.confirm(revision, decision);
        Ok(())
    }

    // The record that this handle may append, with room for it behind the head.
    // `None` without a journal of its own, with a full one, or without memory
    // for either. A whole checkpoint then reports what is wrong, if anything is.
    fn next_record(
        &mut self,
        revision: u64,
        decision: Option<&Decision>,
        admission: &Admission<'_>,
    ) -> Option<Vec<u8>> {
        let journal = self.journal?;
        let share = (self.head.len() - journal) / JOURNAL_SHARE;
        let left = share.max(JOURNAL_FLOOR).saturating_sub(journal);
        let len = journal::len(decision.is_some(), admission.body_len());
        if len > left {
            return None;
        }
        let change = admission.change(self.document());
        let range = decision.map(|decision| &decision.range);
        let record = journal::encode(&self.head, revision, range, &change).ok()?;
        debug_assert_eq!(record.len(), len);
        // One exact reservation serves the whole journal.
        if self.head.capacity() - self.head.len() < record.len() {
            self.head.try_reserve_exact(left).ok()?;
        }
        Some(record)
    }

    fn confirm(&mut self, revision: u64, decision: Option<Decision>) {
        if let Some(decision) = decision {
            self.witnessed_end = u64::from(decision.receipt.after);
            self.decisions.push(decision);
        }
        self.revision = revision;
        self.active = true;
    }
}

fn require_writer<E: core::error::Error + 'static>(
    manifest: &Manifest,
    station: u32,
) -> Result<(), DurableError<E>> {
    manifest
        .quota(station)
        .map(|_| ())
        .ok_or(DurableError::NotEnrolled(station))
}

fn counter(snapshot: &Snapshot, station: u32) -> u64 {
    snapshot.end_of(station)
}

/// Loads a head and the state it describes.
fn read_head<S: Store>(
    manifest: &Manifest,
    station: u32,
    store: &mut S,
) -> Result<(Vec<u8>, Checkpoint), DurableError<S::Error>> {
    let head = store
        .load()
        .map_err(DurableError::LoadFailed)?
        .ok_or(DurableError::MissingCheckpoint)?;
    let (mut state, mut at) = codec::decode(manifest, station, &head)?;
    check_state(manifest, station, &state)?;
    while let Some((record, end)) = journal::next(manifest, &head, at)? {
        replay(manifest, station, &mut state, record).ok_or(DurableError::InconsistentHistory)?;
        at = end;
    }
    Ok((head, state))
}

/// Applies a record exactly as its writer did, or refuses it.
fn replay(manifest: &Manifest, station: u32, state: &mut Checkpoint, record: Record) -> Option<()> {
    let Record {
        revision,
        range,
        change,
    } = record;
    if state.revision.checked_add(1) != Some(revision) {
        return None;
    }
    manifest.validate_change(&change).ok()?;
    let (snapshot, limits) = (&mut state.snapshot, manifest.limits);
    let Some(range) = range else {
        let admission = Admission::check(snapshot, station, limits, &change).ok()?;
        // A writer records only what was new to it.
        if admission.is_empty() || admission.change(change.document()) != change {
            return None;
        }
        admission.apply(snapshot);
        state.revision = revision;
        return Some(());
    };

    let number = u32::try_from(state.decisions.len()).ok()?.checked_add(1)?;
    if number > manifest.operation_limit {
        return None;
    }
    let inserted = change.inserted().first();
    let text = inserted.and_then(|run| change.run_text(run)).unwrap_or("");
    let planned = crate::text::plan_edit(snapshot, station, limits, range.clone(), text).ok()?;
    // Peers may hold the stored anchor, so it counts even where a later version
    // of Minerva would pick another. It must lead to the same place, see below.
    let same_edit = planned.document() == change.document()
        && planned.removed() == change.removed()
        && match (planned.inserted(), change.inserted()) {
            ([], []) => true,
            ([planned_run], [stored_run]) => {
                planned_run.span.first == stored_run.span.first
                    && planned_run.span.len == stored_run.span.len
                    && planned_run.span.first_tick == stored_run.span.first_tick
                    && planned.run_text(planned_run) == change.run_text(stored_run)
            }
            _ => false,
        };
    if !same_edit {
        return None;
    }
    let same_anchor = match (planned.inserted(), change.inserted()) {
        ([planned_run], [stored_run]) => planned_run.span.anchor == stored_run.span.anchor,
        _ => true,
    };
    let before = u32::try_from(counter(snapshot, station)).ok()?;
    // A planned edit needs no check against the history it was planned on.
    if same_anchor {
        Admission::of_edit(snapshot, &change).apply(snapshot);
    } else {
        let admission = Admission::check_from_any(snapshot, limits, &change).ok()?;
        admission.apply(snapshot);
    }
    let first = inserted.map(|run| run.span.first);
    if first.is_some_and(|first| snapshot.sequence().offset_of(first) != Some(range.start)) {
        return None;
    }
    let after = u32::try_from(counter(snapshot, station)).ok()?;
    state.decisions.push(Decision {
        base_revision: state.revision,
        range,
        replacement: String::from(text),
        receipt: Receipt {
            operation: OperationId(NonZeroU32::new(number)?),
            station,
            before,
            after,
        },
    });
    state.revision = revision;
    Some(())
}

fn check_state<E: core::error::Error + 'static>(
    manifest: &Manifest,
    station: u32,
    state: &Checkpoint,
) -> Result<(), DurableError<E>> {
    manifest.validate(&state.snapshot)?;
    if state.revision == 0 && state.snapshot != manifest.base {
        return Err(DurableError::InconsistentHistory);
    }
    let mut current = manifest.base_counter(station);
    let ceiling = manifest.ceiling(station).expect("writer was enrolled");
    let base_len = manifest.base.sequence().order_len();
    let mut prior_revision = None;
    // The codec numbers the decisions and gives them this station.
    for decision in &state.decisions {
        let receipt = decision.receipt;
        let added = decision.replacement.chars().count() as u32;
        let range_limit = if decision.base_revision == 0 {
            base_len
        } else {
            manifest.limits.max_retained()
        };
        if receipt.before != current
            || decision.base_revision >= state.revision
            || prior_revision.is_some_and(|prior| prior >= decision.base_revision)
            || admission::checked_end(current, ceiling, added) != Some(receipt.after)
            || crate::text::check_range(range_limit, &decision.range).is_err()
        {
            return Err(DurableError::InconsistentHistory);
        }
        for (index, glyph) in decision.replacement.chars().enumerate() {
            let dot = Dot::from_parts(station, u64::from(current) + index as u64 + 1)
                .expect("one-based allocated dot");
            if state
                .snapshot
                .characters()
                .get(&dot)
                .is_some_and(|value| *value != glyph)
            {
                return Err(DurableError::InconsistentHistory);
            }
        }
        current = receipt.after;
        prior_revision = Some(decision.base_revision);
    }
    if counter(&state.snapshot, station) != u64::from(current) {
        return Err(DurableError::InconsistentHistory);
    }
    Ok(())
}
