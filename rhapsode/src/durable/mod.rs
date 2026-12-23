//! Fixed-quota admission with durable edit receipts.
//!
//! Each generation has one manifest and one authoritative store per station.
//! A successful operation publishes the edit and its replay decision together.

mod admission;
mod codec;
mod error;
#[cfg(all(feature = "std", unix))]
mod file;
mod manifest;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::num::NonZeroU32;
use core::ops::Range;

use minerva::metis::Dot;

use crate::sync::Admission;
use crate::{Change, Claim, DocumentId, Received, Rhapsode, Snapshot, Writer};
use manifest::WriterManifest;

pub use codec::CodecError;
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
}

/// A station-local operation number. Allocate them consecutively from one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OperationId(NonZeroU32);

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

/// An active writer backed by one authoritative checkpoint slot.
///
/// The store only sees encoded complete checkpoints. The replica and journal
/// become visible to the application after the same durable CAS succeeds.
pub struct DurableWriter<'manifest, S: Store> {
    manifest: WriterManifest<'manifest>,
    replica: Rhapsode,
    decisions: Vec<Decision>,
    store: S,
    head: Vec<u8>,
    revision: u64,
    witnessed_end: u64,
    active: bool,
}

impl<S: Store> fmt::Debug for DurableWriter<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DurableWriter")
            .field("document", &self.snapshot().document())
            .field("station", &self.replica.writer.0)
            .field("revision", &self.revision)
            .field("decisions", &self.decisions.len())
            .field("active", &self.active)
            .finish()
    }
}

impl<S: Store> DurableWriter<'static, S> {
    /// Initializes a writer that owns its manifest.
    ///
    /// See [`Self::create`] for provisioning and recovery. On failure the
    /// manifest is dropped and the assignment and store are returned.
    pub fn create_owned(
        manifest: Manifest,
        writer: Writer,
        store: S,
    ) -> Result<Self, StartError<S>> {
        Self::create_with(WriterManifest::Owned(manifest.into()), writer, store)
    }

    /// Resumes a writer that owns its manifest.
    ///
    /// See [`Self::open`] for recovery. On failure the manifest is dropped
    /// and the assignment and store are returned.
    pub fn open_owned(manifest: Manifest, writer: Writer, store: S) -> Result<Self, StartError<S>> {
        Self::open_with(WriterManifest::Owned(manifest.into()), writer, store)
    }
}

impl<'manifest, S: Store> DurableWriter<'manifest, S> {
    /// Initializes an empty store slot from the manifest's common base.
    ///
    /// The caller provisions this slot for the station once. After
    /// [`DurableError::OutcomeUnknown`], recover the writer assignment and store with
    /// [`StartError::into_parts`] and use [`Self::open`] to resolve the outcome.
    /// If opening reports [`DurableError::MissingCheckpoint`], retry
    /// initialization with the returned assignment and store.
    ///
    /// # Errors
    /// Refuses an unenrolled station, an occupied slot, or a storage failure.
    /// Every error returns the supplied writer assignment and store. Validation
    /// failures occur before attempting a commit. [`DurableError::AlreadyInitialized`]
    /// leaves the existing head in place.
    pub fn create(
        manifest: &'manifest Manifest,
        writer: Writer,
        store: S,
    ) -> Result<Self, StartError<S>> {
        Self::create_with(WriterManifest::Borrowed(manifest), writer, store)
    }

    fn create_with(
        manifest: WriterManifest<'manifest>,
        writer: Writer,
        mut store: S,
    ) -> Result<Self, StartError<S>> {
        let station = writer.0;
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
            Err(cause) => return Err(StartError::new(cause, writer, store)),
        };
        let cause = match store.commit(None, &head) {
            Ok(CommitStatus::Committed) => {
                return Ok(Self::from_validated_checkpoint(
                    manifest, writer, store, head, checkpoint,
                ));
            }
            Ok(CommitStatus::Changed) => DurableError::AlreadyInitialized,
            Err(error) => DurableError::OutcomeUnknown(error),
        };
        Err(StartError::new(cause, writer, store))
    }

    /// Resumes from the authoritative store's latest durable checkpoint.
    ///
    /// # Errors
    /// Refuses a storage failure, missing checkpoint, mismatched authority, or
    /// invalid history. Every error returns the supplied writer assignment and
    /// store. After a transient load failure, recover both with
    /// [`StartError::into_parts`] and retry opening.
    pub fn open(
        manifest: &'manifest Manifest,
        writer: Writer,
        store: S,
    ) -> Result<Self, StartError<S>> {
        Self::open_with(WriterManifest::Borrowed(manifest), writer, store)
    }

    fn open_with(
        manifest: WriterManifest<'manifest>,
        writer: Writer,
        mut store: S,
    ) -> Result<Self, StartError<S>> {
        let station = writer.0;
        let prepared = (|| {
            require_writer(&manifest, station)?;
            let (head, checkpoint) = read_checkpoint(&manifest, station, &mut store)?;
            manifest
                .limits
                .check(checkpoint.snapshot.sequence().skeleton_len())?;
            Ok((head, checkpoint))
        })();
        match prepared {
            Ok((head, checkpoint)) => Ok(Self::from_validated_checkpoint(
                manifest, writer, store, head, checkpoint,
            )),
            Err(cause) => Err(StartError::new(cause, writer, store)),
        }
    }

    // Both constructors check the retained limit before consuming the assignment.
    fn from_validated_checkpoint(
        manifest: WriterManifest<'manifest>,
        writer: Writer,
        store: S,
        head: Vec<u8>,
        checkpoint: Checkpoint,
    ) -> Self {
        let witnessed_end = counter(&checkpoint.snapshot, writer.0);
        Self {
            replica: Rhapsode {
                writer,
                limits: manifest.limits,
                snapshot: checkpoint.snapshot,
            },
            manifest,
            decisions: checkpoint.decisions,
            store,
            head,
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
        let station = self.replica.writer.0;
        let (head, checkpoint) = read_checkpoint(&self.manifest, station, &mut self.store)?;
        let end = counter(&checkpoint.snapshot, station);
        if end < self.witnessed_end
            || checkpoint.revision < self.revision
            || (checkpoint.revision == self.revision && head != self.head)
            || !checkpoint.decisions.starts_with(&self.decisions)
        {
            return Err(DurableError::RecoveryBehind);
        }
        self.replica.snapshot = checkpoint.snapshot;
        self.decisions = checkpoint.decisions;
        self.head = head;
        self.revision = checkpoint.revision;
        self.witnessed_end = end;
        self.active = true;
        Ok(())
    }

    /// Reads the last confirmed durable snapshot, including after an error.
    #[must_use]
    pub const fn snapshot(&self) -> &Snapshot {
        self.replica.snapshot()
    }

    /// Returns the version of the last confirmed durable snapshot.
    #[must_use]
    pub const fn view_version(&self) -> ViewVersion {
        ViewVersion {
            document: self.snapshot().document(),
            station: self.replica.writer.0,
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
            return Err(DurableError::ViewAuthority);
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
            Err(DurableError::IntentConflict(id.get()))
        }
    }

    /// Renders the last confirmed durable snapshot in scalar order.
    #[must_use]
    pub fn text(&self) -> String {
        self.replica.text()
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
        crate::check_range(self.replica.len(), &range)?;

        let station = self.replica.writer.0;
        let ceiling = self.manifest.ceiling(station).expect("writer was enrolled");
        let held = self.snapshot();
        let before =
            u32::try_from(counter(held, station)).expect("confirmed prefix fits its quota");
        let remaining = ceiling - before;
        let added = replacement.chars().take(remaining as usize + 1).count() as u32;
        let after = admission::checked_end(before, ceiling, added)
            .ok_or(DurableError::NoRights { remaining })?;
        let retained = held.sequence().skeleton_len();
        let mut candidate = held.clone();
        crate::replace_snapshot(
            &mut candidate,
            station,
            self.manifest.limits,
            range.clone(),
            replacement,
        )?;
        if counter(&candidate, station) != u64::from(after)
            || candidate.sequence().skeleton_len() != retained + added as usize
        {
            return Err(DurableError::InconsistentHistory);
        }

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
        self.commit(candidate, Some(decision))?;
        Ok(receipt)
    }

    /// Durably joins a compatible peer snapshot under the shared manifest.
    ///
    /// The caller supplies authentic peer history from the same generation
    /// and allocation. Receipt and debit state remains local to its station.
    /// # Errors
    /// Refuses incompatible history or a checkpoint that cannot be committed.
    /// An authentic peer ahead of the local station disables the writer until
    /// the store recovers at least that witnessed prefix.
    pub fn receive(&mut self, incoming: &Snapshot) -> Result<Received, DurableError<S::Error>> {
        self.manifest.validate(incoming)?;
        self.witness(counter(incoming, self.replica.writer.0))?;
        self.ensure_active()?;
        let changed = crate::receive_changes(
            self.snapshot(),
            self.replica.writer.0,
            self.manifest.limits,
            incoming,
        )?;
        if changed {
            let mut candidate = self.snapshot().clone();
            crate::merge_snapshot(&mut candidate, incoming);
            self.commit(candidate, None)?;
        }
        Ok(Received { changed })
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
        self.witness(claim.held_by(self.replica.writer.0))?;
        Ok(self.snapshot().changes_since(claim)?)
    }

    /// Durably applies a peer's edits under the shared manifest.
    ///
    /// The change meets the same premises as a snapshot given to
    /// [`Self::receive`]. The commit still replaces the complete checkpoint.
    /// # Errors
    /// Refuses a change that builds on history this writer lacks, in addition
    /// to the refusals of [`Self::receive`]. An authentic peer ahead of the
    /// local station disables the writer in the same way.
    pub fn receive_change(&mut self, change: &Change) -> Result<Received, DurableError<S::Error>> {
        self.manifest.validate_change(change)?;
        self.witness(change.named_by(self.replica.writer.0))?;
        self.ensure_active()?;
        let admission = Admission::check(
            self.snapshot(),
            self.replica.writer.0,
            self.manifest.limits,
            change,
        )?;
        let changed = !admission.is_empty();
        if changed {
            let mut candidate = self.snapshot().clone();
            admission.apply(&mut candidate);
            self.commit(candidate, None)?;
        }
        Ok(Received { changed })
    }

    // A peer that has seen later local births proves that this checkpoint is
    // behind. Inactive handles still take note, so recovery must cover them.
    fn witness(&mut self, seen: u64) -> Result<(), DurableError<S::Error>> {
        let checked = self.snapshot().check_writer(self.replica.writer.0, seen);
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

    fn commit(
        &mut self,
        snapshot: Snapshot,
        decision: Option<Decision>,
    ) -> Result<(), DurableError<S::Error>> {
        let revision = self
            .revision
            .checked_add(1)
            .ok_or(DurableError::RevisionExhausted)?;
        // Once the store has decided, recording the edit must not allocate.
        self.decisions
            .try_reserve(usize::from(decision.is_some()))
            .map_err(|_| CodecError::BufferUnavailable)?;
        let encoded = codec::encode(
            &self.manifest,
            self.replica.writer.0,
            revision,
            &snapshot,
            &self.decisions,
            decision.as_ref(),
        )?;
        // If the store unwinds or returns an unknown outcome, keep the last
        // confirmed state and require recovery before preparing another edit.
        self.active = false;
        match self.store.commit(Some(&self.head), &encoded) {
            Ok(CommitStatus::Changed) => return Err(DurableError::Stale),
            Err(error) => return Err(DurableError::OutcomeUnknown(error)),
            Ok(CommitStatus::Committed) => {}
        }
        self.replica.snapshot = snapshot;
        if let Some(decision) = decision {
            self.witnessed_end = u64::from(decision.receipt.after);
            self.decisions.push(decision);
        }
        self.head = encoded;
        self.revision = revision;
        self.active = true;
        Ok(())
    }
}

fn require_writer<E: core::error::Error + 'static>(
    manifest: &Manifest,
    station: u32,
) -> Result<(), DurableError<E>> {
    manifest
        .quota(station)
        .map(|_| ())
        .ok_or(DurableError::UnknownWriter(station))
}

fn counter(snapshot: &Snapshot, station: u32) -> u64 {
    snapshot.end_of(station)
}

fn read_checkpoint<S: Store>(
    manifest: &Manifest,
    station: u32,
    store: &mut S,
) -> Result<(Vec<u8>, Checkpoint), DurableError<S::Error>> {
    let head = store
        .load()
        .map_err(DurableError::Load)?
        .ok_or(DurableError::MissingCheckpoint)?;
    let state = codec::decode(manifest, station, &head)?;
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
            manifest.limits.max_retained
        };
        if receipt.before != current
            || decision.base_revision >= state.revision
            || prior_revision.is_some_and(|prior| prior >= decision.base_revision)
            || admission::checked_end(current, ceiling, added) != Some(receipt.after)
            || crate::check_range(range_limit, &decision.range).is_err()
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
    Ok((head, state))
}
