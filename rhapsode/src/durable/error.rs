use core::fmt;

use minerva::metis::Dot;

use crate::{DocumentId, Error, Writer};

use super::{CodecError, Store};

/// A manifest could not allocate a sound retained-history envelope.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ManifestError {
    /// The number of enrolled stations is invalid.
    #[error("manifest station count is outside the supported range")]
    RosterSize,
    /// The requested retry journal exceeds the supported size.
    #[error("manifest operation limit exceeds the supported maximum")]
    OperationLimit,
    /// The base contains a station absent from the roster.
    #[error("charged base includes unenrolled station {0}")]
    BaseStation(u32),
    /// The charged base and allocated quotas exceed the retained cap.
    #[error("charged base and station quotas require at least {required} loci, limit is {limit}")]
    Capacity {
        /// The manifest's retained cap.
        limit: usize,
        /// The base and all quotas together, or `usize::MAX` if they exceed it.
        required: usize,
    },
    /// The base or manifest cannot be encoded.
    #[error(transparent)]
    Encoding(#[from] CodecError),
}

/// A snapshot fell outside the manifest's admitted histories.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum HistoryError {
    /// The snapshot belongs to another generation.
    #[error("history belongs to a different generation")]
    Document {
        /// The manifest's document.
        expected: DocumentId,
        /// The supplied document.
        received: DocumentId,
    },
    /// A station is not enrolled in the manifest.
    #[error("station {0} is not enrolled")]
    Station(u32),
    /// A station's history exceeds its preallocated quota.
    #[error("station {station} exceeds its retained prefix ceiling {ceiling}")]
    Quota {
        /// The station whose prefix exceeded the ceiling.
        station: u32,
        /// The base prefix plus the quota.
        ceiling: u32,
    },
    /// A retained record or visibility at the shared base is incompatible.
    #[error("history conflicts with charged base at {0:?}")]
    Base(Dot),
}

/// A failed writer startup that still owns the supplied writer assignment and store.
pub struct StartError<S: Store> {
    cause: DurableError<S::Error>,
    writer: Writer,
    store: S,
}

impl<S: Store> StartError<S> {
    pub(super) fn new(cause: DurableError<S::Error>, writer: Writer, store: S) -> Self {
        Self {
            cause,
            writer,
            store,
        }
    }

    /// Borrows the reason the writer could not start.
    #[must_use]
    pub const fn cause(&self) -> &DurableError<S::Error> {
        &self.cause
    }

    /// Returns the failure, original writer assignment, and original store.
    #[must_use]
    pub fn into_parts(self) -> (DurableError<S::Error>, Writer, S) {
        (self.cause, self.writer, self.store)
    }
}

impl<S: Store> fmt::Debug for StartError<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StartError")
            .field("cause", &self.cause)
            .finish_non_exhaustive()
    }
}

impl<S: Store> fmt::Display for StartError<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.cause, f)
    }
}

/// Displays as its cause, so the source is what lies beneath the cause.
impl<S: Store> core::error::Error for StartError<S> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        core::error::Error::source(&self.cause)
    }
}

/// A refused durable operation or a storage result requiring recovery.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum DurableError<E: core::error::Error + 'static> {
    /// The requested writer station is absent from the manifest.
    #[error("writer station {0} is not enrolled")]
    UnknownWriter(u32),
    /// The durable slot is already initialized.
    #[error("durable writer is already initialized")]
    AlreadyInitialized,
    /// There is no authoritative checkpoint to resume.
    #[error("durable writer has no checkpoint")]
    MissingCheckpoint,
    /// An input snapshot failed manifest validation.
    #[error(transparent)]
    History(#[from] HistoryError),
    /// An edit or merge was refused by the underlying controller.
    #[error(transparent)]
    Edit(#[from] Error),
    /// The next edit would require more than this station's remaining rights.
    #[error("insufficient insertion quota, {remaining} identities remain")]
    NoRights {
        /// New identities the writer can still allocate.
        remaining: u32,
    },
    /// This generation's operation journal cannot retain another decision.
    #[error("durable operation journal is full")]
    JournalFull,
    /// A reused ID refers to a different edit.
    #[error("operation ID {0} was already used for a different edit")]
    IntentConflict(u32),
    /// The supplied view belongs to another writer or generation.
    #[error("view version belongs to a different writer or generation")]
    ViewAuthority,
    /// An undecided request was prepared against a different view.
    #[error("edit view {provided} differs from the current revision {current}")]
    ViewChanged {
        /// The revision against which the edit was prepared.
        provided: u64,
        /// The current durable revision.
        current: u64,
    },
    /// The required next durable revision cannot be represented.
    #[error("durable checkpoint revision is exhausted")]
    RevisionExhausted,
    /// The operation number skipped an uncommitted decision.
    #[error("expected next operation {expected}, got {provided}")]
    OutOfOrder {
        /// The next uncommitted operation number.
        expected: u32,
        /// The submitted operation number.
        provided: u32,
    },
    /// The recovered decisions or proposed state disagree with observed history.
    #[error("durable edit decisions disagree with retained history")]
    InconsistentHistory,
    /// The checkpoint cannot be encoded or decoded.
    #[error(transparent)]
    Codec(#[from] CodecError),
    /// The store could not determine its durable head.
    #[error("cannot read the authoritative checkpoint")]
    Load(#[source] E),
    /// The recovered checkpoint omits a previously witnessed decision or birth.
    #[error("checkpoint is behind this writer's confirmed history")]
    RecoveryBehind,
    /// Another head was observed in the store. Reload before retrying.
    #[error("durable head changed, reload required")]
    Stale,
    /// The commit may have taken effect. Resolve it by loading the durable head.
    #[error("commit outcome is unknown, reload required")]
    OutcomeUnknown(#[source] E),
    /// The handle is inactive until it reloads an authoritative checkpoint.
    #[error("reload the authoritative checkpoint before continuing")]
    Inactive,
}
