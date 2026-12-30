use alloc::boxed::Box;
use core::fmt;

use minerva::metis::Dot;

use crate::text::{DocumentId, TextError};
use crate::{FrameError, Writer};

use super::{Manifest, Store};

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
    #[error("the base has edits of station {0}, which is not enrolled")]
    NotEnrolled(u32),
    /// The charged base and allocated quotas exceed the retained cap.
    #[error("charged base and station quotas require at least {required} loci, limit is {limit}")]
    LimitExceeded {
        /// The manifest's retained cap.
        limit: usize,
        /// The base and all quotas together, or `usize::MAX` if they exceed it.
        required: usize,
    },
    /// The base or manifest cannot be encoded.
    #[error(transparent)]
    Encoding(#[from] FrameError),
}

impl ManifestError {
    /// The name of the variant, or the [code](FrameError::code) of an
    /// [`Encoding`](Self::Encoding) failure. It stays the same however the
    /// message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::RosterSize => "RosterSize",
            Self::OperationLimit => "OperationLimit",
            Self::NotEnrolled(_) => "NotEnrolled",
            Self::LimitExceeded { .. } => "LimitExceeded",
            Self::Encoding(error) => error.code(),
        }
    }
}

/// A snapshot fell outside the manifest's admitted histories.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum HistoryError {
    /// The snapshot belongs to another generation.
    #[error("document {received} is not {expected}")]
    DocumentMismatch {
        /// The manifest's document.
        expected: DocumentId,
        /// The supplied document.
        received: DocumentId,
    },
    /// A station is not enrolled in the manifest.
    #[error("station {0} is not enrolled")]
    NotEnrolled(u32),
    /// A station's history exceeds its preallocated quota.
    #[error("station {station} exceeds its retained prefix ceiling {ceiling}")]
    QuotaExceeded {
        /// The station whose prefix exceeded the ceiling.
        station: u32,
        /// The base prefix plus the quota.
        ceiling: u32,
    },
    /// The history says something else of an element than the manifest's base does.
    #[error("history conflicts with the base of the manifest at {0}")]
    BaseMismatch(Dot),
}

impl HistoryError {
    /// The name of the variant, which stays the same however the message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::DocumentMismatch { .. } => "DocumentMismatch",
            Self::NotEnrolled(_) => "NotEnrolled",
            Self::QuotaExceeded { .. } => "QuotaExceeded",
            Self::BaseMismatch(_) => "BaseMismatch",
        }
    }
}

/// A failed start, which still owns the manifest, writer assignment and store that it was given.
///
/// Converted into a [`DurableError`], as `?` does in a function that returns one, it keeps the
/// cause and drops the rest. An error that wraps it, such as a `Box<dyn Error>`, holds them all,
/// the open store included, until that is dropped.
pub struct StartError<S: Store>(Box<Failed<S>>);

struct Failed<S: Store> {
    cause: DurableError<S::Error>,
    manifest: Manifest,
    writer: Writer,
    store: S,
}

impl<S: Store> StartError<S> {
    pub(super) fn new(
        cause: DurableError<S::Error>,
        manifest: Manifest,
        writer: Writer,
        store: S,
    ) -> Self {
        Self(Box::new(Failed {
            cause,
            manifest,
            writer,
            store,
        }))
    }

    /// Borrows the reason the writer could not start.
    #[must_use]
    pub const fn cause(&self) -> &DurableError<S::Error> {
        &self.0.cause
    }

    /// The [code](DurableError::code) of the cause.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        self.cause().code()
    }

    /// Returns the failure, and the manifest, writer assignment and store for another start.
    #[must_use]
    pub fn into_parts(self) -> (DurableError<S::Error>, Manifest, Writer, S) {
        let failed = *self.0;
        (failed.cause, failed.manifest, failed.writer, failed.store)
    }
}

impl<S: Store> From<StartError<S>> for DurableError<S::Error> {
    fn from(error: StartError<S>) -> Self {
        error.0.cause
    }
}

impl<S: Store> fmt::Debug for StartError<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StartError")
            .field("cause", self.cause())
            .finish_non_exhaustive()
    }
}

impl<S: Store> fmt::Display for StartError<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.cause(), f)
    }
}

/// Displays as its cause, so the source is what lies beneath the cause.
impl<S: Store> core::error::Error for StartError<S> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        core::error::Error::source(self.cause())
    }
}

/// A refused durable operation or a storage result requiring recovery.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum DurableError<E: core::error::Error + 'static> {
    /// The requested writer station is absent from the manifest.
    #[error("writer station {0} is not enrolled")]
    NotEnrolled(u32),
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
    Edit(#[from] TextError),
    /// The edit would insert more than what remains of this station's quota.
    #[error("the edit inserts more than the {remaining} characters left of its quota")]
    QuotaExhausted {
        /// How many characters the writer can still insert.
        remaining: u32,
    },
    /// This generation's operation journal cannot retain another decision.
    #[error("durable operation journal is full")]
    JournalFull,
    /// A reused ID refers to a different edit.
    #[error("operation ID {0} was already used for a different edit")]
    OperationReused(u32),
    /// The supplied view belongs to another writer or generation.
    #[error("view version belongs to a different writer or generation")]
    ViewMismatch,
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
    /// The checkpoint belongs to a different manifest or station.
    #[error("checkpoint belongs to a different manifest or station")]
    ManifestMismatch,
    /// The checkpoint cannot be encoded, or the stored bytes are none that this
    /// version wrote. They are left as they are.
    #[error(transparent)]
    Codec(#[from] FrameError),
    /// The store could not determine its durable head.
    #[error("cannot read the authoritative checkpoint")]
    LoadFailed(#[source] E),
    /// The recovered checkpoint omits a previously witnessed decision or birth.
    #[error("checkpoint is behind this writer's confirmed history")]
    CheckpointBehind,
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

impl<E: core::error::Error + 'static> DurableError<E> {
    /// The name of the variant, or the code of the error that a
    /// [`History`](Self::History), [`Edit`](Self::Edit) or [`Codec`](Self::Codec)
    /// holds. It stays the same however the message changes. Two failures can share
    /// one: `NotEnrolled` is this writer's station, or one that the history names.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::NotEnrolled(_) => "NotEnrolled",
            Self::AlreadyInitialized => "AlreadyInitialized",
            Self::MissingCheckpoint => "MissingCheckpoint",
            Self::History(error) => error.code(),
            Self::Edit(error) => error.code(),
            Self::QuotaExhausted { .. } => "QuotaExhausted",
            Self::JournalFull => "JournalFull",
            Self::OperationReused(_) => "OperationReused",
            Self::ViewMismatch => "ViewMismatch",
            Self::ViewChanged { .. } => "ViewChanged",
            Self::RevisionExhausted => "RevisionExhausted",
            Self::OutOfOrder { .. } => "OutOfOrder",
            Self::InconsistentHistory => "InconsistentHistory",
            Self::ManifestMismatch => "ManifestMismatch",
            Self::Codec(error) => error.code(),
            Self::LoadFailed(_) => "LoadFailed",
            Self::CheckpointBehind => "CheckpointBehind",
            Self::Stale => "Stale",
            Self::OutcomeUnknown(_) => "OutcomeUnknown",
            Self::Inactive => "Inactive",
        }
    }
}
