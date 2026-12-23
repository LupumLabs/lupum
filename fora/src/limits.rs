//! Hard ceilings and the refusals they produce.

use minerva::kairos::Kairos;
use minerva::metis::Dot;
use thiserror::Error;

use crate::id::MessageId;
use crate::name::MAX_NAME_BYTES;
use crate::wire;

/// Ceilings checked before any state changes.
///
/// Set what you need and end with `..Limits::default()`, since a later version may add a ceiling.
///
/// Replicas of one board should share one value. A replica with lower ceilings refuses what its
/// peers admit. Retiring makes room for what is live, but what has been seen is never forgotten: a
/// replica past `max_stations`, or past `max_context_exceptions` over a gap that nobody can fill,
/// needs a higher ceiling to converge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Maximum number of distinct stations whose writes this board has observed. Departed stations
    /// and replaced IDs continue to count permanently, so preserve station IDs across restarts.
    /// Once full, writes from new stations are refused until the board is restored with a higher
    /// limit.
    pub max_stations: usize,
    /// Dots held above a gap in the causal context.
    pub max_context_exceptions: usize,
    /// Mailboxes holding at least one live message.
    pub max_boxes: usize,
    /// Live messages in one mailbox.
    pub max_messages_per_box: usize,
    /// Live messages in all.
    pub max_total_messages: usize,
    /// Bytes in one message body.
    pub max_payload_bytes: usize,
    /// Labels on one message, counting concurrent duplicates.
    pub max_labels_per_message: usize,
    /// Labels in all.
    pub max_total_labels: usize,
    /// Read marks in all: one per reader and mailbox, plus concurrent siblings.
    pub max_read_marks: usize,
    /// Maximum contiguous runs in one read mark: roughly one per station, plus one per causal gap
    /// and per unread message skipped over. Keep this well above `max_stations`.
    pub max_read_runs: usize,
    /// Bytes in one delta or beacon frame.
    pub max_frame_bytes: usize,
    /// How far a peer's stamp may run ahead of the caller's clock, in the unit all stations share.
    pub max_lead: u64,
}

impl Default for Limits {
    /// Sized for a local agent fleet over UDP with a nanosecond clock (five minutes of clock lead).
    ///
    /// Each frame plus a typical host envelope fits in one UDP datagram on macOS (which rejects
    /// datagrams larger than 9,216 bytes).
    ///
    /// These defaults remain fixed across 0.1.x releases; later minor releases may raise ceilings
    /// but will not lower them. Specify limits explicitly when replicas run mixed versions.
    fn default() -> Self {
        Self {
            max_stations: 256,
            max_context_exceptions: 4_096,
            max_boxes: 256,
            max_messages_per_box: 512,
            max_total_messages: 4_096,
            max_payload_bytes: 4_096,
            max_labels_per_message: 16,
            max_total_labels: 8_192,
            max_read_marks: 1_024,
            max_read_runs: 1_024,
            max_frame_bytes: 8_192,
            max_lead: 300_000_000_000,
        }
    }
}

/// `max_frame_bytes` is too small for the other ceilings to be usable.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[error("max_frame_bytes is {actual}, below the {required} its sibling limits require")]
#[non_exhaustive]
pub struct LimitsError {
    /// The configured frame ceiling.
    pub actual: usize,
    /// The least ceiling that fits any admissible message and any floor-only beacon.
    pub required: usize,
}

impl Limits {
    /// Proves every admissible message and a floor-only beacon fit in one frame.
    pub(crate) fn check(&self) -> Result<(), LimitsError> {
        let message = wire::MESSAGE_OVERHEAD.saturating_add(self.max_payload_bytes);
        let beacon = self
            .max_stations
            .saturating_mul(wire::BEACON_ROW)
            .saturating_add(wire::BEACON_OVERHEAD);
        let required = message.max(beacon);
        if self.max_frame_bytes < required {
            return Err(LimitsError {
                actual: self.max_frame_bytes,
                required,
            });
        }
        Ok(())
    }
}

/// Which ceiling an operation would have crossed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Limit {
    /// [`Limits::max_stations`].
    Stations,
    /// [`Limits::max_context_exceptions`].
    ContextExceptions,
    /// [`Limits::max_boxes`].
    Boxes,
    /// [`Limits::max_messages_per_box`].
    MessagesPerBox,
    /// [`Limits::max_total_messages`].
    TotalMessages,
    /// [`Limits::max_payload_bytes`].
    PayloadBytes,
    /// [`Limits::max_labels_per_message`].
    LabelsPerMessage,
    /// [`Limits::max_total_labels`].
    TotalLabels,
    /// [`Limits::max_read_marks`].
    ReadMarks,
    /// [`Limits::max_read_runs`].
    ReadRuns,
    /// [`Limits::max_frame_bytes`].
    FrameBytes,
}

/// An atomic operation refusal; the board state is completely unchanged.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum Refusal {
    /// A configured ceiling would be exceeded. Retry after freeing space: retiring messages frees
    /// messages and their attached labels, [`unlabel`](crate::Station::unlabel) frees thread/topic
    /// labels, and [`forget_read`](crate::Station::forget_read) frees read marks. Filling causal
    /// gaps frees [`Limit::ContextExceptions`]. Nothing frees [`Limit::Stations`].
    ///
    /// A record that exceeds a per-record ceiling on its own will never fit; send a smaller record.
    /// A read mark can shrink below [`Limit::ReadRuns`] once skipped unread messages are read or
    /// retired and causal gaps close, though it still needs at least one run per covered station.
    #[error("{limit:?} would exceed {max}")]
    Limit {
        /// The ceiling.
        limit: Limit,
        /// Its configured value.
        max: usize,
    },
    /// Two distinct writes share one dot: some station minted the same identity twice (typically
    /// after restoring a stale snapshot or running two writers under one ID). Retiring the dot
    /// resolves the conflict but deletes both messages, so copy each message from a replica that
    /// holds it first and resend both under a fresh station ID. Conflicting labels or read marks
    /// can be dropped directly.
    #[error("two different writes carry the identity {}:{}", .0.station(), .0.counter())]
    Conflict(Dot),
    /// A peer has seen writes under this station's identity that this station never made: its
    /// state was rolled back. Restore under a fresh station id.
    #[error("peer names {}:{}, which this station never minted", .0.station(), .0.counter())]
    Unminted(Dot),
    /// The target message is not available here: it was never observed, was already retired (when
    /// attaching a label), or belongs to a different mailbox (when marking read).
    #[error("no message {0} here to act on")]
    Unknown(MessageId),
    /// The reply names a different thread than its parent does.
    #[error("message {0} belongs to another thread")]
    ThreadMismatch(MessageId),
    /// A stamp runs too far ahead of the caller's clock. Retry later, or distrust the peer.
    #[error("stamp at {physical} runs more than {max_lead} ahead of {now}")]
    Ahead {
        /// Physical component of the refused stamp.
        physical: u64,
        /// The caller's clock reading.
        now: u64,
        /// The configured allowance.
        max_lead: u64,
    },
    /// This station has minted its last identity or stamp.
    #[error("the station's identity or clock space is exhausted")]
    Exhausted,
}

impl Refusal {
    /// `Err` when `actual` exceeds `max`.
    pub(crate) const fn unless(limit: Limit, actual: usize, max: usize) -> Result<(), Self> {
        if actual > max {
            Err(Self::Limit { limit, max })
        } else {
            Ok(())
        }
    }

    pub(crate) fn unless_lead(stamp: Kairos, now: u64, max_lead: u64) -> Result<(), Self> {
        if stamp.physical() > now.saturating_add(max_lead) {
            return Err(Self::Ahead {
                physical: stamp.physical(),
                now,
                max_lead,
            });
        }
        Ok(())
    }
}

/// Longest encoded name: a length byte and the name.
pub(crate) const NAME_MAX: usize = 1 + MAX_NAME_BYTES;
