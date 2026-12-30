//! Hard ceilings and the refusals they produce.

use core::fmt;

use minerva::kairos::Kairos;
use minerva::metis::Dot;
use thiserror::Error;

use crate::id::{BoardId, MessageId};
use crate::name::MAX_NAME_BYTES;
use crate::wire;

/// Ceilings checked before any state changes.
///
/// Set what you need and end with `..Limits::default()`, since a later version may add a ceiling.
///
/// Replicas of one board should share one value. A replica with lower ceilings refuses what its
/// peers admit. Retiring makes room for what is live, but what has been seen is never forgotten: a
/// replica past `max_stations`, or past `max_gaps` where nobody can fill them, needs a higher
/// ceiling to converge. Equal ceilings do not help once boards are full of stations: each has taken the
/// newcomers that it heard first, and refuses the others. So watch `board().seen().station_count()`, and
/// raise every replica before then.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Maximum number of distinct stations whose writes this board has observed. Departed stations
    /// and replaced IDs continue to count permanently, so preserve station IDs across restarts.
    /// Once full, writes from new stations are refused until the board is restored with a higher
    /// limit. A station has its slot from its first write, so let each long-lived one write early.
    /// A station with nothing live and no gaps costs about 64 bytes of memory and 8 of a snapshot, so as
    /// many as the default allows cost about 260 KB and 32 KB.
    pub max_stations: usize,
    /// Gaps in what was seen of any station. One costs the same however wide it is, and a station's
    /// own writes never leave one.
    pub max_gaps: usize,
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
    /// Runs of messages in one read mark. A mark names the read mail of one mailbox, so it has at most
    /// one run for each message there that is live, or that another mark names and that has yet to
    /// arrive. Stations that have come and gone add none. So this is never below `max_messages_per_box`,
    /// and wants room above it for what has yet to arrive.
    ///
    /// Keep `max_frame_bytes` above what the mark of a full mailbox takes. That is at most 11 bytes for
    /// each of those messages, live or yet to arrive, if its station has written fewer than two million
    /// times, 25 if not, and 256 for the rest of the frame. A run stays whole while one of its messages
    /// is live, so that one can cost as much as the longest run.
    pub max_read_runs: usize,
    /// Bytes in one delta or beacon frame between peers. [`Frame::decode`](crate::Frame::decode) refuses a
    /// longer one, so give all stations the same. A journal entry or a snapshot can be longer.
    pub max_frame_bytes: usize,
    /// How far a peer's stamp may run ahead of the caller's clock, in the unit all stations share.
    pub max_lead: u64,
}

impl Default for Limits {
    /// Sized for a local agent fleet over UDP with a nanosecond clock (five minutes of clock lead).
    ///
    /// Each frame plus a typical host envelope fits in one UDP datagram on macOS (which rejects
    /// datagrams larger than 9,216 bytes).
    fn default() -> Self {
        Self {
            max_stations: 4_096,
            max_gaps: 4_096,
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

/// Ceilings of which one admits what another then refuses.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum LimitsError {
    /// [`Limits::max_frame_bytes`] has no room for a message of [`Limits::max_payload_bytes`].
    #[error("max_frame_bytes is {actual}, below the {required} that max_payload_bytes requires")]
    FrameBytes {
        /// The configured frame ceiling.
        actual: usize,
        /// The least ceiling that surely fits any admissible message and any beacon.
        required: usize,
    },
    /// [`Limits::max_read_runs`] has no room for the mark of a mailbox that is full. Nobody could mark it
    /// read before some of it is retired.
    #[error("max_read_runs is {actual}, below the {required} that max_messages_per_box requires")]
    ReadRuns {
        /// The configured ceiling.
        actual: usize,
        /// The least that will do, which is [`Limits::max_messages_per_box`].
        required: usize,
    },
}

impl Limits {
    /// Proves every admissible message fits in one frame, and then so does every beacon, and that a full
    /// mailbox can be marked read by its count of runs.
    pub(crate) fn check(&self) -> Result<(), LimitsError> {
        let required = wire::MESSAGE_OVERHEAD.saturating_add(self.max_payload_bytes);
        let actual = self.max_frame_bytes;
        if actual < required {
            return Err(LimitsError::FrameBytes { actual, required });
        }
        let (actual, required) = (self.max_read_runs, self.max_messages_per_box);
        if actual < required {
            return Err(LimitsError::ReadRuns { actual, required });
        }
        Ok(())
    }
}

/// Which ceiling an operation would have crossed.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Limit {
    /// [`Limits::max_stations`].
    Stations,
    /// [`Limits::max_gaps`].
    Gaps,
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

/// The field of [`Limits`], by its name.
impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Stations => "max_stations",
            Self::Gaps => "max_gaps",
            Self::Boxes => "max_boxes",
            Self::MessagesPerBox => "max_messages_per_box",
            Self::TotalMessages => "max_total_messages",
            Self::PayloadBytes => "max_payload_bytes",
            Self::LabelsPerMessage => "max_labels_per_message",
            Self::TotalLabels => "max_total_labels",
            Self::ReadMarks => "max_read_marks",
            Self::ReadRuns => "max_read_runs",
            Self::FrameBytes => "max_frame_bytes",
        })
    }
}

/// An atomic operation refusal; the board state is completely unchanged.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum Refusal {
    /// A configured ceiling would be exceeded. Retry after freeing space: retiring messages frees
    /// messages and their attached labels, [`unlabel`](crate::Station::unlabel) frees thread/topic
    /// labels, and [`forget_read`](crate::Station::forget_read) frees read marks. Filling
    /// gaps frees [`Limit::Gaps`]. Nothing frees [`Limit::Stations`].
    ///
    /// A record that exceeds a per-record ceiling on its own will never fit; send a smaller record.
    /// But mail can be marked read again, past [`Limit::ReadRuns`] or [`Limit::FrameBytes`], once enough
    /// read messages of that mailbox are retired: a new mark leaves out each run that is gone.
    #[error("this would exceed {limit}, which is {max}")]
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
    /// Something names a write under this station's identity that this station never made, either past
    /// its last one or where it made another: its state was rolled back. Save and send nothing more,
    /// and restore under a fresh station id.
    #[error("{}:{} is named as a write of this station, which never made it", .0.station(), .0.counter())]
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
    /// A delta or beacon belongs to a different board than the target operation.
    #[error("value belongs to board {actual}, expected {expected}")]
    WrongBoard {
        /// The board identifier expected by the caller.
        expected: BoardId,
        /// The board identifier carried by the rejected delta or beacon.
        actual: BoardId,
    },
    /// Epoch rollover requires a fresh [`BoardId`] distinct from the source board.
    #[error("reseed requires a board identifier distinct from {0}")]
    SameBoard(BoardId),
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
