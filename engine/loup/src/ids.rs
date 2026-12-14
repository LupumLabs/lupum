//! Typed domain identifiers, monotonic counters, and bounded validated names.

#[cfg(feature = "alloc")]
use alloc::string::String;
use core::fmt;

/// Maximum byte length permitted for a validated name (`ValidatedName`).
pub const MAX_NAME_LEN: usize = 128;

/// Error returned when a symbolic identifier fails boundary validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameError {
    /// Identifier was empty.
    Empty,
    /// Identifier exceeded [`MAX_NAME_LEN`] bytes.
    TooLong {
        /// Byte length of the rejected input.
        len: usize,
    },
    /// Identifier contained a byte outside `[A-Za-z0-9._:/-]`.
    InvalidByte {
        /// Zero-based byte offset of the invalid character.
        index: usize,
        /// Rejected byte value.
        byte: u8,
    },
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("identifier must not be empty"),
            Self::TooLong { len } => {
                write!(f, "identifier length {len} exceeds limit {MAX_NAME_LEN}")
            }
            Self::InvalidByte { index, byte } => {
                write!(f, "invalid identifier byte 0x{byte:02x} at offset {index}")
            }
        }
    }
}

impl core::error::Error for NameError {}

/// Checks whether a byte is legal in a normalized provider, model, route, or verifier name.
pub const fn is_valid_name_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'/' | b'-')
}

/// Validates a borrowed name slice against [`MAX_NAME_LEN`] and ASCII slug rules.
pub fn validate_name(raw: &str) -> Result<(), NameError> {
    if raw.is_empty() {
        return Err(NameError::Empty);
    }
    if raw.len() > MAX_NAME_LEN {
        return Err(NameError::TooLong { len: raw.len() });
    }
    for (index, byte) in raw.bytes().enumerate() {
        if !is_valid_name_byte(byte) {
            return Err(NameError::InvalidByte { index, byte });
        }
    }
    Ok(())
}

/// Non-empty, bounded ASCII identifier (`[A-Za-z0-9._:/-]`, at most [`MAX_NAME_LEN`] bytes).
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValidatedName(String);

#[cfg(feature = "alloc")]
impl ValidatedName {
    /// Validates and wraps a symbolic identifier.
    pub fn new(raw: impl Into<String>) -> Result<Self, NameError> {
        let s = raw.into();
        validate_name(&s)?;
        Ok(Self(s))
    }

    /// Borrows the validated string slice.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[cfg(feature = "alloc")]
impl fmt::Display for ValidatedName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

macro_rules! define_u64_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u64);

        impl $name {
            /// Returns the underlying raw integer value.
            pub const fn get(self) -> u64 {
                self.0
            }

            /// Returns the next strictly greater value, or `None` on overflow.
            pub const fn checked_next(self) -> Option<Self> {
                match self.0.checked_add(1) {
                    Some(v) => Some(Self(v)),
                    None => None,
                }
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}", self.0)
            }
        }
    };
}

/// Zero-based partition index within a gateway topic.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PartitionId(pub u32);

impl PartitionId {
    /// Returns the raw partition index.
    pub const fn get(self) -> u32 {
        self.0
    }
}

impl fmt::Display for PartitionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

define_u64_id!(
    /// Durable monotonic leader/fencing epoch (axiom `(S3')`).
    Epoch
);
define_u64_id!(
    /// Zero-based sequential offset within a single partition log.
    Offset
);
define_u64_id!(
    /// Unique identifier for a client or `marcellus` editor session.
    SessionId
);
define_u64_id!(
    /// Unique identifier for a live/cold stream subscriber.
    SubscriberId
);
define_u64_id!(
    /// Strictly increasing per-session idempotency request identifier.
    RequestId
);
define_u64_id!(
    /// Unique identifier for a recorded RLVR episode.
    EpisodeId
);
define_u64_id!(
    /// Turn counter within a multi-step agent or autopilot session.
    TurnId
);
define_u64_id!(
    /// Monotonic version of an active routing or optimization policy.
    PolicyVersion
);
define_u64_id!(
    /// Logical monotonic clock tick (never wall-clock epoch seconds).
    Tick
);
define_u64_id!(
    /// Whole-workspace CAS version counter preventing cross-file write-skew.
    WorkspaceVersion
);
define_u64_id!(
    /// Strictly increasing lease grant generation within an epoch, preventing ABA token reuse.
    LeaseGeneration
);
define_u64_id!(
    /// Unique non-zero incarnation identifier distinguishing separate partition core instances
    /// (for example, concurrent failover contenders recovering the same partition snapshot).
    CoreIncarnation
);

/// Incarnation- and epoch-bound monotonic identifier correlating a storage command with its
/// completion token.
///
/// Binding every command identifier to both the owning [`CoreIncarnation`] and the fencing
/// [`Epoch`] guarantees that neither replacement leaders after failover nor concurrent
/// contenders recovering the same epoch can collide on command identifiers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CommandId {
    /// Unique non-zero core incarnation owning this command.
    pub incarnation: CoreIncarnation,
    /// Durable leader epoch (or target fence epoch) owning this command.
    pub epoch: Epoch,
    /// Strictly increasing per-core command sequence number (`>= 1`).
    pub seq: u64,
}

impl CommandId {
    /// Constructs an incarnation- and epoch-bound command identifier.
    pub const fn new(incarnation: CoreIncarnation, epoch: Epoch, seq: u64) -> Self {
        Self {
            incarnation,
            epoch,
            seq,
        }
    }
}

impl fmt::Display for CommandId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "i{}:e{}:#{}", self.incarnation.0, self.epoch.0, self.seq)
    }
}

/// Monotonic-tick fenced lease token authorizing exclusive partition mutations.
///
/// Replaces wall-clock TTL leases to eliminate clock-skew split-brain overwrites.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LeaseToken {
    /// Fencing epoch bound to this lease holder.
    pub epoch: Epoch,
    /// Unique grant generation within `epoch` (never reused after release).
    pub generation: LeaseGeneration,
    /// Holder session owning the lease.
    pub holder: SessionId,
    /// Exclusive expiration tick: valid while `now_tick < expires_at`.
    pub expires_at: Tick,
}

impl LeaseToken {
    /// Returns `true` iff this lease is active at `now_tick` under durable `current_epoch`.
    pub const fn is_valid_at(self, current_epoch: Epoch, now_tick: Tick) -> bool {
        self.epoch.0 == current_epoch.0 && now_tick.0 < self.expires_at.0
    }
}
