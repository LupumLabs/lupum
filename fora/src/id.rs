//! Causal identity and the one canonical message order.

use core::fmt;
use core::num::{NonZeroU32, NonZeroU64};
use core::str::FromStr;

use minerva::kairos::{KAIROS_WIRE_LEN, Kairos};
use minerva::metis::Dot;
use thiserror::Error;

/// Identity of one message: the station that minted it and that station's counter.
///
/// Spelled `station:counter`. Never reused, so it is safe to hold after the message is retired.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MessageId(pub(crate) Dot);

impl MessageId {
    /// Names the message `station` minted at `counter`.
    #[must_use]
    pub const fn new(station: NonZeroU32, counter: NonZeroU64) -> Self {
        Self(Dot::new(station.get(), counter))
    }

    /// The minting station.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.0.station()
    }

    /// The one-based counter at that station.
    #[must_use]
    pub const fn counter(self) -> u64 {
        self.0.counter()
    }

    /// The underlying Minerva identity.
    #[must_use]
    pub const fn dot(self) -> Dot {
        self.0
    }
}

impl fmt::Display for MessageId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.station(), self.counter())
    }
}

/// Text that is not a canonical identifier or cursor.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum ParseError {
    /// Expected `station:counter`, both nonzero decimals without padding.
    #[error("expected `station:counter` with nonzero decimal parts")]
    MessageId,
    /// Expected the exact lowercase hexadecimal spelling of a cursor.
    #[error("expected a cursor in lowercase hexadecimal")]
    Cursor,
}

/// Accepts exactly the digits `Display` prints: no sign, no leading zero.
fn canonical(raw: &str) -> Option<u64> {
    let digits = raw.bytes().all(|byte| byte.is_ascii_digit());
    (digits && !raw.starts_with('0')).then(|| raw.parse().ok())?
}

impl FromStr for MessageId {
    type Err = ParseError;

    fn from_str(raw: &str) -> Result<Self, ParseError> {
        let parse = || {
            let (station, counter) = raw.split_once(':')?;
            let station = u32::try_from(canonical(station)?).ok()?;
            let counter = canonical(counter)?;
            Some(Self::new(
                NonZeroU32::new(station)?,
                NonZeroU64::new(counter)?,
            ))
        };
        parse().ok_or(ParseError::MessageId)
    }
}

/// Identity of a thread: the message that opened it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ThreadId(pub(crate) MessageId);

impl ThreadId {
    /// The thread `root` opened.
    #[must_use]
    pub const fn new(root: MessageId) -> Self {
        Self(root)
    }

    /// The opening message, which may be retired or not yet delivered.
    #[must_use]
    pub const fn root(self) -> MessageId {
        self.0
    }
}

impl fmt::Display for ThreadId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// A message's place in the canonical order: stamp first, identity to break ties.
///
/// A reply always sorts after its parent, because a sender stamps past everything it has seen.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Position {
    pub(crate) stamp: Kairos,
    pub(crate) id: MessageId,
}

impl Position {
    /// The least position carrying `stamp`.
    pub(crate) fn floor_of(stamp: Kairos) -> Self {
        Self {
            stamp,
            id: MessageId(Dot::new(0, NonZeroU64::MIN)),
        }
    }
}

const CURSOR_BYTES: usize = KAIROS_WIRE_LEN + 4 + 8;

/// Opaque resume point for a paged query.
///
/// It names a position, not an offset, so arrivals never shift or repeat a page. Its text form
/// is fixed-width lowercase hexadecimal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Cursor(pub(crate) Position);

impl Cursor {
    fn to_bytes(self) -> [u8; CURSOR_BYTES] {
        let Position { stamp, id } = self.0;
        let mut out = [0; CURSOR_BYTES];
        out[..KAIROS_WIRE_LEN].copy_from_slice(&stamp.to_bytes());
        out[KAIROS_WIRE_LEN..][..4].copy_from_slice(&id.station().to_be_bytes());
        out[KAIROS_WIRE_LEN + 4..].copy_from_slice(&id.counter().to_be_bytes());
        out
    }

    fn from_bytes(bytes: [u8; CURSOR_BYTES]) -> Option<Self> {
        let (stamp, id) = bytes.split_at(KAIROS_WIRE_LEN);
        let (station, counter) = id.split_at(4);
        let station = u32::from_be_bytes(station.try_into().ok()?);
        let counter = u64::from_be_bytes(counter.try_into().ok()?);
        Some(Self(Position {
            stamp: Kairos::from_bytes(stamp).ok()?,
            id: MessageId::new(NonZeroU32::new(station)?, NonZeroU64::new(counter)?),
        }))
    }
}

impl fmt::Display for Cursor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_bytes()
            .iter()
            .try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl FromStr for Cursor {
    type Err = ParseError;

    fn from_str(raw: &str) -> Result<Self, ParseError> {
        let nibble = |byte: u8| match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            _ => None,
        };
        let parse = || {
            let (pairs, []) = raw.as_bytes().as_chunks::<2>() else {
                return None;
            };
            let mut bytes = [0; CURSOR_BYTES];
            if pairs.len() != CURSOR_BYTES {
                return None;
            }
            for (slot, [high, low]) in bytes.iter_mut().zip(pairs) {
                *slot = nibble(*high)? << 4 | nibble(*low)?;
            }
            Self::from_bytes(bytes)
        };
        parse().ok_or(ParseError::Cursor)
    }
}
