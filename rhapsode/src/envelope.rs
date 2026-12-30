//! The envelope of every portable frame, and of a durable checkpoint.
//!
//! It holds `RHAP`, one byte each for version, family and kind, the scope, the
//! body, and the CRC-32/ISO-HDLC of every byte before it.

use crate::domain::Scope;
use crate::wire::{FrameError, FrameReader, FrameWriter, crc32};

const MAGIC: &[u8; 4] = b"RHAP";
const VERSION: u8 = 1;

/// What an envelope adds to its scope and body.
pub(crate) const ENVELOPE_BYTES: usize = MAGIC.len() + 1 + 1 + 1 + CHECKSUM_BYTES;

pub(crate) const CHECKSUM_BYTES: usize = 4;

/// The type that a frame is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Family {
    /// A multi-value register.
    Register = 1,
    /// An observed set.
    Set = 2,
    /// An observed map.
    Map = 3,
    /// A text.
    Text = 4,
    /// Application records in a causal domain.
    Records = 5,
}

impl Family {
    const ALL: [Self; 5] = [
        Self::Register,
        Self::Set,
        Self::Map,
        Self::Text,
        Self::Records,
    ];

    /// The name of the variant in lower case, as the packages for other languages show it.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Register => "register",
            Self::Set => "set",
            Self::Map => "map",
            Self::Text => "text",
            Self::Records => "records",
        }
    }
}

/// What a frame says.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Kind {
    /// Edits, or an answer to a claim.
    Change = 1,
    /// What a replica holds.
    Claim = 2,
    /// Complete state.
    Snapshot = 3,
    /// A claim cut short to fit a budget. Only records have one.
    AbridgedClaim = 4,
    /// The state of a durable writer. Only a text has one, and it is never sent.
    Checkpoint = 5,
}

impl Kind {
    const ALL: [Self; 5] = [
        Self::Change,
        Self::Claim,
        Self::Snapshot,
        Self::AbridgedClaim,
        Self::Checkpoint,
    ];

    /// The name of the variant in snake case, as the packages for other languages show it.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Change => "change",
            Self::Claim => "claim",
            Self::Snapshot => "snapshot",
            Self::AbridgedClaim => "abridged_claim",
            Self::Checkpoint => "checkpoint",
        }
    }

    const fn belongs_to(self, family: Family) -> bool {
        match self {
            Self::Change | Self::Claim | Self::Snapshot => true,
            Self::AbridgedClaim => matches!(family, Family::Records),
            Self::Checkpoint => matches!(family, Family::Text),
        }
    }
}

/// What a frame says it is, as [`peek`] reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Header {
    /// The type that the frame is about.
    pub family: Family,
    /// What it says of that.
    pub kind: Kind,
    /// Which object it is for.
    ///
    /// A [`Text`](Family::Text) has only a [`DocumentId`](crate::text::DocumentId), which is the
    /// `object`. Its `domain` and `generation` are always 0, and that names no domain 0. So route
    /// by the family first.
    pub scope: Scope,
}

/// Reads what a frame says it is, and nothing else. Nothing is verified.
///
/// So a host with many replicas can find the one that a frame is for, and decode it under the
/// limits of that one. The bytes may still be damaged, cut short or forged, and only the decoder
/// tells.
///
/// ```
/// use rhapsode::collections::{CollectionLimits, Frame, FrameLimits};
/// use rhapsode::{Family, Header, Kind, ObservedSet, Scope, Writer, peek};
///
/// let scope = Scope { object: 42, domain: 7, generation: 0 };
/// let writer = Writer::assume_exclusive(1);
/// let set = ObservedSet::<Vec<u8>>::new(scope, writer, CollectionLimits::default());
/// let frame = set.claim().to_bytes(FrameLimits::default())?;
/// assert_eq!(peek(&frame)?, Header { family: Family::Set, kind: Kind::Claim, scope });
/// # Ok::<(), rhapsode::FrameError>(())
/// ```
///
/// # Errors
///
/// [`FrameError::InvalidFormat`] if no frame starts like this, and [`FrameError::UnknownVersion`],
/// [`FrameError::UnknownFamily`] or [`FrameError::UnknownKind`] for a code that no decoder knows.
/// Unlike elsewhere, these can come from damage.
pub fn peek(bytes: &[u8]) -> Result<Header, FrameError> {
    let mut frame = FrameReader(bytes);
    let Tag { family, kind } = Tag::read(&mut frame)?;
    let scope = match family {
        Family::Text => Scope {
            object: frame.u128()?,
            domain: 0,
            generation: 0,
        },
        _ => frame.scope()?,
    };
    Ok(Header {
        family,
        kind,
        scope,
    })
}

/// The kind of frame to read a change from. A snapshot is one too, and whatever else the bytes may
/// be is for the decoder of a change to refuse.
pub(crate) fn change_kind(bytes: &[u8]) -> Kind {
    match Tag::read(&mut FrameReader(bytes)) {
        Ok(Tag {
            kind: Kind::Snapshot,
            ..
        }) => Kind::Snapshot,
        _ => Kind::Change,
    }
}

/// What tells the decoders apart.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Tag {
    pub(crate) family: Family,
    pub(crate) kind: Kind,
}

impl Tag {
    /// Reads what a frame says it is, before anything vouches for it.
    pub(crate) fn read(frame: &mut FrameReader<'_>) -> Result<Self, FrameError> {
        if frame.fixed()? != MAGIC {
            return Err(FrameError::InvalidFormat);
        }
        let [version] = *frame.fixed()?;
        if version != VERSION {
            return Err(FrameError::UnknownVersion(version));
        }
        let [family, kind] = *frame.fixed()?;
        let family = Family::ALL
            .into_iter()
            .find(|&known| known as u8 == family)
            .ok_or(FrameError::UnknownFamily(family))?;
        let kind = Kind::ALL
            .into_iter()
            .find(|&known| known as u8 == kind && known.belongs_to(family))
            .ok_or(FrameError::UnknownKind { family, kind })?;
        Ok(Self { family, kind })
    }

    /// Starts a frame. [`FrameWriter::with_checksum`] ends it.
    pub(crate) fn write(
        self,
        mut frame: FrameWriter,
        scope: &[u8],
    ) -> Result<FrameWriter, FrameError> {
        let Self { family, kind } = self;
        debug_assert!(kind.belongs_to(family), "no frame says {family:?} {kind:?}");
        frame.bytes(MAGIC)?;
        frame.bytes(&[VERSION, family as u8, kind as u8])?;
        frame.bytes(scope)?;
        Ok(frame)
    }
}

/// Takes the envelope off a frame that must be what `wanted` says, leaving its
/// scope and body unread.
///
/// The order of the checks is part of the format. `check_length` holds a known
/// kind to its bound first, so that no excess is summed. What else the tag may
/// say is reported only once the checksum shows that it was meant.
pub(crate) fn open<'a>(
    bytes: &'a [u8],
    wanted: Tag,
    max_bytes: usize,
    check_length: impl FnOnce(Tag) -> Result<(), FrameError>,
) -> Result<FrameReader<'a>, FrameError> {
    if bytes.len() > max_bytes || !bytes.starts_with(MAGIC) {
        return Err(FrameError::InvalidFormat);
    }
    let (payload, checksum) = bytes.split_last_chunk().ok_or(FrameError::InvalidFormat)?;
    let mut frame = FrameReader(payload);
    let tag = Tag::read(&mut frame);
    if let Ok(tag) = tag {
        check_length(tag)?;
    }
    if crc32(payload) != u32::from_be_bytes(*checksum) {
        return Err(FrameError::ChecksumMismatch);
    }
    let tag = tag?;
    if tag != wanted {
        let Tag { family, kind } = tag;
        return Err(FrameError::Unexpected { family, kind });
    }
    Ok(frame)
}
