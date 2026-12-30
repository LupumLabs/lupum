//! Sticky, [`DocumentId`]-scoped text anchors that survive concurrent edits,
//! tombstones, snapshots, and sync.

use minerva::metis::Dot;

use super::{DocumentId, Snapshot, TextError, check_range};
use crate::wire::{FrameError, crc32};

const MAGIC: &[u8; 4] = b"RANC";
const VERSION: u8 = 1;
const TAG_START: u8 = 1;
const TAG_END: u8 = 2;
const TAG_DOT_LEFT: u8 = 3;
const TAG_DOT_RIGHT: u8 = 4;

/// Which side of an insertion at a boundary an [`Anchor`] stays on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Bias {
    /// Stay to the left of text inserted at this boundary (attaches to the
    /// preceding scalar, or document start when at offset `0`).
    Left,
    /// Stay to the right of text inserted at this boundary (attaches to the
    /// following scalar, or document end when at `len()`).
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Target {
    Start,
    End,
    Dot { dot: Dot, bias: Bias },
}

/// A sticky, [`DocumentId`]-scoped position in a [`Text`](super::Text) or
/// [`DurableText`](crate::DurableText).
///
/// Anchors survive concurrent edits, deletions, snapshots, and sync. Passing an
/// anchor to a replica of a different document generation fails closed with
/// [`TextError::DocumentMismatch`]. Serialize an anchor for bookmarks, comments,
/// or presence channels with [`Self::to_bytes`] and [`Self::from_bytes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Anchor {
    document: DocumentId,
    target: Target,
}

impl Anchor {
    /// Exact byte length of [`Self::to_bytes`].
    pub const ENCODED_LEN: usize = 38;

    /// The document generation this anchor belongs to.
    #[must_use]
    pub const fn document(self) -> DocumentId {
        self.document
    }

    /// The insertion affinity of this anchor.
    #[must_use]
    pub const fn bias(self) -> Bias {
        match self.target {
            Target::Start => Bias::Left,
            Target::End => Bias::Right,
            Target::Dot { bias, .. } => bias,
        }
    }

    /// Encodes this anchor into a canonical, checksummed opaque byte token.
    #[must_use]
    pub fn to_bytes(self) -> [u8; Self::ENCODED_LEN] {
        let mut out = [0u8; Self::ENCODED_LEN];
        out[0..4].copy_from_slice(MAGIC);
        out[4] = VERSION;
        out[6..22].copy_from_slice(&self.document.0.to_be_bytes());
        match self.target {
            Target::Start => {
                out[5] = TAG_START;
            }
            Target::End => {
                out[5] = TAG_END;
            }
            Target::Dot { dot, bias } => {
                out[5] = match bias {
                    Bias::Left => TAG_DOT_LEFT,
                    Bias::Right => TAG_DOT_RIGHT,
                };
                out[22..26].copy_from_slice(&dot.station().to_be_bytes());
                out[26..34].copy_from_slice(&dot.counter().to_be_bytes());
            }
        }
        let checksum = crc32(&out[..34]);
        out[34..38].copy_from_slice(&checksum.to_be_bytes());
        out
    }

    /// Decodes an opaque byte token produced by [`Self::to_bytes`].
    ///
    /// # Errors
    ///
    /// Refuses wrong length or magic with [`FrameError::InvalidFormat`],
    /// corrupted bytes with [`FrameError::ChecksumMismatch`], an unknown version
    /// byte with [`FrameError::UnknownVersion`], and invalid tags or non-canonical
    /// padding with [`FrameError::InvalidFormat`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FrameError> {
        let raw: &[u8; Self::ENCODED_LEN] =
            bytes.try_into().map_err(|_| FrameError::InvalidFormat)?;
        if &raw[0..4] != MAGIC {
            return Err(FrameError::InvalidFormat);
        }
        let expected_crc = u32::from_be_bytes([raw[34], raw[35], raw[36], raw[37]]);
        if crc32(&raw[..34]) != expected_crc {
            return Err(FrameError::ChecksumMismatch);
        }
        let version = raw[4];
        if version != VERSION {
            return Err(FrameError::UnknownVersion(version));
        }
        let doc_bytes: [u8; 16] = raw[6..22].try_into().expect("fixed slice");
        let document = DocumentId(u128::from_be_bytes(doc_bytes));
        let tag = raw[5];
        let target = match tag {
            TAG_START | TAG_END => {
                if raw[22..34] != [0u8; 12] {
                    return Err(FrameError::InvalidFormat);
                }
                if tag == TAG_START {
                    Target::Start
                } else {
                    Target::End
                }
            }
            TAG_DOT_LEFT | TAG_DOT_RIGHT => {
                let station = u32::from_be_bytes([raw[22], raw[23], raw[24], raw[25]]);
                let counter = u64::from_be_bytes([
                    raw[26], raw[27], raw[28], raw[29], raw[30], raw[31], raw[32], raw[33],
                ]);
                let dot =
                    Dot::from_parts(station, counter).map_err(|_| FrameError::InvalidFormat)?;
                let bias = if tag == TAG_DOT_LEFT {
                    Bias::Left
                } else {
                    Bias::Right
                };
                Target::Dot { dot, bias }
            }
            _ => return Err(FrameError::InvalidFormat),
        };
        Ok(Self { document, target })
    }
}

impl Snapshot {
    /// Captures a sticky [`Anchor`] at a Unicode scalar offset (`0..=len`).
    ///
    /// # Errors
    ///
    /// Refuses an offset past the visible scalar length with [`TextError::InvalidRange`].
    pub fn anchor_at(&self, offset: usize, bias: Bias) -> Result<Anchor, TextError> {
        let len = self.sequence().order_len();
        check_range(len, &(offset..offset))?;
        let target = match bias {
            Bias::Left => match offset.checked_sub(1) {
                None => Target::Start,
                Some(prev) => Target::Dot {
                    dot: self
                        .sequence()
                        .order_at(prev)
                        .expect("visible offset is in bounds"),
                    bias,
                },
            },
            Bias::Right => {
                if offset == len {
                    Target::End
                } else {
                    Target::Dot {
                        dot: self
                            .sequence()
                            .order_at(offset)
                            .expect("visible offset is in bounds"),
                        bias,
                    }
                }
            }
        };
        Ok(Anchor {
            document: self.document,
            target,
        })
    }

    /// Resolves a sticky [`Anchor`] to its current Unicode scalar offset in this snapshot.
    ///
    /// Returns `Ok(None)` when the anchor names an edit from this document that
    /// this snapshot has not yet received. If the anchored character was deleted
    /// (tombstoned), resolves deterministically to the boundary of the nearest
    /// surviving neighbor in skeleton order.
    ///
    /// # Errors
    ///
    /// Refuses an anchor from another document generation with
    /// [`TextError::DocumentMismatch`].
    pub fn resolve_anchor(&self, anchor: Anchor) -> Result<Option<usize>, TextError> {
        if anchor.document != self.document {
            return Err(TextError::DocumentMismatch {
                expected: self.document,
                received: anchor.document,
            });
        }
        let sequence = self.sequence();
        let offset = match anchor.target {
            Target::Start => Some(0),
            Target::End => Some(sequence.order_len()),
            Target::Dot { dot, bias } => {
                // `offset_of` returns `None` for unknown dots and the exact count of
                // visible scalars strictly preceding `dot` in skeleton order (whether
                // `dot` is currently visible or a tombstone).
                sequence.offset_of(dot).map(|visible_before| {
                    if bias == Bias::Left && sequence.is_visible(dot) {
                        visible_before + 1
                    } else {
                        visible_before
                    }
                })
            }
        };
        Ok(offset)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Writer;
    use crate::text::{Text, TextLimits};

    #[test]
    fn fast_tombstone_resolution_matches_neighbor_walk_oracle() {
        let doc = DocumentId(55);
        let mut a = Text::new(doc, Writer::assume_exclusive(1), TextLimits::default());
        let mut b = Text::new(doc, Writer::assume_exclusive(2), TextLimits::default());
        let c1 = a.insert(0, "abcdef").unwrap();
        b.receive(&c1).unwrap();
        let c_mid = b.insert(3, "XY").unwrap();
        let c_del = a.delete(1..5).unwrap();
        a.receive(&c_mid).unwrap();
        b.receive(&c_del).unwrap();

        let seq = a.snapshot().sequence();
        for row in seq.woven().stations() {
            for counter in 1..=row.high_water() {
                let dot = Dot::from_parts(row.station(), counter).unwrap();
                for bias in [Bias::Left, Bias::Right] {
                    let anchor = Anchor {
                        document: doc,
                        target: Target::Dot { dot, bias },
                    };
                    let resolved = a.resolve_anchor(anchor).unwrap().unwrap();
                    let oracle = if seq.is_visible(dot) {
                        let pos = seq.offset_of(dot).unwrap();
                        if bias == Bias::Left { pos + 1 } else { pos }
                    } else {
                        match bias {
                            Bias::Left => seq
                                .order_walk_rev_before(dot)
                                .unwrap()
                                .next()
                                .map_or(0, |prev| seq.offset_of(prev).unwrap() + 1),
                            Bias::Right => seq
                                .order_walk_after(dot)
                                .unwrap()
                                .next()
                                .map_or(seq.order_len(), |next| seq.offset_of(next).unwrap()),
                        }
                    };
                    assert_eq!(resolved, oracle);
                }
            }
        }
    }
}
