extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use thiserror::Error;

use super::VersionVector;

/// Version tag for the canonical `VersionVector` wire encoding (PRD 0007). A distinct
/// version space from the `Kairos` tag: the two frames evolve independently.
const VV_WIRE_V1: u8 = 0x01;
/// Frame header: one version byte plus a `u32` big-endian entry count.
const VV_WIRE_HEADER_LEN: usize = 5;
/// One canonical entry: a `u32` `station_id` then its `u64` counter, both big-endian.
/// Fixed width is what keeps the length check, and so the allocation bound, `O(1)`.
const VV_WIRE_ENTRY_LEN: usize = 12;
/// Largest byte allocation a `Vec<u8>` may represent on this target.
#[allow(clippy::cast_sign_loss)]
const VV_MAX_FRAME_LEN: usize = isize::MAX as usize;

/// Checked facts required before allocating a version-1 frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct V1EncodePlan {
    entry_count: u32,
    encoded_len: usize,
}

impl V1EncodePlan {
    fn for_entries(entries: usize, max_frame_len: usize) -> Result<Self, EncodeError> {
        let Ok(entry_count) = u32::try_from(entries) else {
            return Err(EncodeError::EntryCountOverflow { entries });
        };
        let Some(row_bytes) = entries.checked_mul(VV_WIRE_ENTRY_LEN) else {
            return Err(EncodeError::FrameTooLarge {
                entries,
                max_bytes: max_frame_len,
            });
        };
        let Some(encoded_len) = VV_WIRE_HEADER_LEN.checked_add(row_bytes) else {
            return Err(EncodeError::FrameTooLarge {
                entries,
                max_bytes: max_frame_len,
            });
        };
        if encoded_len > max_frame_len {
            return Err(EncodeError::FrameTooLarge {
                entries,
                max_bytes: max_frame_len,
            });
        }
        Ok(Self {
            entry_count,
            encoded_len,
        })
    }

    fn for_vector(vector: &VersionVector) -> Result<Self, EncodeError> {
        Self::for_entries(vector.counters.len(), VV_MAX_FRAME_LEN)
    }
}

#[allow(clippy::cast_possible_truncation)]
const fn usize_saturating_from_u64(value: u64) -> usize {
    if value > usize::MAX as u64 {
        usize::MAX
    } else {
        value as usize
    }
}

/// A structurally valid frame split before entry materialization.
struct WireFrame<'a> {
    entries: &'a [u8],
    tail: &'a [u8],
    entry_count: u32,
}

impl VersionVector {
    /// Reads the declared entry count after validating the fixed header and
    /// the input-backed frame length. Embedding decoders use this to apply
    /// their own resource ceiling before this codec materializes the map.
    pub(crate) fn wire_entry_count(bytes: &[u8]) -> Result<u32, DecodeError> {
        Ok(inspect_frame(bytes)?.entry_count)
    }

    /// Exact byte length of a successful [`to_bytes`](Self::to_bytes), computed
    /// without allocating the frame.
    ///
    /// Embedding protocols use this to enforce their outer byte budget before
    /// asking the canonical encoder to allocate.
    ///
    /// # Errors
    ///
    /// Returns the same intrinsic wire-count and host-layout errors as
    /// [`to_bytes`](Self::to_bytes). It does not allocate and therefore never
    /// returns [`EncodeError::ReservationFailed`].
    pub fn encoded_len(&self) -> Result<usize, EncodeError> {
        Ok(V1EncodePlan::for_vector(self)?.encoded_len)
    }

    /// Encodes this vector as its canonical version-1 wire frame (PRD 0007):
    ///
    /// 1. one version byte;
    /// 2. a `u32` big-endian entry count;
    /// 3. that many fixed 12-byte `(station_id: u32, counter: u64)` entries.
    ///
    /// Entries run in strictly ascending station order, which is the map's
    /// own order. Every counter is `>= 1` (canonical form). Count and frame
    /// length admission complete before allocation, and no partial frame
    /// escapes on refusal.
    ///
    /// Equal vectors encode to identical bytes, so the frame is a sound content hash or
    /// dedup key. It is deliberately *not* a causal sort key: a `VersionVector` is only
    /// partially ordered, so byte order cannot track happens-before (contrast
    /// [`Kairos::to_bytes`](crate::kairos::Kairos::to_bytes), whose frame sorts causally).
    ///
    /// # Byte identity is protocol, not just a durable format
    ///
    /// Since `pinax`'s anti-entropy session v1 (its S57, verified 2026-07-02), this
    /// frame rides at the head of every session body, split off by
    /// [`from_prefix`](Self::from_prefix) from network bytes. The session's own
    /// version byte therefore transitively pins frame v1: a frame v2 would be a
    /// session *wire break* for that consumer, not merely a new durable format. Any
    /// v2 ships only with advance notice to the named consumers, and a coordinated
    /// bump rides the embedding protocol's own version byte (the same discipline as
    /// the `Kairos` frame's signature-preimage pin; PRD 0007).
    /// # Errors
    ///
    /// [`EncodeError::EntryCountOverflow`] if the map has more entries than the
    /// v1 count field can represent; [`EncodeError::FrameTooLarge`] if one
    /// contiguous `Vec<u8>` cannot represent the frame on this target; and
    /// [`EncodeError::ReservationFailed`] if fallible reservation refuses the
    /// required allocation.
    pub fn to_bytes(&self) -> Result<Vec<u8>, EncodeError> {
        let plan = V1EncodePlan::for_vector(self)?;
        let mut out = Vec::new();
        match out.try_reserve_exact(plan.encoded_len) {
            Ok(()) => {}
            Err(_) => {
                return Err(EncodeError::ReservationFailed {
                    requested_bytes: plan.encoded_len,
                });
            }
        }
        out.push(VV_WIRE_V1);
        out.extend_from_slice(&plan.entry_count.to_be_bytes());
        for (&station, &counter) in &self.counters {
            out.extend_from_slice(&station.to_be_bytes());
            out.extend_from_slice(&counter.to_be_bytes());
        }
        debug_assert_eq!(out.len(), plan.encoded_len);
        Ok(out)
    }

    /// Decodes exactly one canonical frame produced by a successful
    /// [`to_bytes`](Self::to_bytes), rejecting trailing bytes.
    ///
    /// # Errors
    /// [`DecodeError::UnexpectedLength`] if `bytes` is shorter than the count prefix
    /// requires or carries trailing bytes; otherwise the variants of
    /// [`from_prefix`](Self::from_prefix). Never panics on adversarial input.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        let (vector, tail) = Self::from_prefix(bytes)?;
        if tail.is_empty() {
            Ok(vector)
        } else {
            // `from_bytes` is `from_prefix` plus "the tail must be empty"; the consumed
            // prefix is the exact frame the count described.
            Err(DecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len(),
                found: bytes.len(),
            })
        }
    }

    /// Decodes a canonical frame from the start of `bytes`, returning the
    /// vector and the unconsumed tail. This is the seam that composes the
    /// `Event` envelope `(stamp, deps)`: the tail is the caller's payload,
    /// handed back untouched (PRD 0007). Since `pinax`'s anti-entropy session
    /// (its S57) it is also a *network* trust boundary. It decodes the horizon
    /// frame off the head of every session body. Its guarantees therefore hold
    /// against adversarial bytes, not against durable bytes alone. The fuzz
    /// target `envelope_from_prefix` drives exactly this composition.
    ///
    /// Decode validates structure *and* canonical form, so a frame the type's own
    /// constructors could never produce (a zero counter, unsorted or duplicate stations)
    /// is rejected rather than admitted, and an accepted frame round-trips bit-for-bit.
    /// Allocation is bounded by the input length, never by the untrusted count: the
    /// required frame length is checked against `bytes.len()` before the map is built,
    /// computed in `u64` so it cannot overflow `usize` on a 32-bit target.
    ///
    /// # Errors
    /// [`DecodeError::UnknownVersion`] for an unrecognized version byte;
    /// [`DecodeError::UnexpectedLength`] if `bytes` is shorter than `5 + count * 12`;
    /// [`DecodeError::ZeroCounter`] for a zero counter; and
    /// [`DecodeError::NonAscendingStations`] for entries not in strictly ascending
    /// station order. Never panics on adversarial input.
    pub fn from_prefix(bytes: &[u8]) -> Result<(Self, &[u8]), DecodeError> {
        let WireFrame {
            mut entries,
            tail,
            entry_count: _,
        } = inspect_frame(bytes)?;
        let mut counters = BTreeMap::new();
        let mut previous: Option<u32> = None;
        while let Some((entry, rest)) = entries.split_first_chunk::<VV_WIRE_ENTRY_LEN>() {
            let [s0, s1, s2, s3, c0, c1, c2, c3, c4, c5, c6, c7] = *entry;
            let station = u32::from_be_bytes([s0, s1, s2, s3]);
            let counter = u64::from_be_bytes([c0, c1, c2, c3, c4, c5, c6, c7]);
            if counter == 0 {
                return Err(DecodeError::ZeroCounter { station });
            }
            if let Some(previous) = previous
                && station <= previous
            {
                return Err(DecodeError::NonAscendingStations {
                    previous,
                    found: station,
                });
            }
            previous = Some(station);
            let _ = counters.insert(station, counter);
            entries = rest;
        }
        Ok((Self { counters }, tail))
    }
}

/// Splits one input-backed vector frame without materializing its entries.
fn inspect_frame(bytes: &[u8]) -> Result<WireFrame<'_>, DecodeError> {
    let Some((header, after_header)) = bytes.split_first_chunk::<VV_WIRE_HEADER_LEN>() else {
        return Err(DecodeError::UnexpectedLength {
            expected: VV_WIRE_HEADER_LEN,
            found: bytes.len(),
        });
    };
    let [version, c0, c1, c2, c3] = *header;
    if version != VV_WIRE_V1 {
        return Err(DecodeError::UnknownVersion(version));
    }
    let count = u32::from_be_bytes([c0, c1, c2, c3]);
    // Compute in `u64`: `count * 12` can overflow `usize` on 32-bit
    // targets. The length check precedes every per-entry allocation.
    let frame_len = VV_WIRE_HEADER_LEN as u64 + u64::from(count) * VV_WIRE_ENTRY_LEN as u64;
    let expected = usize_saturating_from_u64(frame_len);
    if (bytes.len() as u64) < frame_len {
        return Err(DecodeError::UnexpectedLength {
            expected,
            found: bytes.len(),
        });
    }
    let entry_bytes = expected - VV_WIRE_HEADER_LEN;
    let Some((entries, tail)) = after_header.split_at_checked(entry_bytes) else {
        return Err(DecodeError::UnexpectedLength {
            expected,
            found: bytes.len(),
        });
    };
    Ok(WireFrame {
        entries,
        tail,
        entry_count: count,
    })
}

/// Selects the production prefix decoder with the tail observation used by
/// affine embedding cursors.
#[allow(dead_code)]
pub(super) fn version_vector_prefix_extraction_root(
    bytes: &[u8],
) -> Result<(VersionVector, usize), DecodeError> {
    match VersionVector::from_prefix(bytes) {
        Ok((vector, tail)) => Ok((vector, tail.len())),
        Err(error) => Err(error),
    }
}

/// Selects the production whole-frame decoder for extraction.
#[allow(dead_code)]
pub(super) fn version_vector_decoder_extraction_root(
    bytes: &[u8],
) -> Result<VersionVector, DecodeError> {
    VersionVector::from_bytes(bytes)
}

/// Selects the production structural count preflight for extraction.
#[allow(dead_code)]
pub(super) fn version_vector_entry_count_extraction_root(bytes: &[u8]) -> Result<u32, DecodeError> {
    VersionVector::wire_entry_count(bytes)
}

/// Selects the production canonical encoder for extraction.
#[allow(dead_code)]
pub(super) fn version_vector_encoder_extraction_root(
    vector: &VersionVector,
) -> Result<Vec<u8>, EncodeError> {
    vector.to_bytes()
}

/// Encode failure for a [`VersionVector`] wire frame.
#[non_exhaustive]
#[derive(Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum EncodeError {
    /// The number of stations cannot be represented by the v1 `u32` count.
    #[error("VersionVector has {entries} entries, past the v1 limit")]
    EntryCountOverflow {
        /// Number of entries in the vector.
        entries: usize,
    },
    /// The complete frame cannot be represented by one `Vec<u8>` on this target.
    #[error(
        "VersionVector frame for {entries} entries exceeds this target's {max_bytes}-byte limit"
    )]
    FrameTooLarge {
        /// Number of entries whose frame was planned.
        entries: usize,
        /// Largest supported contiguous frame on this target.
        max_bytes: usize,
    },
    /// Fallible reservation refused the exact frame allocation.
    #[error("VersionVector frame reservation of {requested_bytes} bytes failed")]
    ReservationFailed {
        /// Exact frame size requested from the allocator.
        requested_bytes: usize,
    },
}

#[cfg(test)]
mod encode_plan_tests {
    use super::{EncodeError, V1EncodePlan};

    #[test]
    fn plan_accepts_exact_host_limit() {
        let plan = V1EncodePlan::for_entries(1, 17).expect("one row fits exactly");
        assert_eq!(plan.entry_count, 1);
        assert_eq!(plan.encoded_len, 17);
    }

    #[test]
    fn plan_refuses_frame_past_host_limit() {
        assert_eq!(
            V1EncodePlan::for_entries(1, 16),
            Err(EncodeError::FrameTooLarge {
                entries: 1,
                max_bytes: 16,
            })
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn plan_refuses_entry_count_past_wire_limit() {
        let entries = usize::try_from(u64::from(u32::MAX) + 1).expect("64-bit usize");
        assert_eq!(
            V1EncodePlan::for_entries(entries, usize::MAX),
            Err(EncodeError::EntryCountOverflow { entries })
        );
    }
}

/// Decode failure for a [`VersionVector`] wire frame (PRD 0007).
///
/// Distinct from [`kairos::DecodeError`](crate::kairos::DecodeError): canonical form is
/// a `metis` concept, so `metis` owns this error rather than growing a `metis`-specific
/// variant onto the `kairos` stamp error (the dependency runs `metis -> kairos`, never
/// the reverse). `#[non_exhaustive]` so a future version's validation failure is additive.
#[non_exhaustive]
#[derive(Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeError {
    /// The leading version byte is not a version this build understands.
    #[error("unknown VersionVector wire version: {0:#04x}")]
    UnknownVersion(u8),
    /// The input was shorter than the frame the count prefix requires, or (for
    /// [`from_bytes`](VersionVector::from_bytes)) carried trailing bytes.
    #[error("unexpected VersionVector frame length: expected {expected}, found {found}")]
    UnexpectedLength {
        /// The frame length the count prefix requires (`5 + count * 12`).
        expected: usize,
        /// The actual length of the supplied input.
        found: usize,
    },
    /// An entry carried a zero counter. Canonical form holds a zero-count station absent,
    /// so no `VersionVector` constructor can produce one.
    #[error("non-canonical VersionVector: zero counter for station {station}")]
    ZeroCounter {
        /// The station whose entry carried the illegal zero counter.
        station: u32,
    },
    /// Entries were not in strictly ascending `station_id` order (unsorted, or a
    /// duplicate station), so the frame is non-canonical.
    #[error("non-canonical VersionVector: station {found} is not strictly after {previous}")]
    NonAscendingStations {
        /// The preceding entry's `station_id`.
        previous: u32,
        /// The offending `station_id`, not strictly greater than `previous`.
        found: u32,
    },
}
