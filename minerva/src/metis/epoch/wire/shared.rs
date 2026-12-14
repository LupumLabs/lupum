extern crate alloc;

use alloc::vec::Vec;

use crate::metis::dot::Dot;
use crate::metis::dot_set::{
    DotSet, HaveSetDecodeBudget, HaveSetDecodeError, HaveSetEncodeError, HaveSetFrameV1,
    gap_free_encoded_len,
};
use crate::metis::{Cut, VersionVector};

use super::super::gate::EpochAddress;
use super::error::WireCutError;

/// The width of one dot on the wire: a `u32` station and a `u64` index.
pub(super) const WIRE_DOT_LEN: usize = 12;
/// The width of one epoch address: a `u64` generation plus its dot.
pub(super) const WIRE_ADDRESS_LEN: usize = 8 + WIRE_DOT_LEN;

/// The exact wire length of a gap-free cut embedding.
pub(super) fn cut_embedding_len(vector: &VersionVector) -> Result<usize, HaveSetEncodeError> {
    gap_free_encoded_len(vector.iter().count())
}

/// Appends the canonical gap-free have-set embedding of `vector`.
pub(super) fn encode_cut_into(
    out: &mut Vec<u8>,
    vector: &VersionVector,
) -> Result<(), HaveSetEncodeError> {
    let frame = DotSet::from_cut(vector).encode_v1()?;
    out.extend_from_slice(frame.as_bytes());
    Ok(())
}

/// The cut codec door: the PRD 0025 section-4 embedding, spoken at the
/// witness level (ruling R-108, on alma's ten-site census).
impl Cut {
    /// The exact wire length of this cut's canonical embedding, without
    /// materializing the bytes.
    ///
    /// Equals `self.encode_v1()?.as_bytes().len()`: the have-set frame header plus one
    /// run-free station record per represented station (a gap-free cut is
    /// all floor, so no exception run exists to spell).
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError::TooManyStations`] if the v1 count
    /// cannot represent this cut's station rows.
    pub fn wire_len(&self) -> Result<usize, HaveSetEncodeError> {
        cut_embedding_len(self.as_vector())
    }

    /// The canonical gap-free have-set embedding of this cut.
    ///
    /// Byte-identical to `self.to_have_set().encode_v1()`: the door adds
    /// no wire byte, it names the spelling every record frame already
    /// uses (PRD 0025 section 4).
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError::TooManyStations`] if the v1 count
    /// cannot represent this cut's station rows.
    pub fn encode_v1(&self) -> Result<HaveSetFrameV1, HaveSetEncodeError> {
        DotSet::from_cut(self.as_vector()).encode_v1()
    }

    /// Decodes and proves one gap-free embedding from the front of
    /// `bytes`, returning the proven cut beside the unconsumed tail.
    ///
    /// # What decode proves, and what it cannot
    ///
    /// Shape only. The embedding decodes under a zero-exception budget,
    /// so any per-station gap refuses as [`WireCutError::Gapped`] with
    /// its evidence, and the accepted value passes through the floor:
    /// the returned `Cut` witnesses structural gap-freedom, never the
    /// sender's honesty, currency, or causal closure (the R-97
    /// division). A caller that needs any of those facts must require
    /// its own evidence.
    ///
    /// # Errors
    ///
    /// [`WireCutError::Gapped`] names the first gapped station and the
    /// counter its run resumes at; every other malformation surfaces as
    /// [`WireCutError::HaveSet`] with the have-set decoder's refusal.
    ///
    /// ```
    /// use minerva::metis::Cut;
    ///
    /// let mut framed = Cut::bottom().encode_v1().expect("the bottom cut is encodable").as_bytes().to_vec();
    /// framed.push(0xEE);
    /// let (decoded, tail) = Cut::from_prefix(&framed).expect("a canonical embedding decodes");
    /// assert_eq!(decoded, Cut::bottom());
    /// assert_eq!(tail, [0xEE]);
    /// ```
    pub fn from_prefix(bytes: &[u8]) -> Result<(Self, &[u8]), WireCutError> {
        let (set, tail) = DotSet::from_prefix_with_budget(bytes, HaveSetDecodeBudget::new(0))
            .map_err(cut_refusal)?;
        Ok((Self::floor_of(&set), tail))
    }

    /// Decodes and proves one gap-free embedding that must span `bytes`
    /// exactly.
    ///
    /// The whole-buffer twin of [`from_prefix`](Self::from_prefix), for a
    /// consumer whose outer framing already isolated the embedding (a
    /// length-prefixed section, a field of known extent): trailing bytes
    /// refuse through the have-set decoder's own length refusal instead
    /// of returning a tail the caller must reject by hand. Everything
    /// else is `from_prefix`: shape only, the R-97 division, the same
    /// refusal vocabulary.
    ///
    /// # Errors
    ///
    /// The [`WireCutError`] contract of [`from_prefix`](Self::from_prefix),
    /// plus [`WireCutError::HaveSet`] with the decoder's length refusal
    /// when `bytes` extends past the one embedding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireCutError> {
        let set = DotSet::from_bytes_with_budget(bytes, HaveSetDecodeBudget::new(0))
            .map_err(cut_refusal)?;
        Ok(Self::floor_of(&set))
    }
}

/// Maps the have-set decoder's refusal into the cut door's vocabulary: a
/// budget overrun at the zero-exception budget is a genuine gap (shape
/// refuses before the budget, so no malformed run reaches this arm), and
/// every other refusal keeps its own name.
const fn cut_refusal(error: HaveSetDecodeError) -> WireCutError {
    match error {
        HaveSetDecodeError::RunTooLong { station, start, .. } => {
            WireCutError::Gapped { station, start }
        }
        other => WireCutError::HaveSet(other),
    }
}

/// Reads a big-endian `u32`; the caller owns the typed length refusal.
pub(super) fn read_u32(rest: &[u8]) -> Option<(u32, &[u8])> {
    let word: [u8; 4] = rest.get(..4)?.try_into().ok()?;
    Some((u32::from_be_bytes(word), &rest[4..]))
}

/// Reads a big-endian `u64`.
pub(super) fn read_u64(rest: &[u8]) -> Option<(u64, &[u8])> {
    let word: [u8; 8] = rest.get(..8)?.try_into().ok()?;
    Some((u64::from_be_bytes(word), &rest[8..]))
}

/// Reads one wire dot as raw parts. The frame owns the typed refusal: a
/// counter zero is refused by the frame's own arm before any [`Dot`] is
/// built, so acceptance is byte-identical (ruling R-91).
pub(super) fn read_dot(rest: &[u8]) -> Option<((u32, u64), &[u8])> {
    let (station, rest) = read_u32(rest)?;
    let (index, rest) = read_u64(rest)?;
    Some(((station, index), rest))
}

/// Appends one wire dot.
pub(super) fn encode_dot_into(out: &mut Vec<u8>, dot: Dot) {
    out.extend_from_slice(&dot.station().to_be_bytes());
    out.extend_from_slice(&dot.counter().to_be_bytes());
}

/// Appends one epoch address.
pub(super) fn encode_address_into(out: &mut Vec<u8>, address: EpochAddress) {
    out.extend_from_slice(&address.generation().to_be_bytes());
    encode_dot_into(out, address.declaration());
}

/// One address's raw wire parts beside the unconsumed tail.
pub(super) type AddressParts<'a> = ((u64, (u32, u64)), &'a [u8]);

/// Reads one epoch address's raw parts; the frame owns typed validation.
pub(super) fn read_address_parts(rest: &[u8]) -> Option<AddressParts<'_>> {
    let (generation, rest) = read_u64(rest)?;
    let (dot, rest) = read_dot(rest)?;
    Some(((generation, dot), rest))
}
