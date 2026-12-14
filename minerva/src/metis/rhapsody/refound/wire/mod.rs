//! Canonical V1 rename-map frames for epoch lineage commitments.
//!
//! Rows are ordered by station. Each carries its cut ceiling and survivor
//! count; an entry's one-based position is its new index. Old-index order
//! therefore carries the compaction permutation, and cross-station renames
//! are unrepresentable. Accepted frames re-encode byte for byte.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::num::NonZeroU64;

use crate::metis::VersionVector;

use super::super::placement::Dot;
use super::RefoundMap;

mod error;

pub use error::{RefoundMapDecodeBudget, RefoundMapDecodeError};

// Each codec owns its version space.
const REFOUND_MAP_WIRE_V1: u8 = 0x01;
// Version byte and big-endian u64 station count.
const REFOUND_MAP_WIRE_HEADER_LEN: usize = 9;
// Big-endian station, cut ceiling, and live count, before variable entries.
const REFOUND_MAP_WIRE_ROW_PREFIX_LEN: usize = 20;
const REFOUND_MAP_WIRE_ENTRY_LEN: usize = 8;

impl RefoundMap {
    /// Encodes the canonical V1 frame, entirely big-endian: version byte,
    /// `u64` station count, then ascending rows of `u32` station, `u64`
    /// ceiling, `u64` live count, and that many `u64` old indices.
    /// Entry position is the one-based new index.
    ///
    /// Fully swept stations retain their ceilings to preserve the affine
    /// translation window. Equal maps have identical bytes; each accepted
    /// frame re-encodes to itself. Format changes require a new version.
    /// Allocation comprises the frame and one per-station image buffer.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let count = self.ceilings.fold_observed(0usize, |count, _, _| count + 1);
        let mut out = Vec::with_capacity(
            REFOUND_MAP_WIRE_HEADER_LEN
                + count * REFOUND_MAP_WIRE_ROW_PREFIX_LEN
                + self.live_len() * REFOUND_MAP_WIRE_ENTRY_LEN,
        );
        out.push(REFOUND_MAP_WIRE_V1);
        out.extend_from_slice(&(count as u64).to_be_bytes());

        let (out, entries_emitted) = self.ceilings.fold_observed(
            (out, 0usize),
            |(out, entries_emitted), station, ceiling| {
                let (out, count) = self.encode_station(out, station, ceiling);
                (out, entries_emitted + count)
            },
        );
        debug_assert_eq!(
            entries_emitted,
            self.live_len(),
            "every compacted station sits inside the ceilings (the bound-cut invariant)"
        );
        out
    }

    fn encode_station(&self, mut out: Vec<u8>, station: u32, ceiling: u64) -> (Vec<u8>, usize) {
        let images = self.station_images(station);
        debug_assert!(
            images_are_contiguous(&images),
            "station {station}'s new indices are exactly 1..=n (the proven compaction image)"
        );
        let count = images.len();
        debug_assert_eq!(count as u64, self.live_of(station));

        out.extend_from_slice(&station.to_be_bytes());
        out.extend_from_slice(&ceiling.to_be_bytes());
        out.extend_from_slice(&(count as u64).to_be_bytes());
        for (_, old) in images {
            out.extend_from_slice(&old.to_be_bytes());
        }
        (out, count)
    }

    // Invert old-to-new storage into new-index wire order.
    fn station_images(&self, station: u32) -> Vec<(u64, u64)> {
        let mut images = Vec::new();
        for (old, new) in self
            .compacted
            .range(Dot::new(station, NonZeroU64::MIN)..=Dot::new(station, NonZeroU64::MAX))
        {
            debug_assert_eq!(new.station(), station, "the re-mint preserves the station");
            images.push((new.counter(), old.counter()));
        }
        images.sort_unstable();
        images
    }

    /// Decodes one canonical V1 frame and rejects trailing bytes.
    /// Input length bounds allocation; use [`Self::from_bytes_with_budget`]
    /// for stricter station and entry limits.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::from_bytes_with_budget`] except
    /// budget refusals. Counts unsupported by the remaining bytes yield
    /// [`RefoundMapDecodeError::UnexpectedLength`] before row or entry work.
    /// Never panics on adversarial input.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, RefoundMapDecodeError> {
        Self::decode(bytes, None)
    }

    /// Decodes one canonical V1 frame within caller-owned resource bounds.
    ///
    /// Rows ascend strictly by station and carry a positive ceiling with
    /// `live <= ceiling`. Old indices are distinct within each row and lie
    /// in `1..=ceiling`. Entry order carries the compaction permutation.
    /// Accepted frames re-encode byte for byte.
    ///
    /// Station counts are checked against the budget and input length
    /// before row work. Each row's entry count is checked against the
    /// cumulative budget and remaining bytes before materialization.
    ///
    /// # Errors
    ///
    /// [`RefoundMapDecodeError::UnknownVersion`] for an unrecognized
    /// version byte; [`RefoundMapDecodeError::TooManyStations`] and
    /// [`RefoundMapDecodeError::TooManyEntries`] for declared counts past
    /// the budget; [`RefoundMapDecodeError::UnexpectedLength`] if the
    /// input is shorter than the declared counts require, or carries
    /// trailing bytes;
    /// [`RefoundMapDecodeError::NonAscendingStations`],
    /// [`RefoundMapDecodeError::ZeroCeiling`],
    /// [`RefoundMapDecodeError::LiveExceedsCeiling`],
    /// [`RefoundMapDecodeError::IndexOutOfRange`], and
    /// [`RefoundMapDecodeError::DuplicateIndex`] for the canonical-form
    /// violations. Never panics on adversarial input.
    pub fn from_bytes_with_budget(
        bytes: &[u8],
        budget: RefoundMapDecodeBudget,
    ) -> Result<Self, RefoundMapDecodeError> {
        Self::decode(bytes, Some(budget))
    }

    fn decode(
        bytes: &[u8],
        budget: Option<RefoundMapDecodeBudget>,
    ) -> Result<Self, RefoundMapDecodeError> {
        let header: [u8; REFOUND_MAP_WIRE_HEADER_LEN] = bytes
            .get(..REFOUND_MAP_WIRE_HEADER_LEN)
            .and_then(|h| h.try_into().ok())
            .ok_or(RefoundMapDecodeError::UnexpectedLength {
                expected: REFOUND_MAP_WIRE_HEADER_LEN,
                found: bytes.len(),
            })?;
        let [version, c0, c1, c2, c3, c4, c5, c6, c7] = header;
        if version != REFOUND_MAP_WIRE_V1 {
            return Err(RefoundMapDecodeError::UnknownVersion(version));
        }
        let count = u64::from_be_bytes([c0, c1, c2, c3, c4, c5, c6, c7]);
        // Budget refusal precedes the input-backing check.
        if let Some(budget) = budget
            && count > budget.max_stations() as u64
        {
            return Err(RefoundMapDecodeError::TooManyStations {
                count,
                budget: budget.max_stations() as u64,
            });
        }
        // Declared counts cannot drive work beyond input-backed rows.
        let body = bytes.len() - REFOUND_MAP_WIRE_HEADER_LEN;
        if count > (body / REFOUND_MAP_WIRE_ROW_PREFIX_LEN) as u64 {
            let expected = count
                .saturating_mul(REFOUND_MAP_WIRE_ROW_PREFIX_LEN as u64)
                .saturating_add(REFOUND_MAP_WIRE_HEADER_LEN as u64);
            return Err(RefoundMapDecodeError::UnexpectedLength {
                expected: usize::try_from(expected).unwrap_or(usize::MAX),
                found: bytes.len(),
            });
        }

        // Every successful row returns an unconsumed suffix of this frame.
        let mut rest = &bytes[REFOUND_MAP_WIRE_HEADER_LEN..];
        let mut compacted: BTreeMap<Dot, Dot> = BTreeMap::new();
        let mut ceilings = VersionVector::new();
        let mut live: BTreeMap<u32, u64> = BTreeMap::new();
        let mut previous_station: Option<u32> = None;
        let mut entries_declared: u64 = 0;

        for _ in 0..count {
            let (station, ceiling, declared_live, tail) = decode_row(
                bytes,
                rest,
                previous_station,
                budget,
                &mut entries_declared,
                &mut compacted,
            )?;
            rest = tail;
            previous_station = Some(station);
            ceilings.observe(station, ceiling);
            if declared_live > 0 {
                let _ = live.insert(station, declared_live);
            }
        }

        if rest.is_empty() {
            Ok(Self {
                compacted,
                ceilings,
                live,
            })
        } else {
            // The consumed prefix is the exact frame the counts described.
            Err(RefoundMapDecodeError::UnexpectedLength {
                expected: bytes.len() - rest.len(),
                found: bytes.len(),
            })
        }
    }
}

type DecodedRow<'a> = (u32, u64, u64, &'a [u8]);

fn images_are_contiguous(images: &[(u64, u64)]) -> bool {
    for (position, &(new, _)) in images.iter().enumerate() {
        if new != position as u64 + 1 {
            return false;
        }
    }
    true
}

// `rest` must be a suffix of `bytes`. Errors retain prior internal mutations.
fn decode_row<'a>(
    bytes: &[u8],
    rest: &'a [u8],
    previous_station: Option<u32>,
    budget: Option<RefoundMapDecodeBudget>,
    entries_declared: &mut u64,
    compacted: &mut BTreeMap<Dot, Dot>,
) -> Result<DecodedRow<'a>, RefoundMapDecodeError> {
    let prefix: [u8; REFOUND_MAP_WIRE_ROW_PREFIX_LEN] = rest
        .get(..REFOUND_MAP_WIRE_ROW_PREFIX_LEN)
        .and_then(|p| p.try_into().ok())
        .ok_or(RefoundMapDecodeError::UnexpectedLength {
            expected: bytes.len() - rest.len() + REFOUND_MAP_WIRE_ROW_PREFIX_LEN,
            found: bytes.len(),
        })?;
    let [
        s0,
        s1,
        s2,
        s3,
        h0,
        h1,
        h2,
        h3,
        h4,
        h5,
        h6,
        h7,
        n0,
        n1,
        n2,
        n3,
        n4,
        n5,
        n6,
        n7,
    ] = prefix;
    let station = u32::from_be_bytes([s0, s1, s2, s3]);
    let ceiling = u64::from_be_bytes([h0, h1, h2, h3, h4, h5, h6, h7]);
    let declared_live = u64::from_be_bytes([n0, n1, n2, n3, n4, n5, n6, n7]);
    let rest = &rest[REFOUND_MAP_WIRE_ROW_PREFIX_LEN..];

    // Strict station order makes duplicate keys a within-row error.
    if let Some(previous) = previous_station
        && station <= previous
    {
        return Err(RefoundMapDecodeError::NonAscendingStations {
            previous,
            found: station,
        });
    }
    if ceiling == 0 {
        return Err(RefoundMapDecodeError::ZeroCeiling { station });
    }
    if declared_live > ceiling {
        return Err(RefoundMapDecodeError::LiveExceedsCeiling {
            station,
            live: declared_live,
            ceiling,
        });
    }
    // Charge before entry validation, including on a later refusal.
    *entries_declared = entries_declared.saturating_add(declared_live);
    if let Some(budget) = budget
        && *entries_declared > budget.max_entries() as u64
    {
        return Err(RefoundMapDecodeError::TooManyEntries {
            count: *entries_declared,
            budget: budget.max_entries() as u64,
        });
    }
    // Reject unbacked runs before reading an entry.
    if declared_live > (rest.len() / REFOUND_MAP_WIRE_ENTRY_LEN) as u64 {
        let expected = declared_live
            .saturating_mul(REFOUND_MAP_WIRE_ENTRY_LEN as u64)
            .saturating_add((bytes.len() - rest.len()) as u64);
        return Err(RefoundMapDecodeError::UnexpectedLength {
            expected: usize::try_from(expected).unwrap_or(usize::MAX),
            found: bytes.len(),
        });
    }

    let rest = decode_entries(bytes, rest, station, ceiling, declared_live, compacted)?;

    Ok((station, ceiling, declared_live, rest))
}

// Entry positions are the one-based new indices. `rest` is a suffix of `bytes`.
fn decode_entries<'a>(
    bytes: &[u8],
    rest: &'a [u8],
    station: u32,
    ceiling: u64,
    declared_live: u64,
    compacted: &mut BTreeMap<Dot, Dot>,
) -> Result<&'a [u8], RefoundMapDecodeError> {
    // Keep the loop cursor owned; each checked read bounds its next offset.
    let mut consumed = 0;
    for new_index in 1..=declared_live {
        let tail = &rest[consumed..];
        let entry: [u8; REFOUND_MAP_WIRE_ENTRY_LEN] = tail
            .get(..REFOUND_MAP_WIRE_ENTRY_LEN)
            .and_then(|e| e.try_into().ok())
            .ok_or(RefoundMapDecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len() + REFOUND_MAP_WIRE_ENTRY_LEN,
                found: bytes.len(),
            })?;
        consumed += REFOUND_MAP_WIRE_ENTRY_LEN;
        let old_index = u64::from_be_bytes(entry);
        let (Some(old), Some(new)) = (
            NonZeroU64::new(old_index).filter(|_| old_index <= ceiling),
            NonZeroU64::new(new_index),
        ) else {
            return Err(RefoundMapDecodeError::IndexOutOfRange {
                station,
                index: old_index,
                ceiling,
            });
        };
        // Duplicate refusal retains the replacement, as does BTreeMap::insert.
        if compacted
            .insert(Dot::new(station, old), Dot::new(station, new))
            .is_some()
        {
            return Err(RefoundMapDecodeError::DuplicateIndex {
                station,
                index: old_index,
            });
        }
    }
    Ok(&rest[consumed..])
}

#[allow(dead_code)]
fn refound_map_to_bytes_extraction_root(map: &RefoundMap) -> Vec<u8> {
    map.to_bytes()
}

#[allow(dead_code)]
fn refound_map_from_bytes_extraction_root(
    bytes: &[u8],
) -> Result<RefoundMap, RefoundMapDecodeError> {
    RefoundMap::from_bytes(bytes)
}

#[allow(dead_code)]
fn refound_map_from_bytes_with_budget_extraction_root(
    bytes: &[u8],
    budget: RefoundMapDecodeBudget,
) -> Result<RefoundMap, RefoundMapDecodeError> {
    RefoundMap::from_bytes_with_budget(bytes, budget)
}

#[cfg(test)]
mod tests;
