extern crate alloc;

use alloc::collections::BTreeSet;

use crate::metis::Cut;
use crate::metis::dot::Dot;
use crate::metis::dot_set::HAVE_SET_WIRE_HEADER_LEN;

use super::super::super::EpochProfile;
use super::super::super::RecordedEviction;
use super::super::super::arrival::Admission;
use super::super::super::eviction::SealedMembership;
use super::super::super::gate::EpochAddress;
use super::super::shared::{
    WIRE_ADDRESS_LEN, WIRE_DOT_LEN, read_address_parts, read_dot, read_u32, read_u64,
};
use super::{
    SEAL_WIRE_MIN_LEN, SEAL_WIRE_V1, SEAL_WIRE_V2, SEAL_WIRE_V3, SEAL_WIRE_V4, SEAL_WIRE_V5,
    SEAL_WIRE_V6, SealDecodeError, SealRecord,
};

/// The default admission-joiner ceiling.
const SEAL_DEFAULT_MAX_JOINERS: usize = 1024;

/// Ceilings for what a [`SealRecord`] decoder may materialize.
///
/// Each retained set is checked independently in the frame's candidate
/// unit. Admission joiners have their own ceiling. The unbudgeted door
/// remains bounded by the input bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SealDecodeBudget {
    max_candidates: usize,
    max_joiners: usize,
}

impl SealDecodeBudget {
    /// Allows at most `max_candidates` rows in each retained set.
    #[must_use]
    pub const fn new(max_candidates: usize) -> Self {
        Self {
            max_candidates,
            max_joiners: SEAL_DEFAULT_MAX_JOINERS,
        }
    }

    /// Replaces the admission-joiner ceiling.
    #[must_use]
    pub const fn with_max_joiners(self, max_joiners: usize) -> Self {
        Self {
            max_joiners,
            ..self
        }
    }

    /// Maximum rows per retained set.
    #[must_use]
    pub const fn max_candidates(self) -> usize {
        self.max_candidates
    }

    /// Maximum joiners in a version-2 admission section.
    #[must_use]
    pub const fn max_joiners(self) -> usize {
        self.max_joiners
    }
}

type DecodedSet<'a, T> = (BTreeSet<T>, &'a [u8]);

fn read_admission<'a>(
    bytes: &[u8],
    rest: &'a [u8],
    declaration: EpochAddress,
    budget: Option<SealDecodeBudget>,
) -> Result<(Admission, &'a [u8]), SealDecodeError> {
    let short = |rest: &[u8]| SealDecodeError::UnexpectedLength {
        expected: bytes.len() + (WIRE_ADDRESS_LEN + 4).saturating_sub(rest.len()),
        found: bytes.len(),
    };
    let ((base_generation, base_dot), rest) =
        read_address_parts(rest).ok_or_else(|| short(rest))?;
    let base = EpochAddress::try_from_parts(base_generation, base_dot)?;
    if base_generation.checked_add(1) != Some(declaration.generation()) {
        return Err(SealDecodeError::AdmissionBaseMismatch {
            base: base_generation,
            record: declaration.generation(),
        });
    }
    let (count, mut rest) = read_u32(rest).ok_or_else(|| short(rest))?;
    if count == 0 {
        return Err(SealDecodeError::EmptyAdmission);
    }
    if (count as usize).saturating_mul(4) > rest.len() {
        return Err(short(rest));
    }
    if let Some(budget) = budget
        && count as usize > budget.max_joiners()
    {
        return Err(SealDecodeError::TooManyJoiners {
            count: u64::from(count),
            budget: budget.max_joiners() as u64,
        });
    }
    let mut joiners = BTreeSet::new();
    let mut previous: Option<u32> = None;
    for _ in 0..count {
        let (joiner, tail) = read_u32(rest).ok_or_else(|| short(rest))?;
        if previous.is_some_and(|previous| joiner <= previous) {
            return Err(SealDecodeError::NonAscendingJoiners {
                previous: previous.unwrap_or(0),
                found: joiner,
            });
        }
        previous = Some(joiner);
        let _ = joiners.insert(joiner);
        rest = tail;
    }
    let admission =
        Admission::new(base, joiners).map_err(|_refusal| SealDecodeError::EmptyAdmission)?;
    Ok((admission, rest))
}

fn read_candidate_set<'a>(
    bytes: &[u8],
    rest: &'a [u8],
    budget: Option<SealDecodeBudget>,
) -> Result<DecodedSet<'a, EpochAddress>, SealDecodeError> {
    let short = |rest: &[u8], needed: u64| SealDecodeError::UnexpectedLength {
        expected: usize::try_from(
            (u64::try_from(bytes.len() - rest.len()).unwrap_or(u64::MAX)).saturating_add(needed),
        )
        .unwrap_or(usize::MAX),
        found: bytes.len(),
    };
    let (count, rest) = read_u32(rest).ok_or_else(|| short(rest, 4))?;
    if let Some(budget) = budget
        && u64::from(count) > budget.max_candidates() as u64
    {
        return Err(SealDecodeError::TooManyCandidates {
            count: u64::from(count),
            budget: budget.max_candidates() as u64,
        });
    }

    let reserved = 4 + HAVE_SET_WIRE_HEADER_LEN;
    let backable = rest.len().saturating_sub(reserved) / WIRE_ADDRESS_LEN;
    if count as usize > backable {
        let floor = u64::from(count)
            .saturating_mul(WIRE_ADDRESS_LEN as u64)
            .saturating_add(reserved as u64);
        return Err(short(rest, floor));
    }

    let mut candidates = BTreeSet::new();
    let mut previous: Option<EpochAddress> = None;
    let mut rest = rest;
    for _ in 0..count {
        let ((generation, dot), tail) =
            read_address_parts(rest).ok_or_else(|| short(rest, WIRE_ADDRESS_LEN as u64))?;
        let candidate = EpochAddress::try_from_parts(generation, dot)?;
        if let Some(previous) = previous
            && candidate <= previous
        {
            return Err(SealDecodeError::NonAscendingCandidates {
                previous,
                found: candidate,
            });
        }
        previous = Some(candidate);
        let _ = candidates.insert(candidate);
        rest = tail;
    }
    Ok((candidates, rest))
}

fn read_ledger_set<'a>(
    bytes: &[u8],
    rest: &'a [u8],
    budget: Option<SealDecodeBudget>,
) -> Result<DecodedSet<'a, Dot>, SealDecodeError> {
    let short = |rest: &[u8], needed: u64| SealDecodeError::UnexpectedLength {
        expected: usize::try_from(
            (u64::try_from(bytes.len() - rest.len()).unwrap_or(u64::MAX)).saturating_add(needed),
        )
        .unwrap_or(usize::MAX),
        found: bytes.len(),
    };
    let (count, rest) = read_u32(rest).ok_or_else(|| short(rest, 4))?;
    if let Some(budget) = budget
        && u64::from(count) > budget.max_candidates() as u64
    {
        return Err(SealDecodeError::TooManyLedgerDots {
            count: u64::from(count),
            budget: budget.max_candidates() as u64,
        });
    }

    let backable = rest.len().saturating_sub(HAVE_SET_WIRE_HEADER_LEN) / WIRE_DOT_LEN;
    if count as usize > backable {
        let floor = u64::from(count)
            .saturating_mul(WIRE_DOT_LEN as u64)
            .saturating_add(HAVE_SET_WIRE_HEADER_LEN as u64);
        return Err(short(rest, floor));
    }

    let mut protocol = BTreeSet::new();
    let mut previous: Option<Dot> = None;
    let mut rest = rest;
    for _ in 0..count {
        let (raw, tail) = read_dot(rest).ok_or_else(|| short(rest, WIRE_DOT_LEN as u64))?;
        let Ok(dot) = Dot::from_parts(raw.0, raw.1) else {
            return Err(SealDecodeError::ZeroLedgerDot { station: raw.0 });
        };
        if let Some(previous) = previous
            && dot <= previous
        {
            return Err(SealDecodeError::NonAscendingLedger {
                previous,
                found: dot,
            });
        }
        previous = Some(dot);
        let _ = protocol.insert(dot);
        rest = tail;
    }
    Ok((protocol, rest))
}

impl SealRecord {
    /// Decodes one canonical frame under the input-length ceiling.
    ///
    /// # Errors
    ///
    /// Returns [`SealDecodeError`] for malformed structure or content.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SealDecodeError> {
        let (record, tail) = Self::from_prefix(bytes)?;
        Self::reject_tail(bytes, tail)?;
        Ok(record)
    }

    /// Decodes one canonical frame under a caller-owned retained-set budget.
    ///
    /// # Errors
    ///
    /// Returns [`SealDecodeError`] for budget, structure, or content refusals.
    pub fn from_bytes_with_budget(
        bytes: &[u8],
        budget: SealDecodeBudget,
    ) -> Result<Self, SealDecodeError> {
        let (record, tail) = Self::from_prefix_with_budget(bytes, Some(budget))?;
        Self::reject_tail(bytes, tail)?;
        Ok(record)
    }

    /// Decodes a self-delimiting frame prefix.
    ///
    /// # Errors
    ///
    /// Returns [`SealDecodeError`] for malformed structure or content.
    pub fn from_prefix(bytes: &[u8]) -> Result<(Self, &[u8]), SealDecodeError> {
        Self::from_prefix_with_budget(bytes, None)
    }

    /// Decode core shared with the lineage-proof frame.
    pub(in super::super) fn from_prefix_with_budget(
        bytes: &[u8],
        budget: Option<SealDecodeBudget>,
    ) -> Result<(Self, &[u8]), SealDecodeError> {
        if bytes.len() < SEAL_WIRE_MIN_LEN {
            return Err(SealDecodeError::UnexpectedLength {
                expected: SEAL_WIRE_MIN_LEN,
                found: bytes.len(),
            });
        }
        let version = bytes[0];
        if !matches!(
            version,
            SEAL_WIRE_V1 | SEAL_WIRE_V2 | SEAL_WIRE_V3 | SEAL_WIRE_V4 | SEAL_WIRE_V5 | SEAL_WIRE_V6
        ) {
            return Err(SealDecodeError::UnknownVersion(version));
        }
        let ((generation, dot), rest) =
            read_address_parts(&bytes[1..]).ok_or(SealDecodeError::UnexpectedLength {
                expected: SEAL_WIRE_MIN_LEN,
                found: bytes.len(),
            })?;
        let declaration = EpochAddress::try_from_parts(generation, dot)?;
        let (candidates, rest) = read_candidate_set(bytes, rest, budget)?;
        let (protocol, rest) = read_ledger_set(bytes, rest, budget)?;
        let (sealed_join, tail) = Cut::from_prefix(rest)?;
        let sealed_join = sealed_join.into_vector();
        let (membership, tail) = if matches!(version, SEAL_WIRE_V2 | SEAL_WIRE_V5) {
            let (admission, tail) = read_admission(bytes, tail, declaration, budget)?;
            (Some(SealedMembership::Admission(admission)), tail)
        } else if matches!(version, SEAL_WIRE_V3 | SEAL_WIRE_V6) {
            let short = SealDecodeError::UnexpectedLength {
                expected: bytes
                    .len()
                    .saturating_add(12usize.saturating_sub(tail.len())),
                found: bytes.len(),
            };
            let (station, tail) = read_u32(tail).ok_or(short)?;
            let (bound, tail) = read_u64(tail).ok_or(short)?;
            (
                Some(SealedMembership::Eviction(RecordedEviction::from_parts(
                    station, bound,
                ))),
                tail,
            )
        } else {
            (None, tail)
        };
        Ok((
            Self {
                profile: if version >= SEAL_WIRE_V4 {
                    EpochProfile::Recorded
                } else {
                    EpochProfile::CrashOnly
                },
                declaration,
                candidates,
                protocol,
                sealed_join,
                membership,
            },
            tail,
        ))
    }

    const fn reject_tail(bytes: &[u8], tail: &[u8]) -> Result<(), SealDecodeError> {
        if tail.is_empty() {
            Ok(())
        } else {
            Err(SealDecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len(),
                found: bytes.len(),
            })
        }
    }
}
