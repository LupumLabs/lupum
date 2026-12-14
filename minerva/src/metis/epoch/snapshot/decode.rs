//! Bounded canonical epoch-ledger decoding.

extern crate alloc;

mod reader;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::num::NonZeroU64;

use crate::kairos::{KAIROS_WIRE_LEN, Kairos};
use crate::metis::dot::Dot;
use crate::metis::{Cut, Departure, VersionVector, Vouched};

use super::super::arrival::{Admission, ArrivalRound};
use super::super::eviction::{DeclaredMembership, SealedMembership};
use super::super::{
    Candidates, Declaration, EpochAddress, EpochProfile, LatchedWinner, RecordedEviction,
    RetainedMembership, Round, SealedEpoch, Window,
};
use super::format::{DOT_LEN, EpochLedgerWireVersion, SEALED_MIN_LEN, VECTOR_MIN_LEN};
use super::state::SnapshotState;
use super::{
    EpochLedgerCollection, EpochLedgerDecodeBudget, EpochLedgerDecodeError, EpochLedgerSnapshot,
    EpochLedgerVectorField,
};
use reader::{
    Cursor, CursorResult as DecodeResult, read_array, read_count, read_dot, read_generation,
    read_u8, read_u32, read_u64,
};

impl EpochLedgerSnapshot {
    /// Decodes exactly one canonical frame under the caller's budget,
    /// rejecting trailing bytes.
    ///
    /// The budget is not optional: a checkpoint is always decoded inside
    /// a configuration the caller knows (its roster size, its horizon,
    /// its candidate and traffic expectations), and every ceiling is
    /// checked before the collection it bounds is materialized.
    /// Allocation is bounded by the input regardless: every declared
    /// count is checked against the bytes that would have to back it
    /// before its loop runs, in `O(1)`.
    ///
    /// The result is an inert [`EpochLedgerSnapshot`], never a live
    /// machine: accepted bytes re-encode identically (the canonical
    /// bijection), and state no machine run can produce refuses as
    /// [`InvalidState`](EpochLedgerDecodeError::InvalidState), so
    /// the [`Epochs`](super::super::Epochs) rehydration doors never
    /// installs an impossible checkpoint.
    ///
    /// # Errors
    ///
    /// The layered [`EpochLedgerDecodeError`] vocabulary: framing,
    /// budget, canonical-form, nested-codec, and machine-invariant
    /// refusals. Never panics on adversarial input.
    pub fn from_bytes(
        bytes: &[u8],
        budget: EpochLedgerDecodeBudget,
    ) -> Result<Self, EpochLedgerDecodeError> {
        Self::decode(bytes, budget, None)
    }

    /// Migrates a narrowed, quiescent legacy v3 checkpoint into recorded state.
    ///
    /// Membership authenticates the newest closing-plane bounds, including
    /// aged-out departures. Missing intermediate bounds must be uniquely
    /// determined by the retained upper bounds and authenticated final values.
    /// Ambiguous coordinates, open windows, and live departure rounds refuse.
    /// Success re-encodes as v5; successor authority still requires an epoch basis.
    ///
    /// # Errors
    ///
    /// Returns the ordinary bounded decoder errors, or [`InvalidState`](
    /// EpochLedgerDecodeError::InvalidState) when the input is not an
    /// compatible quiescent v3 checkpoint or the membership does not match.
    pub fn from_recorded_v3_bytes(
        bytes: &[u8],
        budget: EpochLedgerDecodeBudget,
        membership: &RetainedMembership,
    ) -> Result<Self, EpochLedgerDecodeError> {
        Self::decode(
            bytes,
            budget,
            Some((EpochLedgerWireVersion::V3, membership)),
        )
    }

    /// Migrates v4 using authenticated membership and newest closing-plane bounds.
    /// Missing intermediate coordinates refuse unless those bounds determine
    /// them uniquely. No current-plane consignment authority is reconstructed.
    ///
    /// # Errors
    ///
    /// Returns ordinary bounded decoder errors, or [`InvalidState`](
    /// EpochLedgerDecodeError::InvalidState) when the frame or authenticated
    /// membership does not match this migration door.
    pub fn from_recorded_v4_bytes(
        bytes: &[u8],
        budget: EpochLedgerDecodeBudget,
        membership: &RetainedMembership,
    ) -> Result<Self, EpochLedgerDecodeError> {
        Self::decode(
            bytes,
            budget,
            Some((EpochLedgerWireVersion::V4, membership)),
        )
    }

    #[allow(
        clippy::too_many_lines,
        reason = "bounded decode preserves framing and invariant error precedence"
    )]
    fn decode(
        bytes: &[u8],
        budget: EpochLedgerDecodeBudget,
        migration: Option<(EpochLedgerWireVersion, &RetainedMembership)>,
    ) -> Result<Self, EpochLedgerDecodeError> {
        let cursor = Cursor::new(bytes);
        let (tag, cursor) = read_u8(cursor)?;
        let version = EpochLedgerWireVersion::from_tag(tag)
            .ok_or(EpochLedgerDecodeError::UnknownVersion(tag))?;
        if migration.is_some_and(|(expected, _)| expected != version) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "recorded migration door does not match the snapshot version",
            ));
        }
        let (profile, cursor) = decode_profile(cursor, version)?;
        if matches!(version, EpochLedgerWireVersion::V4) && migration.is_none() {
            return Err(EpochLedgerDecodeError::InvalidState(
                "recorded v4 requires authenticated historical-bound migration",
            ));
        }
        let recorded = version.carries_recorded_membership();
        let departures = version.carries_departure_state();
        let (generation, cursor) = read_generation(cursor)?;
        let (horizon, cursor) = read_u64(cursor)?;
        if horizon == 0 {
            return Err(EpochLedgerDecodeError::ZeroHorizon);
        }

        let (roster, cursor) = decode_roster(cursor, budget)?;
        let (family, cursor) = if version.carries_family() {
            decode_family(cursor, budget, &roster)?
        } else {
            (roster.clone(), cursor)
        };
        let (departure_bounds, cursor) = if version.carries_departure_bounds() {
            decode_historical_departures(cursor, budget, &roster, &family)?
        } else {
            (BTreeMap::new(), cursor)
        };
        if let Some((_, membership)) = migration
            && (membership.roster_set() != &roster || membership.family_set() != &family)
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "authenticated migration membership disagrees with the checkpoint",
            ));
        }
        let recorded_lineage = profile == EpochProfile::Recorded || migration.is_some();
        validate_family_profile(&roster, &family, recorded_lineage)?;

        let (lineage_count, mut cursor) = read_count(
            cursor,
            EpochLedgerCollection::Lineage,
            budget.max_lineage(),
            SEALED_MIN_LEN,
        )?;
        if lineage_count > horizon {
            return Err(EpochLedgerDecodeError::InvalidState(
                "lineage exceeds the horizon",
            ));
        }
        if family != roster && lineage_count == 0 {
            return Err(EpochLedgerDecodeError::InvalidState(
                "a narrowed active family requires retained lineage",
            ));
        }
        let mut lineage = Vec::new();
        for _ in 0..lineage_count {
            let (sealed, next) =
                decode_sealed(cursor, budget, &roster, recorded, departures, profile)?;
            cursor = next;
            lineage.push(sealed);
        }
        validate_retained_admissions(&lineage, &roster)?;
        // Seals advance the generation by exactly one, and the lineage
        // retains a contiguous most-recent run, so the recorded
        // generations are consecutive and end one below the current.
        for pair in lineage.windows(2) {
            // Checked: a crafted generation at the integer ceiling must
            // refuse, never overflow (debug builds trap on wrap, and a
            // profile-dependent verdict is its own defect).
            if pair[0].declaration.generation().checked_add(1)
                != Some(pair[1].declaration.generation())
            {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "lineage generations are not consecutive",
                ));
            }
        }
        if let Some(last) = lineage.last()
            && last.declaration.generation() != generation.get() - 1
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "lineage does not end one generation below the current",
            ));
        }

        let (window_tag, next) = read_u8(cursor)?;
        cursor = next;
        let window = match window_tag {
            0x00 => None,
            0x01 => {
                let (window, next) =
                    decode_window(cursor, budget, generation, &family, recorded, departures)?;
                cursor = next;
                Some(window)
            }
            tag => {
                return Err(EpochLedgerDecodeError::BadTag {
                    field: "window",
                    tag,
                });
            }
        };
        let ((arrival, departure), cursor) = decode_pending_sections(
            cursor,
            budget,
            version,
            window.as_ref(),
            &lineage,
            &roster,
            &family,
        )?;
        let mut snapshot = assemble_snapshot(
            profile, generation, roster, family, horizon, window, lineage, arrival, departure,
        );
        let migrated = migrate_recorded_legacy(&mut snapshot, version, migration)?;
        let authenticated_departures = migration.map_or(&departure_bounds, |(_, membership)| {
            membership.departure_map()
        });
        validate_lineage_containment(
            &snapshot.state.lineage,
            &snapshot.state.roster,
            &snapshot.state.family,
            recorded_lineage,
            authenticated_departures,
        )?;
        validate_profile_content(&snapshot.state)?;
        if !migrated && version != EpochLedgerWireVersion::for_state(&snapshot.state) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "epoch-ledger version is non-canonical for its content",
            ));
        }

        cursor.finish()?;
        Ok(snapshot)
    }
}

fn migrate_recorded_legacy(
    snapshot: &mut EpochLedgerSnapshot,
    version: EpochLedgerWireVersion,
    migration: Option<(EpochLedgerWireVersion, &RetainedMembership)>,
) -> Result<bool, EpochLedgerDecodeError> {
    let Some((expected, membership)) = migration else {
        return Ok(false);
    };
    let quiescent_v3 = version == EpochLedgerWireVersion::V3
        && snapshot.state.family != snapshot.state.roster
        && snapshot.state.window.is_none()
        && snapshot.state.departure.is_none();
    let legacy_v4 =
        version == EpochLedgerWireVersion::V4 && snapshot.state.profile == EpochProfile::Recorded;
    if expected != version || !(quiescent_v3 || legacy_v4) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "recorded migration requires narrowed quiescent v3 or recorded v4 input",
        ));
    }
    let mut oldest_departures = membership.departure_map().clone();
    for sealed in snapshot.state.lineage.iter().rev() {
        if let Some(eviction) = sealed.eviction() {
            if let Some(&authenticated) = membership.departure_map().get(&eviction.station())
                && authenticated > eviction.bound()
            {
                return Err(EpochLedgerDecodeError::HistoricalBoundMismatch {
                    generation: sealed.declaration.generation(),
                    station: eviction.station(),
                    sealed: eviction.bound(),
                    authenticated,
                });
            }
            let _ = oldest_departures.remove(&eviction.station());
        }
    }
    let mut departures: BTreeMap<u32, u64> = oldest_departures
        .keys()
        .map(|&station| (station, u64::MAX))
        .collect();
    let last = snapshot.state.lineage.len().saturating_sub(1);
    for (index, sealed) in snapshot.state.lineage.iter_mut().enumerate() {
        sealed.profile = EpochProfile::Recorded;
        for (&station, upper) in &mut departures {
            let Some(&final_bound) = membership.departure_map().get(&station) else {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "legacy eviction station is not an authenticated inactive seat",
                ));
            };
            let legacy = sealed.sealed_join.get(station);
            let bound = if legacy != 0 {
                legacy
            } else if index == last || *upper == final_bound {
                final_bound
            } else {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "legacy departure requires authenticated per-plane bounds",
                ));
            };
            if bound < final_bound || bound > *upper {
                return Err(EpochLedgerDecodeError::HistoricalBoundMismatch {
                    generation: sealed.declaration.generation(),
                    station,
                    sealed: bound,
                    authenticated: final_bound,
                });
            }
            sealed.sealed_join.observe(station, bound);
            *upper = bound;
        }
        if let Some(eviction) = sealed.eviction() {
            let _ = departures.insert(eviction.station(), eviction.bound());
        }
    }
    snapshot.state.profile = EpochProfile::Recorded;
    Ok(true)
}

fn decode_profile(
    cursor: Cursor<'_>,
    version: EpochLedgerWireVersion,
) -> DecodeResult<'_, EpochProfile> {
    if !version.carries_profile() {
        return Ok((EpochProfile::CrashOnly, cursor));
    }
    let (tag, cursor) = read_u8(cursor)?;
    let profile = match tag {
        0x00 => EpochProfile::CrashOnly,
        0x01 => EpochProfile::Recorded,
        tag => {
            return Err(EpochLedgerDecodeError::BadTag {
                field: "protocol profile",
                tag,
            });
        }
    };
    Ok((profile, cursor))
}

fn validate_profile_content(state: &SnapshotState) -> Result<(), EpochLedgerDecodeError> {
    if matches!(state.profile, EpochProfile::CrashOnly) && super::format::eviction_content(state) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "recorded eviction state requires the recorded protocol profile",
        ));
    }
    Ok(())
}

/// Validates pending tagged candidates against the newest retained record and
/// decodes the recorded-membership arrival section.
/// A pending admission is founded on the newest retained record and
/// admits only off-roster stations; both relations are machine invariants
/// the frame can witness.
fn decode_pending_sections<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    version: EpochLedgerWireVersion,
    window: Option<&Window>,
    lineage: &[SealedEpoch],
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
) -> DecodeResult<'a, (Option<ArrivalRound>, Option<Departure>)> {
    let newest = lineage.last().map(|sealed| sealed.declaration);
    if let Some(window) = window {
        for declaration in window.candidates.values() {
            let Some(admission) = declaration.admission() else {
                continue;
            };
            validate_pending(admission, newest, roster)?;
        }
    }
    let (arrival, cursor) = if version.carries_recorded_membership() {
        let (arrival_tag, cursor) = read_u8(cursor)?;
        match arrival_tag {
            0x00 => (None, cursor),
            0x01 => {
                let (arrival, cursor) = decode_arrival(cursor, budget, newest, roster, family)?;
                (Some(arrival), cursor)
            }
            tag => {
                return Err(EpochLedgerDecodeError::BadTag {
                    field: "arrival",
                    tag,
                });
            }
        }
    } else {
        (None, cursor)
    };
    let (departure, cursor) = if version.carries_departure_state() {
        decode_departure(cursor, budget, family)?
    } else {
        (None, cursor)
    };
    if let Some(window) = window {
        let held = departure
            .as_ref()
            .and_then(Departure::sealed)
            .map(RecordedEviction::from_departed);
        match (window.substitution, held, departure.is_some()) {
            (None, None, false) => {}
            (Some(expected), Some(actual), true) if expected == actual => {}
            (Some(_), None, _) => {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "eviction-tagged candidate has no completed departure round",
                ));
            }
            _ => {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "window membership act disagrees with the departure round",
                ));
            }
        }
    }
    // Adoption is the assent (PRD 0028 R2): a live machine adopts a
    // tagged winner only over its own round holding the identical
    // boundary, and the round outlives the adoption (only a seal ends
    // it). A frame claiming the adoption without that round would hand
    // `try_seal` an admission this machine never assented to. This is the
    // one schedule that could bypass `UnassentedAdmission`, so the
    // invariant is re-proven here. What is deliberately NOT re-proven
    // (the R-57 residue pattern): that the round's `own` is *this*
    // caller's station. The frame does not carry the machine's identity
    // anywhere. Identity is the caller's, like the roster, so an
    // own-swapped frame is another station's honest checkpoint, state a
    // machine run can produce, and refusing it would refuse lawful
    // frames. Restoring another station's checkpoint is the same
    // misconfiguration class as a wrong roster; it turns loud at the
    // caller's next `open_arrival` (`DiscordantVoice`).
    if let Some(window) = window
        && window.adopted
        && let Some(winner) = &window.fixed
        && let Some(required) = winner.declaration().admission()
        && (arrival.as_ref().map(ArrivalRound::admission) != Some(required)
            || arrival.as_ref().map(ArrivalRound::commitment)
                != winner.declaration().admission_commitment())
    {
        return Err(EpochLedgerDecodeError::InvalidState(
            "an adopted tagged winner without its endorsed arrival round",
        ));
    }
    Ok(((arrival, departure), cursor))
}

/// Decodes the strictly ascending roster under its count budget.
fn decode_roster(
    cursor: Cursor<'_>,
    budget: EpochLedgerDecodeBudget,
) -> DecodeResult<'_, BTreeSet<u32>> {
    let (roster_count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::Roster,
        budget.max_roster(),
        4,
    )?;
    let mut roster = BTreeSet::new();
    let mut previous: Option<u32> = None;
    for _ in 0..roster_count {
        let (station, next) = read_u32(cursor)?;
        cursor = next;
        if previous.is_some_and(|previous| station <= previous) {
            return Err(EpochLedgerDecodeError::NonAscendingRoster {
                previous: previous.unwrap_or(0),
                found: station,
            });
        }
        previous = Some(station);
        let _ = roster.insert(station);
    }
    Ok((roster, cursor))
}

/// Decodes the version-3-or-4 active family and proves it is a roster subset.
/// Only an empty roster may carry an empty family. Pre-horizon departures need
/// no retained record beside this state.
fn decode_family<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    roster: &BTreeSet<u32>,
) -> DecodeResult<'a, BTreeSet<u32>> {
    let (count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::Family,
        budget.max_roster(),
        4,
    )?;
    if count == 0 && !roster.is_empty() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "active family is empty",
        ));
    }
    let mut family = BTreeSet::new();
    let mut previous: Option<u32> = None;
    for _ in 0..count {
        let (station, next) = read_u32(cursor)?;
        cursor = next;
        if previous.is_some_and(|previous| station <= previous) {
            return Err(EpochLedgerDecodeError::NonAscendingFamily {
                previous: previous.unwrap_or(0),
                found: station,
            });
        }
        previous = Some(station);
        if !roster.contains(&station) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "active family member is outside the roster",
            ));
        }
        let _ = family.insert(station);
    }
    Ok((family, cursor))
}

fn decode_historical_departures<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
) -> DecodeResult<'a, BTreeMap<u32, u64>> {
    let (count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::HistoricalDepartures,
        budget.max_roster(),
        12,
    )?;
    if usize::try_from(count).ok() != Some(roster.len().saturating_sub(family.len())) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "historical departure rows do not cover every inactive seat",
        ));
    }
    let mut departures = BTreeMap::new();
    let mut previous = None;
    for _ in 0..count {
        let (station, next) = read_u32(cursor)?;
        let (bound, next) = read_u64(next)?;
        cursor = next;
        if previous.is_some_and(|previous| station <= previous) {
            return Err(EpochLedgerDecodeError::NonAscendingHistoricalDepartures {
                previous: previous.unwrap_or(0),
                found: station,
            });
        }
        if !roster.contains(&station) || family.contains(&station) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "historical departure row does not name an inactive roster seat",
            ));
        }
        previous = Some(station);
        let _ = departures.insert(station, bound);
    }
    Ok((departures, cursor))
}

/// Validates the retained admissions: a retained admission's relations
/// are the seal's own. Its base is the predecessor record, and its
/// joiners were applied to the roster the moment it sealed.
fn validate_retained_admissions(
    lineage: &[SealedEpoch],
    roster: &BTreeSet<u32>,
) -> Result<(), EpochLedgerDecodeError> {
    for (index, sealed) in lineage.iter().enumerate() {
        let Some(admission) = sealed.admission() else {
            continue;
        };
        if admission.base().generation().checked_add(1) != Some(sealed.declaration.generation()) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed admission base is not the predecessor generation",
            ));
        }
        if let Some(previous) = index.checked_sub(1).and_then(|index| lineage.get(index))
            && previous.declaration != admission.base()
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed admission base is not the retained predecessor",
            ));
        }
        if admission
            .joiners()
            .any(|station| !roster.contains(&station))
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed admission joiner is missing from the roster",
            ));
        }
    }
    Ok(())
}

/// Validates a pending admission: founded on the newest retained record,
/// admitting only off-roster stations.
fn validate_pending(
    admission: &Admission,
    newest: Option<EpochAddress>,
    roster: &BTreeSet<u32>,
) -> Result<(), EpochLedgerDecodeError> {
    if newest != Some(admission.base()) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "pending admission base is not the newest retained record",
        ));
    }
    if admission.joiners().any(|station| roster.contains(&station)) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "pending admission joiner is already on the roster",
        ));
    }
    Ok(())
}

/// Decodes one optional admission slot.
fn decode_admission_slot(
    cursor: Cursor<'_>,
    budget: EpochLedgerDecodeBudget,
) -> DecodeResult<'_, Option<Admission>> {
    let (tag, cursor) = read_u8(cursor)?;
    match tag {
        0x00 => Ok((None, cursor)),
        0x01 => {
            let (admission, cursor) = decode_admission(cursor, budget)?;
            Ok((Some(admission), cursor))
        }
        tag => Err(EpochLedgerDecodeError::BadTag {
            field: "admission",
            tag,
        }),
    }
}

fn decode_departure<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    family: &BTreeSet<u32>,
) -> DecodeResult<'a, Option<Departure>> {
    let (tag, cursor) = read_u8(cursor)?;
    if tag == 0x00 {
        return Ok((None, cursor));
    }
    if tag != 0x01 {
        return Err(EpochLedgerDecodeError::BadTag {
            field: "departure round",
            tag,
        });
    }
    let (station, cursor) = read_u32(cursor)?;
    let (own, cursor) = read_u32(cursor)?;
    let (count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::DepartureProposals,
        budget.max_roster(),
        5,
    )?;
    if !family.contains(&station) || usize::try_from(count).ok() != family.len().checked_sub(1) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "departure round does not partition the active family",
        ));
    }
    let survivors: BTreeSet<u32> = family
        .iter()
        .copied()
        .filter(|&member| member != station)
        .collect();
    let mut proposals = BTreeMap::new();
    let mut previous = None;
    for _ in 0..count {
        let (survivor, next) = read_u32(cursor)?;
        cursor = next;
        if previous.is_some_and(|previous| survivor <= previous) || !survivors.contains(&survivor) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "departure proposals are not the canonical survivor family",
            ));
        }
        let (proposal, next) = decode_optional_u64(cursor, "departure proposal")?;
        cursor = next;
        let _ = proposals.insert(survivor, proposal);
        previous = Some(survivor);
    }
    if proposals.keys().copied().ne(survivors.iter().copied()) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "departure proposals are not the canonical survivor family",
        ));
    }
    let (fence, cursor) = decode_optional_u64(cursor, "departure fence")?;
    let (sealed, cursor) = decode_eviction_slot(cursor, "departure seal")?;
    let mut round = Departure::opened(station, own, survivors).map_err(|_| {
        EpochLedgerDecodeError::InvalidState("invalid machine-held departure round")
    })?;
    for (&survivor, &proposal) in &proposals {
        let Some(proposal) = proposal else {
            continue;
        };
        if survivor == own {
            round.reinstate(proposal).map_err(|_| {
                EpochLedgerDecodeError::InvalidState("invalid local departure proposal")
            })?;
        } else {
            round
                .fold(&Vouched::trust(survivor, proposal))
                .map_err(|_| {
                    EpochLedgerDecodeError::InvalidState("invalid peer departure proposal")
                })?;
        }
    }
    if let Some(sealed) = sealed {
        let rebuilt = round
            .try_seal()
            .ok_or(EpochLedgerDecodeError::InvalidState(
                "sealed departure round is incomplete",
            ))?;
        if RecordedEviction::from_departed(rebuilt) != sealed {
            return Err(EpochLedgerDecodeError::InvalidState(
                "departure seal disagrees with its proposals",
            ));
        }
    } else if round.sealed().is_some() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "open departure round carries a seal",
        ));
    }
    if round.fence() != fence {
        return Err(EpochLedgerDecodeError::InvalidState(
            "departure fence disagrees with its round state",
        ));
    }
    Ok((Some(round), cursor))
}

fn decode_optional_u64<'a>(
    cursor: Cursor<'a>,
    field: &'static str,
) -> DecodeResult<'a, Option<u64>> {
    let (tag, cursor) = read_u8(cursor)?;
    match tag {
        0x00 => Ok((None, cursor)),
        0x01 => {
            let (value, cursor) = read_u64(cursor)?;
            Ok((Some(value), cursor))
        }
        tag => Err(EpochLedgerDecodeError::BadTag { field, tag }),
    }
}

/// Decodes one optional recorded-eviction slot.
fn decode_eviction_slot<'a>(
    cursor: Cursor<'a>,
    field: &'static str,
) -> DecodeResult<'a, Option<RecordedEviction>> {
    let (tag, cursor) = read_u8(cursor)?;
    match tag {
        0x00 => Ok((None, cursor)),
        0x01 => {
            let (station, cursor) = read_u32(cursor)?;
            let (bound, cursor) = read_u64(cursor)?;
            Ok((Some(RecordedEviction::from_parts(station, bound)), cursor))
        }
        tag => Err(EpochLedgerDecodeError::BadTag { field, tag }),
    }
}

/// Decodes one admission: a valid base address and a nonempty, strictly
/// ascending joiner set under the roster ceiling.
fn decode_admission(
    cursor: Cursor<'_>,
    budget: EpochLedgerDecodeBudget,
) -> DecodeResult<'_, Admission> {
    let (base_generation, cursor) = read_generation(cursor)?;
    let (base_dot, cursor) = read_dot(cursor, EpochLedgerCollection::AdmissionBase)?;
    let base = EpochAddress::new(base_generation, base_dot);
    let (count, cursor) = read_count(
        cursor,
        EpochLedgerCollection::AdmissionJoiners,
        budget.max_roster(),
        4,
    )?;
    if count == 0 {
        return Err(EpochLedgerDecodeError::InvalidState(
            "admission carries no joiners",
        ));
    }
    let mut joiners = BTreeSet::new();
    let mut previous: Option<u32> = None;
    let mut outcome = Ok(cursor);
    for _ in 0..count {
        outcome = match outcome {
            Ok(cursor) => match read_u32(cursor) {
                Ok((joiner, _next)) if previous.is_some_and(|previous| joiner <= previous) => Err(
                    EpochLedgerDecodeError::InvalidState("admission joiners are not ascending"),
                ),
                Ok((joiner, next)) => {
                    previous = Some(joiner);
                    let _ = joiners.insert(joiner);
                    Ok(next)
                }
                Err(error) => Err(error),
            },
            Err(error) => Err(error),
        };
        if outcome.is_err() {
            break;
        }
    }
    let cursor = outcome?;
    let admission = Admission::new(base, joiners)
        .map_err(|_refusal| EpochLedgerDecodeError::InvalidState("admission carries no joiners"))?;
    Ok((admission, cursor))
}

/// Decodes the arrival-round section: the boundary, the owner, and one
/// latched slot per family member, re-proving the machine invariants:
/// the base is the newest retained record, the family sits inside the
/// roster, and the opener's own slot is endorsed (opening endorses).
fn decode_arrival<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    newest: Option<EpochAddress>,
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
) -> DecodeResult<'a, ArrivalRound> {
    let (admission, cursor) = decode_admission(cursor, budget)?;
    validate_pending(&admission, newest, roster)?;
    let (commitment, cursor) = read_array(cursor)?;
    let (own, cursor) = read_u32(cursor)?;
    let (family_count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::ArrivalFamily,
        budget.max_roster(),
        5,
    )?;
    if family_count == 0 {
        return Err(EpochLedgerDecodeError::InvalidState(
            "arrival round carries no family",
        ));
    }
    let mut slots = alloc::collections::BTreeMap::new();
    let mut previous: Option<u32> = None;
    for _ in 0..family_count {
        let (station, next) = read_u32(cursor)?;
        cursor = next;
        if previous.is_some_and(|previous| station <= previous) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "arrival family is not ascending",
            ));
        }
        previous = Some(station);
        if !family.contains(&station) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "arrival round member is outside the active family",
            ));
        }
        let (tag, next) = read_u8(cursor)?;
        cursor = next;
        let endorsed = match tag {
            0x00 => false,
            0x01 => true,
            tag => {
                return Err(EpochLedgerDecodeError::BadTag {
                    field: "arrival slot",
                    tag,
                });
            }
        };
        let _ = slots.insert(station, endorsed);
    }
    if slots.get(&own) != Some(&true) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "arrival round's own slot is not an endorsement",
        ));
    }
    Ok((
        ArrivalRound {
            admission,
            commitment: super::super::PredecessorRecordCommitment::new(commitment),
            slots,
            own,
        },
        cursor,
    ))
}

fn decode_sealed<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    family: &BTreeSet<u32>,
    recorded: bool,
    departures: bool,
    profile: EpochProfile,
) -> DecodeResult<'a, SealedEpoch> {
    let (generation, cursor) = read_generation(cursor)?;
    let (winner_dot, cursor) = read_dot(cursor, EpochLedgerCollection::SealedDeclaration)?;
    let declaration = EpochAddress::new(generation, winner_dot);

    let (candidate_count, mut cursor) = read_count(
        cursor,
        EpochLedgerCollection::SealedCandidates,
        budget.max_candidates(),
        DOT_LEN,
    )?;
    let mut candidates = BTreeSet::new();
    let mut previous: Option<Dot> = None;
    for _ in 0..candidate_count {
        let (dot, next) = read_dot(cursor, EpochLedgerCollection::SealedCandidates)?;
        cursor = next;
        if let Some(previous) = previous
            && dot <= previous
        {
            return Err(EpochLedgerDecodeError::NonAscendingDots {
                collection: EpochLedgerCollection::SealedCandidates,
                previous,
                found: dot,
            });
        }
        previous = Some(dot);
        if !family.contains(&dot.station()) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed candidate minted outside the active family",
            ));
        }
        let _ = candidates.insert(EpochAddress::new(generation, dot));
    }
    if !candidates.contains(&declaration) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "sealed winner is not among its candidates",
        ));
    }

    // The checks here range over the permanent roster, a sound
    // over-approximation of every retained generation's family. Strict
    // per-generation containment needs the complete retained membership
    // fold and is `validate_lineage_containment`'s second layer.
    let (protocol, cursor) = decode_dots(
        cursor,
        EpochLedgerCollection::SealedProtocol,
        budget.max_protocol_dots(),
        Some(family),
    )?;
    let (sealed_join, cursor) = decode_vector(cursor, EpochLedgerVectorField::SealedJoin, budget)?;
    // Adoption reports and carried departures are both roster-scoped. An
    // off-roster coordinate would hand `recognize` authority to foreign
    // traffic.
    for (station, _counter) in &sealed_join {
        if !family.contains(&station) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed join covers a station outside the permanent roster",
            ));
        }
    }
    // The seal canonicalizes its ledger against the join: nothing above
    // it survives into the recognizer.
    for dot in &protocol {
        if dot.counter() > sealed_join.get(dot.station()) {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed protocol dot above the sealed join",
            ));
        }
    }
    let (admission, cursor) = if recorded {
        decode_admission_slot(cursor, budget)?
    } else {
        (None, cursor)
    };
    let (eviction, cursor) = if departures {
        decode_eviction_slot(cursor, "sealed eviction")?
    } else {
        (None, cursor)
    };
    if admission.is_some() && eviction.is_some() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "sealed record carries two membership acts",
        ));
    }
    Ok((
        SealedEpoch {
            profile,
            declaration,
            candidates,
            protocol,
            sealed_join,
            membership: match (admission, eviction) {
                (Some(admission), None) => Some(SealedMembership::Admission(admission)),
                (None, Some(eviction)) => Some(SealedMembership::Eviction(eviction)),
                (None, None) => None,
                (Some(_), Some(_)) => unreachable!("checked above"),
            },
        },
        cursor,
    ))
}

/// Validates each retained generation against reconstructed membership.
/// Reversing retained membership acts recovers the oldest retained family;
/// the forward fold then proves every record against the family it closes.
/// It cannot prove a joiner was absent from the founding roster: local
/// checkpoint provenance is caller-trusted, while peer bootstrap receives
/// authenticated oldest ground.
#[allow(
    clippy::too_many_lines,
    reason = "the reverse and forward membership folds form one lineage invariant"
)]
fn validate_lineage_containment(
    lineage: &[SealedEpoch],
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
    recorded: bool,
    authenticated_departures: &BTreeMap<u32, u64>,
) -> Result<(), EpochLedgerDecodeError> {
    let mut historical_roster = roster.clone();
    let mut historical_family = family.clone();
    for sealed in lineage.iter().rev() {
        if let Some(admission) = sealed.admission() {
            for joiner in admission.joiners() {
                let _ = historical_roster.remove(&joiner);
                let _ = historical_family.remove(&joiner);
            }
        }
        if let Some(eviction) = sealed.eviction() {
            if !roster.contains(&eviction.station()) {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed eviction station is missing from the roster",
                ));
            }
            let _ = historical_family.insert(eviction.station());
        }
    }
    if recorded {
        if authenticated_departures.len() != roster.len().saturating_sub(family.len())
            || authenticated_departures
                .keys()
                .any(|station| !roster.contains(station) || family.contains(station))
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "authenticated historical bounds do not exactly cover inactive seats",
            ));
        }
    } else if !authenticated_departures.is_empty() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "crash-only lineage carries historical departure bounds",
        ));
    }
    let mut departures: BTreeMap<u32, u64> = lineage.first().map_or_else(BTreeMap::new, |oldest| {
        historical_roster
            .difference(&historical_family)
            .map(|&station| (station, oldest.sealed_join.get(station)))
            .collect()
    });
    for sealed in lineage {
        for (&station, previous) in &mut departures {
            let bound = sealed.sealed_join.get(station);
            if bound > *previous {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed join increases a retired departure coordinate",
                ));
            }
            *previous = bound;
        }
        if sealed.profile
            != if recorded {
                EpochProfile::Recorded
            } else {
                EpochProfile::CrashOnly
            }
        {
            return Err(EpochLedgerDecodeError::InvalidState(
                "sealed record profile disagrees with its snapshot",
            ));
        }
        for candidate in &sealed.candidates {
            if !historical_family.contains(&candidate.declaration().station()) {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed candidate minted outside the active family",
                ));
            }
        }
        for dot in &sealed.protocol {
            if !historical_family.contains(&dot.station()) {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "protocol dot minted outside the active family",
                ));
            }
        }
        validate_sealed_join_scope(sealed, &historical_roster, &historical_family, recorded)?;
        if let Some(admission) = sealed.admission() {
            // A second retained admission of one station remains visible
            // after reconstruction and is state no machine run can produce.
            // Founding-seat freshness requires trusted oldest-roster ground.
            if admission
                .joiners()
                .any(|joiner| historical_roster.contains(&joiner))
            {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed admission joiner is already a member",
                ));
            }
            historical_roster.extend(admission.joiners());
            historical_family.extend(admission.joiners());
        }
        if let Some(eviction) = sealed.eviction() {
            if !historical_family.contains(&eviction.station()) {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed eviction station is outside the active family",
                ));
            }
            if historical_family.len() == 1 {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed eviction removes the last active member",
                ));
            }
            if sealed.sealed_join.get(eviction.station()) != eviction.bound() {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "sealed eviction bound disagrees with the sealed join",
                ));
            }
            if recorded {
                let _ = departures.insert(eviction.station(), eviction.bound());
            }
            let removed = historical_family.remove(&eviction.station());
            debug_assert!(removed, "membership was checked before removal");
        }
    }
    if &historical_roster != roster {
        return Err(EpochLedgerDecodeError::InvalidState(
            "retained admissions do not derive the final roster",
        ));
    }
    if &historical_family != family {
        return Err(EpochLedgerDecodeError::InvalidState(
            "retained admissions do not derive the final active family",
        ));
    }
    if let Some(newest) = lineage.last() {
        validate_departure_rows(newest, authenticated_departures, recorded)?;
    }
    Ok(())
}

fn validate_family_profile(
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
    recorded: bool,
) -> Result<(), EpochLedgerDecodeError> {
    if family != roster && !recorded {
        return Err(EpochLedgerDecodeError::InvalidState(
            "a narrowed active family requires the recorded profile",
        ));
    }
    Ok(())
}

fn validate_sealed_join_scope(
    sealed: &SealedEpoch,
    roster: &BTreeSet<u32>,
    family: &BTreeSet<u32>,
    recorded: bool,
) -> Result<(), EpochLedgerDecodeError> {
    // Only recorded lineage may carry inactive permanent-seat bounds.
    let scope = if recorded { roster } else { family };
    if sealed
        .sealed_join
        .iter()
        .any(|(station, _counter)| !scope.contains(&station))
    {
        return Err(EpochLedgerDecodeError::InvalidState(if recorded {
            "sealed join covers a station outside the permanent roster"
        } else {
            "sealed join covers a station outside the active family"
        }));
    }
    Ok(())
}

fn validate_departure_rows(
    sealed: &SealedEpoch,
    departures: &BTreeMap<u32, u64>,
    recorded: bool,
) -> Result<(), EpochLedgerDecodeError> {
    if !recorded {
        return Ok(());
    }
    for (&station, &expected) in departures {
        if sealed.sealed_join.get(station) != expected {
            return Err(EpochLedgerDecodeError::InvalidState(
                "newest sealed join disagrees with historical departure rows",
            ));
        }
    }
    Ok(())
}

/// One candidate row after its local framing and semantic checks.
///
/// The fields stay coupled until the registry derives its key from the
/// declaration. Cross-row ordering remains the window driver's concern.
struct DecodedCandidate {
    declaration: Declaration,
    adoptions: Round,
}

/// Transactional candidate assembly for one decoded window.
///
/// Ordering advances only after insertion succeeds, and the registry derives
/// every key from the row's declaration. A refusal leaves both unchanged.
struct CandidateAccumulator {
    candidates: Candidates,
    previous: Option<Dot>,
}

impl CandidateAccumulator {
    const fn new() -> Self {
        Self {
            candidates: Candidates::new(),
            previous: None,
        }
    }

    const fn previous(&self) -> Option<Dot> {
        self.previous
    }

    fn commit(&mut self, candidate: DecodedCandidate) -> Result<(), EpochLedgerDecodeError> {
        let dot = candidate.declaration.address().declaration();
        if let Some(previous) = self.previous
            && dot <= previous
        {
            return Err(EpochLedgerDecodeError::NonAscendingDots {
                collection: EpochLedgerCollection::WindowCandidates,
                previous,
                found: dot,
            });
        }
        self.previous = Some(dot);
        self.candidates
            .insert(candidate.declaration, candidate.adoptions);
        Ok(())
    }

    fn finish(self) -> Candidates {
        self.candidates
    }
}

fn decode_candidate<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    generation: NonZeroU64,
    family: &BTreeSet<u32>,
    recorded: bool,
    departures: bool,
    previous: Option<Dot>,
) -> DecodeResult<'a, DecodedCandidate> {
    let (dot, cursor) = read_dot(cursor, EpochLedgerCollection::WindowCandidates)?;
    if let Some(previous) = previous
        && dot <= previous
    {
        return Err(EpochLedgerDecodeError::NonAscendingDots {
            collection: EpochLedgerCollection::WindowCandidates,
            previous,
            found: dot,
        });
    }
    if !family.contains(&dot.station()) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "candidate minted outside the active family",
        ));
    }
    let (rank_bytes, cursor) = read_array::<KAIROS_WIRE_LEN>(cursor)?;
    let rank = Kairos::from_bytes(&rank_bytes).map_err(EpochLedgerDecodeError::Rank)?;
    let (cut_vector, cursor) = decode_vector(cursor, EpochLedgerVectorField::CandidateCut, budget)?;
    if dot.counter() <= cut_vector.get(dot.station()) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "candidate dot is covered by its own cut",
        ));
    }
    let (admission, cursor) = if recorded {
        decode_admission_slot(cursor, budget)?
    } else {
        (None, cursor)
    };
    let (admission_commitment, cursor) = if admission.is_some() {
        let (commitment, cursor) = read_array(cursor)?;
        (Some(commitment), cursor)
    } else {
        (None, cursor)
    };
    let (eviction, cursor) = if departures {
        decode_eviction_slot(cursor, "candidate eviction")?
    } else {
        (None, cursor)
    };
    if admission.is_some() && eviction.is_some() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "candidate carries two membership acts",
        ));
    }
    let (adoptions, cursor) = decode_round(
        cursor,
        EpochLedgerVectorField::CandidateAdoptions,
        budget,
        family,
    )?;
    Ok((
        DecodedCandidate {
            declaration: Declaration {
                address: EpochAddress::new(generation, dot),
                rank,
                cut: Cut::from_witnessed(cut_vector),
                membership: match (admission, admission_commitment, eviction) {
                    (Some(admission), Some(commitment), None) => {
                        Some(DeclaredMembership::Admission {
                            admission,
                            commitment: super::super::PredecessorRecordCommitment::new(commitment),
                        })
                    }
                    (None, None, Some(eviction)) => Some(DeclaredMembership::Eviction(eviction)),
                    (None, None, None) => None,
                    _ => unreachable!("membership slots were validated"),
                },
            },
            adoptions,
        },
        cursor,
    ))
}

fn protocol_covers_candidates(candidates: &Candidates, protocol: &BTreeSet<Dot>) -> bool {
    let mut covered = true;
    for address in candidates.keys() {
        if !protocol.contains(&address.declaration()) {
            covered = false;
            break;
        }
    }
    covered
}

const fn assemble_window(
    candidates: Candidates,
    protocol: BTreeSet<Dot>,
    confirmations: Round,
    substitution: Option<RecordedEviction>,
    fixed: Option<LatchedWinner>,
    adopted: bool,
) -> Window {
    Window {
        candidates,
        protocol,
        confirmations,
        substitution,
        fixed,
        adopted,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the extraction root observes the snapshot fields individually"
)]
const fn assemble_snapshot(
    profile: EpochProfile,
    generation: NonZeroU64,
    roster: BTreeSet<u32>,
    family: BTreeSet<u32>,
    horizon: u64,
    window: Option<Window>,
    lineage: Vec<SealedEpoch>,
    arrival: Option<ArrivalRound>,
    departure: Option<Departure>,
) -> EpochLedgerSnapshot {
    EpochLedgerSnapshot {
        state: SnapshotState {
            profile,
            generation,
            roster,
            family,
            horizon,
            window,
            lineage,
            arrival,
            departure,
        },
    }
}

#[allow(dead_code, clippy::too_many_arguments)]
pub(in crate::metis::epoch) const fn snapshot_assembly_extraction_root(
    candidates: Candidates,
    protocol: BTreeSet<Dot>,
    confirmations: Round,
    fixed: Option<LatchedWinner>,
    adopted: bool,
    generation: NonZeroU64,
    roster: BTreeSet<u32>,
    family: BTreeSet<u32>,
    horizon: u64,
    lineage: Vec<SealedEpoch>,
    arrival: Option<ArrivalRound>,
) -> EpochLedgerSnapshot {
    let window = assemble_window(candidates, protocol, confirmations, None, fixed, adopted);
    assemble_snapshot(
        EpochProfile::CrashOnly,
        generation,
        roster,
        family,
        horizon,
        Some(window),
        lineage,
        arrival,
        None,
    )
}

fn decode_window<'a>(
    cursor: Cursor<'a>,
    budget: EpochLedgerDecodeBudget,
    generation: NonZeroU64,
    family: &BTreeSet<u32>,
    recorded: bool,
    departures: bool,
) -> DecodeResult<'a, Window> {
    // A window exists only around at least one candidate, and each
    // candidate row carries at least its dot, rank, an empty cut frame,
    // and one round tag per active family member.
    let candidate_min = DOT_LEN + KAIROS_WIRE_LEN + VECTOR_MIN_LEN + family.len();
    let (candidate_count, cursor) = read_count(
        cursor,
        EpochLedgerCollection::WindowCandidates,
        budget.max_candidates(),
        candidate_min,
    )?;
    if candidate_count == 0 {
        return Err(EpochLedgerDecodeError::InvalidState(
            "open window carries no candidates",
        ));
    }
    let mut candidates = CandidateAccumulator::new();
    let mut outcome = Ok(cursor);
    for _ in 0..candidate_count {
        outcome = match outcome {
            Ok(cursor) => match decode_candidate(
                cursor,
                budget,
                generation,
                family,
                recorded,
                departures,
                candidates.previous(),
            ) {
                Ok((candidate, next)) => match candidates.commit(candidate) {
                    Ok(()) => Ok(next),
                    Err(error) => Err(error),
                },
                Err(error) => Err(error),
            },
            Err(error) => Err(error),
        };
        if outcome.is_err() {
            break;
        }
    }
    let cursor = outcome?;
    let candidates = candidates.finish();
    let substitution = candidates.values().next().and_then(Declaration::eviction);
    if candidates
        .values()
        .any(|declaration| declaration.eviction() != substitution)
    {
        return Err(EpochLedgerDecodeError::InvalidState(
            "window candidates disagree on recorded eviction",
        ));
    }

    let (protocol, cursor) = decode_dots(
        cursor,
        EpochLedgerCollection::WindowProtocol,
        budget.max_protocol_dots(),
        Some(family),
    )?;
    if !protocol_covers_candidates(&candidates, &protocol) {
        return Err(EpochLedgerDecodeError::InvalidState(
            "candidate missing from the protocol ledger",
        ));
    }
    let (confirmations, cursor) = decode_round(
        cursor,
        EpochLedgerVectorField::Confirmations,
        budget,
        family,
    )?;
    let ((fixed, adopted), cursor) = decode_latch(cursor, generation, &candidates)?;
    Ok((
        assemble_window(
            candidates,
            protocol,
            confirmations,
            substitution,
            fixed,
            adopted,
        ),
        cursor,
    ))
}

/// Decodes the winner latch and the local adoption bit, re-proving the
/// latch invariants: the winner is a candidate, it is the candidates'
/// maximum by the fixed public rule (the latch takes the maximum at
/// fixation and the candidate set is frozen from that observation on),
/// and adoption implies a latched winner.
fn decode_latch<'a>(
    cursor: Cursor<'a>,
    generation: NonZeroU64,
    candidates: &Candidates,
) -> DecodeResult<'a, (Option<LatchedWinner>, bool)> {
    let (fixed_tag, cursor) = read_u8(cursor)?;
    let (fixed, cursor) = match fixed_tag {
        0x00 => (None, cursor),
        0x01 => {
            let (dot, cursor) = read_dot(cursor, EpochLedgerCollection::FixedWinner)?;
            let address = EpochAddress::new(generation, dot);
            if !candidates.contains(&address) {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "fixed winner is not a candidate",
                ));
            }
            let Some(winner) = candidates.winner() else {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "fixed winner is not a candidate",
                ));
            };
            if winner.address() != address {
                return Err(EpochLedgerDecodeError::InvalidState(
                    "fixed winner is not the candidates' maximum",
                ));
            }
            (Some(winner), cursor)
        }
        tag => {
            return Err(EpochLedgerDecodeError::BadTag {
                field: "fixed",
                tag,
            });
        }
    };
    let (adopted_tag, cursor) = read_u8(cursor)?;
    let adopted = match adopted_tag {
        0x00 => false,
        0x01 => true,
        tag => {
            return Err(EpochLedgerDecodeError::BadTag {
                field: "adopted",
                tag,
            });
        }
    };
    if adopted && fixed.is_none() {
        return Err(EpochLedgerDecodeError::InvalidState(
            "adopted without a fixed winner",
        ));
    }
    Ok(((fixed, adopted), cursor))
}

/// Decodes one family-implied report round in ascending station order.
fn decode_round_slot(
    cursor: Cursor<'_>,
    field: EpochLedgerVectorField,
    budget: EpochLedgerDecodeBudget,
) -> DecodeResult<'_, Option<VersionVector>> {
    let (tag, cursor) = read_u8(cursor)?;
    match tag {
        0x00 => Ok((None, cursor)),
        0x01 => {
            let (vector, cursor) = decode_vector(cursor, field, budget)?;
            Ok((Some(vector), cursor))
        }
        tag => Err(EpochLedgerDecodeError::BadTag {
            field: field.label(),
            tag,
        }),
    }
}

fn decode_round<'a>(
    cursor: Cursor<'a>,
    field: EpochLedgerVectorField,
    budget: EpochLedgerDecodeBudget,
    family: &BTreeSet<u32>,
) -> DecodeResult<'a, Round> {
    let mut reports = BTreeMap::new();
    let mut outcome = Ok(cursor);
    for &station in family {
        outcome = match outcome {
            Ok(cursor) => match decode_round_slot(cursor, field, budget) {
                Ok((slot, next)) => {
                    let _ = reports.insert(station, slot);
                    Ok(next)
                }
                Err(error) => Err(error),
            },
            Err(error) => Err(error),
        };
        if outcome.is_err() {
            break;
        }
    }
    let cursor = outcome?;
    Ok((Round { reports }, cursor))
}

/// Decodes an ascending, zero-refusing dot set under its membership bound.
fn decode_dot_entry<'a>(
    cursor: Cursor<'a>,
    collection: EpochLedgerCollection,
    previous: Option<Dot>,
    allowed: Option<&BTreeSet<u32>>,
) -> DecodeResult<'a, Dot> {
    let (dot, cursor) = read_dot(cursor, collection)?;
    if let Some(previous) = previous
        && dot <= previous
    {
        return Err(EpochLedgerDecodeError::NonAscendingDots {
            collection,
            previous,
            found: dot,
        });
    }
    if let Some(allowed) = allowed
        && !allowed.contains(&dot.station())
    {
        return Err(EpochLedgerDecodeError::InvalidState(
            "protocol dot minted outside the active family",
        ));
    }
    Ok((dot, cursor))
}

fn decode_dots<'a>(
    cursor: Cursor<'a>,
    collection: EpochLedgerCollection,
    max: usize,
    allowed: Option<&BTreeSet<u32>>,
) -> DecodeResult<'a, BTreeSet<Dot>> {
    let (count, cursor) = read_count(cursor, collection, max, DOT_LEN)?;
    let mut dots = BTreeSet::new();
    let mut previous: Option<Dot> = None;
    let mut outcome = Ok(cursor);
    for _ in 0..count {
        outcome = match outcome {
            Ok(cursor) => match decode_dot_entry(cursor, collection, previous, allowed) {
                Ok((dot, next)) => {
                    previous = Some(dot);
                    let _ = dots.insert(dot);
                    Ok(next)
                }
                Err(error) => Err(error),
            },
            Err(error) => Err(error),
        };
        if outcome.is_err() {
            break;
        }
    }
    let cursor = outcome?;
    Ok((dots, cursor))
}

enum DecodeVectorError {
    Wire(crate::metis::DecodeError),
    TooMany { count: u64, budget: u64 },
    Cursor(EpochLedgerDecodeError),
}

/// Decodes one nested version-vector frame under its entry ceiling.
fn decode_vector(
    cursor: Cursor<'_>,
    field: EpochLedgerVectorField,
    budget: EpochLedgerDecodeBudget,
) -> DecodeResult<'_, VersionVector> {
    match decode_vector_frame(cursor, budget.max_vector_entries()) {
        Ok(decoded) => Ok(decoded),
        Err(DecodeVectorError::Wire(source)) => {
            Err(EpochLedgerDecodeError::Vector { field, source })
        }
        Err(DecodeVectorError::TooMany { count, budget }) => {
            Err(EpochLedgerDecodeError::TooManyVectorEntries {
                field,
                count,
                budget,
            })
        }
        Err(DecodeVectorError::Cursor(error)) => Err(error),
    }
}

fn decode_vector_frame(
    cursor: Cursor<'_>,
    max_entries: usize,
) -> Result<(VersionVector, Cursor<'_>), DecodeVectorError> {
    let frame = cursor.remaining();
    let entries = match VersionVector::wire_entry_count(frame) {
        Ok(entries) => entries,
        Err(source) => return Err(DecodeVectorError::Wire(source)),
    };
    if u64::from(entries) > max_entries as u64 {
        return Err(DecodeVectorError::TooMany {
            count: u64::from(entries),
            budget: max_entries as u64,
        });
    }
    let (vector, suffix_len) = match VersionVector::from_prefix(frame) {
        Ok((vector, tail)) => (vector, tail.len()),
        Err(source) => return Err(DecodeVectorError::Wire(source)),
    };
    let cursor = match cursor.retain_suffix(suffix_len) {
        Ok(cursor) => cursor,
        Err(error) => return Err(DecodeVectorError::Cursor(error)),
    };
    Ok((vector, cursor))
}
