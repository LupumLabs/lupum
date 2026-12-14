//! Canonical epoch-ledger serialization.

extern crate alloc;

use alloc::vec::Vec;

use crate::metis::{Departure, Dot, VersionVector};

use super::super::{Admission, RecordedEviction, Round, Window};
use super::format::EpochLedgerWireVersion;
use super::state::SnapshotState;
use super::{EpochLedgerEncodeError, EpochLedgerSnapshot, EpochLedgerVectorField};

impl EpochLedgerSnapshot {
    /// Encodes this checkpoint as its sole canonical sibling. Version 2 carries
    /// crash-only admission state. Version 3 additionally carries an explicit
    /// crash-only active family and reserved eviction slots. Version 4 is the
    /// legacy recorded spelling. Version 5 additionally carries one exact
    /// historical-bound row for every inactive permanent seat. Big-endian throughout. The
    /// private output buffer reserves before every append, and each nested
    /// vector refuses before malformed bytes can enter the frame.
    ///
    /// # Errors
    ///
    /// [`EpochLedgerEncodeError::Vector`] if a nested version vector is outside
    /// its wire or host domain, [`EpochLedgerEncodeError::InvalidState`] if a
    /// private construction invariant is broken, or
    /// [`EpochLedgerEncodeError::ReservationFailed`] if fallible output-buffer
    /// reservation fails. No partial frame escapes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, EpochLedgerEncodeError> {
        let state = &self.state;
        let version = EpochLedgerWireVersion::for_state(state);
        let recorded = version.carries_recorded_membership();
        let departures = version.carries_departure_state();
        let mut out = EncodeBuffer::new();
        out.push(version.tag())?;
        if version.carries_profile() {
            out.push(match state.profile {
                super::super::EpochProfile::CrashOnly => 0x00,
                super::super::EpochProfile::Recorded => 0x01,
            })?;
        }
        out.extend(&state.generation.get().to_be_bytes())?;
        out.extend(&state.horizon.to_be_bytes())?;
        out.extend(&(state.roster.len() as u64).to_be_bytes())?;
        for &station in &state.roster {
            out.extend(&station.to_be_bytes())?;
        }
        if version.carries_family() {
            out.extend(&(state.family.len() as u64).to_be_bytes())?;
            for &station in &state.family {
                out.extend(&station.to_be_bytes())?;
            }
        }
        if version.carries_departure_bounds() {
            encode_departure_bounds(&mut out, state)?;
        }
        encode_lineage(&mut out, state, recorded, departures)?;
        encode_window(&mut out, state.window.as_ref(), recorded, departures)?;
        encode_arrival(&mut out, state, recorded)?;
        if departures {
            encode_departure(&mut out, state.departure.as_ref())?;
        }
        Ok(out.finish())
    }
}

fn encode_departure_bounds(
    out: &mut EncodeBuffer,
    state: &SnapshotState,
) -> Result<(), EpochLedgerEncodeError> {
    // Live sealing and decode both prove every nonzero inactive bound is
    // carried by the newest join. Sparse absence therefore denotes only the
    // explicit zero row emitted here.
    let inactive = state.roster.difference(&state.family);
    let count = inactive.clone().count();
    out.extend(&(count as u64).to_be_bytes())?;
    let newest = state.lineage.last();
    for &station in inactive {
        let newest = newest.ok_or(EpochLedgerEncodeError::InvalidState(
            "a narrowed active family requires retained lineage",
        ))?;
        out.extend(&station.to_be_bytes())?;
        out.extend(&newest.sealed_join.get(station).to_be_bytes())?;
    }
    Ok(())
}

fn encode_lineage(
    out: &mut EncodeBuffer,
    state: &SnapshotState,
    recorded: bool,
    departures: bool,
) -> Result<(), EpochLedgerEncodeError> {
    out.extend(&(state.lineage.len() as u64).to_be_bytes())?;
    for sealed in &state.lineage {
        out.extend(&sealed.declaration.generation().to_be_bytes())?;
        encode_dot(out, sealed.declaration.declaration())?;
        out.extend(&(sealed.candidates.len() as u64).to_be_bytes())?;
        for candidate in &sealed.candidates {
            // One window, one generation: candidates share the winner's
            // generation, so only the dot travels.
            encode_dot(out, candidate.declaration())?;
        }
        out.extend(&(sealed.protocol.len() as u64).to_be_bytes())?;
        for &dot in &sealed.protocol {
            encode_dot(out, dot)?;
        }
        encode_vector(out, &sealed.sealed_join, EpochLedgerVectorField::SealedJoin)?;
        if recorded {
            encode_admission_slot(out, sealed.admission())?;
        }
        if departures {
            encode_eviction_slot(out, sealed.eviction())?;
        }
    }
    Ok(())
}

fn encode_window(
    out: &mut EncodeBuffer,
    window: Option<&Window>,
    recorded: bool,
    departures: bool,
) -> Result<(), EpochLedgerEncodeError> {
    let Some(window) = window else {
        return out.push(0x00);
    };
    out.push(0x01)?;
    out.extend(&(window.candidates.len() as u64).to_be_bytes())?;
    for (address, declaration, adoptions) in window.candidates.entries() {
        encode_dot(out, address.declaration())?;
        out.extend(&declaration.rank().to_bytes())?;
        encode_vector(
            out,
            declaration.cut().as_vector(),
            EpochLedgerVectorField::CandidateCut,
        )?;
        if recorded {
            encode_admission_slot(out, declaration.admission())?;
            if let Some(commitment) = declaration.admission_commitment() {
                out.extend(commitment.as_bytes())?;
            }
        }
        if departures {
            encode_eviction_slot(out, declaration.eviction())?;
        }
        // The adoption round rides inside its candidate entry.
        encode_round(out, adoptions, EpochLedgerVectorField::CandidateAdoptions)?;
    }
    out.extend(&(window.protocol.len() as u64).to_be_bytes())?;
    for &dot in &window.protocol {
        encode_dot(out, dot)?;
    }
    encode_round(
        out,
        &window.confirmations,
        EpochLedgerVectorField::Confirmations,
    )?;
    match &window.fixed {
        None => out.push(0x00)?,
        Some(winner) => {
            out.push(0x01)?;
            encode_dot(out, winner.address().declaration())?;
        }
    }
    out.push(u8::from(window.adopted))
}

fn encode_arrival(
    out: &mut EncodeBuffer,
    state: &SnapshotState,
    recorded: bool,
) -> Result<(), EpochLedgerEncodeError> {
    if !recorded {
        return Ok(());
    }
    let Some(round) = &state.arrival else {
        return out.push(0x00);
    };
    out.push(0x01)?;
    encode_admission(out, &round.admission)?;
    out.extend(round.commitment.as_bytes())?;
    out.extend(&round.own.to_be_bytes())?;
    out.extend(&(round.slots.len() as u64).to_be_bytes())?;
    for (&station, &endorsed) in &round.slots {
        out.extend(&station.to_be_bytes())?;
        out.push(u8::from(endorsed))?;
    }
    Ok(())
}

fn encode_departure(
    out: &mut EncodeBuffer,
    departure: Option<&Departure>,
) -> Result<(), EpochLedgerEncodeError> {
    let Some(round) = departure else {
        return out.push(0x00);
    };
    out.push(0x01)?;
    out.extend(&round.station().to_be_bytes())?;
    out.extend(&round.own().to_be_bytes())?;
    out.extend(&(round.proposals().count() as u64).to_be_bytes())?;
    for (station, proposal) in round.proposals() {
        out.extend(&station.to_be_bytes())?;
        encode_optional_u64(out, proposal)?;
    }
    encode_optional_u64(out, round.fence())?;
    encode_eviction_slot(out, round.sealed().map(RecordedEviction::from_departed))
}

fn encode_optional_u64(
    out: &mut EncodeBuffer,
    value: Option<u64>,
) -> Result<(), EpochLedgerEncodeError> {
    match value {
        None => out.push(0x00),
        Some(value) => {
            out.push(0x01)?;
            out.extend(&value.to_be_bytes())
        }
    }
}

struct EncodeBuffer {
    bytes: Vec<u8>,
}

impl EncodeBuffer {
    const fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    fn reserve(&mut self, additional_bytes: usize) -> Result<(), EpochLedgerEncodeError> {
        self.bytes.try_reserve(additional_bytes).map_err(|_| {
            EpochLedgerEncodeError::ReservationFailed {
                current_bytes: self.bytes.len(),
                additional_bytes,
            }
        })
    }

    fn push(&mut self, byte: u8) -> Result<(), EpochLedgerEncodeError> {
        self.reserve(1)?;
        self.bytes.push(byte);
        Ok(())
    }

    fn extend(&mut self, bytes: &[u8]) -> Result<(), EpochLedgerEncodeError> {
        self.reserve(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

fn encode_vector(
    out: &mut EncodeBuffer,
    vector: &VersionVector,
    field: EpochLedgerVectorField,
) -> Result<(), EpochLedgerEncodeError> {
    let frame = vector
        .to_bytes()
        .map_err(|source| EpochLedgerEncodeError::Vector { field, source })?;
    out.extend(&frame)
}

/// Encodes one optional admission slot.
fn encode_admission_slot(
    out: &mut EncodeBuffer,
    admission: Option<&Admission>,
) -> Result<(), EpochLedgerEncodeError> {
    match admission {
        None => out.push(0x00),
        Some(admission) => {
            out.push(0x01)?;
            encode_admission(out, admission)
        }
    }
}

/// Encodes one optional recorded-eviction slot.
fn encode_eviction_slot(
    out: &mut EncodeBuffer,
    eviction: Option<RecordedEviction>,
) -> Result<(), EpochLedgerEncodeError> {
    match eviction {
        None => out.push(0x00),
        Some(eviction) => {
            out.push(0x01)?;
            out.extend(&eviction.station().to_be_bytes())?;
            out.extend(&eviction.bound().to_be_bytes())
        }
    }
}

/// Encodes one admission: the base address, then the joiners ascending.
fn encode_admission(
    out: &mut EncodeBuffer,
    admission: &Admission,
) -> Result<(), EpochLedgerEncodeError> {
    out.extend(&admission.base().generation().to_be_bytes())?;
    encode_dot(out, admission.base().declaration())?;
    out.extend(&(admission.joiners().count() as u64).to_be_bytes())?;
    for joiner in admission.joiners() {
        out.extend(&joiner.to_be_bytes())?;
    }
    Ok(())
}

/// Encodes one dot.
fn encode_dot(out: &mut EncodeBuffer, dot: Dot) -> Result<(), EpochLedgerEncodeError> {
    out.extend(&dot.station().to_be_bytes())?;
    out.extend(&dot.counter().to_be_bytes())
}

/// Encodes one family-implied report round: the machine constructs
/// every round over exactly the active family (`Round::over`) and its fold
/// refuses unknown stations, so only the slots travel, in family order.
fn encode_round(
    out: &mut EncodeBuffer,
    round: &Round,
    field: EpochLedgerVectorField,
) -> Result<(), EpochLedgerEncodeError> {
    for slot in round.reports.values() {
        match slot {
            None => out.push(0x00)?,
            Some(report) => {
                out.push(0x01)?;
                encode_vector(out, report, field)?;
            }
        }
    }
    Ok(())
}
