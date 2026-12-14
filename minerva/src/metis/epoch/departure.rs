//! Recorded-profile custody of the departure round.

use thiserror::Error;

use crate::metis::{Departed, Departure, DepartureRefusal, DotSet, Vouched};

use super::{EpochAddress, EpochProfile, Epochs};

/// Failure to operate the recorded profile's machine-held departure round.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EpochDepartureError {
    /// Departure custody exists only in the recorded profile.
    #[error("machine-held departure requires the recorded epoch profile")]
    CrashOnlyProfile,
    /// A window freezes its membership and substitution inputs until seal.
    #[error("departure deferred while epoch window {open:?} is open")]
    WindowOpen {
        /// The fixed winner or first provisional candidate.
        open: EpochAddress,
    },
    /// Another departure round already owns the machine slot.
    #[error("departure round for station {held} already open")]
    RoundOpen {
        /// The evictee named by the held round.
        held: u32,
    },
    /// The requested operation has no machine-held round.
    #[error("no departure round is open")]
    NoRound,
    /// The evictee is not in the current active family.
    #[error("departure station {station} is not active")]
    InactiveStation {
        /// The requested evictee.
        station: u32,
    },
    /// Defensive refusal for an impossible open window without candidates.
    #[error("open epoch window has no candidate")]
    EmptyWindow,
    /// The underlying departure mechanism refused visible evidence.
    #[error(transparent)]
    Departure(#[from] DepartureRefusal),
}

impl Epochs {
    /// Opens the recorded profile's durable departure round.
    ///
    /// The round ranges over the current active family minus `station`.
    /// Opening during a lifecycle window refuses, so a window's substitution
    /// inputs cannot change after candidate entry.
    ///
    /// # Errors
    ///
    /// Refuses the crash-only profile, an open window or other departure,
    /// an inactive evictee, or an invalid survivor family.
    pub fn open_departure(&mut self, station: u32, own: u32) -> Result<(), EpochDepartureError> {
        if self.profile.kind() != EpochProfile::Recorded {
            return Err(EpochDepartureError::CrashOnlyProfile);
        }
        if let Some(window) = &self.window {
            let Some(open) = window
                .fixed
                .as_ref()
                .map(super::LatchedWinner::address)
                .or_else(|| window.candidates.keys().next().copied())
            else {
                return Err(EpochDepartureError::EmptyWindow);
            };
            return Err(EpochDepartureError::WindowOpen { open });
        }
        if !self.family.contains(&station) {
            return Err(EpochDepartureError::InactiveStation { station });
        }
        if let Some(held) = &self.departure {
            if held.station() == station && held.own() == own {
                return Ok(());
            }
            return Err(EpochDepartureError::RoundOpen {
                held: held.station(),
            });
        }
        let survivors = self
            .family
            .iter()
            .copied()
            .filter(|&member| member != station);
        self.departure = Some(Departure::opened(station, own, survivors)?);
        Ok(())
    }

    /// Proposes and fences this replica's durable departure round.
    ///
    /// # Errors
    ///
    /// Refuses when no round exists or the underlying departure evidence is
    /// ragged, successor-held, or fence-breaking.
    pub fn propose_departure(
        &mut self,
        held: &DotSet,
        successor: &DotSet,
    ) -> Result<u64, EpochDepartureError> {
        self.departure
            .as_mut()
            .ok_or(EpochDepartureError::NoRound)?
            .propose(held, successor)
            .map_err(Into::into)
    }

    /// Reinstates this machine's durable proposal during journal replay.
    ///
    /// The caller supplies the exact value fenced before the original report
    /// left. Recomputing it from restored holdings could lower a promise peers
    /// already priced.
    ///
    /// # Errors
    ///
    /// Refuses when no round exists or the underlying departure rejects the
    /// replayed value.
    pub fn reinstate_departure(&mut self, prefix: u64) -> Result<(), EpochDepartureError> {
        self.departure
            .as_mut()
            .ok_or(EpochDepartureError::NoRound)?
            .reinstate(prefix)
            .map_err(Into::into)
    }

    /// Folds one attributed survivor proposal into the durable round.
    /// Reports after seal absorb without changing the durable witness.
    ///
    /// # Errors
    ///
    /// Refuses when no round exists or the report is unknown or impersonated.
    pub fn fold_departure(&mut self, report: &Vouched<u64>) -> Result<(), EpochDepartureError> {
        let departure = self
            .departure
            .as_mut()
            .ok_or(EpochDepartureError::NoRound)?;
        departure.validate_reporter(report.by())?;
        if departure.sealed().is_some() {
            return Ok(());
        }
        departure.fold(report).map_err(Into::into)
    }

    /// Seals the durable round once every survivor has proposed.
    pub fn try_seal_departure(&mut self) -> Option<&Departed> {
        self.departure.as_mut()?.try_seal()
    }

    /// The machine-held departure round, if one is open or sealed.
    #[must_use]
    pub const fn departure(&self) -> Option<&Departure> {
        self.departure.as_ref()
    }
}
