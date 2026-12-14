//! Canonical persistence for the epoch lifecycle record.

extern crate alloc;

pub(super) mod decode;
mod encode;
mod error;
mod format;
mod state;

use alloc::collections::BTreeSet;
use core::num::NonZeroUsize;

pub use error::{
    EpochLedgerCollection, EpochLedgerDecodeBudget, EpochLedgerDecodeError, EpochLedgerEncodeError,
    EpochLedgerRehydrateError, EpochLedgerVectorField,
};
use state::SnapshotState;

use super::{CandidateContentCommitment, Declaration, EpochProfile, Epochs, ProfileState};

/// An inert, validated record of an [`Epochs`] lifecycle machine.
///
/// Decoding bytes yields this record, never an `Epochs`, an
/// [`Adopted`](crate::metis::Adopted), or a
/// [`SealedEpoch`](crate::metis::SealedEpoch). This distinction is the trust
/// boundary: peer bytes are evidence a caller may compare or retain, while
/// only an explicit [`Epochs`] rehydration door installs a trusted local
/// checkpoint into a new machine. The type is opaque so decoded state cannot be edited
/// into a stronger claim before that compatibility check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochLedgerSnapshot {
    state: SnapshotState,
}

impl EpochLedgerSnapshot {
    /// The next window's lineage generation.
    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.state.generation.get()
    }

    /// The checkpointed generation's roster, admissions included, in
    /// ascending order.
    pub fn roster(&self) -> impl Iterator<Item = u32> + '_ {
        self.state.roster.iter().copied()
    }

    /// The checkpointed generation's active family, in ascending order.
    pub fn family(&self) -> impl Iterator<Item = u32> + '_ {
        self.state.family.iter().copied()
    }

    /// The retained-recognizer horizon recorded by the checkpoint.
    #[must_use]
    pub const fn horizon(&self) -> u64 {
        self.state.horizon
    }

    /// The immutable lifecycle profile persisted by the checkpoint.
    #[must_use]
    pub const fn profile(&self) -> EpochProfile {
        self.state.profile
    }

    /// Whether the checkpoint preserves an open lifecycle window.
    #[must_use]
    pub const fn has_open_window(&self) -> bool {
        self.state.window.is_some()
    }

    /// Number of retained sealed recognizers.
    #[must_use]
    pub const fn sealed_len(&self) -> usize {
        self.state.lineage.len()
    }

    /// Number of candidates in the open window, or zero when closed.
    #[must_use]
    pub fn candidate_len(&self) -> usize {
        self.state
            .window
            .as_ref()
            .map_or(0, |window| window.candidates.len())
    }
}

impl Epochs {
    /// Captures this machine's complete lifecycle state as an inert snapshot.
    ///
    /// In-flight confirmation and adoption reports ride whole. They are
    /// idempotent receipts whose loss is repairable, but retaining them makes a
    /// clean restart exact and bounded by the same roster and candidate limits
    /// as the live machine. The affine [`Adopted`](crate::metis::Adopted)
    /// witness does not ride. The bit remains checkpoint evidence, but
    /// recorded rehydration clears it so the local departure owner must
    /// re-earn authority through [`adopt_recorded`](Self::adopt_recorded).
    /// Crash-only rehydration restores it because that profile has no
    /// station-owned departure fence.
    #[must_use]
    pub fn snapshot(&self) -> EpochLedgerSnapshot {
        EpochLedgerSnapshot {
            state: SnapshotState::from_epochs(self),
        }
    }

    /// Rehydrates a crash-only lifecycle machine from a trusted local snapshot.
    ///
    /// `roster` and `horizon` are the caller's current configuration, not
    /// values silently accepted from storage. Both must match the checkpoint
    /// exactly before any state is installed. Ordinary peer bytes should stay
    /// an [`EpochLedgerSnapshot`] and enter the live machine only through its
    /// report doors; this constructor is the explicit local-checkpoint trust
    /// decision.
    ///
    /// # Errors
    ///
    /// [`EpochLedgerRehydrateError::RosterMismatch`] or
    /// [`EpochLedgerRehydrateError::HorizonMismatch`] when the current
    /// configuration differs from the checkpoint. The snapshot remains
    /// available to the caller on refusal.
    pub fn rehydrate_crash_only(
        snapshot: &EpochLedgerSnapshot,
        roster: impl IntoIterator<Item = u32>,
        horizon: NonZeroUsize,
    ) -> Result<Self, EpochLedgerRehydrateError> {
        let roster = roster.into_iter().collect();
        if snapshot.state.profile != EpochProfile::CrashOnly {
            return Err(EpochLedgerRehydrateError::ProfileMismatch {
                checkpoint: snapshot.state.profile,
                configured: EpochProfile::CrashOnly,
            });
        }
        Self::rehydrate_checked(snapshot, &roster, horizon, ProfileState::CrashOnly)
    }

    /// Rehydrates a recorded-profile machine and rebinds every open
    /// candidate to its carrier-owned content commitment.
    ///
    /// Candidate commitments are intentionally not Minerva checkpoint bytes:
    /// their authenticated preimage includes carrier configuration and
    /// lineage scope. `bind` must recompute them from that verified external
    /// ground. It runs before any live machine is returned. An open window's
    /// local adoption authority is cleared; the recovering departure owner
    /// must call [`adopt_recorded`](Self::adopt_recorded) again against current
    /// stability evidence before the window can seal.
    ///
    /// # Errors
    ///
    /// Refuses a roster or horizon mismatch before installing state.
    pub fn rehydrate_recorded(
        snapshot: &EpochLedgerSnapshot,
        roster: impl IntoIterator<Item = u32>,
        horizon: NonZeroUsize,
        mut bind: impl FnMut(&Declaration) -> CandidateContentCommitment,
    ) -> Result<Self, EpochLedgerRehydrateError> {
        if snapshot.state.profile != EpochProfile::Recorded {
            return Err(EpochLedgerRehydrateError::ProfileMismatch {
                checkpoint: snapshot.state.profile,
                configured: EpochProfile::Recorded,
            });
        }
        let roster = roster.into_iter().collect();
        Self::validate_rehydrate_configuration(snapshot, &roster, horizon)?;
        let mut candidates = alloc::collections::BTreeMap::new();
        if let Some(window) = &snapshot.state.window {
            for declaration in window.candidates.values() {
                let _ = candidates.insert(declaration.address(), bind(declaration));
            }
        }
        Self::rehydrate_checked(
            snapshot,
            &roster,
            horizon,
            ProfileState::Recorded { candidates },
        )
    }

    // Concrete core shared by the public iterator boundary and extraction.
    pub(super) fn rehydrate_checked(
        snapshot: &EpochLedgerSnapshot,
        roster: &BTreeSet<u32>,
        horizon: NonZeroUsize,
        profile: ProfileState,
    ) -> Result<Self, EpochLedgerRehydrateError> {
        Self::validate_rehydrate_configuration(snapshot, roster, horizon)?;
        let recorded = match profile {
            ProfileState::CrashOnly => false,
            ProfileState::Recorded { .. } => true,
        };
        let mut epochs = snapshot.state.to_epochs(horizon, profile);
        if recorded && let Some(window) = &mut epochs.window {
            window.adopted = false;
        }
        Ok(epochs)
    }

    fn validate_rehydrate_configuration(
        snapshot: &EpochLedgerSnapshot,
        roster: &BTreeSet<u32>,
        horizon: NonZeroUsize,
    ) -> Result<(), EpochLedgerRehydrateError> {
        if roster != &snapshot.state.roster {
            return Err(EpochLedgerRehydrateError::RosterMismatch);
        }
        let configured = u64::try_from(horizon.get()).unwrap_or(u64::MAX);
        if configured != snapshot.state.horizon {
            return Err(EpochLedgerRehydrateError::HorizonMismatch {
                checkpoint: snapshot.state.horizon,
                configured,
            });
        }
        Ok(())
    }
}
