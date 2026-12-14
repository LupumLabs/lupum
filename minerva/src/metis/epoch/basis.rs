use super::{EpochAddress, SealedEpoch};
use crate::metis::{Cut, DotSet};

/// A plane's opening frontier bound to the exact seal that produced it.
///
/// Local evidence comes from [`EpochConsignment::basis`](super::EpochConsignment::basis).
/// Restored evidence requires the explicit caller authority of [`Self::vouch`].
/// A sealed join alone is insufficient: it describes the preceding plane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochBasis {
    record: Option<SealedEpoch>,
    opening: Cut,
}

impl EpochBasis {
    /// The empty founding plane, before any seal exists.
    #[must_use]
    pub const fn founding() -> Self {
        Self {
            record: None,
            opening: Cut::bottom(),
        }
    }

    /// Asserts that `base` is the opening context consigned from `record`.
    ///
    /// This is a restore trust boundary, not a consignment check. The caller
    /// must authenticate the exact record and restored document base together.
    /// Peer snapshot decoding or address equality alone does not discharge that
    /// obligation. Like [`super::Consigned::vouch`], this constructor makes every
    /// source of unearned local authority auditable.
    ///
    /// # Errors
    ///
    /// Refuses a context exceeding the sealed join: refoundation cannot add
    /// station dots. Passing this check does not authenticate the supplied base.
    pub fn vouch(record: SealedEpoch, base: &DotSet) -> Result<Self, EpochBasisError> {
        for (station, opening) in &base.high_water() {
            let sealed = record.sealed_join().get(station);
            if opening > sealed {
                return Err(EpochBasisError {
                    station,
                    opening,
                    sealed,
                });
            }
        }
        Ok(Self::accepted(record, base))
    }

    pub(super) fn accepted(record: SealedEpoch, base: &DotSet) -> Self {
        Self {
            record: Some(record),
            opening: Cut::from_witnessed(base.floor()),
        }
    }

    /// The predecessor's address, absent only for the founding plane.
    #[must_use]
    pub fn predecessor(&self) -> Option<EpochAddress> {
        self.record.as_ref().map(SealedEpoch::declaration)
    }

    /// The current plane's opening frontier.
    #[must_use]
    pub const fn opening(&self) -> &Cut {
        &self.opening
    }

    pub(super) fn binds(&self, record: Option<&SealedEpoch>) -> bool {
        self.record.as_ref() == record
    }
}

/// A restored context claims dots that its predecessor could not have consigned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("epoch basis station {station} reaches {opening}, beyond sealed bound {sealed}")]
pub struct EpochBasisError {
    /// The offending station, possibly outside the sealed join's support.
    pub station: u32,
    /// The restored context's highest counter, including exceptions.
    pub opening: u64,
    /// The preceding plane's sealed bound.
    pub sealed: u64,
}
