use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use crate::text::{Change, Claim, DocumentId, Snapshot, TextLimits};

use super::{HistoryError, ManifestError, codec, counter};

/// One charged base, fixed station assignments and a bounded retry journal.
///
/// Provision one manifest under a fresh document generation ID before signing
/// any acceptance under that ID. All stations use this same allocation and base.
#[derive(Clone)]
pub struct Manifest {
    pub(super) base: Snapshot,
    pub(super) quotas: BTreeMap<u32, u32>,
    pub(super) limits: TextLimits,
    pub(super) operation_limit: u32,
    pub(super) encoding: Vec<u8>,
}

/// Equal manifests open the same checkpoints.
impl PartialEq for Manifest {
    fn eq(&self, other: &Self) -> bool {
        self.document() == other.document() && self.encoding == other.encoding
    }
}

impl Eq for Manifest {}

impl fmt::Debug for Manifest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Manifest")
            .field("base", &self.base)
            .field("stations", &self.quotas.len())
            .field("limits", &self.limits)
            .field("operation_limit", &self.operation_limit)
            .finish()
    }
}

impl Manifest {
    /// Maximum number of enrolled stations in a manifest.
    pub const MAX_STATIONS: usize = 65_536;

    /// Maximum number of retained local decisions per station.
    pub const MAX_OPERATIONS: u32 = 1_000_000;

    /// Allocates a new empty generation.
    ///
    /// See [`Self::new`] for bounds and errors.
    pub fn empty(
        document: DocumentId,
        quotas: BTreeMap<u32, u32>,
        limits: TextLimits,
        operation_limit: u32,
    ) -> Result<Self, ManifestError> {
        Self::new(Snapshot::empty(document), quotas, limits, operation_limit)
    }

    /// Allocates additional identity capacity above a common charged base.
    ///
    /// All base stations must be enrolled, with a zero quota allowed. The
    /// operation limit counts successful local decisions, including no-ops and
    /// deletes. Decisions are retained for this generation's lifetime.
    ///
    /// The caller supplies the complete authenticated base for this generation.
    /// # Errors
    /// Refuses invalid roster or journal sizes, uncovered base stations, an
    /// overcommitted cap, or a base that cannot be encoded.
    pub fn new(
        base: Snapshot,
        quotas: BTreeMap<u32, u32>,
        limits: TextLimits,
        operation_limit: u32,
    ) -> Result<Self, ManifestError> {
        if quotas.is_empty() || quotas.len() > Self::MAX_STATIONS {
            return Err(ManifestError::RosterSize);
        }
        if operation_limit > Self::MAX_OPERATIONS {
            return Err(ManifestError::OperationLimit);
        }
        for row in base.sequence().woven().stations() {
            if !quotas.contains_key(&row.station()) {
                return Err(ManifestError::NotEnrolled(row.station()));
            }
        }
        // The roster size bounds the sum, which can still exceed a 32-bit `usize`.
        let allocated: u64 = quotas.values().copied().map(u64::from).sum();
        let required = usize::try_from(allocated)
            .unwrap_or(usize::MAX)
            .saturating_add(base.sequence().skeleton_len());
        let limit = limits.max_retained();
        if required > limit {
            return Err(ManifestError::LimitExceeded { limit, required });
        }
        let encoding = codec::encode_manifest(&base, &quotas, limits, operation_limit)?;
        Ok(Self {
            base,
            quotas,
            limits,
            operation_limit,
            encoding,
        })
    }

    /// Returns the document that this generation is of.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.base.document()
    }

    /// Returns the limits that every station holds the text to.
    #[must_use]
    pub const fn limits(&self) -> TextLimits {
        self.limits
    }

    /// Returns how many decisions each station may journal.
    #[must_use]
    pub const fn operation_limit(&self) -> u32 {
        self.operation_limit
    }

    /// Every enrolled station and its quota, in ascending order.
    pub fn quotas(&self) -> impl ExactSizeIterator<Item = (u32, u32)> + '_ {
        self.quotas
            .iter()
            .map(|(&station, &quota)| (station, quota))
    }

    /// Returns the fixed quota for an enrolled station.
    #[must_use]
    pub fn quota(&self, station: u32) -> Option<u32> {
        self.quotas.get(&station).copied()
    }

    pub(super) fn base_counter(&self, station: u32) -> u32 {
        u32::try_from(counter(&self.base, station)).expect("manifest bounds the base prefix")
    }

    pub(super) fn ceiling(&self, station: u32) -> Option<u32> {
        self.quota(station)
            .map(|quota| self.base_counter(station) + quota)
    }

    pub(super) fn validate(&self, snapshot: &Snapshot) -> Result<(), HistoryError> {
        let rows = snapshot.sequence().woven().stations();
        self.check_quotas(
            snapshot.document(),
            rows.map(|row| (row.station(), row.high_water())),
        )?;
        for dot in self.base.sequence().woven().dots() {
            if snapshot.sequence().locus(dot) != self.base.sequence().locus(dot)
                || snapshot
                    .characters()
                    .get(&dot)
                    .is_some_and(|glyph| self.base.characters().get(&dot) != Some(glyph))
            {
                return Err(HistoryError::BaseMismatch(dot));
            }
        }
        Ok(())
    }

    /// Checks the change's own elements. The base keeps characters that the
    /// writer may since have removed, so admission cannot check those.
    pub(super) fn validate_change(&self, change: &Change) -> Result<(), HistoryError> {
        let expected = self.base.document();
        if change.document() != expected {
            return Err(HistoryError::DocumentMismatch {
                expected,
                received: change.document(),
            });
        }
        // Scan named dots directly with zero heap allocation, keeping deterministic
        // lowest-station error precedence when multiple stations violate quotas.
        let mut earliest: Option<(u32, HistoryError)> = None;
        for dot in change.named() {
            let station = dot.station();
            if earliest.as_ref().is_some_and(|&(best, _)| station >= best) {
                continue;
            }
            let violation = match self.ceiling(station) {
                None => Some(HistoryError::NotEnrolled(station)),
                Some(ceiling) if dot.counter() > u64::from(ceiling) => {
                    Some(HistoryError::QuotaExceeded { station, ceiling })
                }
                Some(_) => None,
            };
            if let Some(err) = violation {
                earliest = Some((station, err));
            }
        }
        if let Some((_, err)) = earliest {
            return Err(err);
        }
        for run in change.inserted() {
            let end = counter(&self.base, run.span.first.station());
            let based = run
                .elements(change.text())
                .take_while(|(dot, ..)| dot.counter() <= end);
            for (dot, locus, glyph) in based {
                if self.base.sequence().locus(dot) != Some(locus)
                    || glyph.is_some_and(|glyph| self.base.characters().get(&dot) != Some(&glyph))
                {
                    return Err(HistoryError::BaseMismatch(dot));
                }
            }
        }
        Ok(())
    }

    pub(super) fn validate_claim(&self, claim: &Claim) -> Result<(), HistoryError> {
        self.check_quotas(claim.document(), claim.held().iter().copied())
    }

    fn check_quotas(
        &self,
        document: DocumentId,
        frontiers: impl IntoIterator<Item = (u32, u64)>,
    ) -> Result<(), HistoryError> {
        let expected = self.base.document();
        if document != expected {
            return Err(HistoryError::DocumentMismatch {
                expected,
                received: document,
            });
        }
        for (station, end) in frontiers {
            let ceiling = self
                .ceiling(station)
                .ok_or(HistoryError::NotEnrolled(station))?;
            if end > u64::from(ceiling) {
                return Err(HistoryError::QuotaExceeded { station, ceiling });
            }
        }
        Ok(())
    }
}
