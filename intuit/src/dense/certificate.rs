//! Complete borrowed evidence tables, without a logical validity claim.

use super::{DenseError, DenseLayout, admit};
use crate::Limits;

/// Candidate exclusion at its table's implicit dense signature index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DenseExclusion {
    /// Raw DAG position of an explicit implication.
    pub implication: usize,
    /// Positive rank; gaps and maximal machine ranks are permitted.
    pub rank: usize,
}

/// Candidate reason at its table's implicit dense assignment index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DenseReason {
    /// The reconstructed root has the requested value.
    Conclusion,
    /// This observed world's profile violates local laws.
    InvalidLocal {
        /// Raw observed-world position.
        world: usize,
    },
    /// This immediate edge fails profile inclusion.
    Nonpersistent {
        /// Raw observed source world.
        source: usize,
        /// Raw observed target world.
        target: usize,
    },
    /// This observed world's local profile has an exclusion record.
    Excluded {
        /// Raw observed-world position.
        world: usize,
    },
}

/// Complete immutable tables with valid rank and coordinate representations.
///
/// Admission establishes no exclusion, case-reason validity, or realizability.
/// `None` means only that the row has no exclusion record.
///
/// ```compile_fail
/// use intuit::{DenseExclusion, DenseLayout, DenseReason, Limits};
/// fn overwrite(layout: DenseLayout<'_, '_, '_>, exclusions: &mut [Option<DenseExclusion>],
///     reasons: &[DenseReason], limits: Limits) {
///     let certificate = layout.certificate(exclusions, reasons, limits).unwrap();
///     exclusions[0] = None;
///     let _ = certificate.exclusions();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseCertificate<'r, 'm, 'f, 'p> {
    layout: DenseLayout<'r, 'm, 'f>,
    exclusions: &'p [Option<DenseExclusion>],
    reasons: &'p [DenseReason],
    admission_work: usize,
}

impl<'r, 'm, 'f> DenseLayout<'r, 'm, 'f> {
    /// Admit complete dense certificate tables without allocation or mutation.
    ///
    /// Table positions supply the existing signature and assignment numbering.
    /// Every present exclusion must name an explicit implication and a positive
    /// rank, including rows that violate local laws. Every reason's worlds must
    /// belong to the complete observation; reachability and exhaustion do not
    /// restrict structural admission.
    ///
    /// Input and per-table cell limits precede exact length checks. Exclusions
    /// precede reasons, with one shared allowance charging each row before its
    /// checks. `None` and `Conclusion` rows cost one unit each. Logical checking
    /// has a separate work envelope; admission grants no logical receipt.
    ///
    /// # Errors
    /// Rejects incorrect lengths, zero ranks, non-implication positions, or
    /// out-of-range worlds. Refuses insufficient input limits or admission work.
    pub fn certificate<'p>(
        self,
        exclusions: &'p [Option<DenseExclusion>],
        reasons: &'p [DenseReason],
        limits: Limits,
    ) -> Result<DenseCertificate<'r, 'm, 'f, 'p>, DenseError> {
        let remaining = admit::certificate(self, exclusions, reasons, limits)?;
        Ok(DenseCertificate {
            layout: self,
            exclusions,
            reasons,
            admission_work: limits.work - remaining.remaining,
        })
    }
}

impl<'r, 'm, 'f, 'p> DenseCertificate<'r, 'm, 'f, 'p> {
    /// The exact admitted subject and finite-space dimensions.
    #[must_use]
    pub const fn layout(&self) -> DenseLayout<'r, 'm, 'f> {
        self.layout
    }

    /// One structurally valid optional record per dense signature.
    #[must_use]
    pub const fn exclusions(&self) -> &'p [Option<DenseExclusion>] {
        self.exclusions
    }

    /// One structurally valid reason per dense boundary assignment.
    #[must_use]
    pub const fn reasons(&self) -> &'p [DenseReason] {
        self.reasons
    }

    /// Charged exclusion and reason rows, excluding sizing and logical checking.
    #[must_use]
    pub const fn admission_work(&self) -> usize {
        self.admission_work
    }
}
