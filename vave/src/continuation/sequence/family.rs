//! Finite normalization bound to a successful producer for an admitted tail.

use super::{Journal, Prepared};
use crate::desc::{self, prepared::Receipt};
use std::fmt;
use vav::{finite, owned::sequence::Captured, sequence_family};

/// Why an admitted tail has no successful producer view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageError {
    /// This index does not name an admitted tail.
    Tail,
    /// The tail's producer has not committed a receipt.
    Missing,
    /// The producer committed a refusal or fault rather than success.
    NonSuccessful(desc::Tag),
    /// An Ok receipt lacks the resource required for a successful view.
    MissingResource,
}

impl fmt::Display for StageError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Tail => output.write_str("no admitted tail at this index"),
            Self::Missing => output.write_str("the tail's producer has not committed"),
            Self::NonSuccessful(tag) => write!(output, "the tail's producer returned {tag:?}"),
            Self::MissingResource => output.write_str("the Ok producer has no resource snapshot"),
        }
    }
}

impl std::error::Error for StageError {}

/// One indexed successful producer, borrowing its exact source and snapshot.
///
/// Tail `i` uses the receipt of invocation `i`; this view does not cover the
/// final invocation, which has no following tail. Its private fields can only
/// be obtained from a paused or stopped sequence's committed journal.
/// Historical snapshots grant no current store authority.
///
/// The journal owner cannot be consumed while its stage remains in use:
/// ```compile_fail
/// use vave::{continuation::sequence::Residual, desc::{Store, prepared::Limits}};
/// fn resume(residual: Residual<'_>, store: &mut Store, limits: Limits) {
///     let stage = residual.successful_for_tail(0).unwrap();
///     let _ = residual.resume(store, limits);
///     let _ = stage.snapshot();
/// }
/// ```
pub struct SuccessfulStage<'r> {
    source: &'r Captured,
    producer: usize,
    receipt: &'r Receipt,
    snapshot: &'r desc::State,
}

pub(super) fn successful<'r>(
    prepared: &'r Prepared,
    journal: &'r Journal,
    tail: usize,
) -> Result<SuccessfulStage<'r>, StageError> {
    if tail >= prepared.source().program().source().tails.len() {
        return Err(StageError::Tail);
    }
    let receipt = match journal.receipt(tail) {
        Some(receipt) => receipt,
        None => return Err(StageError::Missing),
    };
    if receipt.outcome().tag != desc::Tag::Ok {
        return Err(StageError::NonSuccessful(receipt.outcome().tag));
    }
    let snapshot = match &receipt.outcome().resource {
        Some(snapshot) => snapshot,
        None => return Err(StageError::MissingResource),
    };
    Ok(SuccessfulStage {
        source: prepared.source(),
        producer: tail,
        receipt,
        snapshot,
    })
}

impl<'r> SuccessfulStage<'r> {
    /// The exact prepared source and original captures of this journal.
    pub fn source(&self) -> &'r Captured {
        self.source
    }

    /// The zero-based producer invocation and following tail index.
    pub fn producer(&self) -> usize {
        self.producer
    }

    /// This occurrence's immutable successful receipt.
    pub fn receipt(&self) -> &'r Receipt {
        self.receipt
    }

    /// The retained resource in this occurrence's Ok receipt.
    pub fn snapshot(&self) -> &'r desc::State {
        self.snapshot
    }

    /// Construct complete finite-family rows from this stage's own exact source.
    ///
    /// No separately constructed family or alternate source is accepted.
    ///
    /// # Errors
    /// Preserves [`sequence_family::Family::new`]'s error precedence and returns
    /// both exact code operands on every ordinary construction refusal.
    pub fn family(
        self,
        even: finite::Code,
        odd: finite::Code,
        max_profile_entries: usize,
    ) -> Result<ReceiptFamily<'r>, sequence_family::Refusal> {
        let family = sequence_family::Family::new(self.source, even, odd, max_profile_entries)?;
        Ok(ReceiptFamily {
            family,
            producer: self.producer,
            receipt: self.receipt,
            snapshot: self.snapshot,
        })
    }
}

/// A checked family constructed from its own successful journal occurrence.
///
/// The source and journal borrows cannot escape their owners:
/// ```compile_fail
/// use vav::finite::{Budget, Code};
/// use vave::continuation::sequence::{Execution, ReceiptFamily};
/// fn escape(execution: &Execution<'_>) -> ReceiptFamily<'static> {
///     execution.successful_for_tail(0).unwrap().family(
///         Code::fin(1, Budget::MAX).unwrap(), Code::fin(1, Budget::MAX).unwrap(),
///         usize::MAX).unwrap()
/// }
/// ```
pub struct ReceiptFamily<'r> {
    family: sequence_family::Family<'r>,
    producer: usize,
    receipt: &'r Receipt,
    snapshot: &'r desc::State,
}

impl<'r> ReceiptFamily<'r> {
    /// The exact retained producer occurrence and resource snapshot.
    pub fn stage(&self) -> SuccessfulStage<'r> {
        SuccessfulStage {
            source: self.family.source(),
            producer: self.producer,
            receipt: self.receipt,
            snapshot: self.snapshot,
        }
    }

    /// The complete false and true selector rows, including unreachable tails.
    pub fn rows(&self) -> (&[bool], &[bool]) {
        self.family.rows()
    }

    /// Normalize a supplied payload using only this receipt's resource-prefix count.
    ///
    /// The count is independent of record length, journal size and current store
    /// state. This method neither executes a call nor validates an owner token.
    ///
    /// # Errors
    /// Preserves the selected finite code's ordinary shape and index refusals,
    /// including an empty fibre's index refusal.
    pub fn normalize<'f>(
        &'f self,
        value: &finite::Value,
    ) -> Result<ReceiptNormal<'f, 'r>, finite::Error> {
        let count = self.snapshot.prefix.len();
        let normal = self.family.code(count).normalize(value)?;
        Ok(ReceiptNormal {
            family: &self.family,
            receipt: self.receipt,
            producer: self.producer,
            count,
            normal,
        })
    }
}

/// Actual finite normalization retaining the family and producer occurrence.
///
/// The family cannot be replaced or dropped while this value is in use:
/// ```compile_fail
/// use vav::finite::Value;
/// use vave::continuation::sequence::{ReceiptFamily, ReceiptNormal};
/// fn escape<'r>(family: ReceiptFamily<'r>) -> ReceiptNormal<'r, 'r> {
///     family.normalize(&Value::Index(0)).unwrap()
/// }
/// ```
pub struct ReceiptNormal<'f, 'r> {
    family: &'f sequence_family::Family<'r>,
    receipt: &'r Receipt,
    producer: usize,
    count: usize,
    normal: finite::Normal,
}

impl<'f, 'r> ReceiptNormal<'f, 'r> {
    /// The exact checked family used for this normalization.
    pub fn family(&self) -> &'f sequence_family::Family<'r> {
        self.family
    }

    /// The zero-based producer invocation and following tail index.
    pub fn producer(&self) -> usize {
        self.producer
    }

    /// The exact successful journal receipt used for this normalization.
    pub fn receipt(&self) -> &'r Receipt {
        self.receipt
    }

    /// The resource-prefix count read from the retained successful snapshot.
    pub fn count(&self) -> usize {
        self.count
    }

    /// The normal form produced by the existing selected finite code.
    pub fn normal(&self) -> finite::Normal {
        self.normal
    }

    /// Decode under the same source family and snapshot-derived count.
    ///
    /// # Errors
    /// Preserves the existing finite decoder's refusal boundary.
    pub fn decode(&self) -> Result<finite::Value, finite::Error> {
        self.family.code(self.count).decode(&self.normal)
    }
}
