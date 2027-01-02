//! Fixed-size checks for one provisional verdict.

use super::TelemetryValue;
use core::{cmp::Ordering, fmt};

/// One bit per check, in registration order.
pub const MAX_GATES: usize = u64::BITS as usize;

/// Numeric comparisons require matching types and finite measurements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
#[repr(u8)]
pub enum GateOp {
    /// Strict upper bound.
    Less = 0,
    /// Inclusive upper bound.
    AtMost = 1,
    /// Numeric equality, also permitted for booleans. Signed zeros compare
    /// equal here. The evidence and transcript preserve their distinct bits.
    Equal = 2,
    /// Inclusive lower bound.
    AtLeast = 3,
    /// Strict lower bound.
    Greater = 4,
}

impl GateOp {
    fn compare(self, measured: TelemetryValue, threshold: TelemetryValue) -> Option<bool> {
        use TelemetryValue::*;
        let order = match (measured, threshold) {
            (U64(a), U64(b)) => a.cmp(&b),
            (I64(a), I64(b)) => a.cmp(&b),
            (F64(a), F64(b)) if a.is_finite() && b.is_finite() => a.partial_cmp(&b)?,
            (Bool(a), Bool(b)) if self == Self::Equal => a.cmp(&b),
            _ => return None,
        };
        Some(match self {
            Self::Less => order == Ordering::Less,
            Self::AtMost => order != Ordering::Greater,
            Self::Equal => order == Ordering::Equal,
            Self::AtLeast => order != Ordering::Less,
            Self::Greater => order == Ordering::Greater,
        })
    }
}

/// One observed measurement and its derived result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateCheck {
    /// Unique static identifier within a verdict.
    pub id: &'static str,
    /// Comparison in measurement-to-threshold order.
    pub op: GateOp,
    /// Actual observation.
    pub measured: TelemetryValue,
    /// Required value.
    pub threshold: TelemetryValue,
    /// A failed hard check forbids an overall pass.
    pub hard: bool,
    /// Derived comparison result.
    pub passed: bool,
}

/// An invalid rubric prevents publication even if the verifier ignores the error.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum GateError {
    /// More checks than bits in the transcript mask.
    Full,
    /// Empty, oversized, invalid or duplicate identifier.
    Id,
    /// Mismatched types, unsupported operator or non-finite value.
    Measurement,
    /// A passed verdict contradicted a failed hard check.
    Inconsistent,
}

impl fmt::Display for GateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Full => "rubric full",
            Self::Id => "invalid gate identifier",
            Self::Measurement => "incomparable gate measurements",
            Self::Inconsistent => "passed verdict contradicts hard gate",
        })
    }
}

impl core::error::Error for GateError {}

pub(super) struct Checks {
    records: [GateCheck; MAX_GATES],
    len: usize,
    pub(super) passed: u64,
    pub(super) failed_hard: u64,
    pub(super) fault: Option<GateError>,
}

impl Checks {
    pub(super) fn new() -> Self {
        let empty = GateCheck {
            id: "",
            op: GateOp::Equal,
            measured: TelemetryValue::Bool(false),
            threshold: TelemetryValue::Bool(false),
            hard: false,
            passed: false,
        };
        Self {
            records: [empty; MAX_GATES],
            len: 0,
            passed: 0,
            failed_hard: 0,
            fault: None,
        }
    }

    pub(super) fn records(&self) -> &[GateCheck] {
        &self.records[..self.len]
    }
}

/// A verifier's bounded output sink. Checks publish together with the verdict.
pub struct Rubric<'a>(pub(super) &'a mut Checks);

impl Rubric<'_> {
    /// Record a comparison and return its result. IDs must be unique ASCII
    /// graphic strings of 1 to 64 bytes. Invalid input poisons this attempt.
    pub fn check(
        &mut self,
        id: &'static str,
        op: GateOp,
        measured: TelemetryValue,
        threshold: TelemetryValue,
        hard: bool,
    ) -> Result<bool, GateError> {
        let checks = &mut *self.0;
        if let Some(error) = checks.fault {
            return Err(error);
        }
        if checks.len == MAX_GATES {
            return Err(*checks.fault.insert(GateError::Full));
        }
        if id.is_empty()
            || id.len() > 64
            || !id.bytes().all(|b| b.is_ascii_graphic())
            || checks.records().iter().any(|check| check.id == id)
        {
            return Err(*checks.fault.insert(GateError::Id));
        }
        let Some(passed) = op.compare(measured, threshold) else {
            return Err(*checks.fault.insert(GateError::Measurement));
        };
        let bit = 1u64 << checks.len;
        if passed {
            checks.passed |= bit;
        } else if hard {
            checks.failed_hard |= bit;
        }
        checks.records[checks.len] = GateCheck {
            id,
            op,
            measured,
            threshold,
            hard,
            passed,
        };
        checks.len += 1;
        Ok(passed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use TelemetryValue::*;

    #[test]
    fn last_bit_is_usable_and_overflow_is_sticky() {
        let mut checks = Checks::new();
        let mut rubric = Rubric(&mut checks);
        for id in [
            "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15",
            "16", "17", "18", "19", "20", "21", "22", "23", "24", "25", "26", "27", "28", "29",
            "30", "31", "32", "33", "34", "35", "36", "37", "38", "39", "40", "41", "42", "43",
            "44", "45", "46", "47", "48", "49", "50", "51", "52", "53", "54", "55", "56", "57",
            "58", "59", "60", "61", "62", "63",
        ] {
            assert_eq!(
                rubric.check(id, GateOp::AtLeast, U64(u64::MAX), U64(u64::MAX), true),
                Ok(true)
            );
        }
        for id in ["overflow", "0"] {
            assert_eq!(
                rubric.check(id, GateOp::Equal, Bool(true), Bool(true), false),
                Err(GateError::Full)
            );
        }
        assert_eq!(checks.passed, u64::MAX);
        assert_eq!(checks.failed_hard, 0);
        assert_eq!(checks.records().len(), MAX_GATES);
    }

    #[test]
    fn numeric_equality_accepts_signed_zero_without_normalizing_the_evidence() {
        let mut checks = Checks::new();
        assert_eq!(
            Rubric(&mut checks).check("zero", GateOp::Equal, F64(-0.0), F64(0.0), true),
            Ok(true)
        );
        let record = checks.records()[0];
        assert_ne!(record.measured, record.threshold);
        assert_eq!(record.measured, F64(-0.0));
    }

    #[test]
    fn invalid_measurements_and_labels_poison_even_soft_checks() {
        for (op, a, b) in [
            (GateOp::Less, Bool(false), Bool(true)),
            (GateOp::AtLeast, F64(f64::NAN), F64(1.0)),
            (GateOp::Equal, F64(0.0), F64(f64::INFINITY)),
            (GateOp::Greater, F64(0.0), I64(-2)),
        ] {
            let mut checks = Checks::new();
            let mut rubric = Rubric(&mut checks);
            assert_eq!(
                rubric.check("value", op, a, b, false),
                Err(GateError::Measurement)
            );
            assert_eq!(
                rubric.check("ok", GateOp::Equal, U64(0), U64(0), true),
                Err(GateError::Measurement)
            );
        }
        for id in [
            "",
            "new\nline",
            "01234567890123456789012345678901234567890123456789012345678901234",
        ] {
            let mut checks = Checks::new();
            assert_eq!(
                Rubric(&mut checks).check(id, GateOp::Less, I64(-2), I64(-1), false),
                Err(GateError::Id)
            );
        }
    }
}
