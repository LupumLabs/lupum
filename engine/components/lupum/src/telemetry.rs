use core::fmt;

/// Exact ledger value in the declared units. Binary64 comparisons preserve
/// the sign of zero. Admission rejects infinities and NaNs.
#[derive(Clone, Copy)]
pub enum TelemetryValue {
    /// Binary64 measurement.
    F64(f64),
    /// Unsigned count or counter.
    U64(u64),
    /// Signed balance.
    I64(i64),
    /// Boolean invariant.
    Bool(bool),
}

impl PartialEq for TelemetryValue {
    fn eq(&self, other: &Self) -> bool {
        use TelemetryValue::*;
        match (*self, *other) {
            (F64(a), F64(b)) => a.to_bits() == b.to_bits(),
            (U64(a), U64(b)) => a == b,
            (I64(a), I64(b)) => a == b,
            (Bool(a), Bool(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for TelemetryValue {}

impl fmt::Debug for TelemetryValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::F64(_) => "F64(..)",
            Self::U64(_) => "U64(..)",
            Self::I64(_) => "I64(..)",
            Self::Bool(_) => "Bool(..)",
        })
    }
}
