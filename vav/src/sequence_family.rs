//! Checked finite families over one complete captured sequence source.
//!
//! The retained witness and count are caller-supplied data. Their interpretation
//! as an actual successful resource observation remains a consumer premise.
//! Complete selector rows determine whether the two finite widths may differ.
//! Profile entry limits bound the two logical rows, not allocator behavior.

use crate::{finite, owned::sequence::Captured};
use core::fmt;

/// A resource or cardinality refusal before a family is returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Twice the complete tail count does not fit the machine count.
    ProfileOverflow,
    /// The two complete rows exceed the caller's entry allowance.
    ProfileEntries {
        /// Entries required by both rows together.
        required: usize,
        /// Entries permitted by this construction.
        limit: usize,
    },
    /// Indistinguishable complete rows have incompatible finite widths.
    IncompatibleWidths {
        /// Width selected by an even supplied count.
        even: usize,
        /// Width selected by an odd supplied count.
        odd: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProfileOverflow => output.write_str("complete profile entry count overflows"),
            Self::ProfileEntries { required, limit } => {
                write!(
                    output,
                    "profile requires {required} entries, limit is {limit}"
                )
            }
            Self::IncompatibleWidths { even, odd } => {
                write!(output, "collapsed profile has widths {even} and {odd}")
            }
        }
    }
}

impl core::error::Error for Error {}

fn entry_count(tails: usize, limit: usize) -> Result<usize, Error> {
    let required = match tails.checked_mul(2) {
        Some(required) => required,
        None => return Err(Error::ProfileOverflow),
    };
    if required > limit {
        Err(Error::ProfileEntries { required, limit })
    } else {
        Ok(required)
    }
}

fn row(source: &Captured, readout: bool) -> Vec<bool> {
    let count = source.program().source().tails.len();
    let mut bits = Vec::with_capacity(count);
    let mut index = 0;
    while index < count {
        // The exact source tail count establishes that this view exists.
        let tail = source.tail(index).unwrap();
        bits.push(tail.select(&(), readout));
        index += 1;
    }
    bits
}

fn same_rows(even: &[bool], odd: &[bool]) -> bool {
    if even.len() != odd.len() {
        return false;
    }
    let mut index = 0;
    while index < even.len() {
        if even[index] != odd[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// A construction refusal retaining the exact two submitted code operands.
#[derive(Debug)]
pub struct Refusal {
    error: Error,
    even: finite::Code,
    odd: finite::Code,
}

impl Refusal {
    /// The resource or incompatible-width error.
    pub fn error(&self) -> Error {
        self.error
    }

    /// Recover the original codes in even-then-odd order.
    pub fn into_parts(self) -> (Error, finite::Code, finite::Code) {
        (self.error, self.even, self.odd)
    }
}

/// Two checked finite fibres bound to the exact source and complete selector rows.
///
/// Equal complete rows require equal widths, including when both rows are empty.
/// Distinct rows permit different widths. Neither case establishes resource
/// ownership or the successful execution of a source invocation.
///
/// The source borrow cannot escape its owner:
/// ```compile_fail
/// use vav::{finite::{Budget, Code}, owned::sequence::Captured, sequence_family::Family};
/// fn escape(source: &Captured) -> Family<'static> {
///     Family::new(source, Code::fin(1, Budget::MAX).unwrap(),
///         Code::fin(1, Budget::MAX).unwrap(), usize::MAX).unwrap()
/// }
/// ```
pub struct Family<'s> {
    source: &'s Captured,
    even: finite::Code,
    odd: finite::Code,
    even_row: Vec<bool>,
    odd_row: Vec<bool>,
    collapsed: bool,
}

impl<'s> Family<'s> {
    /// Check the complete profile allowance before allocating either row.
    ///
    /// Every submitted tail is selected at false, then every tail at true,
    /// using the source's original captures. Empty rows collapse and require
    /// equal widths even when the entry allowance is zero.
    /// The allowance counts stored Boolean entries, separately from the codes'
    /// construction budgets and runtime limits. Physical allocation retains
    /// the allocator's nonreturn boundary.
    ///
    /// # Errors
    /// Entry arithmetic and allowance refusals precede incompatible widths.
    /// Both original code operands are retained on every ordinary refusal.
    pub fn new(
        source: &'s Captured,
        even: finite::Code,
        odd: finite::Code,
        max_profile_entries: usize,
    ) -> Result<Self, Refusal> {
        if let Err(error) = entry_count(source.program().source().tails.len(), max_profile_entries)
        {
            return Err(Refusal { error, even, odd });
        }
        let even_row = row(source, false);
        let odd_row = row(source, true);
        let collapsed = same_rows(&even_row, &odd_row);
        if collapsed && even.width() != odd.width() {
            return Err(Refusal {
                error: Error::IncompatibleWidths {
                    even: even.width(),
                    odd: odd.width(),
                },
                even,
                odd,
            });
        }
        Ok(Self {
            source,
            even,
            odd,
            even_row,
            odd_row,
            collapsed,
        })
    }

    /// The exact retained source, including original captures and unreachable tails.
    pub fn source(&self) -> &'s Captured {
        self.source
    }

    /// The complete false row followed by the complete true row.
    pub fn rows(&self) -> (&[bool], &[bool]) {
        (&self.even_row, &self.odd_row)
    }

    /// Whether the two complete rows are equal.
    pub fn collapsed(&self) -> bool {
        self.collapsed
    }

    /// The finite code selected by a supplied count's parity.
    ///
    /// Even counts select the even code and odd counts select the odd code.
    /// This read-only selection establishes no actual receipt interpretation.
    pub fn code(&self, count: usize) -> &finite::Code {
        if count.is_multiple_of(2) {
            &self.even
        } else {
            &self.odd
        }
    }

    /// Normalize a supplied value under the code selected by its supplied count.
    ///
    /// The returned object retains the family and witness borrows. The caller
    /// must establish any actual-receipt interpretation of the witness/count.
    /// No supplied normal form is admitted through this interface.
    ///
    /// # Errors
    /// Returns the selected code's ordinary shape or index refusal.
    pub fn normalize<'f, W>(
        &'f self,
        witness: &'f W,
        count: usize,
        value: &finite::Value,
    ) -> Result<BoundNormal<'f, 's, W>, finite::Error>
    where
        's: 'f,
    {
        let normal = self.code(count).normalize(value)?;
        Ok(BoundNormal {
            family: self,
            witness,
            count,
            normal,
        })
    }
}

/// An actual selected normalization, retaining its source family and witness.
///
/// The family borrow cannot escape its owner:
/// ```compile_fail
/// use vav::{finite::{Budget, Code, Value}, owned::sequence::Captured};
/// use vav::sequence_family::{BoundNormal, Family};
/// fn escape<'s>(source: &'s Captured) -> BoundNormal<'s, 's, ()> {
///     let family = Family::new(source, Code::fin(1, Budget::MAX).unwrap(),
///         Code::fin(1, Budget::MAX).unwrap(), usize::MAX).unwrap();
///     family.normalize(&(), 0, &Value::Index(0)).unwrap()
/// }
/// ```
/// The supplied witness borrow also remains live:
/// ```compile_fail
/// use vav::{finite::Value, sequence_family::Family};
/// fn escape<'f, 's>(family: &'f Family<'s>) {
///     let bound;
///     {
///         let witness = String::from("actual observation");
///         bound = family.normalize(&witness, 0, &Value::Index(0)).unwrap();
///     }
///     let _ = bound.witness();
/// }
/// ```
pub struct BoundNormal<'f, 's, W> {
    family: &'f Family<'s>,
    witness: &'f W,
    count: usize,
    normal: finite::Normal,
}

impl<'f, 's, W> BoundNormal<'f, 's, W> {
    /// The exact family whose selected code produced the normal form.
    pub fn family(&self) -> &'f Family<'s> {
        self.family
    }

    /// The exact source retained by the family.
    pub fn source(&self) -> &'s Captured {
        self.family.source()
    }

    /// The exact caller-supplied witness.
    pub fn witness(&self) -> &'f W {
        self.witness
    }

    /// The exact caller-supplied count, without reinterpretation.
    pub fn count(&self) -> usize {
        self.count
    }

    /// The actual normal form returned by the count-selected code.
    pub fn normal(&self) -> finite::Normal {
        self.normal
    }

    /// Decode under the same family and supplied count used by normalization.
    ///
    /// # Errors
    /// Preserves the underlying decoder's ordinary error boundary. No other
    /// count or supplied normal form can be substituted at this boundary.
    pub fn decode(&self) -> Result<finite::Value, finite::Error> {
        self.family.code(self.count).decode(&self.normal)
    }
}

#[cfg(test)]
mod tests {
    use super::{Error, entry_count};

    #[test]
    fn complete_entry_count_overflow_precedes_allowance() {
        assert_eq!(entry_count(usize::MAX, 0), Err(Error::ProfileOverflow));
        assert_eq!(
            entry_count(usize::MAX / 2 + 1, usize::MAX),
            Err(Error::ProfileOverflow)
        );
        assert_eq!(entry_count(usize::MAX / 2, usize::MAX), Ok(usize::MAX - 1));
        assert_eq!(entry_count(0, 0), Ok(0));
        assert_eq!(
            entry_count(1, 0),
            Err(Error::ProfileEntries {
                required: 2,
                limit: 0
            })
        );
    }
}
