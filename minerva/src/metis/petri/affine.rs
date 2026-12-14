//! Exact unit-velocity segments in the closed unit interval.

mod rational;

use rational::{Fraction, Positive};

/// An invalid content fraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AffineContentError {
    /// The denominator is zero.
    #[error("affine content denominator must be positive")]
    Denominator,
    /// Content exceeds one.
    #[error("affine content is outside the unit interval")]
    OutsideDomain,
}

/// An invalid elapsed-time fraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AffineDurationError {
    /// The denominator is zero.
    #[error("affine duration denominator must be positive")]
    Denominator,
    /// Zero time is not a delay occurrence.
    #[error("affine duration must be positive")]
    Zero,
}

/// A refused exact segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AffineDelayError {
    /// The trajectory would pass the upper boundary.
    #[error("affine delay leaves the unit interval")]
    OutsideDomain,
    /// The reduced endpoint does not fit the bounded rational representation.
    #[error("exact affine endpoint exceeds the rational representation")]
    Representation,
}

/// A refused raw request, preserving its validation or evolution boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AffineCheckError {
    /// Invalid source content.
    #[error(transparent)]
    Content(AffineContentError),
    /// Invalid elapsed time.
    #[error(transparent)]
    Duration(AffineDurationError),
    /// Evolution could not produce an admitted representable endpoint.
    #[error(transparent)]
    Delay(AffineDelayError),
}

/// Canonical nonnegative rational content in `[0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineContent {
    fraction: Fraction,
}

impl AffineContent {
    pub(super) const fn zero() -> Self {
        Self {
            fraction: Fraction::zero(),
        }
    }

    /// Reduces a bounded fraction after checking its domain.
    ///
    /// # Errors
    /// A zero denominator takes precedence over an out-of-domain numerator.
    pub fn new(numerator: u64, denominator: u64) -> Result<Self, AffineContentError> {
        let Some(denominator) = Positive::new(denominator) else {
            return Err(AffineContentError::Denominator);
        };
        if numerator > denominator.get() {
            return Err(AffineContentError::OutsideDomain);
        }
        Ok(Self {
            fraction: Fraction::new(numerator, denominator),
        })
    }

    /// Numerator of the reduced fraction.
    #[must_use]
    pub const fn numerator(self) -> u64 {
        self.fraction.numerator
    }

    /// Positive denominator of the reduced fraction.
    #[must_use]
    pub const fn denominator(self) -> u64 {
        self.fraction.denominator.get()
    }

    /// Checks the whole unit-velocity segment and returns its exact endpoint.
    ///
    /// Reaching one is allowed. Positive flow from one is refused. Normalization
    /// and arithmetic use fixed-width integers without allocation or floating point.
    ///
    /// # Errors
    /// Domain refusal precedes endpoint representation refusal.
    pub fn advance(self, duration: AffineDuration) -> Result<AffineSegment, AffineDelayError> {
        let content_den = u128::from(self.denominator());
        let duration_den = u128::from(duration.denominator());
        let added = u128::from(duration.numerator()) * content_den;
        let room = u128::from(self.denominator() - self.numerator()) * duration_den;
        if added > room {
            return Err(AffineDelayError::OutsideDomain);
        }
        // Admission bounds the sum by the product of the two u64 denominators.
        let numerator = u128::from(self.numerator()) * duration_den + added;
        let denominator = content_den * duration_den;
        let Some(target) = Fraction::from_wide(numerator, denominator) else {
            return Err(AffineDelayError::Representation);
        };
        Ok(AffineSegment {
            source: self,
            duration,
            target: Self { fraction: target },
        })
    }
}

/// Canonical strictly positive rational elapsed time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineDuration {
    numerator: Positive,
    denominator: Positive,
}

impl AffineDuration {
    /// Reduces a positive bounded fraction.
    ///
    /// # Errors
    /// A zero denominator takes precedence over zero duration.
    pub fn new(numerator: u64, denominator: u64) -> Result<Self, AffineDurationError> {
        let Some(denominator) = Positive::new(denominator) else {
            return Err(AffineDurationError::Denominator);
        };
        let Some(numerator) = Positive::new(numerator) else {
            return Err(AffineDurationError::Zero);
        };
        let (numerator, denominator) = numerator.reduce(denominator);
        Ok(Self {
            numerator,
            denominator,
        })
    }

    /// Positive numerator of the reduced fraction.
    #[must_use]
    pub const fn numerator(self) -> u64 {
        self.numerator.get()
    }

    /// Positive denominator of the reduced fraction.
    #[must_use]
    pub const fn denominator(self) -> u64 {
        self.denominator.get()
    }
}

/// Immutable checked segment data with its source and requested duration.
///
/// This value carries no authority to commit an execution state.
///
/// ```
/// use minerva::metis::{AffineContent, AffineSegment};
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let segment = AffineSegment::check(1, 4, 1, 2)?;
/// assert_eq!(segment.source(), AffineContent::new(1, 4)?);
/// assert_eq!(segment.target(), AffineContent::new(3, 4)?);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineSegment {
    source: AffineContent,
    duration: AffineDuration,
    target: AffineContent,
}

impl AffineSegment {
    /// Validates raw fractions and checks the complete segment.
    ///
    /// # Errors
    /// Content validation precedes duration validation, then segment admission.
    pub fn check(
        content_numerator: u64,
        content_denominator: u64,
        duration_numerator: u64,
        duration_denominator: u64,
    ) -> Result<Self, AffineCheckError> {
        let content = match AffineContent::new(content_numerator, content_denominator) {
            Ok(content) => content,
            Err(error) => return Err(AffineCheckError::Content(error)),
        };
        let duration = match AffineDuration::new(duration_numerator, duration_denominator) {
            Ok(duration) => duration,
            Err(error) => return Err(AffineCheckError::Duration(error)),
        };
        match content.advance(duration) {
            Ok(segment) => Ok(segment),
            Err(error) => Err(AffineCheckError::Delay(error)),
        }
    }

    /// Source content of this segment.
    #[must_use]
    pub const fn source(self) -> AffineContent {
        self.source
    }

    /// Requested positive elapsed time.
    #[must_use]
    pub const fn duration(self) -> AffineDuration {
        self.duration
    }

    /// Exact content at the segment endpoint.
    #[must_use]
    pub const fn target(self) -> AffineContent {
        self.target
    }
}

#[cfg(test)]
mod tests;
