use super::*;
use proptest::prelude::*;

fn binary_gcd(mut left: u128, mut right: u128) -> u128 {
    if left == 0 {
        return right;
    }
    let shift = (left | right).trailing_zeros();
    left >>= left.trailing_zeros();
    loop {
        right >>= right.trailing_zeros();
        if left > right {
            core::mem::swap(&mut left, &mut right);
        }
        right -= left;
        if right == 0 {
            return left << shift;
        }
    }
}

fn reference(n: u64, d: u64, p: u64, q: u64) -> Result<(u64, u64), AffineCheckError> {
    if d == 0 {
        return Err(AffineCheckError::Content(AffineContentError::Denominator));
    }
    if n > d {
        return Err(AffineCheckError::Content(AffineContentError::OutsideDomain));
    }
    if q == 0 {
        return Err(AffineCheckError::Duration(AffineDurationError::Denominator));
    }
    if p == 0 {
        return Err(AffineCheckError::Duration(AffineDurationError::Zero));
    }
    let denominator = u128::from(d) * u128::from(q);
    let sum = (u128::from(n) * u128::from(q)).checked_add(u128::from(p) * u128::from(d));
    let Some(numerator) = sum.filter(|sum| *sum <= denominator) else {
        return Err(AffineCheckError::Delay(AffineDelayError::OutsideDomain));
    };
    let common = binary_gcd(numerator, denominator);
    let numerator = u64::try_from(numerator / common)
        .map_err(|_| AffineCheckError::Delay(AffineDelayError::Representation))?;
    let denominator = u64::try_from(denominator / common)
        .map_err(|_| AffineCheckError::Delay(AffineDelayError::Representation))?;
    Ok((numerator, denominator))
}

#[test]
fn canonical_fractions_have_value_equality() {
    assert_eq!(AffineContent::new(1, 2), AffineContent::new(2, 4));
    assert_eq!(AffineContent::new(0, u64::MAX), AffineContent::new(0, 1));
    assert_eq!(
        AffineContent::new(u64::MAX, u64::MAX),
        AffineContent::new(1, 1)
    );
    assert_eq!(AffineDuration::new(1, 2), AffineDuration::new(2, 4));
}

#[test]
fn validation_keeps_input_and_physical_refusals_separate() {
    assert_eq!(
        AffineSegment::check(1, 0, 0, 0),
        Err(AffineCheckError::Content(AffineContentError::Denominator))
    );
    assert_eq!(
        AffineSegment::check(2, 1, 0, 0),
        Err(AffineCheckError::Content(AffineContentError::OutsideDomain))
    );
    assert_eq!(
        AffineSegment::check(0, 1, 0, 0),
        Err(AffineCheckError::Duration(AffineDurationError::Denominator))
    );
    assert_eq!(
        AffineSegment::check(0, 1, 0, 1),
        Err(AffineCheckError::Duration(AffineDurationError::Zero))
    );
    assert_eq!(
        AffineSegment::check(1, 1, 1, u64::MAX),
        Err(AffineCheckError::Delay(AffineDelayError::OutsideDomain))
    );
}

#[test]
fn exact_contact_is_admitted_and_overshoot_is_refused() {
    let interior = AffineSegment::check(1, 4, 1, 2).unwrap();
    assert_eq!(interior.target(), AffineContent::new(3, 4).unwrap());
    let contact = interior
        .target()
        .advance(AffineDuration::new(1, 4).unwrap())
        .unwrap();
    assert_eq!(contact.target(), AffineContent::new(1, 1).unwrap());
    assert_eq!(
        AffineSegment::check(1, 4, 1, 1),
        Err(AffineCheckError::Delay(AffineDelayError::OutsideDomain))
    );
}

#[test]
fn reduction_precedes_endpoint_representation_refusal() {
    let segment = AffineSegment::check(u64::MAX - 1, u64::MAX, 1, u64::MAX).unwrap();
    assert_eq!(segment.target(), AffineContent::new(1, 1).unwrap());
    assert_eq!(
        AffineSegment::check(1, u64::MAX - 1, 1, u64::MAX),
        Err(AffineCheckError::Delay(AffineDelayError::Representation))
    );
}

#[test]
fn refused_attempt_preserves_reusable_inputs() {
    let source = AffineContent::new(1, u64::MAX - 1).unwrap();
    let refused = source.advance(AffineDuration::new(1, u64::MAX).unwrap());
    assert_eq!(refused, Err(AffineDelayError::Representation));
    let contact = source
        .advance(AffineDuration::new(u64::MAX - 2, u64::MAX - 1).unwrap())
        .unwrap();
    assert_eq!(contact.source(), source);
    assert_eq!(contact.target(), AffineContent::new(1, 1).unwrap());
}

proptest! {
    #[test]
    fn agrees_with_independent_full_width_arithmetic(n: u64, d: u64, p: u64, q: u64) {
        let actual = AffineSegment::check(n, d, p, q);
        let expected = reference(n, d, p, q);
        prop_assert_eq!(actual.map(|segment| (segment.target().numerator(), segment.target().denominator())), expected);
        if let Ok(segment) = actual {
            prop_assert_eq!(u128::from(segment.source().numerator()) * u128::from(d),
                u128::from(n) * u128::from(segment.source().denominator()));
            prop_assert_eq!(u128::from(segment.duration().numerator()) * u128::from(q),
                u128::from(p) * u128::from(segment.duration().denominator()));
            prop_assert_eq!(binary_gcd(u128::from(segment.target().numerator()), u128::from(segment.target().denominator())), 1);
        }
    }

    #[test]
    fn splitting_a_representable_delay_preserves_the_endpoint(
        denominator in 1_u64..=u64::MAX, raw_start: u64, raw_first: u64, raw_second: u64,
    ) {
        let start = raw_start % denominator;
        let remaining = denominator - start;
        let first = 1 + raw_first % remaining;
        let second = raw_second % (remaining - first + 1);
        prop_assume!(second > 0);
        let source = AffineContent::new(start, denominator).unwrap();
        let middle = source.advance(AffineDuration::new(first, denominator).unwrap()).unwrap();
        let split = middle.target().advance(AffineDuration::new(second, denominator).unwrap()).unwrap();
        let whole = source.advance(AffineDuration::new(first + second, denominator).unwrap()).unwrap();
        prop_assert_eq!(split.target(), whole.target());
    }
}
