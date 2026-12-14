#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Positive(u64);

impl Positive {
    pub(super) const fn new(value: u64) -> Option<Self> {
        if value == 0 { None } else { Some(Self(value)) }
    }

    pub(super) fn reduce(self, denominator: Self) -> (Self, Self) {
        let reduced = Fraction::new(self.get(), denominator);
        (Self(reduced.numerator), reduced.denominator)
    }

    pub(super) const fn get(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Fraction {
    pub(super) numerator: u64,
    pub(super) denominator: Positive,
}

impl Fraction {
    pub(super) const fn zero() -> Self {
        Self {
            numerator: 0,
            denominator: Positive(1),
        }
    }

    pub(super) fn new(numerator: u64, denominator: Positive) -> Self {
        let Some(common) = narrow(gcd(u128::from(numerator), u128::from(denominator.get()))) else {
            unreachable!();
        };
        Self {
            numerator: numerator / common,
            denominator: Positive(denominator.get() / common),
        }
    }

    pub(super) const fn from_wide(numerator: u128, denominator: u128) -> Option<Self> {
        if denominator == 0 {
            return None;
        }
        let common = gcd(numerator, denominator);
        let Some(numerator) = narrow(numerator / common) else {
            return None;
        };
        let Some(denominator) = narrow(denominator / common) else {
            return None;
        };
        Some(Self {
            numerator,
            denominator: Positive(denominator),
        })
    }
}

const fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let next = left % right;
        left = right;
        right = next;
    }
    left
}

// The comparison establishes that the cast preserves the exact value.
#[allow(clippy::cast_possible_truncation)]
const fn narrow(value: u128) -> Option<u64> {
    if value > u64::MAX as u128 {
        None
    } else {
        Some(value as u64)
    }
}
