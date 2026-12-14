//! Stack-allocated exact IEEE-754 binary64 sum and dot-product superaccumulator.
//!
//! Every finite `f64` value and every product `a * b` of two finite `f64`
//! values is an exact dyadic rational `m * 2^e` with `e >= -2148` and highest
//! set bit at most `2047`. [`ExactSum64`] stores their exact two's-complement
//! fixed-point sum across 68 little-endian `u64` limbs (4,352 bits, 544 bytes
//! on the stack), providing 156 guard bits above `f64::MAX^2` with zero heap
//! allocation, zero rounding error, exact ordering, exact round-to-nearest-even
//! conversion, and tight 1-ULP outward bounds.

use core::cmp::Ordering;
use core::fmt;

/// Number of 64-bit limbs in the two's-complement fixed-point accumulator.
///
/// Covers bit positions `-2148..=2203` (4,352 bits total): exact representation
/// of every `f64 * f64` product (bits `-2148..=2047`) plus 156 top guard bits
/// (one sign bit and 155 overflow headroom bits).
const LIMBS: usize = 68;

/// Bit-index shift mapping mathematical exponent `-2148` to bit index `0`.
const EXPONENT_BIAS: i32 = 2148;

/// Bit index corresponding to the smallest positive `f64` subnormal (`2^-1074`).
const SUBNORMAL_LSB: usize = 1074;

/// Errors returned by [`ExactSum64`] operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExactSumError {
    /// An input binary64 operand was NaN or infinite.
    NonFinite,
    /// The exact sum exceeded the 4,352-bit signed superaccumulator range.
    Overflow,
    /// Two slices passed to [`ExactSum64::add_dot`] had different lengths.
    LengthMismatch,
}

impl fmt::Display for ExactSumError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonFinite => f.write_str("exact binary64 sum input must be finite"),
            Self::Overflow => f.write_str("exact binary64 superaccumulator overflowed"),
            Self::LengthMismatch => f.write_str("exact binary64 dot-product slice lengths differ"),
        }
    }
}

impl core::error::Error for ExactSumError {}

/// Stack-allocated exact binary64 sum and dot-product superaccumulator.
///
/// Failed operations leave the accumulator unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExactSum64 {
    limbs: [u64; LIMBS],
}

impl Default for ExactSum64 {
    fn default() -> Self {
        Self::ZERO
    }
}

impl ExactSum64 {
    /// Exact zero accumulator.
    pub const ZERO: Self = Self { limbs: [0; LIMBS] };

    /// Creates an accumulator initialized to exact zero.
    pub const fn new() -> Self {
        Self::ZERO
    }

    /// Initializes an accumulator from a single finite `f64`.
    pub fn from_f64(value: f64) -> Result<Self, ExactSumError> {
        let mut acc = Self::ZERO;
        acc.add(value)?;
        Ok(acc)
    }

    /// Returns `true` iff the exact accumulated value is zero.
    pub fn is_zero(&self) -> bool {
        self.limbs.iter().all(|&w| w == 0)
    }

    /// Returns `true` iff the exact accumulated value is strictly negative.
    pub const fn is_negative(&self) -> bool {
        (self.limbs[LIMBS - 1] >> 63) != 0
    }

    /// Returns `-1` if strictly negative, `0` if exact zero, or `1` if strictly positive.
    pub fn signum(&self) -> i8 {
        if self.is_zero() {
            0
        } else if self.is_negative() {
            -1
        } else {
            1
        }
    }

    /// Adds a finite `f64` exactly. Leaves `self` unchanged on error.
    pub fn add(&mut self, value: f64) -> Result<(), ExactSumError> {
        self.add_signed_f64(value, false)
    }

    /// Subtracts a finite `f64` exactly. Leaves `self` unchanged on error.
    pub fn sub(&mut self, value: f64) -> Result<(), ExactSumError> {
        self.add_signed_f64(value, true)
    }

    /// Adds the exact product `a * b` of two finite `f64` values without
    /// intermediate rounding. Leaves `self` unchanged on error.
    pub fn add_product(&mut self, a: f64, b: f64) -> Result<(), ExactSumError> {
        self.add_signed_product(a, b, false)
    }

    /// Subtracts the exact product `a * b` of two finite `f64` values without
    /// intermediate rounding. Leaves `self` unchanged on error.
    pub fn sub_product(&mut self, a: f64, b: f64) -> Result<(), ExactSumError> {
        self.add_signed_product(a, b, true)
    }

    /// Adds every element of `values` atomically: if any element is non-finite
    /// or the sum overflows, `self` is left unchanged.
    ///
    /// Accumulates the slice delta from zero before merging into `self` so
    /// cancelling slices succeed independently of term order even at the
    /// accumulator extremes.
    pub fn add_slice(&mut self, values: &[f64]) -> Result<(), ExactSumError> {
        let mut delta = Self::ZERO;
        for &v in values {
            delta.add(v)?;
        }
        self.add_exact(&delta)
    }

    /// Adds the exact dot product `sum_i left[i] * right[i]` atomically.
    ///
    /// Returns [`ExactSumError::LengthMismatch`] without mutating `self` if
    /// `left.len() != right.len()`. Accumulates the dot product from zero
    /// before merging into `self` so cancelling terms succeed independently of
    /// term order even at the accumulator extremes.
    pub fn add_dot(&mut self, left: &[f64], right: &[f64]) -> Result<(), ExactSumError> {
        if left.len() != right.len() {
            return Err(ExactSumError::LengthMismatch);
        }
        let mut delta = Self::ZERO;
        for (&a, &b) in left.iter().zip(right.iter()) {
            delta.add_product(a, b)?;
        }
        self.add_exact(&delta)
    }

    /// Adds another exact accumulator to `self`, checking two's-complement overflow.
    pub fn add_exact(&mut self, other: &Self) -> Result<(), ExactSumError> {
        let a_neg = self.is_negative();
        let b_neg = other.is_negative();
        let mut next = [0u64; LIMBS];
        let mut carry = false;
        for (dst, (&a, &b)) in next
            .iter_mut()
            .zip(self.limbs.iter().zip(other.limbs.iter()))
        {
            let (s1, c1) = a.overflowing_add(b);
            let (s2, c2) = s1.overflowing_add(u64::from(carry));
            *dst = s2;
            carry = c1 || c2;
        }
        let r_neg = (next[LIMBS - 1] >> 63) != 0;
        if a_neg == b_neg && r_neg != a_neg {
            return Err(ExactSumError::Overflow);
        }
        self.limbs = next;
        Ok(())
    }

    /// Subtracts another exact accumulator from `self`, checking overflow.
    pub fn sub_exact(&mut self, other: &Self) -> Result<(), ExactSumError> {
        let a_neg = self.is_negative();
        let b_neg = other.is_negative();
        let mut next = [0u64; LIMBS];
        let mut borrow = false;
        for (dst, (&a, &b)) in next
            .iter_mut()
            .zip(self.limbs.iter().zip(other.limbs.iter()))
        {
            let (d1, b1) = a.overflowing_sub(b);
            let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
            *dst = d2;
            borrow = b1 || b2;
        }
        let r_neg = (next[LIMBS - 1] >> 63) != 0;
        if a_neg != b_neg && r_neg != a_neg {
            return Err(ExactSumError::Overflow);
        }
        self.limbs = next;
        Ok(())
    }

    /// Negates `self` in place, refusing the lone asymmetric minimum value.
    pub fn negate(&mut self) -> Result<(), ExactSumError> {
        let mut next = [0u64; LIMBS];
        let mut carry = 1u64;
        for (dst, &src) in next.iter_mut().zip(self.limbs.iter()) {
            let (sum, c) = (!src).overflowing_add(carry);
            *dst = sum;
            carry = u64::from(c);
        }
        if self.is_negative() && (next[LIMBS - 1] >> 63) != 0 {
            return Err(ExactSumError::Overflow);
        }
        self.limbs = next;
        Ok(())
    }

    /// Converts the exact accumulated sum to `f64` using IEEE-754
    /// round-to-nearest-ties-to-even.
    ///
    /// Exact zero returns `+0.0`; nonzero values that underflow to zero
    /// preserve their sign (`+0.0` or `-0.0`). Values whose magnitude is at or
    /// above the IEEE-754 overflow threshold `(2 - 2^-53) * 2^1023` return
    /// signed infinity.
    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let neg = self.is_negative();
        let sign_bit = u64::from(neg) << 63;
        let Some(mag) = self.abs_limbs() else {
            // Exact minimum value -2^4351 overflows -f64::MAX.
            return f64::NEG_INFINITY;
        };
        let msb = highest_set_bit(&mag).expect("nonzero magnitude has a set bit");
        let true_exp = (msb as i32) - EXPONENT_BIAS;

        if true_exp >= 1024 {
            return if neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
        }

        if true_exp >= -1022 {
            // Normal range: msb >= 1126, so lsb = msb - 52 >= 1074 >= 1.
            let lsb = msb - 52;
            let mut sig = extract_bits(&mag, lsb, 53);
            let round_bit = get_bit(&mag, lsb - 1);
            let sticky = any_bit_below(&mag, lsb - 1);
            if round_bit && (sticky || (sig & 1) == 1) {
                sig += 1;
            }
            let mut exp = true_exp;
            if sig == (1u64 << 53) {
                sig >>= 1;
                exp += 1;
                if exp >= 1024 {
                    return if neg {
                        f64::NEG_INFINITY
                    } else {
                        f64::INFINITY
                    };
                }
            }
            let exp_bits = ((exp + 1023) as u64) << 52;
            let frac_bits = sig & ((1u64 << 52) - 1);
            f64::from_bits(sign_bit | exp_bits | frac_bits)
        } else {
            // Subnormal / underflow range: true_exp <= -1023, so msb <= 1125.
            let mut sig = extract_bits(&mag, SUBNORMAL_LSB, 52);
            let round_bit = get_bit(&mag, SUBNORMAL_LSB - 1);
            let sticky = any_bit_below(&mag, SUBNORMAL_LSB - 1);
            if round_bit && (sticky || (sig & 1) == 1) {
                sig += 1;
            }
            // Note: if sig == 1 << 52, its bit pattern is 0x0010_0000_0000_0000,
            // which is already the exact IEEE-754 encoding of f64::MIN_POSITIVE.
            // When sig == 0, `sign_bit | 0` preserves `-0.0` for negative underflow.
            f64::from_bits(sign_bit | sig)
        }
    }

    /// Returns the tightest outward-rounded binary64 bracket `(lower, upper)`
    /// satisfying `lower <= self <= upper` mathematically.
    ///
    /// When `self` is exactly representable as a finite `f64`, `lower == upper`.
    /// Otherwise `lower` and `upper` are adjacent binary64 values (or a finite
    /// extreme paired with signed infinity when `|self| > f64::MAX`).
    pub fn to_f64_bounds(&self) -> (f64, f64) {
        if self.is_zero() {
            return (0.0, 0.0);
        }
        let neg = self.is_negative();
        let Some(mag) = self.abs_limbs() else {
            return (f64::NEG_INFINITY, -f64::MAX);
        };
        let msb = highest_set_bit(&mag).expect("nonzero magnitude has a set bit");
        let true_exp = (msb as i32) - EXPONENT_BIAS;

        if true_exp >= 1024 {
            return if neg {
                (f64::NEG_INFINITY, -f64::MAX)
            } else {
                (f64::MAX, f64::INFINITY)
            };
        }

        let (trunc_bits, inexact) = if true_exp >= -1022 {
            let lsb = msb - 52;
            let sig = extract_bits(&mag, lsb, 53);
            let inexact = any_bit_below(&mag, lsb);
            let exp_bits = ((true_exp + 1023) as u64) << 52;
            let frac_bits = sig & ((1u64 << 52) - 1);
            (exp_bits | frac_bits, inexact)
        } else {
            let sig = extract_bits(&mag, SUBNORMAL_LSB, 52);
            let inexact = any_bit_below(&mag, SUBNORMAL_LSB);
            (sig, inexact)
        };

        let trunc = f64::from_bits(trunc_bits);
        if !inexact {
            if neg {
                (-trunc, -trunc)
            } else {
                (trunc, trunc)
            }
        } else {
            // For every non-negative finite f64 bit pattern, `trunc_bits + 1`
            // is the exact next representable f64 upward (including 0 -> 2^-1074,
            // max subnormal -> MIN_POSITIVE, and f64::MAX -> INFINITY).
            let up = f64::from_bits(trunc_bits + 1);
            if neg { (-up, -trunc) } else { (trunc, up) }
        }
    }

    fn add_signed_f64(&mut self, value: f64, flip_sign: bool) -> Result<(), ExactSumError> {
        if !value.is_finite() {
            return Err(ExactSumError::NonFinite);
        }
        if value == 0.0 {
            return Ok(());
        }
        let (neg, mantissa, exp) = decode_nonzero_finite_f64(value);
        let shift = (exp + EXPONENT_BIAS) as usize;
        self.add_shifted_u128(u128::from(mantissa), shift, neg ^ flip_sign)
    }

    fn add_signed_product(&mut self, a: f64, b: f64, flip_sign: bool) -> Result<(), ExactSumError> {
        if !a.is_finite() || !b.is_finite() {
            return Err(ExactSumError::NonFinite);
        }
        if a == 0.0 || b == 0.0 {
            return Ok(());
        }
        let (neg_a, man_a, exp_a) = decode_nonzero_finite_f64(a);
        let (neg_b, man_b, exp_b) = decode_nonzero_finite_f64(b);
        let prod = u128::from(man_a) * u128::from(man_b);
        let shift = (exp_a + exp_b + EXPONENT_BIAS) as usize;
        self.add_shifted_u128(prod, shift, neg_a ^ neg_b ^ flip_sign)
    }

    fn add_shifted_u128(
        &mut self,
        mag: u128,
        bit_shift: usize,
        neg: bool,
    ) -> Result<(), ExactSumError> {
        let word = bit_shift / 64;
        let rem = bit_shift % 64;
        let w0 = (mag as u64) << rem;
        let w1 = if rem == 0 {
            (mag >> 64) as u64
        } else {
            (mag >> (64 - rem)) as u64
        };
        let w2 = if rem == 0 {
            0
        } else {
            (mag >> (128 - rem)) as u64
        };

        let old_neg = self.is_negative();
        let mut next = self.limbs;
        let addends = [w0, w1, w2];

        if !neg {
            let mut carry = false;
            for (k, &addend) in addends.iter().enumerate() {
                let idx = word + k;
                let (s1, c1) = next[idx].overflowing_add(addend);
                let (s2, c2) = s1.overflowing_add(u64::from(carry));
                next[idx] = s2;
                carry = c1 || c2;
            }
            let mut idx = word + 3;
            while carry && idx < LIMBS {
                let (s, c) = next[idx].overflowing_add(1);
                next[idx] = s;
                carry = c;
                idx += 1;
            }
            let new_neg = (next[LIMBS - 1] >> 63) != 0;
            if !old_neg && new_neg {
                return Err(ExactSumError::Overflow);
            }
        } else {
            let mut borrow = false;
            for (k, &subend) in addends.iter().enumerate() {
                let idx = word + k;
                let (d1, b1) = next[idx].overflowing_sub(subend);
                let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
                next[idx] = d2;
                borrow = b1 || b2;
            }
            let mut idx = word + 3;
            while borrow && idx < LIMBS {
                let (d, b) = next[idx].overflowing_sub(1);
                next[idx] = d;
                borrow = b;
                idx += 1;
            }
            let new_neg = (next[LIMBS - 1] >> 63) != 0;
            if old_neg && !new_neg {
                return Err(ExactSumError::Overflow);
            }
        }

        self.limbs = next;
        Ok(())
    }

    /// Returns the unsigned magnitude limbs, or `None` for the asymmetric two's-complement minimum.
    fn abs_limbs(&self) -> Option<[u64; LIMBS]> {
        if !self.is_negative() {
            return Some(self.limbs);
        }
        let mut mag = [0u64; LIMBS];
        let mut carry = 1u64;
        for (dst, &src) in mag.iter_mut().zip(self.limbs.iter()) {
            let (sum, c) = (!src).overflowing_add(carry);
            *dst = sum;
            carry = u64::from(c);
        }
        if (mag[LIMBS - 1] >> 63) != 0 {
            None
        } else {
            Some(mag)
        }
    }
}

impl Ord for ExactSum64 {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            _ => {
                // Within the same sign class, two's-complement limb order from
                // MSB to LSB matches exact signed numerical order.
                for i in (0..LIMBS).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
        }
    }
}

impl PartialOrd for ExactSum64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Decodes a finite nonzero `f64` into `(negative, mantissa, exponent)` such that
/// `value == (-1)^negative * mantissa * 2^exponent` with `1 <= mantissa < 2^53`
/// and `-1074 <= exponent <= 971`.
fn decode_nonzero_finite_f64(value: f64) -> (bool, u64, i32) {
    let bits = value.to_bits();
    let neg = (bits >> 63) != 0;
    let raw_exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if raw_exp == 0 {
        (neg, frac, -1074)
    } else {
        (neg, (1u64 << 52) | frac, raw_exp - 1023 - 52)
    }
}

fn highest_set_bit(limbs: &[u64; LIMBS]) -> Option<usize> {
    for i in (0..LIMBS).rev() {
        let w = limbs[i];
        if w != 0 {
            let bit = 63 - (w.leading_zeros() as usize);
            return Some(i * 64 + bit);
        }
    }
    None
}

fn get_bit(limbs: &[u64; LIMBS], bit_index: usize) -> bool {
    let word = bit_index / 64;
    let rem = bit_index % 64;
    ((limbs[word] >> rem) & 1) != 0
}

/// Returns `true` iff any bit strictly below `bit_index` (`0..bit_index`) is set.
fn any_bit_below(limbs: &[u64; LIMBS], bit_index: usize) -> bool {
    let word = bit_index / 64;
    let rem = bit_index % 64;
    for &limb in &limbs[..word] {
        if limb != 0 {
            return true;
        }
    }
    if rem != 0 {
        let mask = (1u64 << rem) - 1;
        if (limbs[word] & mask) != 0 {
            return true;
        }
    }
    false
}

/// Extracts `width` bits (`1 <= width <= 64`) starting at `lsb`.
fn extract_bits(limbs: &[u64; LIMBS], lsb: usize, width: usize) -> u64 {
    let word = lsb / 64;
    let rem = lsb % 64;
    let low = limbs[word] >> rem;
    let combined = if rem == 0 || word + 1 >= LIMBS {
        low
    } else {
        low | (limbs[word + 1] << (64 - rem))
    };
    if width == 64 {
        combined
    } else {
        combined & ((1u64 << width) - 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn catastrophic_cancellation_recovers_exact_subnormal() {
        let tiny = f64::from_bits(1); // 2^-1074
        let mut acc = ExactSum64::new();
        acc.add(f64::MAX).unwrap();
        acc.add(tiny).unwrap();
        acc.add(-f64::MAX).unwrap();
        assert_eq!(acc.signum(), 1);
        assert_eq!(acc.to_f64(), tiny);
        assert_eq!(acc.to_f64_bounds(), (tiny, tiny));
    }

    #[test]
    fn exact_dot_product_cancels_large_terms_and_preserves_tiny_product() {
        let tiny = f64::from_bits(1); // 2^-1074
        let mut acc = ExactSum64::new();
        acc.add_product(1e154, 1e154).unwrap();
        acc.add_product(tiny, tiny).unwrap(); // 2^-2148!
        acc.add_product(-1e154, 1e154).unwrap();
        assert!(!acc.is_zero());
        assert_eq!(acc.signum(), 1);
        // 2^-2148 < 0.5 * 2^-1074, so nearest-even is +0.0, while outward bounds
        // bracket it tightly between 0.0 and 2^-1074!
        assert_eq!(acc.to_f64().to_bits(), 0.0_f64.to_bits());
        assert_eq!(acc.to_f64_bounds(), (0.0, tiny));

        // Negative underflow (-2^-1074 * 2^-1074 = -2^-2148) must round to -0.0
        // under IEEE-754 round-to-nearest-even, preserving sign via `to_bits`.
        let mut neg_underflow = ExactSum64::new();
        neg_underflow.add_product(-tiny, tiny).unwrap();
        assert_eq!(neg_underflow.signum(), -1);
        assert_eq!(neg_underflow.to_f64().to_bits(), (-0.0_f64).to_bits());
        assert_eq!(neg_underflow.to_f64_bounds(), (-tiny, -0.0));

        // Exact lowest product bit for two normal operands:
        // (1 + 2^-52)^2 - (1 + 2^-51) = 2^-104.
        let one_plus_eps = 1.0 + f64::EPSILON;
        let expected_lsb = 2.0_f64.powi(-104);
        let mut lsb = ExactSum64::new();
        lsb.add_dot(
            &[one_plus_eps, -1.0],
            &[one_plus_eps, 1.0 + 2.0_f64.powi(-51)],
        )
        .unwrap();
        assert_eq!(lsb.to_f64().to_bits(), expected_lsb.to_bits());
        assert_eq!(lsb.to_f64_bounds(), (expected_lsb, expected_lsb));
    }

    #[test]
    fn round_to_nearest_ties_to_even_and_subnormal_carry_into_normal() {
        // 1.0 + 2^-53 is an exact midpoint between 1.0 (even LSB) and 1.0 + 2^-52 (odd).
        let mut tie_even = ExactSum64::from_f64(1.0).unwrap();
        tie_even.add(2.0_f64.powi(-53)).unwrap();
        assert_eq!(tie_even.to_f64(), 1.0);
        let (lo, hi) = tie_even.to_f64_bounds();
        assert_eq!(lo, 1.0);
        assert_eq!(hi, 1.0_f64.next_up());

        // (1.0 + 2^-52) + 2^-53 is an exact midpoint above an odd LSB -> rounds up.
        let mut tie_odd = ExactSum64::from_f64(1.0_f64.next_up()).unwrap();
        tie_odd.add(2.0_f64.powi(-53)).unwrap();
        assert_eq!(tie_odd.to_f64(), 1.0_f64.next_up().next_up());

        // Largest subnormal + 0.5 ULP (2^-1075) ties to even -> carries to MIN_POSITIVE!
        let max_subnormal = f64::from_bits((1u64 << 52) - 1);
        let mut carry_normal = ExactSum64::from_f64(max_subnormal).unwrap();
        carry_normal.add_product(f64::from_bits(1), 0.5).unwrap();
        assert_eq!(carry_normal.to_f64(), f64::MIN_POSITIVE);
        assert_eq!(
            carry_normal.to_f64_bounds(),
            (max_subnormal, f64::MIN_POSITIVE)
        );
    }

    #[test]
    fn overflow_threshold_and_nonfinite_rejection_leave_accumulator_unchanged() {
        let mut acc = ExactSum64::from_f64(3.5).unwrap();
        assert_eq!(acc.add(f64::NAN), Err(ExactSumError::NonFinite));
        assert_eq!(acc.add(f64::INFINITY), Err(ExactSumError::NonFinite));
        assert_eq!(
            acc.add_product(2.0, f64::NEG_INFINITY),
            Err(ExactSumError::NonFinite)
        );
        assert_eq!(acc.to_f64(), 3.5);

        // Two copies of f64::MAX exceed f64::MAX without overflowing ExactSum64.
        let mut huge = ExactSum64::new();
        huge.add(f64::MAX).unwrap();
        huge.add(f64::MAX).unwrap();
        assert_eq!(huge.to_f64(), f64::INFINITY);
        assert_eq!(huge.to_f64_bounds(), (f64::MAX, f64::INFINITY));
        huge.negate().unwrap();
        assert_eq!(huge.to_f64(), f64::NEG_INFINITY);
        assert_eq!(huge.to_f64_bounds(), (f64::NEG_INFINITY, -f64::MAX));

        // Exact IEEE-754 overflow boundary: f64::MAX = (2^53 - 1) * 2^971,
        // 1 ULP = 2^971, half-ULP = 2^970. Adding 2^970 ties to even -> +inf;
        // adding 2^969 stays strictly below midpoint -> f64::MAX.
        let mut at_overflow_tie = ExactSum64::from_f64(f64::MAX).unwrap();
        at_overflow_tie.add(2.0_f64.powi(970)).unwrap();
        assert_eq!(at_overflow_tie.to_f64(), f64::INFINITY);
        assert_eq!(at_overflow_tie.to_f64_bounds(), (f64::MAX, f64::INFINITY));

        let mut below_overflow_tie = ExactSum64::from_f64(f64::MAX).unwrap();
        below_overflow_tie.add(2.0_f64.powi(969)).unwrap();
        assert_eq!(below_overflow_tie.to_f64(), f64::MAX);
        assert_eq!(
            below_overflow_tie.to_f64_bounds(),
            (f64::MAX, f64::INFINITY)
        );

        // Mismatched dot-product slice lengths fail atomically.
        let mut dot_acc = ExactSum64::from_f64(1.0).unwrap();
        assert_eq!(
            dot_acc.add_dot(&[1.0, 2.0], &[3.0]),
            Err(ExactSumError::LengthMismatch)
        );
        assert_eq!(dot_acc.to_f64(), 1.0);

        // Reaching two's-complement overflow via repeated doubling leaves acc unchanged.
        let mut big = ExactSum64::from_f64(1.0).unwrap();
        let mut overflowed = false;
        for _ in 0..4400 {
            let snap = big;
            match big.add_exact(&snap) {
                Ok(()) => {}
                Err(ExactSumError::Overflow) => {
                    assert_eq!(big, snap);
                    overflowed = true;
                    break;
                }
                Err(other) => panic!("unexpected error: {other}"),
            }
        }
        assert!(overflowed);

        // At the valid two's-complement minimum (-2^4351), adding a zero-sum
        // dot product or slice succeeds in both term orders.
        let mut min_acc = ExactSum64 { limbs: [0; LIMBS] };
        min_acc.limbs[LIMBS - 1] = 1u64 << 63;
        assert!(min_acc.is_negative());
        assert_eq!(min_acc.add(-1.0), Err(ExactSumError::Overflow));
        let mut min_a = min_acc;
        let mut min_b = min_acc;
        min_a.add_dot(&[-1.0, 1.0], &[1.0, 1.0]).unwrap();
        min_b.add_dot(&[1.0, -1.0], &[1.0, 1.0]).unwrap();
        assert_eq!(min_a, min_acc);
        assert_eq!(min_b, min_acc);
        min_a.add_slice(&[-1.0, 1.0]).unwrap();
        min_b.add_slice(&[1.0, -1.0]).unwrap();
        assert_eq!(min_a, min_acc);
        assert_eq!(min_b, min_acc);
    }

    fn finite_f64() -> impl Strategy<Value = f64> {
        prop_oneof![
            any::<f64>().prop_filter("finite", |x| x.is_finite()),
            (-20i32..20).prop_map(|e| 2.0_f64.powi(e)),
            Just(f64::from_bits(1)),
            Just(-f64::from_bits(1)),
            Just(f64::MIN_POSITIVE),
            Just(-f64::MIN_POSITIVE),
            Just(f64::MAX),
            Just(-f64::MAX),
            Just(0.0),
        ]
    }

    proptest! {
        #[test]
        fn every_finite_f64_round_trips_exactly(x in finite_f64()) {
            let acc = ExactSum64::from_f64(x).unwrap();
            let canonical = if x == 0.0 { 0.0 } else { x };
            prop_assert_eq!(acc.to_f64().to_bits(), canonical.to_bits());
            let (lo, hi) = acc.to_f64_bounds();
            prop_assert_eq!(lo.to_bits(), canonical.to_bits());
            prop_assert_eq!(hi.to_bits(), canonical.to_bits());
        }

        #[test]
        fn bounds_and_nearest_even_satisfy_exact_ordering_laws(
            pairs in prop::collection::vec((finite_f64(), finite_f64()), 0..24),
        ) {
            let xs: std::vec::Vec<f64> = pairs.iter().map(|&(x, _)| x).collect();
            let ys: std::vec::Vec<f64> = pairs.iter().map(|&(_, y)| y).collect();
            let mut acc = ExactSum64::new();
            acc.add_slice(&xs).unwrap();
            acc.add_dot(&xs, &ys).unwrap();

            // Exact cancellation test: subtracting the exact same sum yields zero.
            let mut cancel = acc;
            cancel.sub_exact(&acc).unwrap();
            prop_assert!(cancel.is_zero());

            let (lo, hi) = acc.to_f64_bounds();
            let nearest = acc.to_f64();
            prop_assert!(lo <= hi);
            prop_assert!(nearest == lo || nearest == hi);

            if lo.is_finite() && hi.is_finite() {
                let lo_exact = ExactSum64::from_f64(lo).unwrap();
                let hi_exact = ExactSum64::from_f64(hi).unwrap();
                prop_assert!(lo_exact <= acc);
                prop_assert!(acc <= hi_exact);
                if lo != hi {
                    // Adjacent binary64 values: no f64 lies strictly between lo and hi.
                    prop_assert_eq!(lo.next_up(), hi);
                    // Nearest-even minimizes exact distance to `acc`.
                    let mut d_lo = acc;
                    d_lo.sub_exact(&lo_exact).unwrap();
                    let mut d_hi = hi_exact;
                    d_hi.sub_exact(&acc).unwrap();
                    match d_lo.cmp(&d_hi) {
                        Ordering::Less => prop_assert_eq!(nearest, lo),
                        Ordering::Greater => prop_assert_eq!(nearest, hi),
                        Ordering::Equal => {
                            // Exact tie must select the even significand LSB.
                            prop_assert_eq!(nearest.to_bits() & 1, 0);
                        }
                    }
                }
            }
        }

        #[test]
        fn sum_is_order_independent_and_matches_i128_on_integers(
            ints in prop::collection::vec(-1_000_000_000_i64..1_000_000_000_i64, 0..32)
        ) {
            let mut fwd = ExactSum64::new();
            let mut rev = ExactSum64::new();
            let mut expected: i128 = 0;
            for &v in &ints {
                fwd.add(v as f64).unwrap();
                expected += i128::from(v);
            }
            for &v in ints.iter().rev() {
                rev.add(v as f64).unwrap();
            }
            prop_assert_eq!(fwd, rev);
            prop_assert_eq!(fwd.to_f64(), expected as f64);
        }
    }
}
