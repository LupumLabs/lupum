//! Checked integer cost circuits, exact incremental summary registers, and
//! offline cut placement for pre-commit metering.
//!
//! All core arithmetic, summary banks, and signature primitives are `#![no_std]`
//! with zero heap allocation and explicit overflow refusal (no silent
//! saturation). Offline dynamic-programming cut planners are enabled under the
//! `alloc` feature.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use core::fmt;
use core::num::{NonZeroU64, NonZeroU128};

/// Maximum number of dynamic-programming or edge-feasibility cells a cut planner
/// may allocate in a single call.
#[cfg(feature = "alloc")]
pub const MAX_PLANNER_CELLS: usize = 1_048_576;

/// Maximum number of planner-owned operations (input scans, table initializations,
/// DP transitions) plus oracle callback invocations a cut planner may perform in a
/// single call.
///
/// Each oracle invocation counts as one unit; callers that require a strict
/// end-to-end synchronous time bound must supply an `O(1)` (or bounded-time)
/// oracle, for example using precomputed prefix sums rather than scanning `[i, j)`.
#[cfg(feature = "alloc")]
pub const MAX_PLANNER_WORK: u64 = 4_194_304;

/// Typed domain errors returned by [`cost_circuit`](self) operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostCircuitError {
    /// A checked fixed-width integer addition, subtraction, or multiplication overflowed.
    Overflow,
    /// A fixed-capacity summary container cannot accept another entry.
    CapacityExceeded,
    /// Removal targeted an item not currently tracked in a [`ClippedBucketBag`].
    ItemNotPresent {
        /// Requested item value that was not present.
        value: u64,
    },
    /// A circuit factor referenced a summary register index out of bounds.
    RegisterOutOfBounds {
        /// Referenced register index.
        index: usize,
        /// Number of supplied registers.
        len: usize,
    },
    /// A geometric bucket was constructed with `lower > upper`.
    InvalidBucketRange {
        /// Requested lower bound.
        lower: u64,
        /// Requested upper bound.
        upper: u64,
    },
    /// A bucket insert or remove value fell outside `[lower, upper]`.
    BucketItemOutOfRange {
        /// Supplied item value.
        value: u64,
        /// Bucket inclusive lower bound.
        lower: u64,
        /// Bucket inclusive upper bound.
        upper: u64,
    },
    /// A stage bound violated `actual <= upper`.
    InvalidStageBounds {
        /// Actual work for the stage.
        actual: u64,
        /// Upper quote envelope for the stage.
        upper: u64,
    },
    /// A block signature violated `delta <= peak`.
    InvalidSignature {
        /// Net committed work delta.
        delta: u64,
        /// Advertised peak reservation.
        peak: u64,
    },
    /// A block upper-envelope oracle returned a quote smaller than the interval's actual work.
    UndersizedBlockQuote {
        /// Interval start cut index.
        start: usize,
        /// Interval end cut index.
        end: usize,
    },
    /// Planner scratch-table sizing exceeded `MAX_PLANNER_CELLS`.
    ScratchBudgetExceeded {
        /// Requested scratch table cell count (saturated to `usize::MAX` on multiplication overflow).
        requested_cells: usize,
        /// Configured ceiling on planner scratch cells.
        max_cells: usize,
    },
    /// Circuit evaluation or cut-planner work exceeded the configured work budget.
    WorkBudgetExceeded {
        /// Worst-case or cumulative work units required (saturated to `u64::MAX` on overflow).
        requested_work: u64,
        /// Configured ceiling on work units.
        max_work: u64,
    },
    /// Backing heap allocation failed while reserving planner scratch space.
    AllocationFailed,
    /// Cut-placement inputs had inconsistent lengths or lacked legal endpoint boundaries.
    InvalidCutInput,
}

impl fmt::Display for CostCircuitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => f.write_str("checked cost-circuit integer overflow"),
            Self::CapacityExceeded => f.write_str("fixed-capacity summary container is full"),
            Self::ItemNotPresent { value } => {
                write!(f, "bucket item {value} is not present for removal")
            }
            Self::RegisterOutOfBounds { index, len } => {
                write!(f, "register index {index} out of bounds for len {len}")
            }
            Self::InvalidBucketRange { lower, upper } => {
                write!(f, "invalid bucket range [{lower}, {upper}]")
            }
            Self::BucketItemOutOfRange {
                value,
                lower,
                upper,
            } => write!(f, "bucket item {value} outside [{lower}, {upper}]"),
            Self::InvalidStageBounds { actual, upper } => write!(
                f,
                "stage actual work {actual} exceeds upper envelope {upper}"
            ),
            Self::InvalidSignature { delta, peak } => write!(
                f,
                "block signature net delta {delta} exceeds peak reservation {peak}"
            ),
            Self::UndersizedBlockQuote { start, end } => write!(
                f,
                "block upper envelope for [{start}, {end}) is smaller than actual work"
            ),
            Self::ScratchBudgetExceeded {
                requested_cells,
                max_cells,
            } => write!(
                f,
                "planner scratch requirement ({requested_cells} cells) exceeds limit ({max_cells})"
            ),
            Self::WorkBudgetExceeded {
                requested_work,
                max_work,
            } => write!(
                f,
                "cost-circuit work requirement ({requested_work} ops) exceeds limit ({max_work})"
            ),
            Self::AllocationFailed => f.write_str("planner scratch heap allocation failed"),
            Self::InvalidCutInput => {
                f.write_str("invalid cut-placement input lengths or endpoint legality")
            }
        }
    }
}

impl core::error::Error for CostCircuitError {}

/// Overflow-safe ceiling division `ceil(a / d)` for `u64`.
///
/// Computes `(a / d) + u64::from(a % d != 0)` so the result never overflows
/// `u64` (unlike `(a + d - 1) / d`, which overflows at `a = u64::MAX, d = 2`).
#[must_use]
pub const fn ceil_div_u64(a: u64, d: NonZeroU64) -> u64 {
    let div = d.get();
    (a / div) + if a.is_multiple_of(div) { 0 } else { 1 }
}

/// Overflow-safe ceiling division `ceil(a / d)` for `u128`.
#[must_use]
pub const fn ceil_div_u128(a: u128, d: NonZeroU128) -> u128 {
    let div = d.get();
    (a / div) + if a.is_multiple_of(div) { 0 } else { 1 }
}

/// Iterative Euclidean greatest common divisor for `u64`.
#[must_use]
pub const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Iterative Euclidean greatest common divisor for `u128`.
#[must_use]
pub const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Overflow-complete ascending GCD-cancelled binomial coefficient `C(n, k)` in `u64`.
///
/// Exploits symmetry `k' = min(k, n - k)` and cancels `gcd(n - i + 1, i)` before
/// every multiplication so the function returns `Some(C(n, k))` if and only if
/// the mathematical value `C(n, k)` fits in `u64`.
#[must_use]
pub const fn binom_checked_u64(n: u64, k: u64) -> Option<u64> {
    if k > n {
        return Some(0);
    }
    let rem = n - k;
    let k_eff = if k < rem { k } else { rem };
    let mut acc: u64 = 1;
    let mut i: u64 = 1;
    while i <= k_eff {
        let a_i = n - i + 1;
        let g = gcd_u64(a_i, i);
        let num = a_i / g;
        let den = i / g;
        let reduced = acc / den;
        let Some(next) = reduced.checked_mul(num) else {
            return None;
        };
        acc = next;
        i += 1;
    }
    Some(acc)
}

/// Overflow-complete ascending GCD-cancelled binomial coefficient `C(n, k)` in `u128`.
///
/// Returns `Some(C(n, k))` if and only if `C(n, k) <= u128::MAX`. Avoids both
/// descending intermediate overflow (such as `C(132, 132)`) and uncancelled
/// ascending overflow (such as `n = 2^43 + 2, k = 3`).
#[must_use]
pub const fn binom_checked_u128(n: u128, k: u128) -> Option<u128> {
    if k > n {
        return Some(0);
    }
    let rem = n - k;
    let k_eff = if k < rem { k } else { rem };
    let mut acc: u128 = 1;
    let mut i: u128 = 1;
    while i <= k_eff {
        let a_i = n - i + 1;
        let g = gcd_u128(a_i, i);
        let num = a_i / g;
        let den = i / g;
        let reduced = acc / den;
        let Some(next) = reduced.checked_mul(num) else {
            return None;
        };
        acc = next;
        i += 1;
    }
    Some(acc)
}

/// One binomial factor `C(registers[register], degree)` in a [`CostTerm`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CostFactor {
    /// Index into the summary-register slice.
    pub register: usize,
    /// Binomial degree `k` in `C(z_r, k)`.
    pub degree: u64,
}

/// Nonnegative rational-basis polynomial term `numerator * prod_j C(z_{r_j}, k_j)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CostTerm<'a> {
    /// Nonnegative integer numerator coefficient under the enclosing circuit's common denominator.
    pub numerator: u64,
    /// Binomial factors multiplied into this term.
    pub factors: &'a [CostFactor],
}

/// Exact global-`u128` checked cost circuit over a shared small denominator `D <= u64::MAX`.
///
/// Evaluates `ceil((sum_t numerator_t * prod_j C(z_{r_j}, k_j)) / denominator)`
/// without per-term rounding inflation or spurious overflow on fitting sums such
/// as `u64::MAX / 2 + u64::MAX / 2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CostCircuit<'a> {
    /// Positive common denominator across all terms.
    pub denominator: NonZeroU64,
    /// Summed polynomial terms.
    pub terms: &'a [CostTerm<'a>],
}

fn charge_eval_work(spent: &mut u64, delta: u128, max_work: u64) -> Result<(), CostCircuitError> {
    let next = u128::from(*spent).saturating_add(delta);
    if next > u128::from(max_work) {
        return Err(CostCircuitError::WorkBudgetExceeded {
            requested_work: u64::try_from(next).unwrap_or(u64::MAX),
            max_work,
        });
    }
    *spent = next as u64;
    Ok(())
}

impl CostCircuit<'_> {
    /// Evaluates the circuit against `registers`, returning the exact ceiling in `u64`.
    ///
    /// Evaluates terms in slice order, validating every factor's register index
    /// within each term before multiplying that term, detecting zero factors
    /// (`z < k` or `numerator == 0`) before multiplication, and accumulating the
    /// global numerator in checked `u128`. Because validation is per term, an
    /// arithmetic overflow in an earlier term takes precedence over an
    /// out-of-bounds register index in a later term.
    ///
    /// Callers evaluating dynamically supplied or aliased circuits (where multiple
    /// terms borrow the same `factors` slice) must bound circuit size or use
    /// [`CostCircuit::eval_with_budget`] to enforce a synchronous work ceiling.
    pub fn eval(&self, registers: &[u64]) -> Result<u64, CostCircuitError> {
        self.eval_with_budget(registers, u64::MAX)
    }

    /// Evaluates the circuit against `registers` while enforcing an explicit work
    /// allowance `max_work`.
    ///
    /// Charges upfront for the ceiling division and all term visits (`1 + terms.len()`),
    /// then charges each term's factor validation slice, non-zero multiplication pass,
    /// and bounded binomial iteration steps before executing them. Refuses with
    /// [`CostCircuitError::WorkBudgetExceeded`] before work exceeds `max_work`,
    /// preventing CPU amplification when many terms alias a shared `factors` slice.
    pub fn eval_with_budget(
        &self,
        registers: &[u64],
        max_work: u64,
    ) -> Result<u64, CostCircuitError> {
        let mut spent = 0u64;
        charge_eval_work(
            &mut spent,
            1u128.saturating_add(self.terms.len() as u128),
            max_work,
        )?;
        let mut total_num: u128 = 0;
        let mut t_idx = 0;
        while t_idx < self.terms.len() {
            let term = self.terms[t_idx];
            charge_eval_work(&mut spent, term.factors.len() as u128, max_work)?;
            // Validate all register indices and detect any zero factor before multiplying.
            let mut is_zero = term.numerator == 0;
            let mut f_idx = 0;
            while f_idx < term.factors.len() {
                let factor = term.factors[f_idx];
                if factor.register >= registers.len() {
                    return Err(CostCircuitError::RegisterOutOfBounds {
                        index: factor.register,
                        len: registers.len(),
                    });
                }
                if registers[factor.register] < factor.degree {
                    is_zero = true;
                }
                f_idx += 1;
            }
            if !is_zero {
                charge_eval_work(&mut spent, term.factors.len() as u128, max_work)?;
                let mut prod: u128 = u128::from(term.numerator);
                let mut m_idx = 0;
                while m_idx < term.factors.len() {
                    let factor = term.factors[m_idx];
                    let val = u128::from(registers[factor.register]);
                    let deg = u128::from(factor.degree);
                    let rem = val - deg;
                    let k_eff = if deg < rem { deg } else { rem };
                    // C(132, 66) > u128::MAX, so binom_checked_u128 executes at most 66 steps.
                    let binom_steps = if k_eff < 66 { k_eff } else { 66 };
                    charge_eval_work(&mut spent, binom_steps, max_work)?;
                    let bin = binom_checked_u128(val, deg).ok_or(CostCircuitError::Overflow)?;
                    prod = prod.checked_mul(bin).ok_or(CostCircuitError::Overflow)?;
                    m_idx += 1;
                }
                total_num = total_num
                    .checked_add(prod)
                    .ok_or(CostCircuitError::Overflow)?;
            }
            t_idx += 1;
        }
        let den = NonZeroU128::from(self.denominator);
        let quote = ceil_div_u128(total_num, den);
        u64::try_from(quote).map_err(|_| CostCircuitError::Overflow)
    }
}

/// Append-only incremental bank for ordered quadratic sums `Q = sum_{i < j} a_i * b_j`.
///
/// Supports `O(1)` checked append with fail-atomic overflow semantics (failed
/// operations leave `self` unchanged). For exact `O(1)` LIFO unwinding backed
/// by authoritative entries, use [`TelescopeStack`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TelescopeBank {
    sum_a: u64,
    sum_b: u64,
    ordered_quad: u64,
    len: u64,
}

impl TelescopeBank {
    /// Empty bank `(0, 0, 0)` with zero entries.
    pub const ZERO: Self = Self {
        sum_a: 0,
        sum_b: 0,
        ordered_quad: 0,
        len: 0,
    };

    /// Creates an empty telescope bank.
    #[must_use]
    pub const fn new() -> Self {
        Self::ZERO
    }

    /// Running prefix sum `A = sum_i a_i`.
    #[must_use]
    pub const fn sum_a(&self) -> u64 {
        self.sum_a
    }

    /// Running prefix sum `B = sum_i b_i`.
    #[must_use]
    pub const fn sum_b(&self) -> u64 {
        self.sum_b
    }

    /// Exact ordered pairwise quadratic sum `Q = sum_{i < j} a_i * b_j`.
    #[must_use]
    pub const fn ordered_quad(&self) -> u64 {
        self.ordered_quad
    }

    /// Number of pairs accumulated in this bank.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.len
    }

    /// Returns `true` if no pairs have been appended.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Appends `(a, b)` in `O(1)`. Leaves `self` unchanged on `u64` overflow.
    pub fn append(&mut self, a: u64, b: u64) -> Result<(), CostCircuitError> {
        let next_len = self.len.checked_add(1).ok_or(CostCircuitError::Overflow)?;
        let next_a = self
            .sum_a
            .checked_add(a)
            .ok_or(CostCircuitError::Overflow)?;
        let next_b = self
            .sum_b
            .checked_add(b)
            .ok_or(CostCircuitError::Overflow)?;
        let delta_q = self
            .sum_a
            .checked_mul(b)
            .ok_or(CostCircuitError::Overflow)?;
        let next_q = self
            .ordered_quad
            .checked_add(delta_q)
            .ok_or(CostCircuitError::Overflow)?;
        self.sum_a = next_a;
        self.sum_b = next_b;
        self.ordered_quad = next_q;
        self.len = next_len;
        Ok(())
    }

    /// Unwinds the verified last appended pair `(a, b)` in `O(1)`.
    ///
    /// Restricted to crate-internal callers (such as [`TelescopeStack`]) that hold
    /// the authoritative LIFO entry so forged or out-of-order pops cannot corrupt `Q`.
    fn pop_verified_last(&mut self, a: u64, b: u64) -> bool {
        let Some(prev_len) = self.len.checked_sub(1) else {
            return false;
        };
        let Some(prev_a) = self.sum_a.checked_sub(a) else {
            return false;
        };
        let Some(prev_b) = self.sum_b.checked_sub(b) else {
            return false;
        };
        let Some(delta_q) = prev_a.checked_mul(b) else {
            return false;
        };
        let Some(prev_q) = self.ordered_quad.checked_sub(delta_q) else {
            return false;
        };
        if prev_len <= 1 && prev_q != 0 {
            return false;
        }
        self.sum_a = prev_a;
        self.sum_b = prev_b;
        self.ordered_quad = prev_q;
        self.len = prev_len;
        true
    }
}

/// Fixed-capacity `#![no_std]` LIFO stack maintaining an exact [`TelescopeBank`].
///
/// Pairing the authoritative entry stack with [`TelescopeBank`] enforces LIFO
/// unwinding by construction so callers cannot pop an empty bank or pass a
/// mismatched `(a, b)` pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TelescopeStack<const N: usize> {
    bank: TelescopeBank,
    entries: [(u64, u64); N],
    len: usize,
}

impl<const N: usize> Default for TelescopeStack<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> TelescopeStack<N> {
    /// Creates an empty fixed-capacity telescope stack.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            bank: TelescopeBank::ZERO,
            entries: [(0, 0); N],
            len: 0,
        }
    }

    /// Returns the live incremental [`TelescopeBank`] summary registers.
    #[must_use]
    pub const fn bank(&self) -> &TelescopeBank {
        &self.bank
    }

    /// Number of active entries on the stack.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the stack contains no entries.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time maximum capacity `N`.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        N
    }

    /// Active `(a, b)` entries in push order.
    #[must_use]
    pub fn entries(&self) -> &[(u64, u64)] {
        &self.entries[..self.len]
    }

    /// Pushes `(a, b)` in `O(1)`. Fail-atomic on capacity or `u64` overflow error.
    pub fn push(&mut self, a: u64, b: u64) -> Result<(), CostCircuitError> {
        if self.len == N {
            return Err(CostCircuitError::CapacityExceeded);
        }
        self.bank.append(a, b)?;
        self.entries[self.len] = (a, b);
        self.len += 1;
        Ok(())
    }

    /// Pops the most recently pushed `(a, b)` pair in `O(1)` and unwinds the bank.
    pub fn pop(&mut self) -> Option<(u64, u64)> {
        if self.len == 0 {
            return None;
        }
        let (a, b) = self.entries[self.len - 1];
        if !self.bank.pop_verified_last(a, b) {
            return None;
        }
        self.len -= 1;
        self.entries[self.len] = (0, 0);
        Some((a, b))
    }
}

/// Append-only exact integer geometric bucket `(count, sum)` for clipped-sum queries
/// `sum_i min(l_i, x)` with `l_i in [lower, upper]`.
///
/// Guarantees `clipped(x) <= estimate_clipped(x)` and
/// `lower * estimate_clipped(x) <= upper * clipped(x)` with zero floating point.
/// For dynamic multiset deletions with membership verification, use [`ClippedBucketBag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ClippedBucket {
    lower: u64,
    upper: u64,
    count: u64,
    sum: u64,
}

impl ClippedBucket {
    /// Creates an empty bucket covering `[lower, upper]`.
    pub const fn new(lower: u64, upper: u64) -> Result<Self, CostCircuitError> {
        if lower > upper {
            return Err(CostCircuitError::InvalidBucketRange { lower, upper });
        }
        Ok(Self {
            lower,
            upper,
            count: 0,
            sum: 0,
        })
    }

    /// Inclusive lower bound of admitted item lengths.
    #[must_use]
    pub const fn lower(&self) -> u64 {
        self.lower
    }

    /// Inclusive upper bound of admitted item lengths.
    #[must_use]
    pub const fn upper(&self) -> u64 {
        self.upper
    }

    /// Number of active items in this bucket.
    #[must_use]
    pub const fn count(&self) -> u64 {
        self.count
    }

    /// Exact sum of active item lengths in this bucket.
    #[must_use]
    pub const fn sum(&self) -> u64 {
        self.sum
    }

    /// Inserts an item length in `[lower, upper]`. Fail-atomic on range or overflow error.
    pub fn insert(&mut self, value: u64) -> Result<(), CostCircuitError> {
        if value < self.lower || value > self.upper {
            return Err(CostCircuitError::BucketItemOutOfRange {
                value,
                lower: self.lower,
                upper: self.upper,
            });
        }
        let next_count = self
            .count
            .checked_add(1)
            .ok_or(CostCircuitError::Overflow)?;
        let next_sum = self
            .sum
            .checked_add(value)
            .ok_or(CostCircuitError::Overflow)?;
        self.count = next_count;
        self.sum = next_sum;
        Ok(())
    }

    /// Removes one verified active item length in `[lower, upper]`.
    ///
    /// Restricted to crate-internal callers (such as [`ClippedBucketBag`]) that
    /// verify multiset membership before decrementing, and additionally guards
    /// the residual sum bounds `next_count * lower <= next_sum <= next_count * upper`.
    fn remove_verified(&mut self, value: u64) -> bool {
        if value < self.lower || value > self.upper {
            return false;
        }
        let Some(next_count) = self.count.checked_sub(1) else {
            return false;
        };
        let Some(next_sum) = self.sum.checked_sub(value) else {
            return false;
        };
        let min_sum = u128::from(next_count) * u128::from(self.lower);
        let max_sum = u128::from(next_count) * u128::from(self.upper);
        let next_sum_128 = u128::from(next_sum);
        if next_sum_128 < min_sum || next_sum_128 > max_sum {
            return false;
        }
        self.count = next_count;
        self.sum = next_sum;
        true
    }

    /// Overflow-free upper bound `min(sum, count * x)` for `sum_i min(l_i, x)`.
    ///
    /// Guards `x > sum / count` before multiplying so `count * x <= sum <= u64::MAX`
    /// holds unconditionally in the multiplication branch.
    #[must_use]
    pub const fn estimate_clipped(&self, x: u64) -> u64 {
        if self.count == 0 {
            0
        } else if x > self.sum / self.count {
            self.sum
        } else {
            self.count * x
        }
    }
}

/// Fixed-capacity `#![no_std]` multiset container pairing authoritative active
/// item lengths with a [`ClippedBucket`] summary register.
///
/// Verifies membership before every deletion so duplicate or fabricated removals
/// cannot corrupt the Theorem O4 upper-bound invariant.
#[derive(Clone, Debug)]
pub struct ClippedBucketBag<const N: usize> {
    bucket: ClippedBucket,
    items: [u64; N],
    len: usize,
}

impl<const N: usize> ClippedBucketBag<N> {
    /// Creates an empty fixed-capacity bucket bag covering `[lower, upper]`.
    pub const fn new(lower: u64, upper: u64) -> Result<Self, CostCircuitError> {
        let bucket = match ClippedBucket::new(lower, upper) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        Ok(Self {
            bucket,
            items: [0; N],
            len: 0,
        })
    }

    /// Returns the live [`ClippedBucket`] summary registers.
    #[must_use]
    pub const fn bucket(&self) -> &ClippedBucket {
        &self.bucket
    }

    /// Number of active items stored in the bag.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no active items are stored.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time maximum capacity `N`.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        N
    }

    /// Slice of currently active items (order is unspecified after deletions).
    #[must_use]
    pub fn items(&self) -> &[u64] {
        &self.items[..self.len]
    }

    /// Inserts one item length in `[lower, upper]`. Fail-atomic on range, capacity, or overflow error.
    pub fn insert(&mut self, value: u64) -> Result<(), CostCircuitError> {
        if value < self.bucket.lower || value > self.bucket.upper {
            return Err(CostCircuitError::BucketItemOutOfRange {
                value,
                lower: self.bucket.lower,
                upper: self.bucket.upper,
            });
        }
        if self.len == N {
            return Err(CostCircuitError::CapacityExceeded);
        }
        self.bucket.insert(value)?;
        self.items[self.len] = value;
        self.len += 1;
        Ok(())
    }

    /// Removes one occurrence of `value` if currently present in the bag.
    ///
    /// Fail-atomic on range error or missing item.
    pub fn remove_value(&mut self, value: u64) -> Result<(), CostCircuitError> {
        if value < self.bucket.lower || value > self.bucket.upper {
            return Err(CostCircuitError::BucketItemOutOfRange {
                value,
                lower: self.bucket.lower,
                upper: self.bucket.upper,
            });
        }
        let mut found: Option<usize> = None;
        let mut idx = 0;
        while idx < self.len {
            if self.items[idx] == value {
                found = Some(idx);
                break;
            }
            idx += 1;
        }
        let Some(pos) = found else {
            return Err(CostCircuitError::ItemNotPresent { value });
        };
        if !self.bucket.remove_verified(value) {
            return Err(CostCircuitError::ItemNotPresent { value });
        }
        self.len -= 1;
        self.items[pos] = self.items[self.len];
        self.items[self.len] = 0;
        Ok(())
    }

    /// Overflow-free upper bound `min(sum, count * x)` for `sum_i min(l_i, x)`.
    #[must_use]
    pub const fn estimate_clipped(&self, x: u64) -> u64 {
        self.bucket.estimate_clipped(x)
    }
}

/// Sequential block work signature `(delta, peak)` with invariant `delta <= peak`,
/// forming a monotone monoid under `(d1, p1) o (d2, p2) = (d1 + d2, max(p1, d1 + p2))`
///.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BlockSignature {
    delta: u64,
    peak: u64,
}

impl BlockSignature {
    /// Monoid identity `(0, 0)`.
    pub const IDENTITY: Self = Self { delta: 0, peak: 0 };

    /// Constructs a validated block signature enforcing `delta <= peak`.
    pub const fn new(delta: u64, peak: u64) -> Result<Self, CostCircuitError> {
        if delta > peak {
            return Err(CostCircuitError::InvalidSignature { delta, peak });
        }
        Ok(Self { delta, peak })
    }

    /// Net irreversible work committed by the block.
    #[must_use]
    pub const fn delta(&self) -> u64 {
        self.delta
    }

    /// Peak reservation required during the block (`>= delta`).
    #[must_use]
    pub const fn peak(&self) -> u64 {
        self.peak
    }

    /// Checked sequential composition `self o next`.
    ///
    /// Preserves `delta <= peak` whenever `self` and `next` satisfy it.
    #[must_use]
    pub const fn compose(self, next: Self) -> Option<Self> {
        let Some(delta) = self.delta.checked_add(next.delta) else {
            return None;
        };
        let Some(shifted_peak) = self.delta.checked_add(next.peak) else {
            return None;
        };
        let peak = if self.peak >= shifted_peak {
            self.peak
        } else {
            shifted_peak
        };
        Some(Self { delta, peak })
    }
}

/// Validated per-stage `(actual, upper)` work bounds enforcing `actual <= upper`
/// for three-architecture comparisons (Theorem C6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StageBounds {
    actual: u64,
    upper: u64,
}

impl StageBounds {
    /// Constructs a validated stage bound requiring `actual <= upper`.
    pub const fn new(actual: u64, upper: u64) -> Result<Self, CostCircuitError> {
        if actual > upper {
            return Err(CostCircuitError::InvalidStageBounds { actual, upper });
        }
        Ok(Self { actual, upper })
    }

    /// Actual stage work `a_j`.
    #[must_use]
    pub const fn actual(&self) -> u64 {
        self.actual
    }

    /// Sound pre-commit stage envelope `u_j >= a_j`.
    #[must_use]
    pub const fn upper(&self) -> u64 {
        self.upper
    }
}

/// Computes exact total actual work `sum_j a_j` (checked `u64`).
pub fn exact_total(stages: &[StageBounds]) -> Result<u64, CostCircuitError> {
    let mut sum: u64 = 0;
    let mut i = 0;
    while i < stages.len() {
        sum = sum
            .checked_add(stages[i].actual)
            .ok_or(CostCircuitError::Overflow)?;
        i += 1;
    }
    Ok(sum)
}

/// Computes lump-sum reservation total `sum_j u_j` (checked `u64`).
pub fn lump_total(stages: &[StageBounds]) -> Result<u64, CostCircuitError> {
    let mut sum: u64 = 0;
    let mut i = 0;
    while i < stages.len() {
        sum = sum
            .checked_add(stages[i].upper)
            .ok_or(CostCircuitError::Overflow)?;
        i += 1;
    }
    Ok(sum)
}

/// Computes hold-and-settle peak `max_j (sum_{i < j} a_i + u_j)` (checked `u64`).
pub fn hold_peak(stages: &[StageBounds]) -> Result<u64, CostCircuitError> {
    let mut pref: u64 = 0;
    let mut peak: u64 = 0;
    let mut i = 0;
    while i < stages.len() {
        let s = stages[i];
        let stage_peak = pref
            .checked_add(s.upper)
            .ok_or(CostCircuitError::Overflow)?;
        if stage_peak > peak {
            peak = stage_peak;
        }
        pref = pref
            .checked_add(s.actual)
            .ok_or(CostCircuitError::Overflow)?;
        i += 1;
    }
    Ok(peak)
}

/// Exact Theorem C6 equality test: returns `true` iff mathematical `hold_peak == lump_total`.
///
/// Holds iff `stages` is empty or some index `j` has zero preceding slack
/// (`a_i == u_i` for all `i < j`) and zero succeeding envelope (`u_i == 0`
/// for all `i > j`). Compares exact mathematical totals in the natural numbers
/// even when checked `u64` evaluation of [`hold_peak`] or [`lump_total`] would
/// return [`CostCircuitError::Overflow`].
#[must_use]
pub fn hold_equals_lump(stages: &[StageBounds]) -> bool {
    if stages.is_empty() {
        return true;
    }
    // Find the last index whose upper envelope is strictly positive.
    // Any valid witness `j` must satisfy `j >= last_nonzero` so suffix upper sums to 0.
    // Every `i < j` must have `actual == upper`. Thus a witness exists iff
    // `actual == upper` holds for all `i < last_nonzero` (or all uppers are 0).
    let mut last_nonzero: Option<usize> = None;
    let mut idx = stages.len();
    while idx > 0 {
        idx -= 1;
        if stages[idx].upper > 0 {
            last_nonzero = Some(idx);
            break;
        }
    }
    let Some(pivot) = last_nonzero else {
        return true;
    };
    let mut i = 0;
    while i < pivot {
        if stages[i].actual != stages[i].upper {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(feature = "alloc")]
fn checked_table_cells(
    rows: usize,
    cols: usize,
    max_cells: usize,
) -> Result<usize, CostCircuitError> {
    let cells = rows
        .checked_mul(cols)
        .ok_or(CostCircuitError::ScratchBudgetExceeded {
            requested_cells: usize::MAX,
            max_cells,
        })?;
    if cells > max_cells {
        return Err(CostCircuitError::ScratchBudgetExceeded {
            requested_cells: cells,
            max_cells,
        });
    }
    Ok(cells)
}

#[cfg(feature = "alloc")]
fn checked_sum_cells(parts: &[usize], max_cells: usize) -> Result<usize, CostCircuitError> {
    let mut total = 0usize;
    for &part in parts {
        total = total
            .checked_add(part)
            .ok_or(CostCircuitError::ScratchBudgetExceeded {
                requested_cells: usize::MAX,
                max_cells,
            })?;
    }
    if total > max_cells {
        return Err(CostCircuitError::ScratchBudgetExceeded {
            requested_cells: total,
            max_cells,
        });
    }
    Ok(total)
}

#[cfg(feature = "alloc")]
fn check_work_budget(work: u128, max_work: u64) -> Result<(), CostCircuitError> {
    if work > u128::from(max_work) {
        return Err(CostCircuitError::WorkBudgetExceeded {
            requested_work: u64::try_from(work).unwrap_or(u64::MAX),
            max_work,
        });
    }
    Ok(())
}

#[cfg(feature = "alloc")]
fn legal_edge_pairs(num_legal: usize) -> u128 {
    let n = num_legal as u128;
    n.saturating_mul(n.saturating_sub(1)) / 2
}

#[cfg(feature = "alloc")]
fn try_vec_with_capacity<T>(cap: usize) -> Result<Vec<T>, CostCircuitError> {
    let mut v = Vec::new();
    v.try_reserve_exact(cap)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    Ok(v)
}

#[cfg(feature = "alloc")]
fn try_vec_filled<T: Copy>(len: usize, value: T) -> Result<Vec<T>, CostCircuitError> {
    let mut v = try_vec_with_capacity(len)?;
    v.resize(len, value);
    Ok(v)
}

#[cfg(feature = "alloc")]
fn sum_u128_checked(values: &[u64]) -> Result<u128, CostCircuitError> {
    let mut acc = 0u128;
    for &v in values {
        acc = acc
            .checked_add(u128::from(v))
            .ok_or(CostCircuitError::Overflow)?;
    }
    Ok(acc)
}

#[cfg(feature = "alloc")]
fn collect_legal_cuts(legal: &[bool], num_legal: usize) -> Result<Vec<usize>, CostCircuitError> {
    let mut cuts = try_vec_with_capacity(num_legal)?;
    for (idx, &is_legal) in legal.iter().enumerate() {
        if is_legal {
            cuts.push(idx);
        }
    }
    Ok(cuts)
}

/// Offline optimal cut schedule produced by [`plan_scalar_cuts`].
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutPlan {
    /// Minimum achievable peak budget across all admissible partitions.
    pub peak: u64,
    /// Strictly increasing legal cut endpoints `[0, c_1, ..., m]`.
    pub cuts: Vec<usize>,
}

/// Exact scalar fixed-prefix chain cut placement DP indexed over legal endpoints (Theorem C2).
///
/// Given `m = actual.len()` stages, legal endpoint flags `legal` of length `m + 1`
/// (requiring `legal[0] && legal[m]`), a block upper-envelope oracle `upper(i, j)`
/// returning `Some(u)` for admissible intervals `[i, j)` (`i < j`), and maximum block
/// count `max_blocks`, returns `Ok(Some(CutPlan))` with the globally minimal peak
/// reservation and reconstructing cut schedule, or `Ok(None)` when no admissible
/// partition exists within `max_blocks` blocks.
///
/// Each legal interval `[i, j)` is queried on `upper(i, j)` at most once and cached
/// across DP layers, so callers do not need to guard against repeated queries and
/// non-idempotent closures cannot produce inconsistent DP rows. All heap allocations
/// (index tables, prefix tables, cached edge peaks, DP table, and cut output) are
/// bounded upfront by [`MAX_PLANNER_CELLS`] with fallible allocation.
///
/// Upfront work checking against [`MAX_PLANNER_WORK`] bounds planner-owned scans,
/// table fills, DP transitions, and the number of `upper` invocations (one unit per
/// callback). Callers that need an end-to-end synchronous work bound must supply a
/// bounded-time (ideally `O(1)`) `upper` callback, such as prefix-sum differences.
#[cfg(feature = "alloc")]
pub fn plan_scalar_cuts<F>(
    actual: &[u64],
    legal: &[bool],
    max_blocks: usize,
    upper: F,
) -> Result<Option<CutPlan>, CostCircuitError>
where
    F: Fn(usize, usize) -> Option<u64>,
{
    plan_scalar_cuts_with_limits(
        actual,
        legal,
        max_blocks,
        upper,
        MAX_PLANNER_CELLS,
        MAX_PLANNER_WORK,
    )
}

#[cfg(feature = "alloc")]
fn plan_scalar_cuts_with_limits<F>(
    actual: &[u64],
    legal: &[bool],
    max_blocks: usize,
    upper: F,
    max_cells: usize,
    max_work: u64,
) -> Result<Option<CutPlan>, CostCircuitError>
where
    F: Fn(usize, usize) -> Option<u64>,
{
    let m = actual.len();
    if legal.len() != m + 1 || !legal[0] || !legal[m] {
        return Err(CostCircuitError::InvalidCutInput);
    }
    if m == 0 {
        let mut cuts = try_vec_with_capacity(1)?;
        cuts.push(0);
        return Ok(Some(CutPlan { peak: 0, cuts }));
    }
    if max_blocks == 0 {
        return Ok(None);
    }
    // Single-block minimum work: count legal endpoints (`m + 1`), sum `actual` (`m`),
    // interval visit + oracle call + validation + store (`4`), and 2-element cut output (`2`).
    let legal_scan_one = (m as u128).saturating_add(1);
    check_work_budget(
        legal_scan_one.saturating_add(m as u128).saturating_add(6),
        max_work,
    )?;

    let num_legal = legal.iter().filter(|&&b| b).count();
    let effective_blocks = max_blocks.min(num_legal - 1);

    // Single-block chains have only one admissible partition `[0, m]`, requiring zero DP scratch.
    if effective_blocks == 1 {
        let block_actual = sum_u128_checked(actual)?;
        let Some(u_0m) = upper(0, m) else {
            return Ok(None);
        };
        if u128::from(u_0m) < block_actual {
            return Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: m });
        }
        let mut cuts = try_vec_with_capacity(2)?;
        cuts.push(0);
        cuts.push(m);
        return Ok(Some(CutPlan { peak: u_0m, cuts }));
    }

    let edge_cells = checked_table_cells(num_legal, num_legal, max_cells)?;
    let dp_cells = checked_table_cells(effective_blocks + 1, num_legal, max_cells)?;
    let out_cells = effective_blocks + 1;
    let total_cells = checked_sum_cells(
        &[num_legal, num_legal, edge_cells, dp_cells, out_cells],
        max_cells,
    )?;

    let pairs = legal_edge_pairs(num_legal);
    // Cumulative worst-case abstract work cost across every loop, visit, and store:
    // - two `legal` scans (`2 * (m + 1)`) and `actual` prefix scan (`m`),
    // - edge precomputation (`num_legal - 1` outer + `4 * pairs` for pair visit, oracle call,
    //   bound check, and table store),
    // - DP layers (`effective_blocks` outer + `2 * effective_blocks * (num_legal - 1)` for
    //   destination visit and store + `2 * effective_blocks * pairs` for transition visit and update),
    // - scratch fills (`total_cells`), base-row init (`effective_blocks + 1`),
    //   and cut reconstruction + reversal (`2 * effective_blocks + 1`).
    let scan_work = legal_scan_one.saturating_mul(2).saturating_add(m as u128);
    let edge_and_oracle_work = ((num_legal - 1) as u128).saturating_add(pairs.saturating_mul(4));
    let per_layer_work = 1u128
        .saturating_add(((num_legal - 1) as u128).saturating_mul(2))
        .saturating_add(pairs.saturating_mul(2));
    let dp_work = (effective_blocks as u128).saturating_mul(per_layer_work);
    let overhead = (total_cells as u128)
        .saturating_add((effective_blocks as u128).saturating_mul(3))
        .saturating_add(2);
    check_work_budget(
        scan_work
            .saturating_add(edge_and_oracle_work)
            .saturating_add(dp_work)
            .saturating_add(overhead),
        max_work,
    )?;
    let legal_cuts = collect_legal_cuts(legal, num_legal)?;

    // Compute prefix sums only at legal cut positions in u128 so overflowing non-optimal
    // candidates never abort the search while a u64-representable optimum exists.
    let mut legal_prefix = try_vec_with_capacity::<u128>(num_legal)?;
    legal_prefix.push(0u128);
    let mut acc = 0u128;
    let mut next_cut = 1usize;
    for (stage_idx, &a) in actual.iter().enumerate() {
        acc = acc
            .checked_add(u128::from(a))
            .ok_or(CostCircuitError::Overflow)?;
        if stage_idx + 1 == legal_cuts[next_cut] {
            legal_prefix.push(acc);
            next_cut += 1;
        }
    }

    // Query and validate each legal interval `[start, end)` exactly once.
    let mut edge_peak: Vec<Option<u128>> = try_vec_filled(edge_cells, None)?;
    for li in 0..(num_legal - 1) {
        let start = legal_cuts[li];
        let pref_start = legal_prefix[li];
        for lj in (li + 1)..num_legal {
            let end = legal_cuts[lj];
            let Some(u_ij) = upper(start, end) else {
                continue;
            };
            let block_actual = legal_prefix[lj] - pref_start;
            if u128::from(u_ij) < block_actual {
                return Err(CostCircuitError::UndersizedBlockQuote { start, end });
            }
            edge_peak[li * num_legal + lj] = pref_start.checked_add(u128::from(u_ij));
        }
    }

    // Flat dp[b * num_legal + lj] = Option<(min_peak_u128, predecessor_legal_idx)>
    // using at most b blocks for [0, legal_cuts[lj]].
    let mut dp: Vec<Option<(u128, usize)>> = try_vec_filled(dp_cells, None)?;
    for b in 0..=effective_blocks {
        dp[b * num_legal] = Some((0, 0));
    }

    for b in 1..=effective_blocks {
        let prev_row = (b - 1) * num_legal;
        let cur_row = b * num_legal;
        for lj in 1..num_legal {
            let mut best: Option<(u128, usize)> = None;
            for li in 0..lj {
                let Some((prev_peak, _)) = dp[prev_row + li] else {
                    continue;
                };
                let Some(block_peak) = edge_peak[li * num_legal + lj] else {
                    continue;
                };
                let cand = prev_peak.max(block_peak);
                if best.is_none_or(|(best_peak, _)| cand < best_peak) {
                    best = Some((cand, li));
                }
            }
            dp[cur_row + lj] = best;
        }
    }

    let last_legal = num_legal - 1;
    let Some((opt_peak_u128, _)) = dp[effective_blocks * num_legal + last_legal] else {
        return Ok(None);
    };
    let opt_peak = u64::try_from(opt_peak_u128).map_err(|_| CostCircuitError::Overflow)?;
    let mut rev_cuts = try_vec_with_capacity::<usize>(effective_blocks + 1)?;
    let mut cur_b = effective_blocks;
    let mut cur_lj = last_legal;
    rev_cuts.push(legal_cuts[cur_lj]);
    while cur_lj > 0 {
        let (_, prev_li) =
            dp[cur_b * num_legal + cur_lj].ok_or(CostCircuitError::InvalidCutInput)?;
        rev_cuts.push(legal_cuts[prev_li]);
        cur_lj = prev_li;
        cur_b -= 1;
    }
    rev_cuts.reverse();
    Ok(Some(CutPlan {
        peak: opt_peak,
        cuts: rev_cuts,
    }))
}

/// Exact polynomial multi-axis target feasibility reachability indexed over legal endpoints (Theorem C3).
///
/// Decides whether there exists an admissible partition of `[0, m]` into at most
/// `max_blocks` legal blocks such that for EVERY axis `ax in 0..D` and EVERY block `[i, j)`,
/// `prefix[ax][i] + upper(ax, i, j) <= budget[ax]`.
/// Returns a feasible ascending cut list `[0, ..., m]` when one exists.
///
/// Validates every axis quote on each examined legal edge before finalizing edge
/// feasibility, so feasibility and error reporting are invariant under axis
/// permutations whenever `upper` assigns each logical `(axis, interval)` a fixed
/// quote independent of callback invocation order. All heap allocations (index
/// tables, prefix tables, edge table, predecessor table, and cut output) are
/// bounded upfront by [`MAX_PLANNER_CELLS`] with fallible allocation.
///
/// Upfront work checking against [`MAX_PLANNER_WORK`] bounds planner-owned scans,
/// axis validation, table fills, reachability transitions, and the number of `upper`
/// invocations (one unit per callback). Callers that need an end-to-end synchronous
/// work bound must supply a bounded-time (ideally `O(1)`) `upper` callback, such as
/// prefix-sum differences.
#[cfg(feature = "alloc")]
pub fn check_multiaxis_feasible<F>(
    actual_by_axis: &[&[u64]],
    legal: &[bool],
    budget_by_axis: &[u64],
    max_blocks: usize,
    upper: F,
) -> Result<Option<Vec<usize>>, CostCircuitError>
where
    F: Fn(usize, usize, usize) -> Option<u64>,
{
    check_multiaxis_feasible_with_limits(
        actual_by_axis,
        legal,
        budget_by_axis,
        max_blocks,
        upper,
        MAX_PLANNER_CELLS,
        MAX_PLANNER_WORK,
    )
}

#[cfg(feature = "alloc")]
fn check_multiaxis_feasible_with_limits<F>(
    actual_by_axis: &[&[u64]],
    legal: &[bool],
    budget_by_axis: &[u64],
    max_blocks: usize,
    upper: F,
    max_cells: usize,
    max_work: u64,
) -> Result<Option<Vec<usize>>, CostCircuitError>
where
    F: Fn(usize, usize, usize) -> Option<u64>,
{
    let axes = actual_by_axis.len();
    if budget_by_axis.len() != axes || legal.is_empty() {
        return Err(CostCircuitError::InvalidCutInput);
    }
    let m = legal.len() - 1;
    if !legal[0] || !legal[m] {
        return Err(CostCircuitError::InvalidCutInput);
    }
    let axis_val_work = axes as u128;
    check_work_budget(axis_val_work, max_work)?;
    for &axis_actual in actual_by_axis {
        if axis_actual.len() != m {
            return Err(CostCircuitError::InvalidCutInput);
        }
    }
    if m == 0 {
        check_work_budget(axis_val_work.saturating_add(1), max_work)?;
        let mut cuts = try_vec_with_capacity(1)?;
        cuts.push(0);
        return Ok(Some(cuts));
    }
    if max_blocks == 0 {
        return Ok(None);
    }
    let legal_scan_one = (m as u128).saturating_add(1);
    let prefix_scan_work = (axes as u128).saturating_mul(m as u128);
    // Single-block minimum work (matching the general path's per-edge accounting):
    // axis validation (`axes`), one `legal` scan (`m + 1`), per-axis loop + prefix sums
    // (`axes + axes * m`), one edge visit + store (`2`) + per-axis oracle call and
    // quote/budget check (`2 * axes`), and 2-element cut output (`2`).
    let single_block_edge_work = 2u128.saturating_add((axes as u128).saturating_mul(3));
    check_work_budget(
        axis_val_work
            .saturating_add(legal_scan_one)
            .saturating_add(prefix_scan_work)
            .saturating_add(single_block_edge_work)
            .saturating_add(2),
        max_work,
    )?;

    let num_legal = legal.iter().filter(|&&b| b).count();
    let effective_blocks = max_blocks.min(num_legal - 1);

    // Single-block chains have only one admissible partition `[0, m]`, requiring zero table scratch.
    if effective_blocks == 1 {
        let mut ok = true;
        for ax in 0..axes {
            let block_actual = sum_u128_checked(actual_by_axis[ax])?;
            let Some(u_0m) = upper(ax, 0, m) else {
                ok = false;
                continue;
            };
            if u128::from(u_0m) < block_actual {
                return Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: m });
            }
            if u_0m > budget_by_axis[ax] {
                ok = false;
            }
        }
        if !ok {
            return Ok(None);
        }
        let mut cuts = try_vec_with_capacity(2)?;
        cuts.push(0);
        cuts.push(m);
        return Ok(Some(cuts));
    }

    let prefix_cells = checked_table_cells(axes, num_legal, max_cells)?;
    let edge_cells = checked_table_cells(num_legal, num_legal, max_cells)?;
    let pred_cells = checked_table_cells(effective_blocks + 1, num_legal, max_cells)?;
    let out_cells = effective_blocks + 1;
    let total_cells = checked_sum_cells(
        &[num_legal, prefix_cells, edge_cells, pred_cells, out_cells],
        max_cells,
    )?;

    let pairs = legal_edge_pairs(num_legal);
    let legal_scans = legal_scan_one.saturating_mul(2);
    // Cumulative worst-case abstract work cost across every loop, visit, and store:
    // - axis validation (`axes`), two `legal` scans (`2 * (m + 1)`), prefix outer+inner (`axes + axes * m`),
    // - edge feasibility (`num_legal - 1` outer + `2 * pairs` for pair visit and table store
    //   + `2 * axes * pairs` for per-axis oracle call and quote/budget checks),
    // - layered reachability (`effective_blocks` outer + `2 * effective_blocks * (num_legal - 1)` for
    //   destination visit and store + `2 * effective_blocks * pairs` for transition visit and check),
    // - scratch fills (`total_cells`), base-row init (`effective_blocks + 1`),
    //   and cut reconstruction + reversal (`2 * effective_blocks + 1`).
    let edge_and_oracle_work = ((num_legal - 1) as u128)
        .saturating_add(pairs.saturating_mul(2))
        .saturating_add((axes as u128).saturating_mul(pairs).saturating_mul(2));
    let per_layer_work = 1u128
        .saturating_add(((num_legal - 1) as u128).saturating_mul(2))
        .saturating_add(pairs.saturating_mul(2));
    let reach_work = (effective_blocks as u128).saturating_mul(per_layer_work);
    let overhead = (total_cells as u128)
        .saturating_add(axes as u128)
        .saturating_add((effective_blocks as u128).saturating_mul(3))
        .saturating_add(2);
    check_work_budget(
        axis_val_work
            .saturating_add(legal_scans)
            .saturating_add(prefix_scan_work)
            .saturating_add(edge_and_oracle_work)
            .saturating_add(reach_work)
            .saturating_add(overhead),
        max_work,
    )?;

    let legal_cuts = collect_legal_cuts(legal, num_legal)?;

    // Flat prefixes[ax * num_legal + t] = sum_{0..legal_cuts[t]} actual_by_axis[ax].
    let mut prefixes = try_vec_with_capacity::<u128>(prefix_cells)?;
    for &axis_actual in actual_by_axis {
        prefixes.push(0u128);
        let mut acc = 0u128;
        let mut next_cut = 1usize;
        for (stage_idx, &a) in axis_actual.iter().enumerate() {
            acc = acc
                .checked_add(u128::from(a))
                .ok_or(CostCircuitError::Overflow)?;
            if stage_idx + 1 == legal_cuts[next_cut] {
                prefixes.push(acc);
                next_cut += 1;
            }
        }
    }

    // Precompute edge feasibility once over legal endpoint pairs, validating every axis quote.
    let mut feasible = try_vec_filled(edge_cells, false)?;
    for li in 0..(num_legal - 1) {
        let start = legal_cuts[li];
        for lj in (li + 1)..num_legal {
            let end = legal_cuts[lj];
            let mut ok = true;
            for ax in 0..axes {
                let Some(u_ij) = upper(ax, start, end) else {
                    ok = false;
                    continue;
                };
                let pref_start = prefixes[ax * num_legal + li];
                let pref_end = prefixes[ax * num_legal + lj];
                let block_actual = pref_end - pref_start;
                if u128::from(u_ij) < block_actual {
                    return Err(CostCircuitError::UndersizedBlockQuote { start, end });
                }
                match pref_start.checked_add(u128::from(u_ij)) {
                    Some(peak) if peak <= u128::from(budget_by_axis[ax]) => {}
                    _ => ok = false,
                }
            }
            feasible[li * num_legal + lj] = ok;
        }
    }

    // Layered reachability in O(num_legal^2 * effective_blocks).
    let mut pred: Vec<Option<usize>> = try_vec_filled(pred_cells, None)?;
    for b in 0..=effective_blocks {
        pred[b * num_legal] = Some(0);
    }
    for b in 1..=effective_blocks {
        let prev_row = (b - 1) * num_legal;
        let cur_row = b * num_legal;
        for lj in 1..num_legal {
            for li in 0..lj {
                if pred[prev_row + li].is_some() && feasible[li * num_legal + lj] {
                    pred[cur_row + lj] = Some(li);
                    break;
                }
            }
        }
    }
    let last_legal = num_legal - 1;
    if pred[effective_blocks * num_legal + last_legal].is_none() {
        return Ok(None);
    }
    let mut rev_cuts = try_vec_with_capacity::<usize>(effective_blocks + 1)?;
    let mut cur_b = effective_blocks;
    let mut cur_lj = last_legal;
    rev_cuts.push(legal_cuts[cur_lj]);
    while cur_lj > 0 {
        let prev_li = pred[cur_b * num_legal + cur_lj].ok_or(CostCircuitError::InvalidCutInput)?;
        rev_cuts.push(legal_cuts[prev_li]);
        cur_lj = prev_li;
        cur_b -= 1;
    }
    rev_cuts.reverse();
    Ok(Some(rev_cuts))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn cost_circuit_arithmetic_witnesses() {
        // Safe ceiling avoids (u64::MAX + 2 - 1) overflow.
        let two = NonZeroU64::new(2).unwrap();
        assert_eq!(ceil_div_u64(u64::MAX, two), 1u64 << 63);
        assert_eq!(
            ceil_div_u128(u128::MAX, NonZeroU128::new(2).unwrap()),
            1u128 << 127
        );

        // Exact u64 binomial overflow boundary: C(67, 33) fits in u64, C(68, 34) overflows u64.
        assert_eq!(binom_checked_u64(67, 33), Some(14_226_520_737_620_288_370));
        assert_eq!(binom_checked_u64(68, 34), None);
        assert_eq!(binom_checked_u64(68, 68), Some(1));
        assert_eq!(binom_checked_u64(u64::MAX, 2), None);
        assert_eq!(binom_checked_u64(u64::MAX, 1), Some(u64::MAX));
        assert_eq!(gcd_u64(0, 0), 0);
        assert_eq!(gcd_u64(48, 18), 6);

        // Descending C(132, 132) = 1 succeeds even though C(132, 66) > u128::MAX.
        assert_eq!(binom_checked_u128(132, 132), Some(1));
        assert_eq!(binom_checked_u128(132, 66), None);

        // Raw ascending multiply overflows u128 at n = 2^43 + 2, k = 3,
        // while GCD-cancelled binom_checked_u128 succeeds exactly.
        let n: u128 = (1u128 << 43) + 2;
        let expected: u128 = 113_427_455_640_351_506_780_685_873_542_877_675_520;
        assert_eq!(binom_checked_u128(n, 3), Some(expected));
        assert!(expected.checked_mul(3).is_none());

        // Zero-factor precheck avoids overflowing on C(u64::MAX, 10) * C(0, 1).
        let zero_factors = [
            CostFactor {
                register: 0,
                degree: 10,
            },
            CostFactor {
                register: 1,
                degree: 1,
            },
        ];
        let zero_terms = [CostTerm {
            numerator: 7,
            factors: &zero_factors,
        }];
        let zero_circuit = CostCircuit {
            denominator: NonZeroU64::new(1).unwrap(),
            terms: &zero_terms,
        };
        assert_eq!(zero_circuit.eval(&[u64::MAX, 0]), Ok(0));

        // Out-of-bounds register is reported even when another factor is zero.
        let oob_factors = [
            CostFactor {
                register: 0,
                degree: 1,
            },
            CostFactor {
                register: 5,
                degree: 1,
            },
        ];
        let oob_terms = [CostTerm {
            numerator: 1,
            factors: &oob_factors,
        }];
        let oob_circuit = CostCircuit {
            denominator: NonZeroU64::new(1).unwrap(),
            terms: &oob_terms,
        };
        assert_eq!(
            oob_circuit.eval(&[0]),
            Err(CostCircuitError::RegisterOutOfBounds { index: 5, len: 1 })
        );

        // Global-u128 avoids per-term ceiling refusal on x/2 + y/2 at u64::MAX.
        let fx = [CostFactor {
            register: 0,
            degree: 1,
        }];
        let fy = [CostFactor {
            register: 1,
            degree: 1,
        }];
        let half_terms = [
            CostTerm {
                numerator: 1,
                factors: &fx,
            },
            CostTerm {
                numerator: 1,
                factors: &fy,
            },
        ];
        let half_circuit = CostCircuit {
            denominator: two,
            terms: &half_terms,
        };
        assert_eq!(half_circuit.eval(&[u64::MAX, u64::MAX]), Ok(u64::MAX));

        // Budgeted evaluation stops aliased factor amplification (1,024 terms borrowing the
        // same 1,024-factor slice = 1,048,576 factor checks) before exhausting CPU.
        let shared_factors = [CostFactor {
            register: 0,
            degree: 0,
        }; 1_024];
        let aliased_terms = [CostTerm {
            numerator: 0,
            factors: &shared_factors,
        }; 1_024];
        let aliased_circuit = CostCircuit {
            denominator: NonZeroU64::new(1).unwrap(),
            terms: &aliased_terms,
        };
        assert_eq!(
            aliased_circuit.eval_with_budget(&[0], 5_000),
            Err(CostCircuitError::WorkBudgetExceeded {
                requested_work: 5_121,
                max_work: 5_000,
            })
        );
        // Tight exact-budget boundary on a single linear term: 1 header + 1 term + 1 val + 1 mul + 1 binom = 5.
        let linear_terms = [CostTerm {
            numerator: 1,
            factors: &fx,
        }];
        let linear_circuit = CostCircuit {
            denominator: NonZeroU64::new(1).unwrap(),
            terms: &linear_terms,
        };
        assert_eq!(linear_circuit.eval_with_budget(&[5], 5), Ok(5));
        assert_eq!(
            linear_circuit.eval_with_budget(&[5], 4),
            Err(CostCircuitError::WorkBudgetExceeded {
                requested_work: 5,
                max_work: 4,
            })
        );
    }

    #[test]
    fn telescope_stack_and_bank_fail_atomic_and_lifo_exact() {
        let mut stack = TelescopeStack::<3>::new();
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);
        stack.push(3, 5).unwrap();
        stack.push(7, 2).unwrap();
        stack.push(4, 9).unwrap();
        // Q = 3*2 + 3*9 + 7*9 = 6 + 27 + 63 = 96.
        assert_eq!(stack.len(), 3);
        assert_eq!(stack.bank().len(), 3);
        assert_eq!(stack.bank().sum_a(), 14);
        assert_eq!(stack.bank().sum_b(), 16);
        assert_eq!(stack.bank().ordered_quad(), 96);

        // Capacity overflow leaves stack and bank completely unchanged.
        let snap = stack.clone();
        assert_eq!(stack.push(1, 1), Err(CostCircuitError::CapacityExceeded));
        assert_eq!(stack, snap);

        // Arithmetic overflow leaves stack and bank completely unchanged.
        let mut bank = *stack.bank();
        assert_eq!(bank.append(u64::MAX, 1), Err(CostCircuitError::Overflow));
        assert_eq!(bank, *stack.bank());

        // Exact LIFO pop sequence unwinds authoritative entries back to ZERO.
        assert_eq!(stack.pop(), Some((4, 9)));
        assert_eq!(stack.bank().ordered_quad(), 6);
        assert_eq!(stack.pop(), Some((7, 2)));
        assert_eq!(stack.bank().ordered_quad(), 0);
        assert_eq!(stack.pop(), Some((3, 5)));
        assert_eq!(*stack.bank(), TelescopeBank::ZERO);
        assert_eq!(stack.pop(), None);

        // Regression: asymmetric pairs [(2, 0), (0, 3)] always unwind in strict LIFO order.
        let mut asym = TelescopeStack::<2>::new();
        asym.push(2, 0).unwrap();
        asym.push(0, 3).unwrap();
        assert_eq!(asym.bank().ordered_quad(), 6);
        assert_eq!(asym.pop(), Some((0, 3)));
        assert_eq!(asym.bank().ordered_quad(), 0);
        assert_eq!(asym.pop(), Some((2, 0)));
        assert_eq!(*asym.bank(), TelescopeBank::ZERO);
    }

    #[test]
    fn clipped_bucket_and_bag_enforce_membership_and_bounds() {
        let mut b = ClippedBucket::new(1, u64::MAX).unwrap();
        b.insert(1_000_000_000_000).unwrap();
        b.insert(2_000_000_000_000).unwrap();
        // Multiplying count * u64::MAX naively would overflow u64; guard returns sum directly.
        assert_eq!(b.estimate_clipped(u64::MAX), 3_000_000_000_000);
        assert_eq!(b.estimate_clipped(500_000_000_000), 1_000_000_000_000);
        assert_eq!(b.estimate_clipped(0), 0);

        let snap = b;
        assert_eq!(
            b.insert(0),
            Err(CostCircuitError::BucketItemOutOfRange {
                value: 0,
                lower: 1,
                upper: u64::MAX,
            })
        );
        assert_eq!(b, snap);

        // Regression: duplicate removal of 4 from {4, 8} is rejected and leaves {8} intact.
        let mut bag = ClippedBucketBag::<2>::new(4, 10).unwrap();
        bag.insert(4).unwrap();
        bag.insert(8).unwrap();
        assert_eq!(bag.insert(6), Err(CostCircuitError::CapacityExceeded));
        bag.remove_value(4).unwrap();
        assert_eq!(bag.bucket().count(), 1);
        assert_eq!(bag.bucket().sum(), 8);
        assert_eq!(bag.estimate_clipped(10), 8);
        assert_eq!(
            bag.remove_value(4),
            Err(CostCircuitError::ItemNotPresent { value: 4 })
        );
        assert_eq!(bag.bucket().count(), 1);
        assert_eq!(bag.bucket().sum(), 8);
        assert_eq!(bag.estimate_clipped(10), 8);
        bag.remove_value(8).unwrap();
        assert!(bag.is_empty());
        assert_eq!(bag.estimate_clipped(10), 0);
    }

    #[test]
    fn theorem_c6_control_and_equality() {
        assert_eq!(
            StageBounds::new(10, 5),
            Err(CostCircuitError::InvalidStageBounds {
                actual: 10,
                upper: 5,
            })
        );
        let gap = [
            StageBounds::new(1, 100).unwrap(),
            StageBounds::new(1, 100).unwrap(),
        ];
        assert_eq!(gap[0].actual(), 1);
        assert_eq!(gap[0].upper(), 100);
        assert_eq!(exact_total(&gap), Ok(2));
        assert_eq!(hold_peak(&gap), Ok(101));
        assert_eq!(lump_total(&gap), Ok(200));
        assert!(!hold_equals_lump(&gap));

        let tight = [
            StageBounds::new(5, 5).unwrap(),
            StageBounds::new(3, 10).unwrap(),
            StageBounds::new(0, 0).unwrap(),
        ];
        assert_eq!(hold_peak(&tight), Ok(15));
        assert_eq!(lump_total(&tight), Ok(15));
        assert!(hold_equals_lump(&tight));

        // hold_equals_lump evaluates exact mathematical equality even when u64 sums overflow.
        let overflow_equal = [
            StageBounds::new(u64::MAX, u64::MAX).unwrap(),
            StageBounds::new(1, 1).unwrap(),
        ];
        assert_eq!(hold_peak(&overflow_equal), Err(CostCircuitError::Overflow));
        assert_eq!(lump_total(&overflow_equal), Err(CostCircuitError::Overflow));
        assert!(hold_equals_lump(&overflow_equal));
        let overflow_strict = [
            StageBounds::new(0, u64::MAX).unwrap(),
            StageBounds::new(1, 1).unwrap(),
        ];
        assert!(!hold_equals_lump(&overflow_strict));
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn scalar_dp_and_multiaxis_match_exhaustive_oracle() {
        // 4 stages with varying envelopes; compare DP against brute-force enumeration of all 2^3 subsets.
        let actual = [2u64, 3, 1, 4];
        let legal = [true, true, true, true, true];
        let prefix: [u64; 5] = [0, 2, 5, 6, 10];
        let upper = |i: usize, j: usize| -> Option<u64> {
            let sum = prefix[j] - prefix[i];
            let span = (j - i) as u64;
            Some(sum + span * span)
        };
        for max_blocks in 1..=4 {
            let plan = plan_scalar_cuts(&actual, &legal, max_blocks, upper)
                .unwrap()
                .expect("feasible");
            let mut brute_best = u64::MAX;
            for mask in 0usize..(1 << 3) {
                let mut cuts = alloc::vec![0usize];
                for bit in 0..3 {
                    if (mask & (1 << bit)) != 0 {
                        cuts.push(bit + 1);
                    }
                }
                cuts.push(4);
                if cuts.len() - 1 > max_blocks {
                    continue;
                }
                let mut peak = 0u64;
                for w in cuts.windows(2) {
                    peak = peak.max(prefix[w[0]] + upper(w[0], w[1]).unwrap());
                }
                brute_best = brute_best.min(peak);
            }
            assert_eq!(plan.peak, brute_best);
            assert_eq!(plan.cuts.first(), Some(&0));
            assert_eq!(plan.cuts.last(), Some(&4));
            assert!(plan.cuts.len() - 1 <= max_blocks);

            // Multi-axis feasibility agrees at exact budget and rejects budget - 1.
            let ok = check_multiaxis_feasible(
                &[&actual, &actual],
                &legal,
                &[brute_best, brute_best],
                max_blocks,
                |_ax, i, j| upper(i, j),
            )
            .unwrap();
            assert!(ok.is_some());
            let fail = check_multiaxis_feasible(
                &[&actual, &actual],
                &legal,
                &[brute_best - 1, brute_best],
                max_blocks,
                |_ax, i, j| upper(i, j),
            )
            .unwrap();
            assert!(fail.is_none());
        }

        // Empty chain, zero-block short-circuit (zero oracle calls), and invalid inputs.
        let empty = plan_scalar_cuts(&[], &[true], 0, |_, _| {
            panic!("oracle must not be invoked on empty chain")
        })
        .unwrap();
        assert_eq!(
            empty,
            Some(CutPlan {
                peak: 0,
                cuts: alloc::vec![0],
            })
        );
        assert_eq!(
            plan_scalar_cuts(&[1], &[true, true], 0, |_, _| {
                panic!("oracle must not be invoked when max_blocks == 0")
            }),
            Ok(None)
        );
        assert_eq!(
            plan_scalar_cuts(&[1], &[false, true], 1, |_, _| Some(1)),
            Err(CostCircuitError::InvalidCutInput)
        );
        assert_eq!(
            check_multiaxis_feasible(&[&[]], &[true], &[0], 0, |_, _, _| {
                panic!("oracle must not be invoked on empty chain")
            }),
            Ok(Some(alloc::vec![0]))
        );
        assert_eq!(
            check_multiaxis_feasible(&[&[1, 2]], &[true, true, true], &[10], 0, |_, _, _| {
                panic!("oracle must not be invoked when max_blocks == 0")
            }),
            Ok(None)
        );
        assert_eq!(
            check_multiaxis_feasible(&[&[1]], &[true, true], &[1, 1], 1, |_, _, _| Some(1)),
            Err(CostCircuitError::InvalidCutInput)
        );
        assert_eq!(
            check_multiaxis_feasible(&[&[1, 2]], &[true, true], &[10], 0, |_, _, _| Some(1)),
            Err(CostCircuitError::InvalidCutInput)
        );

        // Unsound oracle quotes below actual interval work are rejected by both planners.
        assert_eq!(
            plan_scalar_cuts(&[5], &[true, true], 1, |_, _| Some(0)),
            Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: 1 })
        );
        assert_eq!(
            check_multiaxis_feasible(&[&[5]], &[true, true], &[0], 1, |_, _, _| Some(0)),
            Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: 1 })
        );

        // Overflowing non-optimal candidate does not hide a u64-representable optimum.
        let opt_over_overflow =
            plan_scalar_cuts(&[1, 0], &[true, true, true], 2, |i, j| match (i, j) {
                (0, 1) | (0, 2) => Some(1),
                (1, 2) => Some(u64::MAX),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            opt_over_overflow,
            Some(CutPlan {
                peak: 1,
                cuts: alloc::vec![0, 2],
            })
        );

        // When every admissible plan exceeds u64::MAX, the planner reports Overflow.
        let all_overflow =
            plan_scalar_cuts(&[u64::MAX, 1], &[true, true, true], 2, |i, j| {
                match (i, j) {
                    (0, 1) => Some(u64::MAX),
                    (1, 2) => Some(1),
                    _ => None,
                }
            });
        assert_eq!(all_overflow, Err(CostCircuitError::Overflow));

        // Redundant max_blocks = usize::MAX clamps cleanly to legal cut count without panic.
        let huge_scalar =
            plan_scalar_cuts(&[3], &[true, true], usize::MAX, |_, _| Some(5)).unwrap();
        assert_eq!(
            huge_scalar,
            Some(CutPlan {
                peak: 5,
                cuts: alloc::vec![0, 1],
            })
        );
        let huge_multi =
            check_multiaxis_feasible(&[&[3]], &[true, true], &[5], usize::MAX, |_, _, _| Some(5))
                .unwrap();
        assert_eq!(huge_multi, Some(alloc::vec![0, 1]));

        // Sparse legal cuts on 50,000 stages require only O(num_legal) scratch, never O(m^2).
        let sparse_actual = alloc::vec![1u64; 50_000];
        let mut sparse_legal = alloc::vec![false; 50_001];
        sparse_legal[0] = true;
        sparse_legal[50_000] = true;
        let sparse_scalar = plan_scalar_cuts(&sparse_actual, &sparse_legal, usize::MAX, |i, j| {
            Some((j - i) as u64)
        })
        .unwrap();
        assert_eq!(
            sparse_scalar,
            Some(CutPlan {
                peak: 50_000,
                cuts: alloc::vec![0, 50_000],
            })
        );
        let sparse_multi =
            check_multiaxis_feasible(&[&sparse_actual], &sparse_legal, &[50_000], 1, |_, i, j| {
                Some((j - i) as u64)
            })
            .unwrap();
        assert_eq!(sparse_multi, Some(alloc::vec![0, 50_000]));

        // Sparse interior cut at 25,000 with max_blocks = 2 uses a 3-endpoint compressed table.
        sparse_legal[25_000] = true;
        let split_scalar = plan_scalar_cuts(&sparse_actual, &sparse_legal, 2, |i, j| {
            let span = (j - i) as u64;
            if span == 50_000 {
                Some(90_000)
            } else {
                Some(span)
            }
        })
        .unwrap();
        assert_eq!(
            split_scalar,
            Some(CutPlan {
                peak: 50_000,
                cuts: alloc::vec![0, 25_000, 50_000],
            })
        );
        let split_multi =
            check_multiaxis_feasible(&[&sparse_actual], &sparse_legal, &[50_000], 2, |_, i, j| {
                let span = (j - i) as u64;
                if span == 50_000 {
                    Some(90_000)
                } else {
                    Some(span)
                }
            })
            .unwrap();
        assert_eq!(split_multi, Some(alloc::vec![0, 25_000, 50_000]));

        // Dense legal cuts exceeding MAX_PLANNER_CELLS fail with ScratchBudgetExceeded before oracle calls.
        let dense_actual = alloc::vec![1u64; 1_025];
        let dense_legal = alloc::vec![true; 1_026];
        assert!(matches!(
            plan_scalar_cuts(&dense_actual, &dense_legal, usize::MAX, |_, _| {
                panic!("oracle must not run when scratch budget is exceeded")
            }),
            Err(CostCircuitError::ScratchBudgetExceeded { .. })
        ));
        assert!(matches!(
            check_multiaxis_feasible(&[&dense_actual], &dense_legal, &[2_000], 2, |_, _, _| {
                panic!("oracle must not run when scratch budget is exceeded")
            }),
            Err(CostCircuitError::ScratchBudgetExceeded { .. })
        ));

        // Multi-axis scratch boundary: 1,022 legal endpoints, 1 axis, 2 blocks needs
        // 1,048,572 table cells without `legal_cuts`, but 1,049,597 cells with `legal_cuts`
        // and `rev_cuts`, exceeding MAX_PLANNER_CELLS before any allocation or oracle call.
        let edge_boundary_actual = alloc::vec![0u64; 1_021];
        let edge_boundary_legal = alloc::vec![true; 1_022];
        assert_eq!(
            check_multiaxis_feasible(
                &[&edge_boundary_actual],
                &edge_boundary_legal,
                &[0],
                2,
                |_, _, _| { panic!("oracle must not run when legal_cuts tips scratch over limit") },
            ),
            Err(CostCircuitError::ScratchBudgetExceeded {
                requested_cells: 1_049_597,
                max_cells: MAX_PLANNER_CELLS,
            })
        );

        // Non-idempotent oracle regression: each legal interval is queried at most once, so
        // an oracle that yields Some(2) for [0, 2) once and None thereafter still finds [0, 2].
        let full_span_calls = core::cell::Cell::new(0usize);
        let once_plan = plan_scalar_cuts(&[1, 1], &[true, true, true], 2, |i, j| {
            if (i, j) == (0, 2) {
                let count = full_span_calls.get();
                full_span_calls.set(count + 1);
                if count == 0 { Some(2) } else { None }
            } else {
                None
            }
        })
        .unwrap();
        assert_eq!(full_span_calls.get(), 1);
        assert_eq!(
            once_plan,
            Some(CutPlan {
                peak: 2,
                cuts: alloc::vec![0, 2],
            })
        );

        // Inputs that fit MAX_PLANNER_CELLS but exceed MAX_PLANNER_WORK fail before any oracle calls.
        // Scalar boundary: 700 legal endpoints with 16 blocks uses 503,317 scratch cells
        // (under MAX_PLANNER_CELLS) and 3,914,400 DP transitions alone (under MAX_PLANNER_WORK),
        // but cumulative transitions + oracle calls + scans + fill exceeds MAX_PLANNER_WORK.
        let work_scalar_actual = alloc::vec![0u64; 699];
        let work_scalar_legal = alloc::vec![true; 700];
        assert!(matches!(
            plan_scalar_cuts(&work_scalar_actual, &work_scalar_legal, 16, |_, _| {
                panic!("oracle must not run when scalar cumulative work budget is exceeded")
            }),
            Err(CostCircuitError::WorkBudgetExceeded { .. })
        ));
        // Scalar single-block scan boundary (exercised with a small test work limit):
        // `2 * m + 5 > max_work` refuses before scanning or calling the oracle.
        let small_limit = 64u64;
        let long_actual = alloc::vec![0u64; 30];
        let mut long_legal = alloc::vec![false; 31];
        long_legal[0] = true;
        long_legal[30] = true;
        assert_eq!(
            plan_scalar_cuts_with_limits(
                &long_actual,
                &long_legal,
                1,
                |_, _| panic!("oracle must not run when single-block scan work exceeds limit"),
                MAX_PLANNER_CELLS,
                small_limit,
            ),
            Err(CostCircuitError::WorkBudgetExceeded {
                requested_work: 67,
                max_work: small_limit,
            })
        );
        // Multi-axis empty-chain boundary: > max_work axes fails before axis validation loop.
        let empty_slice: &[u64] = &[];
        let too_many_axes = alloc::vec![empty_slice; small_limit as usize + 1];
        let too_many_budgets = alloc::vec![0u64; small_limit as usize + 1];
        assert_eq!(
            check_multiaxis_feasible_with_limits(
                &too_many_axes,
                &[true],
                &too_many_budgets,
                0,
                |_, _, _| panic!("oracle must not run on over-budget empty-chain axis count"),
                MAX_PLANNER_CELLS,
                small_limit,
            ),
            Err(CostCircuitError::WorkBudgetExceeded {
                requested_work: small_limit + 1,
                max_work: small_limit,
            })
        );
        // Scalar destination-store boundary: 245 stages, 246 legal endpoints, 134 blocks fits
        // MAX_PLANNER_CELLS (94,353) and had 4,193,719 ops without destination stores, but
        // including destination stores and edge stores exceeds MAX_PLANNER_WORK before any oracle call.
        let dest_store_actual = alloc::vec![0u64; 245];
        let dest_store_legal = alloc::vec![true; 246];
        assert!(matches!(
            plan_scalar_cuts(&dest_store_actual, &dest_store_legal, 134, |_, _| {
                panic!(
                    "oracle must not run when destination stores push work past MAX_PLANNER_WORK"
                )
            }),
            Err(CostCircuitError::WorkBudgetExceeded { .. })
        ));
        // Multi-axis single-block boundary: 1 stage and 13 axes totals 5*13 + 6 = 71 ops > 64,
        // refusing before any oracle call (whereas oracle-only accounting would accept 3*13 + 3 = 42).
        let single_stage: &[u64] = &[0];
        let single_block_axes = alloc::vec![single_stage; 13];
        let single_block_budgets = alloc::vec![0u64; 13];
        assert_eq!(
            check_multiaxis_feasible_with_limits(
                &single_block_axes,
                &[true, true],
                &single_block_budgets,
                1,
                |_, _, _| {
                    panic!("oracle must not run when single-block multi-axis work exceeds budget")
                },
                MAX_PLANNER_CELLS,
                small_limit,
            ),
            Err(CostCircuitError::WorkBudgetExceeded {
                requested_work: 71,
                max_work: small_limit,
            })
        );
        // Multi-axis pair-visit boundary: 421 legal endpoints, 42 blocks, 1 axis fits
        // MAX_PLANNER_CELLS (196,229) but exceeds MAX_PLANNER_WORK once pair visits and
        // reachability transitions are counted, refusing before any oracle call.
        let pair_actual = alloc::vec![0u64; 420];
        let pair_legal = alloc::vec![true; 421];
        assert!(matches!(
            check_multiaxis_feasible(&[&pair_actual], &pair_legal, &[0], 42, |_, _, _| {
                panic!("oracle must not run when multi-axis pair/reachability work exceeds limit")
            }),
            Err(CostCircuitError::WorkBudgetExceeded { .. })
        ));
        // Multi-axis: 600 legal endpoints, 1,000 axes, 2 blocks fits MAX_PLANNER_CELLS (962,403)
        // but exceeds MAX_PLANNER_WORK before any oracle calls.
        let work_multi_row = alloc::vec![0u64; 599];
        let work_multi_axes: alloc::vec::Vec<&[u64]> =
            alloc::vec![work_multi_row.as_slice(); 1_000];
        let work_multi_legal = alloc::vec![true; 600];
        let work_multi_budgets = alloc::vec![0u64; 1_000];
        assert!(matches!(
            check_multiaxis_feasible(
                &work_multi_axes,
                &work_multi_legal,
                &work_multi_budgets,
                2,
                |_, _, _| { panic!("oracle must not run when multi-axis work budget is exceeded") },
            ),
            Err(CostCircuitError::WorkBudgetExceeded { .. })
        ));

        // Axis-order invariance: over-budget or None on one axis never masks an undersized quote on another.
        let one = [1u64];
        for quotes in [
            [Some(2u64), Some(0u64)],
            [Some(0u64), Some(2u64)],
            [None, Some(0u64)],
            [Some(0u64), None],
        ] {
            assert_eq!(
                check_multiaxis_feasible(&[&one, &one], &[true, true], &[1, 1], 1, |ax, _, _| {
                    quotes[ax]
                }),
                Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: 1 })
            );
        }
        let two = [1u64, 1u64];
        for quotes in [[Some(2u64), Some(0u64)], [Some(0u64), Some(2u64)]] {
            assert_eq!(
                check_multiaxis_feasible(
                    &[&two, &two],
                    &[true, true, true],
                    &[1, 1],
                    2,
                    |ax, i, j| {
                        if (i, j) == (0, 1) {
                            quotes[ax]
                        } else {
                            Some((j - i) as u64)
                        }
                    }
                ),
                Err(CostCircuitError::UndersizedBlockQuote { start: 0, end: 1 })
            );
        }

        // Shared-partition multi-axis regression: each axis is individually feasible in 2 blocks
        // using a different internal cut ([0, 1, 3] vs [0, 2, 3]), so the combined 2-block call
        // must return Ok(None) while 3 blocks succeeds with [0, 1, 2, 3].
        let three = [1u64, 1, 1];
        let legal_three = [true, true, true, true];
        let axis_quotes = |ax: usize, i: usize, j: usize| -> Option<u64> {
            match (ax, i, j) {
                (0, 0, 1) | (0, 1, 2) | (0, 2, 3) => Some(1),
                (0, 1, 3) => Some(2),
                (0, 0, 2) | (0, 0, 3) => Some(10),
                (1, 0, 1) | (1, 1, 2) | (1, 2, 3) => Some(1),
                (1, 0, 2) => Some(2),
                (1, 1, 3) | (1, 0, 3) => Some(10),
                _ => None,
            }
        };
        assert_eq!(
            check_multiaxis_feasible(&[&three], &legal_three, &[3], 2, |_, i, j| {
                axis_quotes(0, i, j)
            }),
            Ok(Some(alloc::vec![0, 1, 3]))
        );
        assert_eq!(
            check_multiaxis_feasible(&[&three], &legal_three, &[3], 2, |_, i, j| {
                axis_quotes(1, i, j)
            }),
            Ok(Some(alloc::vec![0, 2, 3]))
        );
        assert_eq!(
            check_multiaxis_feasible(&[&three, &three], &legal_three, &[3, 3], 2, axis_quotes),
            Ok(None)
        );
        assert_eq!(
            check_multiaxis_feasible(&[&three, &three], &legal_three, &[3, 3], 3, axis_quotes),
            Ok(Some(alloc::vec![0, 1, 2, 3]))
        );

        // Distinct per-axis committed-work prefixes: axis 0 has actuals [0, 1] and axis 1 has
        // actuals [2, 1]. On [1, 2), axis 1's committed prefix (2) plus quote (2) requires
        // budget 4 (infeasible at [1, 3], feasible with [0, 1, 2] at [1, 4]).
        let ax0_actual = [0u64, 1];
        let ax1_actual = [2u64, 1];
        let distinct_quotes = |ax: usize, i: usize, j: usize| -> Option<u64> {
            match (ax, i, j) {
                (0, 0, 1) => Some(0),
                (1, 0, 1) => Some(2),
                (0, 1, 2) => Some(1),
                (1, 1, 2) => Some(2),
                _ => None,
            }
        };
        assert_eq!(
            check_multiaxis_feasible(
                &[&ax0_actual, &ax1_actual],
                &[true, true, true],
                &[1, 3],
                2,
                distinct_quotes,
            ),
            Ok(None)
        );
        assert_eq!(
            check_multiaxis_feasible(
                &[&ax0_actual, &ax1_actual],
                &[true, true, true],
                &[1, 4],
                2,
                distinct_quotes,
            ),
            Ok(Some(alloc::vec![0, 1, 2]))
        );
    }

    #[test]
    fn block_signature_rejects_undersized_peak() {
        assert_eq!(
            BlockSignature::new(5, 1),
            Err(CostCircuitError::InvalidSignature { delta: 5, peak: 1 })
        );
        let sig = BlockSignature::new(5, 5).unwrap();
        assert_eq!(sig.delta(), 5);
        assert_eq!(sig.peak(), 5);
        assert_eq!(BlockSignature::IDENTITY.compose(sig), Some(sig));
        assert_eq!(sig.compose(BlockSignature::IDENTITY), Some(sig));
    }

    #[cfg(feature = "alloc")]
    proptest! {
        #[test]
        fn scalar_dp_and_multiaxis_agree_with_brute_force(
            actual in prop::collection::vec(0u64..25, 1..6),
            mid_legal in prop::collection::vec(any::<bool>(), 4),
            max_blocks in 1usize..=5,
            extra_slack in prop::collection::vec(0u64..20, 36),
        ) {
            let m = actual.len();
            let mut legal = alloc::vec![true; m + 1];
            for idx in 1..m {
                legal[idx] = mid_legal[(idx - 1) % mid_legal.len()];
            }
            let mut prefix = alloc::vec![0u64; m + 1];
            for i in 0..m {
                prefix[i + 1] = prefix[i] + actual[i];
            }
            let upper = |i: usize, j: usize| -> Option<u64> {
                let block_actual = prefix[j] - prefix[i];
                let slot = (i * 6 + j) % extra_slack.len();
                Some(block_actual + extra_slack[slot])
            };
            let plan = plan_scalar_cuts(&actual, &legal, max_blocks, upper).unwrap();

            // Brute-force all legal subsets of internal cuts {1, ..., m - 1}.
            let mut brute_best: Option<u64> = None;
            let internal = m.saturating_sub(1);
            for mask in 0usize..(1usize << internal) {
                let mut cuts = alloc::vec![0usize];
                let mut ok = true;
                for bit in 0..internal {
                    if (mask & (1 << bit)) != 0 {
                        let c = bit + 1;
                        if !legal[c] {
                            ok = false;
                            break;
                        }
                        cuts.push(c);
                    }
                }
                if !ok {
                    continue;
                }
                cuts.push(m);
                if cuts.len() - 1 > max_blocks {
                    continue;
                }
                let mut peak = 0u64;
                for w in cuts.windows(2) {
                    peak = peak.max(prefix[w[0]] + upper(w[0], w[1]).unwrap());
                }
                brute_best = Some(brute_best.map_or(peak, |best| best.min(peak)));
            }
            prop_assert_eq!(plan.as_ref().map(|p| p.peak), brute_best);
            if let Some(p) = plan {
                prop_assert!(p.cuts.len() >= 2 && p.cuts.len() - 1 <= max_blocks);
                prop_assert_eq!(p.cuts[0], 0);
                prop_assert_eq!(*p.cuts.last().unwrap(), m);
                let mut recomputed = 0u64;
                for w in p.cuts.windows(2) {
                    prop_assert!(w[0] < w[1] && legal[w[0]] && legal[w[1]]);
                    recomputed = recomputed.max(prefix[w[0]] + upper(w[0], w[1]).unwrap());
                }
                prop_assert_eq!(recomputed, p.peak);
                prop_assert!(recomputed >= prefix[m]);

                // Multi-axis reachability matches scalar budget characterization.
                let feas = check_multiaxis_feasible(
                    &[&actual],
                    &legal,
                    &[p.peak],
                    max_blocks,
                    |_, i, j| upper(i, j),
                )
                .unwrap();
                prop_assert!(feas.is_some());
                if p.peak > 0 {
                    let infeas = check_multiaxis_feasible(
                        &[&actual],
                        &legal,
                        &[p.peak - 1],
                        max_blocks,
                        |_, i, j| upper(i, j),
                    )
                    .unwrap();
                    prop_assert!(infeas.is_none());
                }
            }
        }
    }

    proptest! {
        #[test]
        fn ceil_div_matches_exact_inequality(a in any::<u64>(), d in 1u64..=u64::MAX) {
            let nz = NonZeroU64::new(d).unwrap();
            let q = ceil_div_u64(a, nz);
            prop_assert!(q <= a);
            prop_assert!(u128::from(a) <= u128::from(q) * u128::from(d));
            if q > 0 {
                prop_assert!(u128::from(q - 1) * u128::from(d) < u128::from(a));
            }
        }

        #[test]
        fn binom_u64_matches_u128_and_symmetry(n in 0u64..=70, k in 0u64..=72) {
            let r64 = binom_checked_u64(n, k);
            let r128 = binom_checked_u128(u128::from(n), u128::from(k)).unwrap();
            if r128 <= u128::from(u64::MAX) {
                prop_assert_eq!(r64, Some(r128 as u64));
            } else {
                prop_assert_eq!(r64, None);
            }
            if k <= n {
                prop_assert_eq!(
                    binom_checked_u128(u128::from(n), u128::from(k)),
                    binom_checked_u128(u128::from(n), u128::from(n - k))
                );
            }
        }

        #[test]
        fn telescope_stack_matches_quadratic_definition_and_lifo(
            pairs in prop::collection::vec((0u64..1000, 0u64..1000), 0..24)
        ) {
            let mut stack = TelescopeStack::<24>::new();
            for &(a, b) in &pairs {
                stack.push(a, b).unwrap();
            }
            let mut expected_q = 0u64;
            for i in 0..pairs.len() {
                for j in (i + 1)..pairs.len() {
                    expected_q += pairs[i].0 * pairs[j].1;
                }
            }
            prop_assert_eq!(stack.bank().ordered_quad(), expected_q);
            prop_assert_eq!(stack.entries(), pairs.as_slice());
            for &(a, b) in pairs.iter().rev() {
                prop_assert_eq!(stack.pop(), Some((a, b)));
            }
            prop_assert_eq!(*stack.bank(), TelescopeBank::ZERO);
            prop_assert_eq!(stack.pop(), None);
        }

        #[test]
        fn clipped_bucket_bag_satisfies_exact_integer_sandwich_across_inserts_and_deletes(
            lower in 1u64..1000,
            span in 0u64..1000,
            ops in prop::collection::vec((any::<bool>(), 0u64..=1000), 0..32),
            x in 0u64..3000,
        ) {
            let upper = lower + span;
            let mut bag = ClippedBucketBag::<32>::new(lower, upper).unwrap();
            let mut active: std::vec::Vec<u64> = std::vec::Vec::new();
            for (is_insert, off) in ops {
                let v = lower + (off % (span + 1));
                if is_insert {
                    bag.insert(v).unwrap();
                    active.push(v);
                } else if let Some(pos) = active.iter().position(|&item| item == v) {
                    bag.remove_value(v).unwrap();
                    active.swap_remove(pos);
                } else {
                    prop_assert_eq!(
                        bag.remove_value(v),
                        Err(CostCircuitError::ItemNotPresent { value: v })
                    );
                }
                let clipped: u128 = active.iter().map(|&item| u128::from(item.min(x))).sum();
                let est = u128::from(bag.estimate_clipped(x));
                prop_assert_eq!(bag.len(), active.len());
                prop_assert!(clipped <= est);
                prop_assert!(u128::from(lower) * est <= u128::from(upper) * clipped);
            }
        }

        #[test]
        fn block_signature_monoid_is_associative_and_unital(
            d1 in 0u64..10_000, s1_slack in 0u64..10_000,
            d2 in 0u64..10_000, s2_slack in 0u64..10_000,
            d3 in 0u64..10_000, s3_slack in 0u64..10_000,
        ) {
            let s1 = BlockSignature::new(d1, d1 + s1_slack).unwrap();
            let s2 = BlockSignature::new(d2, d2 + s2_slack).unwrap();
            let s3 = BlockSignature::new(d3, d3 + s3_slack).unwrap();
            let lhs = s1.compose(s2).unwrap().compose(s3).unwrap();
            let rhs = s1.compose(s2.compose(s3).unwrap()).unwrap();
            prop_assert_eq!(lhs, rhs);
            prop_assert!(lhs.delta() <= lhs.peak());
            prop_assert_eq!(BlockSignature::IDENTITY.compose(s1), Some(s1));
            prop_assert_eq!(s1.compose(BlockSignature::IDENTITY), Some(s1));
        }

        #[test]
        fn theorem_c6_hold_equals_lump_matches_direct_calculation(
            raw in prop::collection::vec((0u64..100, 0u64..100), 0..16)
        ) {
            let stages: std::vec::Vec<StageBounds> = raw
                .into_iter()
                .map(|(a, slack)| StageBounds::new(a, a + slack).unwrap())
                .collect();
            let ex = exact_total(&stages).unwrap();
            let hp = hold_peak(&stages).unwrap();
            let lp = lump_total(&stages).unwrap();
            prop_assert!(ex <= hp);
            prop_assert!(hp <= lp);
            prop_assert_eq!(hold_equals_lump(&stages), hp == lp);
        }
    }
}
