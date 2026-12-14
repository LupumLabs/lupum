//! Checked first-crossing brackets for antitone guard readings.

extern crate alloc;

use alloc::vec::Vec;
use core::cmp::Ordering;

/// Largest admitted guard family. The guards in contact form one `u64` mask.
pub const CROSSING_MAX_GUARDS: usize = 64;

/// Deterministic guard readings along one flow, indexed by ordered `u64` ticks.
///
/// The search reads every sample through this trait; the caller supplies ticks
/// only. Contact is closed: a guard is in contact when its reading is at or below
/// its threshold. The search does not check these premises:
///
/// 1. Each reading is antitone (nonincreasing) in the tick, also between the
///    ticks that the search reads. The search refuses each increase that it reads.
///    It cannot see unread ticks, so a crossing and a recovery between two reads
///    stay hidden.
/// 2. Each reading has the same order against its threshold as the exact model.
///    A bracket then applies to the model. Otherwise it applies to the evaluated
///    readings only.
/// 3. [`read`](Self::read) is deterministic.
pub trait CrossingFlow {
    /// Guard reading. The search compares readings with `PartialOrd` only and
    /// refuses incomparable pairs, for example a NaN.
    type Value: PartialOrd + Copy;
    /// Provider failure, returned unchanged in [`CrossingError::Flow`].
    type Error;

    /// Writes one reading per guard for the flow state at `tick`.
    ///
    /// # Errors
    /// Returns the provider failure. The search stops at it.
    fn read(&mut self, tick: u64, readings: &mut [Self::Value]) -> Result<(), Self::Error>;
}

/// A refused search step. A live search keeps its last checked bracket.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum CrossingError<E> {
    /// The guard family is empty or exceeds [`CROSSING_MAX_GUARDS`].
    #[error("crossing guard family is empty or exceeds the limit")]
    Guards,
    /// The source is not before the horizon, or a split tick is outside the bracket.
    #[error("crossing ticks are not strictly ordered")]
    Order,
    /// Reading storage could not be reserved.
    #[error("could not allocate crossing reading storage")]
    Allocation,
    /// The flow could not read a tick.
    #[error("crossing flow read failed")]
    Flow(E),
    /// A reading is incomparable with its threshold or with a recorded reading.
    #[error("crossing guard {guard} has an incomparable reading at tick {tick}")]
    Incomparable {
        /// Guard index.
        guard: usize,
        /// Tick of the new reading.
        tick: u64,
    },
    /// A guard is in contact at the source, so no positive delay exists.
    #[error("crossing guard {guard} is in contact at the source")]
    Crossed {
        /// Least guard index in contact.
        guard: usize,
    },
    /// A guard reading increases between two read ticks.
    #[error("crossing guard {guard} reading increases from tick {from} to tick {to}")]
    Increasing {
        /// Guard index.
        guard: usize,
        /// Earlier tick.
        from: u64,
        /// Later tick with the larger reading.
        to: u64,
    },
}

/// Immutable evidence that no guard is in contact at the horizon.
///
/// Every guard is above its threshold at the source and at the horizon. Under
/// the premises of [`CrossingFlow`], no guard is in contact on `[source, horizon]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossingClear<V> {
    source: u64,
    horizon: u64,
    upper: Vec<V>,
    reads: u64,
}

impl<V> CrossingClear<V> {
    /// First read tick.
    #[must_use]
    pub const fn source(&self) -> u64 {
        self.source
    }

    /// Last read tick.
    #[must_use]
    pub const fn horizon(&self) -> u64 {
        self.horizon
    }

    /// Readings at the horizon, in guard order.
    #[must_use]
    pub fn upper(&self) -> &[V] {
        &self.upper
    }

    /// Flow reads made. Always two.
    #[must_use]
    pub const fn reads(&self) -> u64 {
        self.reads
    }
}

/// Immutable checked bracket `(lo, hi]` with the guards in contact at `hi`.
///
/// Every guard is above its threshold at `lo`. At least one guard is in contact at
/// `hi`. No recorded reading increases from `lo` to `hi`. Under the premises of
/// [`CrossingFlow`], the first family contact is in `(lo, hi]`, and each guard in
/// [`crossed`](Self::crossed) has its own first contact there. The Lean laws are
/// `Minerva.Order.CrossingBracketAny.mem_Ioc` and `member_mem_Ioc`; they are not
/// a proof of this code. This value carries no authority to commit a state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossingBracket<V> {
    lo: u64,
    hi: u64,
    crossed: u64,
    lower: Vec<V>,
    upper: Vec<V>,
    reads: u64,
}

impl<V> CrossingBracket<V> {
    /// Last read tick with every guard above its threshold.
    #[must_use]
    pub const fn lo(&self) -> u64 {
        self.lo
    }

    /// First read tick with contact.
    #[must_use]
    pub const fn hi(&self) -> u64 {
        self.hi
    }

    /// Mask of the guards in contact at `hi`; bit `i` is guard `i`. Never zero.
    #[must_use]
    pub const fn crossed(&self) -> u64 {
        self.crossed
    }

    /// The guard in contact at `hi`, if exactly one is.
    ///
    /// That guard is then the first family member to cross (Lean:
    /// `Minerva.Order.CrossingBracketAny.sole_first`). With two or more guards in
    /// contact, the order inside the bracket is not resolved.
    #[must_use]
    pub const fn sole(&self) -> Option<usize> {
        if self.crossed.is_power_of_two() {
            Some(self.least())
        } else {
            None
        }
    }

    /// Least guard index in contact at `hi`.
    ///
    /// This is a declared priority. It is not a first-crossing finding unless
    /// [`sole`](Self::sole) returns it.
    #[must_use]
    pub const fn least(&self) -> usize {
        self.crossed.trailing_zeros() as usize
    }

    /// `hi` is `lo + 1`, so no tick is left between them.
    #[must_use]
    pub const fn is_tight(&self) -> bool {
        self.hi - self.lo == 1
    }

    /// Readings at `lo`, in guard order; each is above its threshold.
    #[must_use]
    pub fn lower(&self) -> &[V] {
        &self.lower
    }

    /// Readings at `hi`, in guard order.
    #[must_use]
    pub fn upper(&self) -> &[V] {
        &self.upper
    }

    /// Flow reads made, including refused reads.
    #[must_use]
    pub const fn reads(&self) -> u64 {
        self.reads
    }
}

/// A live bisection that owns its flow and a copy of the thresholds.
///
/// The search reads each tick itself, records the readings at both ends, and
/// refuses an observed increase, an incomparable reading, and contact at the
/// source. Nothing can substitute the flow or a threshold until
/// [`finish`](Self::finish). Ticks are `u64`, so the midpoint is exact and
/// [`bisect`](Self::bisect) makes the bracket tight in at most 64 splits. The
/// caller maps ticks to time monotonically; the Lean law
/// `Minerva.Order.CrossingBracket.comp_monotone` carries a bracket through such a
/// map. The search checks; it does not prove.
///
/// ```
/// use minerva::metis::{CrossingOutcome, CrossingFlow, CrossingSearch};
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// // One guard reads 10 - tick; it reaches the threshold 3 at tick 7.
/// struct Descent;
/// impl CrossingFlow for Descent {
///     type Value = i64;
///     type Error = core::convert::Infallible;
///     fn read(&mut self, tick: u64, readings: &mut [i64]) -> Result<(), Self::Error> {
///         readings[0] = 10 - i64::try_from(tick).unwrap_or(i64::MAX);
///         Ok(())
///     }
/// }
/// let outcome = CrossingSearch::locate(Descent, &[3], 0, 16)?;
/// let CrossingOutcome::Found(mut search) = outcome else {
///     panic!("the guard crosses before tick 16");
/// };
/// assert_eq!(search.bisect(64)?, 4);
/// let (_, bracket) = search.finish();
/// assert_eq!((bracket.lo(), bracket.hi(), bracket.sole()), (6, 7, Some(0)));
/// # Ok(())
/// # }
/// ```
pub struct CrossingSearch<F: CrossingFlow> {
    flow: F,
    thresholds: Vec<F::Value>,
    bracket: CrossingBracket<F::Value>,
    scratch: Vec<F::Value>,
}

/// The result of reading the source and the horizon.
pub enum CrossingOutcome<F: CrossingFlow> {
    /// No guard is in contact at the horizon. The flow is dropped.
    Clear(CrossingClear<F::Value>),
    /// Some guard is in contact at the horizon. The bracket is `(source, horizon]`.
    Found(CrossingSearch<F>),
}

impl<F: CrossingFlow> CrossingSearch<F> {
    /// Reads `source`, then `horizon`, and classifies the guard family.
    ///
    /// Makes two reads. Contact at `source` is refused, not stepped past.
    ///
    /// # Errors
    /// In order: [`Guards`](CrossingError::Guards), [`Order`](CrossingError::Order),
    /// [`Allocation`](CrossingError::Allocation). Then the source read: a flow
    /// failure, an incomparable reading at any guard, then
    /// [`Crossed`](CrossingError::Crossed) at the least guard in contact. Then the
    /// horizon read: a flow failure, an increase or incomparable reading against
    /// the source, then an incomparable reading against a threshold.
    pub fn locate(
        mut flow: F,
        thresholds: &[F::Value],
        source: u64,
        horizon: u64,
    ) -> Result<CrossingOutcome<F>, CrossingError<F::Error>> {
        if thresholds.is_empty() || thresholds.len() > CROSSING_MAX_GUARDS {
            return Err(CrossingError::Guards);
        }
        if source >= horizon {
            return Err(CrossingError::Order);
        }
        let thresholds = buffer(thresholds)?;
        let mut lower = buffer(&thresholds)?;
        let mut upper = buffer(&thresholds)?;
        let scratch = buffer(&thresholds)?;
        flow.read(source, &mut lower).map_err(CrossingError::Flow)?;
        let early = classify(&lower, &thresholds, source)?;
        if early != 0 {
            return Err(CrossingError::Crossed {
                guard: early.trailing_zeros() as usize,
            });
        }
        flow.read(horizon, &mut upper)
            .map_err(CrossingError::Flow)?;
        ordered(&lower, &upper, source, horizon, horizon)?;
        let crossed = classify(&upper, &thresholds, horizon)?;
        if crossed == 0 {
            return Ok(CrossingOutcome::Clear(CrossingClear {
                source,
                horizon,
                upper,
                reads: 2,
            }));
        }
        let bracket = CrossingBracket {
            lo: source,
            hi: horizon,
            crossed,
            lower,
            upper,
            reads: 2,
        };
        Ok(CrossingOutcome::Found(Self {
            flow,
            thresholds,
            bracket,
            scratch,
        }))
    }

    /// Reads `mid` in `(lo, hi)` and keeps the half that holds the crossing.
    ///
    /// Any interior tick is admitted, for example a secant point. Only the
    /// midpoint of [`bisect`](Self::bisect) halves the width. The Lean law is
    /// `Minerva.Order.CrossingBracket.split`.
    ///
    /// # Errors
    /// In order: [`Order`](CrossingError::Order) for a tick outside `(lo, hi)`, a
    /// flow failure, an increase or incomparable reading against `lo`, then
    /// against `hi`, then an incomparable reading against a threshold. A refusal
    /// keeps `lo`, `hi`, the mask and the readings. A refused read still counts in
    /// [`reads`](CrossingBracket::reads).
    pub fn split(&mut self, mid: u64) -> Result<(), CrossingError<F::Error>> {
        let (lo, hi) = (self.bracket.lo, self.bracket.hi);
        if mid <= lo || mid >= hi {
            return Err(CrossingError::Order);
        }
        self.bracket.reads += 1;
        self.flow
            .read(mid, &mut self.scratch)
            .map_err(CrossingError::Flow)?;
        ordered(&self.bracket.lower, &self.scratch, lo, mid, mid)?;
        ordered(&self.scratch, &self.bracket.upper, mid, hi, mid)?;
        let crossed = classify(&self.scratch, &self.thresholds, mid)?;
        if crossed == 0 {
            core::mem::swap(&mut self.bracket.lower, &mut self.scratch);
            self.bracket.lo = mid;
        } else {
            core::mem::swap(&mut self.bracket.upper, &mut self.scratch);
            self.bracket.hi = mid;
            self.bracket.crossed = crossed;
        }
        Ok(())
    }

    /// Splits at the tick midpoint until the bracket is tight or `splits` runs out.
    ///
    /// Returns the splits made. A bracket of width `w` is tight after
    /// `⌈log₂ w⌉` splits, at most 64.
    ///
    /// # Errors
    /// The first refused split. The search keeps its last checked bracket.
    pub fn bisect(&mut self, splits: u32) -> Result<u32, CrossingError<F::Error>> {
        let mut used = 0;
        let mut failure = None;
        while failure.is_none() && used < splits && !self.bracket.is_tight() {
            let mid = self.bracket.lo + (self.bracket.hi - self.bracket.lo) / 2;
            failure = self.split(mid).err();
            used += 1;
        }
        failure.map_or(Ok(used), Err)
    }

    /// The last checked bracket.
    #[must_use]
    pub const fn bracket(&self) -> &CrossingBracket<F::Value> {
        &self.bracket
    }

    /// Ends the search and returns the flow and the last checked bracket.
    #[must_use]
    pub fn finish(self) -> (F, CrossingBracket<F::Value>) {
        (self.flow, self.bracket)
    }
}

fn buffer<V: Copy, E>(from: &[V]) -> Result<Vec<V>, CrossingError<E>> {
    let mut target = Vec::new();
    if target.try_reserve_exact(from.len()).is_err() {
        return Err(CrossingError::Allocation);
    }
    target.extend_from_slice(from);
    Ok(target)
}

// Mask of the guards in contact; the first incomparable reading is refused.
fn classify<V: PartialOrd, E>(
    readings: &[V],
    thresholds: &[V],
    tick: u64,
) -> Result<u64, CrossingError<E>> {
    let mut mask = 0_u64;
    let mut failure = None;
    let mut guard = 0;
    while failure.is_none() && guard < readings.len() {
        match readings[guard].partial_cmp(&thresholds[guard]) {
            None => failure = Some(CrossingError::Incomparable { guard, tick }),
            Some(Ordering::Greater) => {}
            Some(_) => mask |= 1 << guard,
        }
        guard += 1;
    }
    failure.map_or(Ok(mask), Err)
}

// Refuses the first guard whose reading at `to` exceeds its reading at `from`.
// `read` is the tick of the new reading; an incomparable pair names it.
fn ordered<V: PartialOrd, E>(
    earlier: &[V],
    later: &[V],
    from: u64,
    to: u64,
    read: u64,
) -> Result<(), CrossingError<E>> {
    let mut failure = None;
    let mut guard = 0;
    while failure.is_none() && guard < earlier.len() {
        failure = match later[guard].partial_cmp(&earlier[guard]) {
            None => Some(CrossingError::Incomparable { guard, tick: read }),
            Some(Ordering::Greater) => Some(CrossingError::Increasing { guard, from, to }),
            Some(_) => None,
        };
        guard += 1;
    }
    failure.map_or(Ok(()), Err)
}

#[cfg(test)]
mod tests;
