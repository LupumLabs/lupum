//! Thin, concrete-first capability traits for deterministic owned simulations,
//! certified observations, cooperative cancellation, and diagnostics.
//!
//! These traits provide a permissive (`MIT OR Apache-2.0`) entry point so
//! physics runtimes, exact certificate checkers, CAD editors, reinforcement
//! learning rollouts, and agentic harnesses can compose without coupling to a
//! specific solver or license tier.

use core::fmt;
#[cfg(target_has_atomic = "8")]
use core::sync::atomic::{AtomicBool, Ordering};

use crate::budget::{WorkBudget, WorkCharge, WorkUsage};
#[cfg(feature = "alloc")]
use crate::frame::{CanonicalId, FrameWriter};
use crate::frame::{FixedCanonicalId, FixedFrameWriter, FrameError, FrameSink};
use crate::owner::{BuildError, CommitReceipt, Owner, PrepareError, Prepared};
use crate::verdict::Checked;

/// Error constructing a validated closed [`Interval64`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntervalError {
    /// At least one endpoint was NaN or infinite.
    NonFinite,
    /// `lower > upper`.
    Inverted,
}

impl fmt::Display for IntervalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonFinite => f.write_str("interval endpoints must be finite"),
            Self::Inverted => f.write_str("interval lower bound exceeds upper bound"),
        }
    }
}

impl core::error::Error for IntervalError {}

/// Validated finite closed binary64 interval `[lower, upper]` with `lower <= upper`.
///
/// Endpoints are finite and `-0.0` is normalized to `+0.0`, so `Eq` holds cleanly.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Interval64 {
    lower: f64,
    upper: f64,
}

impl Eq for Interval64 {}

impl Interval64 {
    /// Constructs `[lower, upper]`, rejecting non-finite or inverted bounds.
    pub fn new(lower: f64, upper: f64) -> Result<Self, IntervalError> {
        if !lower.is_finite() || !upper.is_finite() {
            return Err(IntervalError::NonFinite);
        }
        if lower > upper {
            return Err(IntervalError::Inverted);
        }
        // Normalize `-0.0` to `+0.0` so equal intervals have identical bit patterns.
        let lower = if lower == 0.0 { 0.0 } else { lower };
        let upper = if upper == 0.0 { 0.0 } else { upper };
        Ok(Self { lower, upper })
    }

    /// Constructs the degenerate point interval `[x, x]`.
    pub fn point(x: f64) -> Result<Self, IntervalError> {
        Self::new(x, x)
    }

    /// Lower endpoint.
    pub const fn lower(self) -> f64 {
        self.lower
    }

    /// Upper endpoint.
    pub const fn upper(self) -> f64 {
        self.upper
    }

    /// Non-negative width `upper - lower` (may be `+inf` if `upper - lower` overflows `f64`).
    pub fn width(self) -> f64 {
        self.upper - self.lower
    }

    /// Correctly rounded midpoint of `[lower, upper]` without intermediate overflow.
    pub fn midpoint(self) -> f64 {
        self.lower.midpoint(self.upper)
    }

    /// Returns `true` iff `x` lies inside `[lower, upper]`.
    pub fn contains(self, x: f64) -> bool {
        x >= self.lower && x <= self.upper
    }

    /// Returns `true` iff `self` and `other` share at least one point.
    pub fn overlaps(self, other: Self) -> bool {
        self.lower <= other.upper && other.lower <= self.upper
    }

    /// Smallest interval containing both `self` and `other`.
    pub fn hull(self, other: Self) -> Self {
        Self {
            lower: if self.lower <= other.lower {
                self.lower
            } else {
                other.lower
            },
            upper: if self.upper >= other.upper {
                self.upper
            } else {
                other.upper
            },
        }
    }
}

/// Error constructing a validated [`DiagnosticMetric`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticError {
    /// Metric name was empty.
    EmptyName,
    /// Metric value was NaN or infinite.
    NonFinite,
}

impl fmt::Display for DiagnosticError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyName => f.write_str("diagnostic metric name must be non-empty"),
            Self::NonFinite => f.write_str("diagnostic metric value must be finite"),
        }
    }
}

impl core::error::Error for DiagnosticError {}

/// A validated finite scalar diagnostic (for example Reynolds, Hartmann,
/// Stuart, kinetic/magnetic energy, or divergence residual).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DiagnosticMetric {
    name: &'static str,
    value: f64,
}

impl Eq for DiagnosticMetric {}

impl DiagnosticMetric {
    /// Constructs a validated finite diagnostic metric.
    pub fn new(name: &'static str, value: f64) -> Result<Self, DiagnosticError> {
        if name.is_empty() {
            return Err(DiagnosticError::EmptyName);
        }
        if !value.is_finite() {
            return Err(DiagnosticError::NonFinite);
        }
        let value = if value == 0.0 { 0.0 } else { value };
        Ok(Self { name, value })
    }

    /// Stable machine-readable metric name.
    pub const fn name(self) -> &'static str {
        self.name
    }

    /// Finite scalar value.
    pub const fn value(self) -> f64 {
        self.value
    }
}

/// Cooperative cancellation signal polled by long-running simulation steps or
/// certificate checks.
pub trait CancellationToken {
    /// Returns `true` if the caller has requested early cancellation.
    fn is_cancelled(&self) -> bool;
}

/// Zero-sized token that never requests cancellation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NeverCancelled;

impl CancellationToken for NeverCancelled {
    fn is_cancelled(&self) -> bool {
        false
    }
}

/// Cooperative cancellation backed by an [`AtomicBool`] flag.
#[cfg(target_has_atomic = "8")]
#[derive(Clone, Copy, Debug)]
pub struct FlagCancellation<'a> {
    flag: &'a AtomicBool,
}

#[cfg(target_has_atomic = "8")]
impl<'a> FlagCancellation<'a> {
    /// Wraps `flag` for cooperative cancellation polling.
    pub const fn new(flag: &'a AtomicBool) -> Self {
        Self { flag }
    }
}

#[cfg(target_has_atomic = "8")]
impl CancellationToken for FlagCancellation<'_> {
    fn is_cancelled(&self) -> bool {
        self.flag.load(Ordering::Relaxed)
    }
}

/// Result returned by [`SimulationModel::prepare_step`].
pub type StepOutput<M> = Result<
    (
        <M as SimulationModel>::State,
        <M as SimulationModel>::StepMeta,
    ),
    BuildError<<M as SimulationModel>::Refusal>,
>;

/// Result returned by [`SimulationModel::prepare_owned`].
pub type PreparedStep<'a, M> = Result<
    Prepared<'a, <M as SimulationModel>::State, <M as SimulationModel>::StepMeta>,
    PrepareError<<M as SimulationModel>::Refusal>,
>;

/// Result returned by [`SimulationModel::advance_owned`].
pub type AdvanceReceipt<M> = Result<
    CommitReceipt<<M as SimulationModel>::State, <M as SimulationModel>::StepMeta>,
    PrepareError<<M as SimulationModel>::Refusal>,
>;

/// Deterministic, owned-state simulation model compatible with [`Owner`],
/// [`WorkCharge`], and canonical identity framing.
pub trait SimulationModel {
    /// Non-empty, versioned domain tag binding this model's canonical identity schema.
    const IDENTITY_TAG: &'static str;

    /// Owned physical or mathematical state.
    type State;
    /// Step control input (timestep, forcing, boundary action, or RL action).
    type Control;
    /// Structured step metadata (receipts, diagnostics, active events).
    type StepMeta;
    /// Typed domain refusal explaining why a step was not admitted.
    type Refusal: core::error::Error + 'static;

    /// Writes this model's canonical payload fields into `sink` (already opened
    /// with [`Self::IDENTITY_TAG`]).
    fn write_identity<W: FrameSink>(&self, sink: &mut W) -> Result<(), FrameError>;

    /// Encodes this model's canonical identity into a fixed-capacity stack buffer.
    fn fixed_canonical_id<const N: usize>(&self) -> Result<FixedCanonicalId<N>, FrameError> {
        let mut writer = FixedFrameWriter::<N>::new(Self::IDENTITY_TAG)?;
        self.write_identity(&mut writer)?;
        Ok(writer.finish())
    }

    /// Encodes this model's canonical identity into a bounded heap buffer.
    #[cfg(feature = "alloc")]
    fn canonical_id(&self, max_bytes: usize) -> Result<CanonicalId, FrameError> {
        let mut writer = FrameWriter::new(Self::IDENTITY_TAG, max_bytes)?;
        self.write_identity(&mut writer)?;
        Ok(writer.finish())
    }

    /// Prepares a candidate successor state without mutating `state`.
    ///
    /// Implementations should bill work through `charge` before expensive
    /// computation, poll `cancel` between iterations, and return
    /// [`BuildError::Cancelled`] when `cancel.is_cancelled()` becomes `true`.
    fn prepare_step(
        &self,
        state: &Self::State,
        control: &Self::Control,
        cancel: &dyn CancellationToken,
        charge: &mut WorkCharge<'_>,
    ) -> StepOutput<Self>
    where
        Self: Sized;

    /// Prepares one candidate step against `owner`, returning a [`Prepared`]
    /// handle that callers can inspect, commit, or cancel.
    ///
    /// Checks `cancel` at entry before starting an owner attempt so an already-set
    /// token returns [`PrepareError::Cancelled`] with [`WorkUsage::ZERO`] charged.
    /// In this split prepare / inspect / commit flow, `prepare_owned` does not
    /// perform a post-preparation poll: callers that inspect the candidate before
    /// installing it own the final cancellation poll immediately before calling
    /// [`Prepared::commit`] and must call [`Prepared::cancel`] when
    /// `cancel.is_cancelled()` is `true`.
    fn prepare_owned<'a>(
        &self,
        owner: &'a mut Owner<Self::State>,
        control: &Self::Control,
        cancel: &dyn CancellationToken,
    ) -> PreparedStep<'a, Self>
    where
        Self: Sized,
    {
        if cancel.is_cancelled() {
            return Err(PrepareError::Cancelled {
                charged: WorkUsage::ZERO,
            });
        }
        owner.prepare(|state, charge| self.prepare_step(state, control, cancel, charge))
    }

    /// Prepares and atomically commits one step on `owner`, enforcing cooperative
    /// cancellation at entry, during preparation, and immediately before commit.
    ///
    /// The final cancellation poll immediately precedes [`Prepared::commit`] and
    /// acts as the cancellation cutoff: if `cancel` is observed at entry, inside
    /// [`Self::prepare_step`] via [`BuildError::Cancelled`], or at the final poll
    /// before commit, live state remains unchanged, any work billed during the
    /// attempt is retained on `owner`, and [`PrepareError::Cancelled`] is returned.
    /// As with [`Owner::prepare`], rollback and unchanged-state guarantees require
    /// plain value states `Self::State` free of interior mutability and require
    /// callers and model implementations to avoid mutating state through shared
    /// `&Self::State` references or external aliases.
    fn advance_owned(
        &self,
        owner: &mut Owner<Self::State>,
        control: &Self::Control,
        cancel: &dyn CancellationToken,
    ) -> AdvanceReceipt<Self>
    where
        Self: Sized,
    {
        let prepared = self.prepare_owned(owner, control, cancel)?;
        if cancel.is_cancelled() {
            let receipt = prepared.cancel();
            return Err(PrepareError::Cancelled {
                charged: receipt.charged,
            });
        }
        Ok(prepared.commit())
    }
}

/// Exact or certified observation boundary over a state `S`.
pub trait CertifiedObserver<S> {
    /// Observation query (patch, guard, action threshold, or functional).
    type Query;
    /// Payload returned when the claim is certified.
    type Certified;
    /// Witness returned when the claim is mathematically refuted.
    type Refutation;
    /// Valid enclosure returned when evidence leaves the claim unsettled.
    type Inconclusive;
    /// Typed refusal returned on invalid inputs or exhausted work budget.
    type Refusal: core::error::Error + 'static;

    /// Evaluates `query` on `state` under `budget`, returning a [`Checked`]
    /// four-outcome [`crate::verdict::Verdict`] paired with exact billed usage.
    fn observe(
        &self,
        state: &S,
        query: &Self::Query,
        budget: WorkBudget,
    ) -> Checked<Self::Certified, Self::Refutation, Self::Inconclusive, Self::Refusal>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::WorkUsage;
    use crate::verdict::Verdict;
    use core::convert::Infallible;

    #[derive(Debug, PartialEq, Eq)]
    struct ToyRefusal(&'static str);

    impl fmt::Display for ToyRefusal {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.0)
        }
    }

    impl core::error::Error for ToyRefusal {}

    struct LinearDecayModel {
        rate_ppm: u32,
    }

    impl SimulationModel for LinearDecayModel {
        const IDENTITY_TAG: &'static str = "hce.toy.v1";

        type State = i64;
        type Control = i64;
        type StepMeta = DiagnosticMetric;
        type Refusal = ToyRefusal;

        fn write_identity<W: FrameSink>(&self, sink: &mut W) -> Result<(), FrameError> {
            sink.write_u32(self.rate_ppm)
        }

        fn prepare_step(
            &self,
            state: &i64,
            control: &i64,
            cancel: &dyn CancellationToken,
            charge: &mut WorkCharge<'_>,
        ) -> Result<(i64, DiagnosticMetric), BuildError<ToyRefusal>> {
            charge.charge_read_words(2).map_err(BuildError::Budget)?;
            if cancel.is_cancelled() {
                return Err(BuildError::Cancelled);
            }
            let next = state
                .checked_add(*control)
                .ok_or(BuildError::Rejected(ToyRefusal("overflow")))?;
            let metric = DiagnosticMetric::new("state", next as f64)
                .map_err(|_| BuildError::Rejected(ToyRefusal("nonfinite")))?;
            Ok((next, metric))
        }
    }

    struct PositiveObserver;

    impl CertifiedObserver<i64> for PositiveObserver {
        type Query = i64;
        type Certified = Interval64;
        type Refutation = i64;
        type Inconclusive = Infallible;
        type Refusal = ToyRefusal;

        fn observe(
            &self,
            state: &i64,
            threshold: &i64,
            budget: WorkBudget,
        ) -> Checked<Interval64, i64, Infallible, ToyRefusal> {
            let mut meter = crate::budget::WorkMeter::new(budget);
            let req = WorkUsage {
                read_words: 1,
                rounds: 1,
                actions: 0,
            };
            if meter.charge(req).is_err() {
                return Checked::new(
                    Verdict::Refused(ToyRefusal("insufficient observer budget")),
                    meter.used(),
                );
            }
            if state >= threshold {
                // Split into signed high 32 bits and unsigned low 32 bits so
                // every i64 (including values beyond 2^53) is represented
                // exactly before taking tight outward binary64 bounds.
                let hi = ((*state >> 32) as f64) * 4_294_967_296.0;
                let lo = (*state as u32) as f64;
                let mut exact = crate::exact_sum::ExactSum64::ZERO;
                exact.add(hi).expect("exact i64 high half");
                exact.add(lo).expect("exact i64 low half");
                let (lo_bound, hi_bound) = exact.to_f64_bounds();
                let iv = Interval64::new(lo_bound, hi_bound).unwrap();
                Checked::new(Verdict::Certified(iv), meter.used())
            } else {
                Checked::new(Verdict::Refuted(*state), meter.used())
            }
        }
    }

    #[test]
    fn interval_validates_bounds_and_computes_safe_midpoint() {
        assert_eq!(
            Interval64::new(f64::NAN, 1.0),
            Err(IntervalError::NonFinite)
        );
        assert_eq!(
            Interval64::new(0.0, f64::INFINITY),
            Err(IntervalError::NonFinite)
        );
        assert_eq!(Interval64::new(2.0, 1.0), Err(IntervalError::Inverted));

        let iv = Interval64::new(-f64::MAX, f64::MAX).unwrap();
        assert_eq!(iv.midpoint().to_bits(), 0.0_f64.to_bits());
        assert!(iv.contains(0.0));

        // Exact midpoint of [-2^-1074, 0.0] is -2^-1075, which rounds to -0.0
        // under IEEE-754 round-to-nearest-even.
        let neg_underflow = Interval64::new(-f64::from_bits(1), 0.0).unwrap();
        assert_eq!(neg_underflow.midpoint().to_bits(), (-0.0_f64).to_bits());

        // Exact midpoint of [-1.0, 1.0 + f64::EPSILON] is 2^-53 (width rounding
        // would lose the LSB and return 0.0).
        let asym = Interval64::new(-1.0, 1.0 + f64::EPSILON).unwrap();
        assert_eq!(asym.midpoint(), 2.0_f64.powi(-53));

        let a = Interval64::new(1.0, 3.0).unwrap();
        let b = Interval64::new(2.5, 4.0).unwrap();
        assert!(a.overlaps(b));
        assert_eq!(a.hull(b), Interval64::new(1.0, 4.0).unwrap());
    }

    #[test]
    fn diagnostic_metric_rejects_empty_name_and_nonfinite() {
        assert_eq!(
            DiagnosticMetric::new("", 1.0),
            Err(DiagnosticError::EmptyName)
        );
        assert_eq!(
            DiagnosticMetric::new("reynolds", f64::NAN),
            Err(DiagnosticError::NonFinite)
        );
        let m = DiagnosticMetric::new("hartmann", -0.0).unwrap();
        assert_eq!(m.name(), "hartmann");
        assert_eq!(m.value().to_bits(), 0.0_f64.to_bits());
    }

    #[test]
    fn simulation_model_and_observer_compose_with_owner_and_cancellation() {
        let model = LinearDecayModel { rate_ppm: 500 };
        let id = model.fixed_canonical_id::<32>().unwrap();
        assert_eq!(id.tag_bytes(), b"hce.toy.v1");
        #[cfg(feature = "alloc")]
        {
            let heap_id = model.canonical_id(32).unwrap();
            assert_eq!(heap_id.as_bytes(), id.as_bytes());
        }

        let mut owner = Owner::new(10i64, WorkBudget::new(20, 10, 4));
        let receipt = model
            .advance_owned(&mut owner, &5, &NeverCancelled)
            .unwrap();
        assert_eq!(receipt.revision, 1);
        assert_eq!(*owner.state(), 15);
        assert_eq!(receipt.metadata.value(), 15.0);

        #[cfg(target_has_atomic = "8")]
        {
            let flag = AtomicBool::new(true);
            let cancel = FlagCancellation::new(&flag);
            // Already-set token short-circuits at entry for both prepare_owned and advance_owned
            // without charging work or mutating counters.
            let prep_err = match model.prepare_owned(&mut owner, &1, &cancel) {
                Ok(_) => panic!("already-cancelled prepare_owned must short-circuit"),
                Err(err) => err,
            };
            assert_eq!(
                prep_err,
                PrepareError::Cancelled {
                    charged: WorkUsage::ZERO,
                }
            );
            let entry_err = model
                .advance_owned(&mut owner, &1, &cancel)
                .expect_err("advance_owned must stop at entry when cancelled");
            assert_eq!(
                entry_err,
                PrepareError::Cancelled {
                    charged: WorkUsage::ZERO,
                }
            );
            assert_eq!(*owner.state(), 15);
            assert_eq!(owner.meter().used().read_words, 2);
            assert_eq!(owner.counters().cancelled, 0);
            assert_eq!(owner.counters().refused, 0);

            // Model observes cancellation arriving after entry and exits early with
            // BuildError::Cancelled: advance_owned propagates PrepareError::Cancelled
            // with billed attempt work and records a cancellation (not a refusal).
            struct MidCancelModel<'a> {
                flag: &'a AtomicBool,
            }
            impl SimulationModel for MidCancelModel<'_> {
                const IDENTITY_TAG: &'static str = "hce.mid-cancel.v1";
                type State = i64;
                type Control = i64;
                type StepMeta = ();
                type Refusal = ToyRefusal;

                fn write_identity<W: FrameSink>(&self, _sink: &mut W) -> Result<(), FrameError> {
                    Ok(())
                }

                fn prepare_step(
                    &self,
                    _state: &i64,
                    _control: &i64,
                    cancel: &dyn CancellationToken,
                    charge: &mut WorkCharge<'_>,
                ) -> StepOutput<Self> {
                    charge.charge_read_words(2)?;
                    self.flag.store(true, Ordering::Relaxed);
                    if cancel.is_cancelled() {
                        return Err(BuildError::Cancelled);
                    }
                    Ok((0, ()))
                }
            }

            let mid_flag = AtomicBool::new(false);
            let mid_cancel = FlagCancellation::new(&mid_flag);
            let mid_model = MidCancelModel { flag: &mid_flag };
            let mid_err = mid_model
                .advance_owned(&mut owner, &1, &mid_cancel)
                .expect_err("mid-step cancellation must propagate as PrepareError::Cancelled");
            assert_eq!(
                mid_err,
                PrepareError::Cancelled {
                    charged: WorkUsage {
                        read_words: 2,
                        rounds: 0,
                        actions: 1,
                    },
                }
            );
            assert_eq!(*owner.state(), 15);
            assert_eq!(owner.counters().cancelled, 1);
            assert_eq!(owner.counters().refused, 0);
            assert_eq!(owner.meter().used().read_words, 4);

            // Single-pass model that never polls `cancel`: flag raised before commit
            // cancels the prepared transition and retains billed work.
            struct LateCancelModel<'a> {
                flag: &'a AtomicBool,
            }
            impl SimulationModel for LateCancelModel<'_> {
                const IDENTITY_TAG: &'static str = "hce.late-cancel.v1";
                type State = i64;
                type Control = i64;
                type StepMeta = ();
                type Refusal = ToyRefusal;

                fn write_identity<W: FrameSink>(&self, _sink: &mut W) -> Result<(), FrameError> {
                    Ok(())
                }

                fn prepare_step(
                    &self,
                    state: &i64,
                    control: &i64,
                    _cancel: &dyn CancellationToken,
                    charge: &mut WorkCharge<'_>,
                ) -> StepOutput<Self> {
                    charge.charge_read_words(3)?;
                    charge.charge_rounds(1)?;
                    self.flag.store(true, Ordering::Relaxed);
                    Ok((*state + *control, ()))
                }
            }

            let late_flag = AtomicBool::new(false);
            let late_cancel = FlagCancellation::new(&late_flag);
            let late_model = LateCancelModel { flag: &late_flag };
            let late_err = late_model
                .advance_owned(&mut owner, &7, &late_cancel)
                .expect_err("advance_owned must poll before commit");
            assert_eq!(
                late_err,
                PrepareError::Cancelled {
                    charged: WorkUsage {
                        read_words: 3,
                        rounds: 1,
                        actions: 1,
                    },
                }
            );
            assert_eq!(*owner.state(), 15);
            assert_eq!(owner.counters().cancelled, 2);
            assert_eq!(owner.counters().refused, 0);
            assert_eq!(owner.meter().used().read_words, 7);

            // Split prepare_owned flow: caller owns the final poll before commit
            // and cancels the prepared handle when late cancellation arrives.
            let split_flag = AtomicBool::new(false);
            let split_cancel = FlagCancellation::new(&split_flag);
            let split_model = LateCancelModel { flag: &split_flag };
            let prepared = split_model
                .prepare_owned(&mut owner, &7, &split_cancel)
                .expect("prepare_owned returns candidate before caller's final poll");
            assert!(split_cancel.is_cancelled());
            let cancel_receipt = prepared.cancel();
            assert_eq!(
                cancel_receipt.charged,
                WorkUsage {
                    read_words: 3,
                    rounds: 1,
                    actions: 1,
                }
            );
            assert_eq!(*owner.state(), 15);
            assert_eq!(owner.counters().cancelled, 3);
            assert_eq!(owner.counters().refused, 0);
            assert_eq!(owner.meter().used().read_words, 10);
        }

        let obs = PositiveObserver.observe(owner.state(), &12, WorkBudget::new(4, 4, 0));
        assert!(obs.verdict.is_settled());
        assert_eq!(
            obs.verdict.certified(),
            Some(&Interval64::point(15.0).unwrap())
        );

        // Non-representable integer 2^53 + 1 must be strictly enclosed by
        // [2^53, 2^53 + 2] rather than rounded to the point 2^53.
        let big = (1_i64 << 53) + 1;
        let obs_big = PositiveObserver.observe(&big, &0, WorkBudget::new(4, 4, 0));
        let iv_big = obs_big.verdict.certified().expect("certified big state");
        assert_eq!(iv_big.lower(), (1_i64 << 53) as f64);
        assert_eq!(iv_big.upper(), ((1_i64 << 53) + 2) as f64);
    }
}
