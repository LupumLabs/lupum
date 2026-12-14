//! Owned state transitions, work budgets, verification verdicts, canonical
//! framing, exact binary64 accumulation, and simulation entry-point traits.
//!
//! `hce` is `#![no_std]` with zero external dependencies (the default
//! `alloc` feature enables heap-backed `CanonicalId` and `FrameWriter`).
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod budget;
pub mod cost_circuit;
pub mod exact_sum;
pub mod frame;
pub mod owner;
pub mod simulation;
pub mod verdict;

pub use budget::{BudgetExceeded, WorkBudget, WorkCharge, WorkMeter, WorkResource, WorkUsage};
pub use cost_circuit::{
    BlockSignature, ClippedBucket, ClippedBucketBag, CostCircuit, CostCircuitError, CostFactor,
    CostTerm, StageBounds, TelescopeBank, TelescopeStack, binom_checked_u64, binom_checked_u128,
    ceil_div_u64, ceil_div_u128, exact_total, gcd_u64, gcd_u128, hold_equals_lump, hold_peak,
    lump_total,
};
#[cfg(feature = "alloc")]
pub use cost_circuit::{
    CutPlan, MAX_PLANNER_CELLS, MAX_PLANNER_WORK, check_multiaxis_feasible, plan_scalar_cuts,
};
pub use exact_sum::{ExactSum64, ExactSumError};
#[cfg(feature = "alloc")]
pub use frame::{CanonicalId, FrameWriter};
pub use frame::{FixedCanonicalId, FixedFrameWriter, FrameError, FrameReader, FrameSink};
pub use owner::{
    BuildError, CancelReceipt, CommitReceipt, Owner, OwnerCounters, PrepareError, Prepared,
};
#[cfg(target_has_atomic = "8")]
pub use simulation::FlagCancellation;
pub use simulation::{
    AdvanceReceipt, CancellationToken, CertifiedObserver, DiagnosticError, DiagnosticMetric,
    Interval64, IntervalError, NeverCancelled, PreparedStep, SimulationModel, StepOutput,
};
pub use verdict::{Checked, Verdict};
