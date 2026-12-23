//! Metered deterministic executor kernel for `lupum`.
//!
//! `lupe` decides whether the next step of a plan may run; the caller runs it.
//! [`LupeExecutor::admit_next`] checks cooperative cancellation
//! ([`hce::CancellationToken`]), the step's peak work reservation, and the remaining
//! [`hce::WorkBudget`], and bills the step before any model turn, tool call, or
//! verification gate executes. [`LupeExecutor::complete_step`] records the outcome as an
//! [`ExecutionReceipt`] and must be called before the next step is admitted.
//!
//! The crate is `#![no_std]` with `alloc` and has no async or I/O dependencies.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub use hce;
pub use loup;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use hce::{
    BlockSignature, BudgetExceeded, CancellationToken, CostCircuitError, Verdict, WorkBudget,
    WorkMeter, WorkUsage,
};
use loup::{ChatRequest, ValidatedName};

/// Four-outcome verification verdict attached to an [`ExecutionReceipt`].
pub type StepVerdict = Verdict<(), String, String, String>;

/// Single discrete step admitted into a [`LupeExecutor`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecutionStep {
    /// Invoke a routed model completion via `lupum`.
    ModelTurn {
        /// Normalized provider-agnostic request.
        request: ChatRequest,
        /// Estimated logical 64-bit read words for pre-commit billing.
        read_words: u64,
    },
    /// Execute a named deterministic tool with serialized arguments.
    ToolCall {
        /// Validated tool identifier.
        tool: ValidatedName,
        /// Serialized tool input payload (JSON or structured text).
        input: String,
        /// Estimated logical read words billed before dispatch.
        read_words: u64,
        /// Peak work reservation required to run the tool safely.
        peak_work: u64,
    },
    /// Run a named RLVR verifier over the current artifact or reply.
    VerifyCheck {
        /// Validated verifier identifier.
        verifier_id: ValidatedName,
        /// Estimated logical read words billed before dispatch.
        read_words: u64,
    },
}

impl ExecutionStep {
    /// Pre-commit work charge billed before this step is allowed to run.
    pub const fn work_charge(&self) -> WorkUsage {
        match self {
            Self::ModelTurn { read_words, .. } => WorkUsage {
                read_words: *read_words,
                rounds: 1,
                actions: 1,
            },
            Self::ToolCall { read_words, .. } => WorkUsage {
                read_words: *read_words,
                rounds: 1,
                actions: 1,
            },
            Self::VerifyCheck { read_words, .. } => WorkUsage {
                read_words: *read_words,
                rounds: 1,
                actions: 0,
            },
        }
    }

    /// Checked block signature `(delta, peak)` ensuring peak reservation >= net step work.
    pub fn block_signature(&self) -> Result<BlockSignature, CostCircuitError> {
        let charge = self.work_charge();
        let delta = charge
            .read_words
            .checked_add(charge.rounds)
            .and_then(|v| v.checked_add(charge.actions))
            .ok_or(CostCircuitError::Overflow)?;
        let peak = match self {
            Self::ToolCall { peak_work, .. } => (*peak_work).max(delta),
            Self::ModelTurn { .. } | Self::VerifyCheck { .. } => delta,
        };
        BlockSignature::new(delta, peak)
    }
}

/// Receipt emitted after a single executed step completes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutionReceipt {
    /// Zero-based index of the step within the plan.
    pub step_index: usize,
    /// Verification or execution verdict.
    pub verdict: StepVerdict,
    /// Cumulative work usage billed through this step.
    pub cumulative_usage: WorkUsage,
    /// Short summary or output preview produced by the step.
    pub summary: String,
}

/// Typed outcome returned by [`LupeExecutor::admit_next`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdmitOutcome {
    /// Step passed cancellation, signature, and pre-commit work-budget checks; ready to execute.
    Ready {
        /// Zero-based step index.
        step_index: usize,
        /// Admitted step to dispatch via outer runtime.
        step: ExecutionStep,
        /// Checked block signature `(delta, peak)`.
        signature: BlockSignature,
        /// Work usage billed so far.
        usage: WorkUsage,
    },
    /// Plan completed all admitted steps.
    Finished {
        /// Total cumulative work usage.
        usage: WorkUsage,
    },
    /// Cooperative cancellation was observed before admitting the next step.
    Cancelled {
        /// Work usage billed prior to cancellation.
        usage: WorkUsage,
    },
    /// Pre-commit work budget refused the next step before any side effect occurred.
    BudgetRefused {
        /// Failing resource dimension and remaining allowance.
        exceeded: BudgetExceeded,
        /// Work usage billed prior to refusal.
        usage: WorkUsage,
    },
    /// Pre-commit hold-and-settle peak reservation exceeded total remaining work across all axes.
    PeakWorkRefused {
        /// Step's checked `BlockSignature::peak()` requirement.
        required_peak: u64,
        /// Total remaining work across `(read_words, rounds, actions)` clamped to `u64::MAX`.
        remaining_total_work: u64,
        /// Work usage billed prior to refusal.
        usage: WorkUsage,
    },
}

/// Typed domain errors returned by [`LupeExecutor`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecutorError {
    /// Plan exceeded the configured maximum step count or contained zero steps.
    InvalidStepCount {
        /// Supplied step count.
        count: usize,
        /// Maximum permitted step count.
        max_steps: usize,
    },
    /// Step's block signature failed checked arithmetic invariants.
    Signature(CostCircuitError),
    /// Caller attempted to record a receipt while no step was dispatched.
    NoStepInFlight,
    /// Caller attempted to admit a new step before recording the previous step's receipt.
    StepAlreadyInFlight {
        /// Index of the in-flight step.
        step_index: usize,
    },
    /// Receipt step index did not match the currently in-flight step.
    StepIndexMismatch {
        /// Expected in-flight index.
        expected: usize,
        /// Observed receipt index.
        observed: usize,
    },
}

impl From<CostCircuitError> for ExecutorError {
    fn from(value: CostCircuitError) -> Self {
        Self::Signature(value)
    }
}

impl fmt::Display for ExecutorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidStepCount { count, max_steps } => {
                write!(
                    f,
                    "execution plan step count {count} must be in 1..={max_steps}"
                )
            }
            Self::Signature(err) => write!(f, "invalid step block signature: {err}"),
            Self::NoStepInFlight => {
                f.write_str("cannot complete step when no step is currently in flight")
            }
            Self::StepAlreadyInFlight { step_index } => {
                write!(f, "step {step_index} is still in flight")
            }
            Self::StepIndexMismatch { expected, observed } => write!(
                f,
                "receipt step index {observed} does not match in-flight step {expected}"
            ),
        }
    }
}

impl core::error::Error for ExecutorError {}

/// Sans-I/O metered executor kernel advancing an admitted step sequence.
///
/// Intentionally non-`Clone` so an active work meter and in-flight step slot cannot be duplicated.
#[derive(Debug)]
pub struct LupeExecutor {
    steps: Vec<Option<ExecutionStep>>,
    plan_signature: BlockSignature,
    cursor: usize,
    in_flight: Option<usize>,
    meter: WorkMeter,
    receipts: Vec<ExecutionReceipt>,
}

impl LupeExecutor {
    /// Default hard ceiling on steps in one bounded execution plan.
    pub const DEFAULT_MAX_STEPS: usize = 64;

    /// Constructs a metered executor over `steps` under `budget`.
    pub fn new(
        steps: Vec<ExecutionStep>,
        budget: WorkBudget,
        max_steps: usize,
    ) -> Result<Self, ExecutorError> {
        if steps.is_empty() || steps.len() > max_steps {
            return Err(ExecutorError::InvalidStepCount {
                count: steps.len(),
                max_steps,
            });
        }
        // Validate every step's block signature and the composed whole-plan signature upfront.
        let mut iter = steps.iter();
        let mut plan_signature = iter.next().expect("non-empty steps").block_signature()?;
        for step in iter {
            let sig = step.block_signature()?;
            plan_signature = plan_signature
                .compose(sig)
                .ok_or(CostCircuitError::Overflow)?;
        }
        Ok(Self {
            steps: steps.into_iter().map(Some).collect(),
            plan_signature,
            cursor: 0,
            in_flight: None,
            meter: WorkMeter::new(budget),
            receipts: Vec::new(),
        })
    }

    /// Composed `(delta, peak)` block signature across the entire admitted step sequence.
    pub const fn plan_signature(&self) -> BlockSignature {
        self.plan_signature
    }

    /// Current cumulative work billed.
    pub const fn usage(&self) -> WorkUsage {
        self.meter.used()
    }

    /// Receipts recorded for completed steps.
    pub fn receipts(&self) -> &[ExecutionReceipt] {
        &self.receipts
    }

    /// Number of steps remaining to be admitted (excluding any step currently in flight).
    pub fn remaining_steps(&self) -> usize {
        let admitted = self.cursor + usize::from(self.in_flight.is_some());
        self.steps.len().saturating_sub(admitted)
    }

    /// Pre-commit gate: checks cancellation, validates signature, bills `WorkMeter`,
    /// and returns the next step to execute.
    pub fn admit_next<C: CancellationToken + ?Sized>(
        &mut self,
        cancel: &C,
    ) -> Result<AdmitOutcome, ExecutorError> {
        if let Some(step_index) = self.in_flight {
            return Err(ExecutorError::StepAlreadyInFlight { step_index });
        }
        if self.cursor >= self.steps.len() {
            return Ok(AdmitOutcome::Finished {
                usage: self.meter.used(),
            });
        }
        if cancel.is_cancelled() {
            return Ok(AdmitOutcome::Cancelled {
                usage: self.meter.used(),
            });
        }
        let step_ref = self.steps[self.cursor]
            .as_ref()
            .expect("unadmitted step present");
        let signature = step_ref.block_signature()?;
        let rem = self.meter.remaining();
        let rem_total =
            u128::from(rem.read_words) + u128::from(rem.rounds) + u128::from(rem.actions);
        if u128::from(signature.peak()) > rem_total {
            return Ok(AdmitOutcome::PeakWorkRefused {
                required_peak: signature.peak(),
                remaining_total_work: rem_total.min(u128::from(u64::MAX)) as u64,
                usage: self.meter.used(),
            });
        }
        let charge = step_ref.work_charge();
        if let Err(exceeded) = self.meter.charge(charge) {
            return Ok(AdmitOutcome::BudgetRefused {
                exceeded,
                usage: self.meter.used(),
            });
        }
        let step_index = self.cursor;
        // Move the owned step out of the plan after admission succeeds (zero payload clone
        // and immediate release of the plan slot).
        let step = self.steps[step_index]
            .take()
            .expect("unadmitted step present");
        self.in_flight = Some(step_index);
        Ok(AdmitOutcome::Ready {
            step_index,
            step,
            signature,
            usage: self.meter.used(),
        })
    }

    /// Records the completion verdict for the in-flight step and advances the cursor.
    pub fn complete_step(
        &mut self,
        step_index: usize,
        verdict: StepVerdict,
        summary: impl Into<String>,
    ) -> Result<&ExecutionReceipt, ExecutorError> {
        let expected = self.in_flight.ok_or(ExecutorError::NoStepInFlight)?;
        if step_index != expected {
            return Err(ExecutorError::StepIndexMismatch {
                expected,
                observed: step_index,
            });
        }
        let summary = summary.into();
        self.receipts.push(ExecutionReceipt {
            step_index,
            verdict,
            cumulative_usage: self.meter.used(),
            summary,
        });
        self.in_flight = None;
        self.cursor += 1;
        Ok(self.receipts.last().expect("pushed receipt"))
    }
}

/// Compiles the README examples as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(test)]
mod tests {
    use super::*;
    use hce::{FlagCancellation, NeverCancelled, WorkResource};

    fn sample_tool_step(read_words: u64) -> ExecutionStep {
        ExecutionStep::ToolCall {
            tool: ValidatedName::new("cargo-check").unwrap(),
            input: String::from("{}"),
            read_words,
            peak_work: read_words + 4,
        }
    }

    #[test]
    fn pre_commit_meter_refuses_step_before_dispatch() {
        let steps = alloc::vec![sample_tool_step(10), sample_tool_step(10)];
        let budget = WorkBudget::new(15, 10, 10);
        let mut exec = LupeExecutor::new(steps, budget, 8).unwrap();

        let first = exec.admit_next(&NeverCancelled).unwrap();
        assert!(matches!(first, AdmitOutcome::Ready { step_index: 0, .. }));
        exec.complete_step(0, StepVerdict::Certified(()), "ok")
            .unwrap();

        // Second step requires 10 read_words but only 5 remain: refused before side effects.
        let second = exec.admit_next(&NeverCancelled).unwrap();
        assert!(matches!(
            second,
            AdmitOutcome::BudgetRefused {
                exceeded: BudgetExceeded {
                    resource: WorkResource::ReadWords,
                    requested: 10,
                    remaining: 5,
                },
                ..
            }
        ));
        assert_eq!(exec.receipts().len(), 1);
    }

    #[test]
    fn cancellation_halts_before_billing() {
        let steps = alloc::vec![sample_tool_step(10)];
        let mut exec = LupeExecutor::new(steps, WorkBudget::UNBOUNDED, 8).unwrap();
        let flag = core::sync::atomic::AtomicBool::new(true);
        let cancel = FlagCancellation::new(&flag);
        let outcome = exec.admit_next(&cancel).unwrap();
        assert!(matches!(
            outcome,
            AdmitOutcome::Cancelled {
                usage: WorkUsage::ZERO
            }
        ));
    }

    #[test]
    fn executor_validates_plan_signature_composition_and_protocol_errors() {
        // Empty and oversized plans are rejected upfront.
        assert_eq!(
            LupeExecutor::new(Vec::new(), WorkBudget::UNBOUNDED, 8).unwrap_err(),
            ExecutorError::InvalidStepCount {
                count: 0,
                max_steps: 8,
            }
        );
        assert_eq!(
            LupeExecutor::new(
                alloc::vec![sample_tool_step(1), sample_tool_step(1)],
                WorkBudget::UNBOUNDED,
                1,
            )
            .unwrap_err(),
            ExecutorError::InvalidStepCount {
                count: 2,
                max_steps: 1,
            }
        );

        // Step delta overflow and composed plan overflow are caught at construction.
        let overflow_step = ExecutionStep::ToolCall {
            tool: ValidatedName::new("overflow").unwrap(),
            input: String::from("{}"),
            read_words: u64::MAX,
            peak_work: u64::MAX,
        };
        assert_eq!(
            LupeExecutor::new(alloc::vec![overflow_step], WorkBudget::UNBOUNDED, 8).unwrap_err(),
            ExecutorError::Signature(CostCircuitError::Overflow)
        );
        let half_max = ExecutionStep::ToolCall {
            tool: ValidatedName::new("big").unwrap(),
            input: String::from("{}"),
            read_words: u64::MAX / 2,
            peak_work: u64::MAX / 2 + 2,
        };
        assert_eq!(
            LupeExecutor::new(
                alloc::vec![half_max.clone(), half_max],
                WorkBudget::UNBOUNDED,
                8,
            )
            .unwrap_err(),
            ExecutorError::Signature(CostCircuitError::Overflow)
        );

        // Plan signature composes sequentially and protocol enforces strict admit/complete ordering.
        let mut exec = LupeExecutor::new(
            alloc::vec![sample_tool_step(10), sample_tool_step(5)],
            WorkBudget::UNBOUNDED,
            8,
        )
        .unwrap();
        let sig = exec.plan_signature();
        // Step 0: delta=12, peak=14; Step 1: delta=7, peak=9 -> composed delta=19, peak=max(14, 12+9)=21.
        assert_eq!(sig.delta(), 19);
        assert_eq!(sig.peak(), 21);

        assert_eq!(
            exec.complete_step(0, StepVerdict::Certified(()), "too early")
                .unwrap_err(),
            ExecutorError::NoStepInFlight
        );
        assert_eq!(exec.remaining_steps(), 2);
        assert!(matches!(
            exec.admit_next(&NeverCancelled).unwrap(),
            AdmitOutcome::Ready { step_index: 0, .. }
        ));
        assert_eq!(exec.remaining_steps(), 1);
        assert_eq!(
            exec.admit_next(&NeverCancelled).unwrap_err(),
            ExecutorError::StepAlreadyInFlight { step_index: 0 }
        );
        assert_eq!(
            exec.complete_step(1, StepVerdict::Certified(()), "wrong idx")
                .unwrap_err(),
            ExecutorError::StepIndexMismatch {
                expected: 0,
                observed: 1,
            }
        );
        exec.complete_step(0, StepVerdict::Certified(()), "ok")
            .unwrap();
        assert!(matches!(
            exec.admit_next(&NeverCancelled).unwrap(),
            AdmitOutcome::Ready { step_index: 1, .. }
        ));
        exec.complete_step(1, StepVerdict::Certified(()), "ok")
            .unwrap();
        assert!(matches!(
            exec.admit_next(&NeverCancelled).unwrap(),
            AdmitOutcome::Finished { .. }
        ));
    }

    #[test]
    fn peak_work_reservation_refuses_transient_spike_before_charging() {
        let spiky = ExecutionStep::ToolCall {
            tool: ValidatedName::new("spiky-tool").unwrap(),
            input: String::from("{}"),
            read_words: 5,
            peak_work: 50,
        };
        // Per-axis charges (5, 1, 1) all fit within (10, 5, 5), but total remaining work is 20 < peak 50.
        let mut exec = LupeExecutor::new(alloc::vec![spiky], WorkBudget::new(10, 5, 5), 8).unwrap();
        let outcome = exec.admit_next(&NeverCancelled).unwrap();
        assert_eq!(
            outcome,
            AdmitOutcome::PeakWorkRefused {
                required_peak: 50,
                remaining_total_work: 20,
                usage: WorkUsage::ZERO,
            }
        );
        // Refusal is strictly pre-commit: zero work billed and no step in flight.
        assert_eq!(exec.usage(), WorkUsage::ZERO);
        assert_eq!(exec.remaining_steps(), 1);
    }

    proptest::proptest! {
        #[test]
        fn pre_commit_meter_never_exceeds_budget_and_plan_delta_matches_sum(
            words in proptest::collection::vec(0u64..100, 1..12),
            peaks in proptest::collection::vec(0u64..150, 1..12),
            max_words in 0u64..500,
            max_rounds in 0u64..16,
            max_actions in 0u64..16,
        ) {
            let n = words.len().min(peaks.len());
            let steps: Vec<ExecutionStep> = (0..n)
                .map(|i| ExecutionStep::ToolCall {
                    tool: ValidatedName::new("prop-tool").unwrap(),
                    input: String::from("{}"),
                    read_words: words[i],
                    peak_work: peaks[i],
                })
                .collect();
            let budget = WorkBudget::new(max_words, max_rounds, max_actions);
            let mut exec = LupeExecutor::new(steps.clone(), budget, 16).unwrap();

            let expected_delta: u64 = steps
                .iter()
                .map(|s| s.block_signature().unwrap().delta())
                .sum();
            proptest::prop_assert_eq!(exec.plan_signature().delta(), expected_delta);
            proptest::prop_assert!(exec.plan_signature().peak() >= expected_delta);

            loop {
                match exec.admit_next(&NeverCancelled).unwrap() {
                    AdmitOutcome::Ready { step_index, usage, .. } => {
                        proptest::prop_assert!(usage.read_words <= budget.max_read_words);
                        proptest::prop_assert!(usage.rounds <= budget.max_rounds);
                        proptest::prop_assert!(usage.actions <= budget.max_actions);
                        exec.complete_step(step_index, StepVerdict::Certified(()), "ok").unwrap();
                    }
                    AdmitOutcome::Finished { usage }
                    | AdmitOutcome::BudgetRefused { usage, .. }
                    | AdmitOutcome::PeakWorkRefused { usage, .. }
                    | AdmitOutcome::Cancelled { usage } => {
                        proptest::prop_assert!(usage.read_words <= budget.max_read_words);
                        proptest::prop_assert!(usage.rounds <= budget.max_rounds);
                        proptest::prop_assert!(usage.actions <= budget.max_actions);
                        break;
                    }
                }
            }
        }
    }
}
