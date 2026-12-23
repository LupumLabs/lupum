//! Deterministic RLVR optimizer kernel (`lupo`).
//!
//! `lupo` consumes immutable [`loup::EpisodeRecord`] trajectories and computes:
//! 1. Order-independent GRPO / RLOO group-relative advantages using [`hce::ExactSum64`]
//!    (eliminating floating-point summation drift across worker shard permutations);
//! 2. Exact per-route verified pass-rate, reward, and cost-efficiency telemetry;
//! 3. Safety-gated [`PolicyUpdateProposal`]s adjusting [`loup::RoutingPolicy`]
//!    weights using zero-float integer Lagrangian scoring.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub use hce;
pub use loup;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::fmt;

use hce::{
    CostCircuitError, CutPlan, ExactSum64, ExactSumError, MAX_PLANNER_CELLS, MAX_PLANNER_WORK,
    StageBounds, check_multiaxis_feasible, plan_scalar_cuts,
};
use loup::{EpisodeId, EpisodeRecord, PolicyVersion, RoutingPolicy, ValidatedName};

/// Single rollout reward observation within a task group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RolloutReward {
    /// Episode identifier.
    pub episode_id: EpisodeId,
    /// Clamped verifier reward in basis points (`-10_000..=10_000`).
    pub score_bps: i32,
}

/// Centered advantage computed for one rollout in a GRPO/RLOO group.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RolloutAdvantage {
    /// Episode identifier.
    pub episode_id: EpisodeId,
    /// Raw normalized reward `score_bps / 10_000.0`.
    pub reward: f64,
    /// Group-centered advantage `reward - group_mean`.
    pub centered_advantage: f64,
    /// Leave-one-out (RLOO) advantage `reward - mean_other`, or `0.0` for singleton groups.
    pub rloo_advantage: f64,
}

/// Order-independent group reward and advantage summary certified via exact integer
/// basis-point accumulation and [`ExactSum64`] squared deviations.
///
/// `advantages[i].centered_advantage` reports the unnormalized mean-centered advantage
/// `r_i - mean`. Callers computing unit-variance GRPO z-scores should divide each
/// `centered_advantage` by `sqrt(exact_sum_sq_dev.to_f64() / advantages.len() as f64)` when
/// `exact_sum_sq_dev.to_f64() > 0.0`, leaving `0.0` unchanged for zero-variance groups.
#[derive(Clone, Debug, PartialEq)]
pub struct GroupAdvantageReport {
    /// Task group identifier.
    pub task_group: ValidatedName,
    /// Exact integer sum of clamped basis-point scores (`-10_000..=10_000` per rollout).
    pub total_bps: i128,
    /// Exact Kulisch sum of integer basis-point scores across all rollouts in the group.
    pub exact_bps_sum: ExactSum64,
    /// Group mean normalized reward computed directly from `total_bps / (10_000 * n)`.
    pub mean_reward: f64,
    /// Certified outward interval `(lo, hi)` enclosing the exact rational reward sum `total_bps / 10_000`.
    pub sum_bounds: (f64, f64),
    /// Exact integer numerator `sum_i (s_i * n - total_bps)^2` of the exact rational sum of
    /// squared deviations `exact_sq_dev_numerator / (10_000 * n)^2`.
    pub exact_sq_dev_numerator: u128,
    /// Exact Kulisch sum of products `d_i * d_i` over the rounded binary64 centered deviations
    /// `d_i = centered_advantage`. Use `exact_sq_dev_numerator / (10_000 * n)^2` when an exact
    /// unrounded rational variance statistic is required.
    pub exact_sum_sq_dev: ExactSum64,
    /// Per-rollout advantages ordered deterministically by [`EpisodeId`].
    pub advantages: Vec<RolloutAdvantage>,
}

/// Aggregated verified performance for one route arm across observed episodes.
#[derive(Clone, Debug, PartialEq)]
pub struct RouteArmStats {
    /// Route identifier.
    pub route_id: ValidatedName,
    /// Total observed episodes routed to this arm (including unverified attempts).
    pub episodes: u64,
    /// Observed episodes on this arm where at least one verifier ran.
    pub verified_episodes: u64,
    /// Episodes where at least one verifier ran and every verifier passed.
    pub verified_passes: u64,
    /// Exact Kulisch sum of episode integer basis-point scores (`-10_000..=10_000` per episode).
    pub exact_bps_sum: ExactSum64,
    /// Mean normalized reward computed directly from `bps_sum / (10_000 * episodes)`.
    pub mean_reward: f64,
    /// Pass rate in integer basis points (`0..=10_000`).
    pub pass_rate_bps: u32,
    /// Total micro-USD cost accumulated on this arm.
    pub total_cost_micro_usd: u128,
    /// Total prompt + completion tokens consumed on this arm.
    pub total_tokens: u128,
    /// Integer Lagrangian utility score (`(bps_sum - total_cost_micro_usd * cost_penalty_per_micro_usd) / episodes`).
    pub lagrangian_score: i64,
}

/// Episode paired with the exact routing inputs (`eligible_routes` and `routing_seed`) evaluated
/// by `loup`'s deterministic selector when the request was routed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CohortObservation<'a> {
    /// Recorded RLVR episode.
    pub episode: &'a EpisodeRecord,
    /// Canonical set of eligible route IDs that competed for this request.
    pub eligible_routes: BTreeSet<ValidatedName>,
    /// Caller-supplied deterministic `ChatRequest::routing_seed` evaluated by `loup`.
    pub routing_seed: u64,
}

/// Proposed weight update for a single route arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteWeightDelta {
    /// Route identifier.
    pub route_id: ValidatedName,
    /// Previous routing weight.
    pub old_weight: u32,
    /// Proposed new routing weight.
    pub new_weight: u32,
}

/// Safety gate decision governing whether a [`PolicyUpdateProposal`] may be promoted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PromotionGate {
    /// Proposal met all sample-size, pass-rate, and step-bound invariants.
    Approved,
    /// Proposal was withheld because an invariant failed.
    Rejected(RejectionReason),
}

/// Concrete reason a policy update was withheld from live promotion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectionReason {
    /// No episode records were supplied.
    NoEpisodes,
    /// Too few total verified episodes to justify changing weights.
    InsufficientTotalSamples {
        /// Observed episode count.
        observed: u64,
        /// Minimum required episodes.
        required: u64,
    },
    /// Aggregate verified pass rate fell below the safety floor.
    PassRateBelowFloor {
        /// Observed pass rate in basis points.
        observed_bps: u32,
        /// Required floor in basis points.
        floor_bps: u32,
    },
    /// Projected weighted pass rate under the proposed weights fell below the safety floor.
    ProjectedPassRateBelowFloor {
        /// Projected weighted pass rate in basis points (unverified arms contribute 0 bps).
        projected_bps: u32,
        /// Required floor in basis points.
        floor_bps: u32,
    },
    /// Per-request route eligibility cohort evidence was missing or invalid while at least one
    /// enabled route had conservative pass rate below `min_overall_pass_rate_bps`.
    MissingEligibilityEvidence,
    /// Every route arm remained unchanged (no-op update).
    NoWeightChange,
    /// Proposed weights would reduce normalized expected Lagrangian utility across scored arms.
    UtilityRegression,
}

/// Opaque seal binding an approved [`PolicyUpdateProposal`] to the exact optimizer
/// configuration, ordered live policy snapshot, per-arm statistics, and deltas that justified it.
#[derive(Clone, Debug, PartialEq)]
struct ProposalSeal {
    config: OptimizerConfig,
    base_policy: RoutingPolicy,
    base_version: PolicyVersion,
    next_version: PolicyVersion,
    episodes_analyzed: u64,
    verified_episodes_analyzed: u64,
    overall_pass_rate_bps: u32,
    arm_stats: Vec<RouteArmStats>,
    weight_deltas: Vec<RouteWeightDelta>,
}

/// Deterministic, auditable routing-policy update produced by [`PolicyOptimizer`].
#[derive(Clone, Debug, PartialEq)]
pub struct PolicyUpdateProposal {
    /// Base policy version this proposal was computed against.
    pub base_version: PolicyVersion,
    /// Target policy version upon promotion (`base_version + 1`).
    pub next_version: PolicyVersion,
    /// Total eligible episodes analyzed (matching `base_version` and enabled routes).
    pub episodes_analyzed: u64,
    /// Eligible episodes analyzed where at least one verifier ran (used for sample floors).
    pub verified_episodes_analyzed: u64,
    /// Aggregate verified pass rate across eligible episodes (`0..=10_000`).
    pub overall_pass_rate_bps: u32,
    /// Per-route statistics in canonical sorted order.
    pub arm_stats: Vec<RouteArmStats>,
    /// Per-route weight deltas in canonical sorted order.
    pub weight_deltas: Vec<RouteWeightDelta>,
    /// Safety gate verdict.
    pub gate: PromotionGate,
    seal: Option<ProposalSeal>,
}

/// Hyperparameters governing [`PolicyOptimizer`] safety bounds and Lagrangian tradeoff.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptimizerConfig {
    /// Minimum total episodes required before promoting any policy change.
    pub min_total_samples: u64,
    /// Minimum episodes on an individual arm before adjusting its weight.
    pub min_samples_per_arm: u64,
    /// Minimum overall verified pass rate (bps) required to promote an update.
    pub min_overall_pass_rate_bps: u32,
    /// Minimum exploration weight preserved on enabled arms (`>= 1`).
    pub min_weight: u32,
    /// Maximum weight cap on any single arm.
    pub max_weight: u32,
    /// Maximum absolute weight delta permitted per promotion step.
    pub max_step_delta: u32,
    /// Integer Lagrangian multiplier penalizing average micro-USD cost per episode.
    pub cost_penalty_per_micro_usd: i64,
}

impl Default for OptimizerConfig {
    fn default() -> Self {
        Self {
            min_total_samples: 4,
            min_samples_per_arm: 2,
            min_overall_pass_rate_bps: 5_000,
            min_weight: 1,
            max_weight: 100,
            max_step_delta: 10,
            cost_penalty_per_micro_usd: 1,
        }
    }
}

/// Typed optimizer errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptimizerError {
    /// Group advantage calculation requires at least one rollout.
    EmptyGroup,
    /// Rollout group contained duplicate episode identifiers.
    DuplicateEpisodeId(EpisodeId),
    /// Exact superaccumulator rejected a non-finite value or overflowed.
    ExactSum(ExactSumError),
    /// Cost-circuit cut placement failed checked arithmetic or budget bounds.
    CostCircuit(CostCircuitError),
    /// Optimizer configuration violated `1 <= min_weight <= max_weight`.
    InvalidWeightBounds {
        /// Configured minimum weight.
        min_weight: u32,
        /// Configured maximum weight.
        max_weight: u32,
    },
    /// Minimum overall pass-rate floor exceeded `10_000` basis points (100%).
    InvalidPassRateFloor(u32),
    /// Cost penalty multiplier was negative (would reward spending more).
    NegativeCostPenalty(i64),
    /// Routing policy contained duplicate route identifiers.
    DuplicatePolicyRoute,
    /// Proposal weight delta targeted an unknown, disabled, duplicate, zero-weight, or stale route.
    InvalidProposalDelta,
    /// Attempted to apply an unapproved proposal.
    ProposalNotApproved(RejectionReason),
    /// Proposal `base_version` did not match the live policy version.
    PolicyVersionMismatch {
        /// Version the proposal was computed from.
        expected: PolicyVersion,
        /// Current live policy version.
        actual: PolicyVersion,
    },
    /// Policy version counter overflowed `u64::MAX`.
    VersionOverflow,
}

impl From<ExactSumError> for OptimizerError {
    fn from(value: ExactSumError) -> Self {
        Self::ExactSum(value)
    }
}

impl From<CostCircuitError> for OptimizerError {
    fn from(value: CostCircuitError) -> Self {
        Self::CostCircuit(value)
    }
}

impl fmt::Display for OptimizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyGroup => f.write_str("cannot compute group advantages over empty group"),
            Self::DuplicateEpisodeId(id) => {
                write!(f, "duplicate episode id {id} in rollout group")
            }
            Self::ExactSum(err) => write!(f, "exact accumulator error: {err}"),
            Self::CostCircuit(err) => write!(f, "cost-circuit cut planner error: {err}"),
            Self::InvalidWeightBounds {
                min_weight,
                max_weight,
            } => write!(
                f,
                "invalid weight bounds: require 1 <= min_weight ({min_weight}) <= max_weight ({max_weight})"
            ),
            Self::InvalidPassRateFloor(bps) => {
                write!(f, "invalid pass-rate floor {bps} bps: must be in 0..=10000")
            }
            Self::NegativeCostPenalty(penalty) => {
                write!(f, "invalid negative cost penalty {penalty}: must be >= 0")
            }
            Self::DuplicatePolicyRoute => {
                f.write_str("routing policy contains duplicate route identifiers")
            }
            Self::InvalidProposalDelta => f.write_str(
                "proposal delta targets unknown, disabled, duplicate, zero-weight, or stale route",
            ),
            Self::ProposalNotApproved(reason) => {
                write!(f, "cannot apply unapproved policy proposal: {reason:?}")
            }
            Self::PolicyVersionMismatch { expected, actual } => write!(
                f,
                "policy version mismatch: proposal expects {expected}, live is {actual}"
            ),
            Self::VersionOverflow => f.write_str("policy version overflowed u64::MAX"),
        }
    }
}

impl core::error::Error for OptimizerError {}

/// Computes order-independent group advantages using exact integer basis-point arithmetic
/// and [`ExactSum64`] squared-deviation accumulation.
///
/// Rollouts are canonically sorted by [`EpisodeId`], summed in exact integer basis points
/// (`total_bps`) before dividing by `10_000`, so exact cancellation (e.g. `[1, 2, -3]`) and
/// equal-score groups (e.g. `[9, 9, 9]`) suffer zero pre-summation binary64 rounding drift.
/// `centered_advantage` is the unnormalized mean-centered advantage `r_i - mean`; callers
/// computing unit-variance GRPO z-scores should divide by `sqrt(exact_sum_sq_dev.to_f64() / n)`
/// when variance is strictly positive (leaving `0.0` when variance is zero).
pub fn compute_group_advantages(
    task_group: ValidatedName,
    rollouts: &[RolloutReward],
) -> Result<GroupAdvantageReport, OptimizerError> {
    if rollouts.is_empty() {
        return Err(OptimizerError::EmptyGroup);
    }
    let mut ordered = rollouts.to_vec();
    ordered.sort_by_key(|r| r.episode_id);
    for pair in ordered.windows(2) {
        if pair[0].episode_id == pair[1].episode_id {
            return Err(OptimizerError::DuplicateEpisodeId(pair[0].episode_id));
        }
    }

    let mut total_bps: i128 = 0;
    let mut exact_bps_sum = ExactSum64::ZERO;
    for r in &ordered {
        let clamped = r.score_bps.clamp(-10_000, 10_000);
        total_bps = total_bps.saturating_add(i128::from(clamped));
        exact_bps_sum.add(f64::from(clamped))?;
    }

    let n_i128 = ordered.len() as i128;
    let mean_reward = if total_bps == 0 {
        0.0
    } else {
        (total_bps as f64) / (10_000.0 * (n_i128 as f64))
    };
    let sum_bounds = exact_bps_ratio_bounds(total_bps);

    let mut exact_sq_dev_numerator: u128 = 0;
    let mut exact_sum_sq_dev = ExactSum64::ZERO;
    let mut advantages = Vec::with_capacity(ordered.len());
    for r in &ordered {
        let clamped = r.score_bps.clamp(-10_000, 10_000);
        let s_i = i128::from(clamped);
        let reward = f64::from(clamped) / 10_000.0;
        let diff_num = s_i * n_i128 - total_bps;
        let diff_abs = diff_num.unsigned_abs();
        let diff_sq = diff_abs
            .checked_mul(diff_abs)
            .ok_or(CostCircuitError::Overflow)?;
        exact_sq_dev_numerator = exact_sq_dev_numerator
            .checked_add(diff_sq)
            .ok_or(CostCircuitError::Overflow)?;
        let centered = if diff_num == 0 {
            0.0
        } else {
            (diff_num as f64) / (10_000.0 * (n_i128 as f64))
        };
        exact_sum_sq_dev.add_product(centered, centered)?;

        let rloo = if ordered.len() > 1 {
            if diff_num == 0 {
                0.0
            } else {
                (diff_num as f64) / (10_000.0 * ((ordered.len() - 1) as f64))
            }
        } else {
            0.0
        };
        advantages.push(RolloutAdvantage {
            episode_id: r.episode_id,
            reward,
            centered_advantage: centered,
            rloo_advantage: rloo,
        });
    }

    Ok(GroupAdvantageReport {
        task_group,
        total_bps,
        exact_bps_sum,
        mean_reward,
        sum_bounds,
        exact_sq_dev_numerator,
        exact_sum_sq_dev,
        advantages,
    })
}

fn exact_bps_ratio_bounds(total_bps: i128) -> (f64, f64) {
    if total_bps == 0 {
        return (0.0, 0.0);
    }
    // 10_000 = 16 * 625; dividing an exact 53-bit integer by 16 shifts only the binary exponent.
    if total_bps % 625 == 0 && (total_bps / 625).unsigned_abs() <= (1u128 << 53) {
        let exact = ((total_bps / 625) as f64) / 16.0;
        return (exact, exact);
    }
    let q = (total_bps as f64) / 10_000.0;
    if total_bps.unsigned_abs() <= (1u128 << 53) {
        (q.next_down(), q.next_up())
    } else {
        (q.next_down().next_down(), q.next_up().next_up())
    }
}

/// Evaluates grouped GRPO/RLOO reports across every `task_group` present in `episodes`.
///
/// Enforces global [`EpisodeId`] uniqueness across all supplied episodes.
pub fn evaluate_episode_groups(
    episodes: &[EpisodeRecord],
) -> Result<Vec<GroupAdvantageReport>, OptimizerError> {
    let mut seen_ids: BTreeSet<EpisodeId> = BTreeSet::new();
    let mut grouped: BTreeMap<ValidatedName, Vec<RolloutReward>> = BTreeMap::new();
    for ep in episodes {
        if !seen_ids.insert(ep.episode_id) {
            return Err(OptimizerError::DuplicateEpisodeId(ep.episode_id));
        }
        let Some(group) = &ep.task_group else {
            continue;
        };
        grouped
            .entry(group.clone())
            .or_default()
            .push(RolloutReward {
                episode_id: ep.episode_id,
                score_bps: ep.mean_score_bps(),
            });
    }
    let mut reports = Vec::with_capacity(grouped.len());
    for (group, rollouts) in grouped {
        reports.push(compute_group_advantages(group, &rollouts)?);
    }
    Ok(reports)
}

/// Computes an optimal scalar pre-commit checkpoint cut plan across `stages` into at most
/// `max_blocks` legal blocks using `hce::cost_circuit::plan_scalar_cuts`.
///
/// `legal` has length `stages.len() + 1` with `legal[0] == true` and `legal[stages.len()] == true`,
/// marking allowed checkpoint cut boundaries. Validates dimensions, preprocessing work/scratch
/// limits, and fallible buffer reservation before allocating, and accumulates upper-envelope
/// prefixes in `u128` so legal splits remain discoverable even when the full-range upper sum
/// exceeds `u64::MAX`.
pub fn plan_rollout_cuts(
    stages: &[StageBounds],
    legal: &[bool],
    max_blocks: usize,
) -> Result<Option<CutPlan>, OptimizerError> {
    let n = stages.len();
    let Some(expected_legal) = n.checked_add(1) else {
        return Err(CostCircuitError::InvalidCutInput.into());
    };
    if max_blocks == 0 || legal.len() != expected_legal || !legal[0] || !legal[n] {
        return Err(CostCircuitError::InvalidCutInput.into());
    }
    let prep_cells = n.saturating_add(expected_legal);
    if prep_cells > MAX_PLANNER_CELLS {
        return Err(CostCircuitError::ScratchBudgetExceeded {
            requested_cells: prep_cells,
            max_cells: MAX_PLANNER_CELLS,
        }
        .into());
    }
    let prep_work = u64::try_from(n).unwrap_or(u64::MAX);
    if prep_work > MAX_PLANNER_WORK {
        return Err(CostCircuitError::WorkBudgetExceeded {
            requested_work: prep_work,
            max_work: MAX_PLANNER_WORK,
        }
        .into());
    }
    let mut actuals = Vec::new();
    actuals
        .try_reserve_exact(n)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    let mut prefix_upper: Vec<u128> = Vec::new();
    prefix_upper
        .try_reserve_exact(expected_legal)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    prefix_upper.push(0u128);
    for stage in stages {
        actuals.push(stage.actual());
        let prev = *prefix_upper.last().expect("seeded prefix");
        let next = prev
            .checked_add(u128::from(stage.upper()))
            .ok_or(CostCircuitError::Overflow)?;
        prefix_upper.push(next);
    }
    let plan = plan_scalar_cuts(&actuals, legal, max_blocks, |start, end| {
        let diff = prefix_upper
            .get(end)?
            .checked_sub(*prefix_upper.get(start)?)?;
        u64::try_from(diff).ok()
    })?;
    Ok(plan)
}

/// Decides whether an admissible checkpoint cut partition into at most `max_blocks` blocks
/// satisfies all `K` multi-axis resource envelopes simultaneously (for example
/// `(tokens, micro_usd, work_units)`) via `hce::cost_circuit::check_multiaxis_feasible`.
///
/// Validates dimensions, preprocessing work/scratch limits, and fallible buffer reservation
/// before allocating, and accumulates upper-envelope prefixes in `u128` so valid multi-block
/// splits remain discoverable when full-span sums exceed `u64::MAX`.
pub fn find_multiaxis_rollout_cuts<const K: usize>(
    stages_per_axis: &[&[StageBounds]; K],
    legal: &[bool],
    budgets: [u64; K],
    max_blocks: usize,
) -> Result<Option<Vec<usize>>, OptimizerError> {
    if K == 0 || max_blocks == 0 {
        return Err(CostCircuitError::InvalidCutInput.into());
    }
    let n = stages_per_axis[0].len();
    let Some(expected_legal) = n.checked_add(1) else {
        return Err(CostCircuitError::InvalidCutInput.into());
    };
    if legal.len() != expected_legal || !legal[0] || !legal[n] {
        return Err(CostCircuitError::InvalidCutInput.into());
    }
    if stages_per_axis.iter().any(|axis| axis.len() != n) {
        return Err(CostCircuitError::InvalidCutInput.into());
    }
    let prep_cells = K.saturating_mul(n.saturating_add(expected_legal));
    if prep_cells > MAX_PLANNER_CELLS {
        return Err(CostCircuitError::ScratchBudgetExceeded {
            requested_cells: prep_cells,
            max_cells: MAX_PLANNER_CELLS,
        }
        .into());
    }
    let prep_work = u64::try_from(K)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(n).unwrap_or(u64::MAX));
    if prep_work > MAX_PLANNER_WORK {
        return Err(CostCircuitError::WorkBudgetExceeded {
            requested_work: prep_work,
            max_work: MAX_PLANNER_WORK,
        }
        .into());
    }

    let mut actuals_owned: Vec<Vec<u64>> = Vec::new();
    actuals_owned
        .try_reserve_exact(K)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    let mut prefixes: Vec<Vec<u128>> = Vec::new();
    prefixes
        .try_reserve_exact(K)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    for axis in stages_per_axis {
        let mut actuals = Vec::new();
        actuals
            .try_reserve_exact(n)
            .map_err(|_| CostCircuitError::AllocationFailed)?;
        let mut p: Vec<u128> = Vec::new();
        p.try_reserve_exact(expected_legal)
            .map_err(|_| CostCircuitError::AllocationFailed)?;
        p.push(0u128);
        for st in *axis {
            actuals.push(st.actual());
            let prev = *p.last().expect("seeded prefix");
            let next = prev
                .checked_add(u128::from(st.upper()))
                .ok_or(CostCircuitError::Overflow)?;
            p.push(next);
        }
        actuals_owned.push(actuals);
        prefixes.push(p);
    }
    let mut actual_refs: Vec<&[u64]> = Vec::new();
    actual_refs
        .try_reserve_exact(K)
        .map_err(|_| CostCircuitError::AllocationFailed)?;
    for actuals in &actuals_owned {
        actual_refs.push(actuals.as_slice());
    }
    let cuts =
        check_multiaxis_feasible(&actual_refs, legal, &budgets, max_blocks, |axis, s, e| {
            let pref = prefixes.get(axis)?;
            let diff = pref.get(e)?.checked_sub(*pref.get(s)?)?;
            u64::try_from(diff).ok()
        })?;
    Ok(cuts)
}

/// Deterministic RLVR policy optimizer computing safety-gated route weight updates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyOptimizer {
    config: OptimizerConfig,
}

impl PolicyOptimizer {
    /// Creates an optimizer after validating weight bounds, pass-rate floor, and cost penalty.
    pub const fn new(config: OptimizerConfig) -> Result<Self, OptimizerError> {
        if config.min_weight == 0 || config.min_weight > config.max_weight {
            return Err(OptimizerError::InvalidWeightBounds {
                min_weight: config.min_weight,
                max_weight: config.max_weight,
            });
        }
        if config.min_overall_pass_rate_bps > 10_000 {
            return Err(OptimizerError::InvalidPassRateFloor(
                config.min_overall_pass_rate_bps,
            ));
        }
        if config.cost_penalty_per_micro_usd < 0 {
            return Err(OptimizerError::NegativeCostPenalty(
                config.cost_penalty_per_micro_usd,
            ));
        }
        Ok(Self { config })
    }

    /// Evaluates eligible `episodes` against `current_policy` without per-request eligibility
    /// cohort sets or routing seeds and emits an auditable proposal.
    ///
    /// Only episodes belonging to the active policy (`ep.policy_version == current_policy.version`
    /// and targeting an enabled positive-weight route in `current_policy.targets`) count toward
    /// pass rates and per-arm Lagrangian scores, and only episodes where at least one verifier
    /// ran count toward `min_total_samples` and `min_samples_per_arm`.
    ///
    /// Because per-request eligibility sets and routing seeds are absent here, any policy with
    /// two or more enabled positive-weight routes withholds approval fail-closed with
    /// [`RejectionReason::MissingEligibilityEvidence`], since a weight change can shift unverified
    /// cohort traffic onto another arm even when every arm shows a 100% pooled pass rate. Use
    /// [`Self::propose_update_with_cohorts`] to replay `loup`'s selector with recorded eligibility
    /// and routing seeds.
    pub fn propose_update(
        &self,
        current_policy: &RoutingPolicy,
        episodes: &[EpisodeRecord],
    ) -> Result<PolicyUpdateProposal, OptimizerError> {
        self.propose_update_inner(current_policy, episodes.iter().map(|ep| (ep, None)), false)
    }

    /// Evaluates eligible `observations` (each carrying the exact set of enabled positive-weight
    /// routes eligible and the exact `routing_seed` evaluated when `loup` routed the request) and
    /// emits an auditable proposal.
    ///
    /// Projected pass rate and cohort utility non-regression are evaluated by replaying `loup`'s
    /// exact deterministic weighted selector (`routing_seed % total_weight` over eligible targets
    /// in policy order) as well as weight-proportional shares using exact rational arithmetic.
    /// Missing or inconsistent cohort/seed evidence withholds approval with
    /// [`RejectionReason::MissingEligibilityEvidence`].
    pub fn propose_update_with_cohorts(
        &self,
        current_policy: &RoutingPolicy,
        observations: &[CohortObservation<'_>],
    ) -> Result<PolicyUpdateProposal, OptimizerError> {
        self.propose_update_inner(
            current_policy,
            observations
                .iter()
                .map(|obs| (obs.episode, Some((&obs.eligible_routes, obs.routing_seed)))),
            true,
        )
    }

    fn propose_update_inner<'a>(
        &self,
        current_policy: &RoutingPolicy,
        observations: impl Iterator<
            Item = (
                &'a EpisodeRecord,
                Option<(&'a BTreeSet<ValidatedName>, u64)>,
            ),
        >,
        cohorts_supplied: bool,
    ) -> Result<PolicyUpdateProposal, OptimizerError> {
        let next_version = current_policy
            .version
            .checked_next()
            .ok_or(OptimizerError::VersionOverflow)?;

        let mut seen_routes: BTreeSet<&ValidatedName> = BTreeSet::new();
        let mut eligible_routes: BTreeSet<&ValidatedName> = BTreeSet::new();
        let mut old_by_route: BTreeMap<&ValidatedName, u32> = BTreeMap::new();
        for target in &current_policy.targets {
            if !seen_routes.insert(&target.route_id) {
                return Err(OptimizerError::DuplicatePolicyRoute);
            }
            if target.enabled && target.weight > 0 {
                eligible_routes.insert(&target.route_id);
                old_by_route.insert(&target.route_id, target.weight);
            }
        }

        struct Accum {
            episodes: u64,
            verified_episodes: u64,
            passes: u64,
            reward_sum: ExactSum64,
            bps_sum: i128,
            cost_sum: u128,
            token_sum: u128,
        }

        struct CohortRouteAccum {
            episodes: u64,
            verified_episodes: u64,
            passes: u64,
            bps_sum: i128,
            cost_sum: u128,
        }

        /// One routed request's recorded assignment and outcome. Replay keeps these per request
        /// so a retained assignment is credited with its own observed outcome, while a
        /// reassignment is credited only from destination-route evidence in the same cohort.
        struct ObservedRequest<'r> {
            routing_seed: u64,
            route_id: &'r ValidatedName,
            passed: bool,
            bps: i128,
            cost_micro_usd: u128,
        }

        struct CohortAccum<'r> {
            total_episodes: u64,
            requests: Vec<ObservedRequest<'r>>,
            per_route: BTreeMap<ValidatedName, CohortRouteAccum>,
        }

        let mut seen_episode_ids: BTreeSet<EpisodeId> = BTreeSet::new();
        let mut per_arm: BTreeMap<ValidatedName, Accum> = BTreeMap::new();
        let mut cohort_stats: BTreeMap<Vec<ValidatedName>, CohortAccum> = BTreeMap::new();
        let mut invalid_cohort_evidence = false;
        let mut total_episodes = 0u64;
        let mut total_verified_episodes = 0u64;
        let mut total_passes = 0u64;
        for (ep, cohort_opt) in observations {
            if !seen_episode_ids.insert(ep.episode_id) {
                return Err(OptimizerError::DuplicateEpisodeId(ep.episode_id));
            }
            if ep.policy_version != current_policy.version
                || !eligible_routes.contains(&ep.route_id)
            {
                continue;
            }
            total_episodes += 1;
            let has_verifier = !ep.verifiers.is_empty();
            if has_verifier {
                total_verified_episodes += 1;
            }
            let passed = ep.all_verifiers_passed();
            if passed {
                total_passes += 1;
            }
            let bps = ep.mean_score_bps().clamp(-10_000, 10_000);
            if cohorts_supplied {
                match cohort_opt {
                    Some((cohort, routing_seed))
                        if !cohort.is_empty()
                            && cohort.contains(&ep.route_id)
                            && cohort.iter().all(|r| eligible_routes.contains(r))
                            && replay_route(
                                &current_policy.targets,
                                cohort,
                                &old_by_route,
                                routing_seed,
                            ) == Some(&ep.route_id) =>
                    {
                        let key: Vec<ValidatedName> = cohort.iter().cloned().collect();
                        let c_acc = cohort_stats.entry(key).or_insert_with(|| CohortAccum {
                            total_episodes: 0,
                            requests: Vec::new(),
                            per_route: BTreeMap::new(),
                        });
                        c_acc.total_episodes += 1;
                        c_acc.requests.push(ObservedRequest {
                            routing_seed,
                            route_id: &ep.route_id,
                            passed,
                            bps: i128::from(bps),
                            cost_micro_usd: u128::from(ep.cost_micro_usd),
                        });
                        let r_acc = c_acc.per_route.entry(ep.route_id.clone()).or_insert(
                            CohortRouteAccum {
                                episodes: 0,
                                verified_episodes: 0,
                                passes: 0,
                                bps_sum: 0,
                                cost_sum: 0,
                            },
                        );
                        r_acc.episodes += 1;
                        if has_verifier {
                            r_acc.verified_episodes += 1;
                        }
                        if passed {
                            r_acc.passes += 1;
                        }
                        r_acc.bps_sum = r_acc.bps_sum.saturating_add(i128::from(bps));
                        r_acc.cost_sum =
                            r_acc.cost_sum.saturating_add(u128::from(ep.cost_micro_usd));
                    }
                    _ => {
                        invalid_cohort_evidence = true;
                    }
                }
            }
            let entry = per_arm.entry(ep.route_id.clone()).or_insert(Accum {
                episodes: 0,
                verified_episodes: 0,
                passes: 0,
                reward_sum: ExactSum64::ZERO,
                bps_sum: 0,
                cost_sum: 0,
                token_sum: 0,
            });
            entry.episodes += 1;
            if has_verifier {
                entry.verified_episodes += 1;
            }
            if passed {
                entry.passes += 1;
            }
            entry.reward_sum.add(f64::from(bps))?;
            entry.bps_sum = entry.bps_sum.saturating_add(i128::from(bps));
            entry.cost_sum = entry.cost_sum.saturating_add(u128::from(ep.cost_micro_usd));
            let ep_tokens = u128::from(ep.response.usage.prompt_tokens)
                + u128::from(ep.response.usage.completion_tokens);
            entry.token_sum = entry.token_sum.saturating_add(ep_tokens);
        }

        if total_episodes == 0 {
            return Ok(PolicyUpdateProposal {
                base_version: current_policy.version,
                next_version,
                episodes_analyzed: 0,
                verified_episodes_analyzed: 0,
                overall_pass_rate_bps: 0,
                arm_stats: Vec::new(),
                weight_deltas: Vec::new(),
                gate: PromotionGate::Rejected(RejectionReason::NoEpisodes),
                seal: None,
            });
        }

        let overall_pass_rate_bps =
            ((u128::from(total_passes) * 10_000) / u128::from(total_episodes)) as u32;

        let mut arm_stats = Vec::with_capacity(per_arm.len());
        let mut score_by_route: BTreeMap<ValidatedName, (u64, i64, u32)> = BTreeMap::new();
        let mut arm_exact_utility: BTreeMap<ValidatedName, Option<(i128, u128)>> = BTreeMap::new();
        for (route_id, acc) in per_arm {
            let pass_rate_bps =
                ((u128::from(acc.passes) * 10_000) / u128::from(acc.episodes)) as u32;
            let mean_reward = if acc.bps_sum == 0 {
                0.0
            } else {
                (acc.bps_sum as f64) / (10_000.0 * (acc.episodes as f64))
            };
            let lagrangian_score = compute_lagrangian_score(
                acc.bps_sum,
                acc.cost_sum,
                acc.episodes,
                self.config.cost_penalty_per_micro_usd,
            );
            let exact_u = exact_utility_rational(
                acc.bps_sum,
                acc.cost_sum,
                acc.episodes,
                self.config.cost_penalty_per_micro_usd,
            );
            score_by_route.insert(
                route_id.clone(),
                (acc.verified_episodes, lagrangian_score, pass_rate_bps),
            );
            arm_exact_utility.insert(route_id.clone(), exact_u);
            arm_stats.push(RouteArmStats {
                route_id,
                episodes: acc.episodes,
                verified_episodes: acc.verified_episodes,
                verified_passes: acc.passes,
                exact_bps_sum: acc.reward_sum,
                mean_reward,
                pass_rate_bps,
                total_cost_micro_usd: acc.cost_sum,
                total_tokens: acc.token_sum,
                lagrangian_score,
            });
        }

        struct ScoredTarget<'b> {
            target: &'b loup::RouteTarget,
            score: i64,
            exact_u: Option<(i128, u128)>,
        }
        let mut scored_targets: Vec<ScoredTarget<'_>> = Vec::new();
        for target in &current_policy.targets {
            if !target.enabled || target.weight == 0 {
                continue;
            }
            let Some(&(verified_samples, score, _)) = score_by_route.get(&target.route_id) else {
                continue;
            };
            if verified_samples < self.config.min_samples_per_arm {
                continue;
            }
            let exact_u = arm_exact_utility.get(&target.route_id).copied().flatten();
            scored_targets.push(ScoredTarget {
                target,
                score,
                exact_u,
            });
        }

        let mut weight_deltas: Vec<RouteWeightDelta> = Vec::with_capacity(scored_targets.len());
        for st in &scored_targets {
            let target = st.target;
            let score = st.score;
            // Positive Lagrangian utility nudges weight up; negative nudges down, bounded by max_step_delta.
            // If an existing route weight starts outside [min_weight, max_weight] (e.g. after tightening
            // config bounds), converge monotonically toward the admissible interval without exceeding max_step_delta.
            let proposed = if target.weight > self.config.max_weight {
                target
                    .weight
                    .saturating_sub(self.config.max_step_delta)
                    .max(self.config.max_weight)
            } else if target.weight < self.config.min_weight {
                target
                    .weight
                    .saturating_add(self.config.max_step_delta)
                    .min(self.config.min_weight)
            } else {
                let raw_delta: i64 = (score / 1_000).clamp(
                    -i64::from(self.config.max_step_delta),
                    i64::from(self.config.max_step_delta),
                );
                if raw_delta >= 0 {
                    target
                        .weight
                        .saturating_add(raw_delta as u32)
                        .clamp(self.config.min_weight, self.config.max_weight)
                } else {
                    target
                        .weight
                        .saturating_sub((-raw_delta) as u32)
                        .clamp(self.config.min_weight, self.config.max_weight)
                }
            };
            weight_deltas.push(RouteWeightDelta {
                route_id: target.route_id.clone(),
                old_weight: target.weight,
                new_weight: proposed,
            });
        }

        // Verify normalized exact expected Lagrangian utility across scored arms never regresses
        // under loup's proportional weighted selection, including when an arm converges toward
        // configured weight bounds. If any scored arm's exact utility is unrepresentable, fail
        // closed so clamped telemetry ties cannot approve utility-regressing weight shifts.
        let mut utility_regressed = false;
        if !scored_targets.is_empty() {
            let old_exact = expected_exact_utility_fraction(
                scored_targets
                    .iter()
                    .map(|st| (st.target.weight, st.exact_u)),
            );
            let new_exact = expected_exact_utility_fraction(
                scored_targets
                    .iter()
                    .zip(weight_deltas.iter())
                    .map(|(st, d)| (d.new_weight, st.exact_u)),
            );
            match (old_exact, new_exact) {
                (Some((old_u_num, old_u_den)), Some((new_u_num, new_u_den))) => {
                    if rational_lt(new_u_num, new_u_den, old_u_num, old_u_den) {
                        let mean_u = i128::try_from(old_u_den)
                            .ok()
                            .map(|d| old_u_num / d)
                            .unwrap_or(0);
                        for (delta, st) in weight_deltas.iter_mut().zip(scored_targets.iter()) {
                            let target = st.target;
                            let score = st.score;
                            // Out-of-bounds arms must keep converging monotonically toward bounds.
                            if target.weight < self.config.min_weight
                                || target.weight > self.config.max_weight
                            {
                                continue;
                            }
                            let adv = i128::from(score) - mean_u;
                            let step = if adv > 0 {
                                let mag = ((adv + 999) / 1_000)
                                    .clamp(1, i128::from(self.config.max_step_delta))
                                    as u32;
                                target
                                    .weight
                                    .saturating_add(mag)
                                    .clamp(self.config.min_weight, self.config.max_weight)
                            } else if adv < 0 {
                                let mag = (((-adv) + 999) / 1_000)
                                    .clamp(1, i128::from(self.config.max_step_delta))
                                    as u32;
                                target
                                    .weight
                                    .saturating_sub(mag)
                                    .clamp(self.config.min_weight, self.config.max_weight)
                            } else {
                                target.weight
                            };
                            delta.new_weight = step;
                        }
                        match expected_exact_utility_fraction(
                            scored_targets
                                .iter()
                                .zip(weight_deltas.iter())
                                .map(|(st, d)| (d.new_weight, st.exact_u)),
                        ) {
                            Some((rel_u_num, rel_u_den)) => {
                                if rational_lt(rel_u_num, rel_u_den, old_u_num, old_u_den) {
                                    utility_regressed = true;
                                }
                            }
                            None => {
                                utility_regressed = true;
                            }
                        }
                    }
                }
                _ => {
                    utility_regressed = true;
                }
            }
        }

        let any_change = weight_deltas.iter().any(|d| d.new_weight != d.old_weight);
        let proposed_by_route: BTreeMap<&ValidatedName, u32> = current_policy
            .targets
            .iter()
            .filter(|t| t.enabled && t.weight > 0)
            .map(|t| {
                let w = weight_deltas
                    .iter()
                    .find(|d| d.route_id == t.route_id)
                    .map(|d| d.new_weight)
                    .unwrap_or(t.weight);
                (&t.route_id, w)
            })
            .collect();

        /// Production selector replay of one cohort under `proposed_by_route`.
        #[derive(Default)]
        struct CohortReplay<'p> {
            /// Replayed request count per route.
            counts: BTreeMap<&'p ValidatedName, u64>,
            /// Requests that replay to their recorded route and passed.
            retained_passes: u64,
            /// Requests reassigned into each destination route.
            incoming: BTreeMap<&'p ValidatedName, u64>,
            /// Observed basis-point and cost sums of every reassigned request.
            outgoing_bps: i128,
            outgoing_cost: u128,
        }

        // Precompute production selector replay under `proposed_by_route` for every cohort.
        let mut cohort_replayed_proposed: Vec<CohortReplay<'_>> =
            Vec::with_capacity(cohort_stats.len());
        if cohorts_supplied && !invalid_cohort_evidence {
            'replay: for (cohort_routes, c_acc) in &cohort_stats {
                let cohort_set: BTreeSet<ValidatedName> = cohort_routes.iter().cloned().collect();
                let mut replay = CohortReplay::default();
                for req in &c_acc.requests {
                    let Some(chosen) = replay_route(
                        &current_policy.targets,
                        &cohort_set,
                        &proposed_by_route,
                        req.routing_seed,
                    ) else {
                        invalid_cohort_evidence = true;
                        break 'replay;
                    };
                    *replay.counts.entry(chosen).or_insert(0) += 1;
                    if chosen == req.route_id {
                        replay.retained_passes += u64::from(req.passed);
                    } else {
                        *replay.incoming.entry(chosen).or_insert(0) += 1;
                        replay.outgoing_bps = replay.outgoing_bps.saturating_add(req.bps);
                        replay.outgoing_cost =
                            replay.outgoing_cost.saturating_add(req.cost_micro_usd);
                    }
                }
                cohort_replayed_proposed.push(replay);
            }
        }

        // When cohort evidence is supplied, ALWAYS verify BOTH exact replayed cohort utility AND
        // exact weight-proportional cohort utility (even when correcting out-of-bounds weights).
        // Require cohort-specific verified utility evidence whenever a route's share or replay
        // count shifts within a cohort (never substitute pooled utility for unobserved routes),
        // and fail closed whenever any exact utility is unrepresentable.
        if cohorts_supplied && !invalid_cohort_evidence {
            let mut replayed_deltas: Vec<(i128, i128, u128)> = Vec::new();
            // Per-request replay: reassigned requests trade their own observed utility for the
            // destination route's cohort mean; retained requests contribute zero delta.
            let mut reassigned_deltas: Vec<(i128, i128, u128)> = Vec::new();
            let mut weighted_cohort_deltas: Vec<(u64, i128, u128, i128, u128)> =
                Vec::with_capacity(cohort_stats.len());
            'cohorts: for ((cohort_routes, c_acc), replay) in
                cohort_stats.iter().zip(cohort_replayed_proposed.iter())
            {
                let replayed_counts = &replay.counts;
                let mut old_w_sum: u128 = 0;
                let mut new_w_sum: u128 = 0;
                for route_id in cohort_routes {
                    if let Some(&old_w) = old_by_route.get(route_id) {
                        old_w_sum += u128::from(old_w);
                        let new_w = proposed_by_route.get(route_id).copied().unwrap_or(old_w);
                        new_w_sum += u128::from(new_w);
                    }
                }
                let mut old_weighted = Some((0i128, 1u128));
                let mut new_weighted = Some((0i128, 1u128));
                let mut any_share_changed = false;
                for route_id in cohort_routes {
                    let Some(&old_w) = old_by_route.get(route_id) else {
                        continue;
                    };
                    let new_w = proposed_by_route.get(route_id).copied().unwrap_or(old_w);
                    let old_cnt = c_acc
                        .per_route
                        .get(route_id)
                        .map(|r| r.episodes)
                        .unwrap_or(0);
                    let new_cnt = replayed_counts.get(route_id).copied().unwrap_or(0);
                    let delta_cnt = i128::from(new_cnt) - i128::from(old_cnt);
                    let share_changed = old_w_sum > 0
                        && new_w_sum > 0
                        && mul_u128_wide(u128::from(new_w), old_w_sum)
                            != mul_u128_wide(u128::from(old_w), new_w_sum);
                    if delta_cnt == 0 && !share_changed {
                        continue;
                    }
                    let Some(r_acc) = c_acc.per_route.get(route_id).filter(|r| {
                        r.episodes > 0 && r.verified_episodes >= self.config.min_samples_per_arm
                    }) else {
                        invalid_cohort_evidence = true;
                        break 'cohorts;
                    };
                    let Some((u_num, u_den)) = exact_utility_rational(
                        r_acc.bps_sum,
                        r_acc.cost_sum,
                        r_acc.episodes,
                        self.config.cost_penalty_per_micro_usd,
                    ) else {
                        utility_regressed = true;
                        continue;
                    };
                    if delta_cnt != 0 {
                        replayed_deltas.push((delta_cnt, u_num, u_den));
                    }
                    if share_changed {
                        any_share_changed = true;
                        if let Some((an, ad)) = old_weighted {
                            old_weighted = signed_rational_add(
                                an,
                                ad,
                                u_num,
                                u_den,
                                u128::from(old_w),
                                old_w_sum,
                            );
                        }
                        if let Some((an, ad)) = new_weighted {
                            new_weighted = signed_rational_add(
                                an,
                                ad,
                                u_num,
                                u_den,
                                u128::from(new_w),
                                new_w_sum,
                            );
                        }
                    }
                }
                if any_share_changed {
                    if let (Some((on, od)), Some((nn, nd))) = (old_weighted, new_weighted) {
                        weighted_cohort_deltas.push((c_acc.total_episodes, on, od, nn, nd));
                    } else {
                        // Fail closed if exact rational accumulation overflowed.
                        utility_regressed = true;
                    }
                }
                // A destination route must carry its own cohort evidence before it can absorb
                // reassigned requests, even when per-route counts are unchanged (route swaps).
                for (&route_id, &in_cnt) in &replay.incoming {
                    let Some(r_acc) = c_acc.per_route.get(route_id).filter(|r| {
                        r.episodes > 0 && r.verified_episodes >= self.config.min_samples_per_arm
                    }) else {
                        invalid_cohort_evidence = true;
                        break 'cohorts;
                    };
                    let Some((u_num, u_den)) = exact_utility_rational(
                        r_acc.bps_sum,
                        r_acc.cost_sum,
                        r_acc.episodes,
                        self.config.cost_penalty_per_micro_usd,
                    ) else {
                        utility_regressed = true;
                        continue;
                    };
                    reassigned_deltas.push((i128::from(in_cnt), u_num, u_den));
                }
                if !replay.incoming.is_empty() {
                    match exact_utility_rational(
                        replay.outgoing_bps,
                        replay.outgoing_cost,
                        1,
                        self.config.cost_penalty_per_micro_usd,
                    ) {
                        Some((out_num, out_den)) => reassigned_deltas.push((-1, out_num, out_den)),
                        None => utility_regressed = true,
                    }
                }
            }
            if !invalid_cohort_evidence
                && !utility_regressed
                && (replayed_utility_regressed(&replayed_deltas)
                    || replayed_utility_regressed(&reassigned_deltas)
                    || cohort_weighted_utility_regressed(&weighted_cohort_deltas))
            {
                utility_regressed = true;
            }
        }
        // Per-arm proposed weight and conservative verified pass rate (0 bps for arms below
        // `min_samples_per_arm` verified observations).
        let mut arm_projection_table: BTreeMap<&ValidatedName, (u32, u32)> = BTreeMap::new();
        let mut min_arm_pass_bps: u32 = 10_000;
        for target in &current_policy.targets {
            if !target.enabled || target.weight == 0 {
                continue;
            }
            let proposed_w = proposed_by_route
                .get(&target.route_id)
                .copied()
                .unwrap_or(target.weight);
            let arm_pass_bps = score_by_route
                .get(&target.route_id)
                .filter(|&&(verified_samples, _, _)| {
                    verified_samples >= self.config.min_samples_per_arm
                })
                .map(|&(_, _, pass_bps)| pass_bps)
                .unwrap_or(0);
            min_arm_pass_bps = min_arm_pass_bps.min(arm_pass_bps);
            arm_projection_table.insert(&target.route_id, (proposed_w, arm_pass_bps));
        }

        // Compute exact rational projected pass rates using conditional per-(cohort, route) pass
        // fractions `passes / episodes` (undersampled pairs contribute 0 fail-closed) under ALL of:
        // 1. Exact production selector replay (`routing_seed % total_weight`) on observed seeds,
        //    crediting each replayed route count with that route's cohort pass fraction,
        // 2. The same replay per request: a retained assignment earns its own observed outcome and
        //    a reassigned request earns only the destination route's cohort pass fraction, so
        //    count-preserving swaps (e.g. `1:1 -> 2:2`) cannot launder failed retained requests,
        // 3. Exact weight-proportional shares across each cohort.
        // Round only the final reported `projected_bps` when rejecting below the floor.
        let projection_verdict: Result<(), RejectionReason> = if cohorts_supplied {
            if invalid_cohort_evidence {
                Err(RejectionReason::MissingEligibilityEvidence)
            } else {
                let mut replayed_exact = Some(RationalU128::ZERO);
                let mut replayed_floor_fallback: u128 = 0;
                let mut per_request_exact = Some(RationalU128::ZERO);
                let mut per_request_floor_fallback: u128 = 0;
                let mut weighted_exact = Some(RationalU128::ZERO);
                let mut weighted_floor_fallback: u128 = 0;

                for ((cohort_routes, c_acc), replay) in
                    cohort_stats.iter().zip(cohort_replayed_proposed.iter())
                {
                    let replayed_counts = &replay.counts;
                    let retained = u128::from(replay.retained_passes);
                    per_request_exact = per_request_exact
                        .and_then(|acc| acc.checked_add(RationalU128::new(retained, 1)));
                    per_request_floor_fallback = per_request_floor_fallback
                        .saturating_add(retained.saturating_mul(FALLBACK_SCALE));
                    let cohort_w_sum: u128 = cohort_routes
                        .iter()
                        .filter_map(|r| arm_projection_table.get(r).map(|&(w, _)| u128::from(w)))
                        .sum();
                    for route_id in cohort_routes {
                        let Some(&(w, _)) = arm_projection_table.get(route_id) else {
                            continue;
                        };
                        let cond = c_acc
                            .per_route
                            .get(route_id)
                            .filter(|r| {
                                r.episodes > 0
                                    && r.verified_episodes >= self.config.min_samples_per_arm
                            })
                            .map(|r| (r.passes, r.episodes));
                        let Some((passes, episodes)) = cond else {
                            continue;
                        };
                        let in_cnt = replay.incoming.get(route_id).copied().unwrap_or(0);
                        if in_cnt > 0 {
                            let num = u128::from(in_cnt) * u128::from(passes);
                            per_request_exact = per_request_exact.and_then(|acc| {
                                acc.checked_add(RationalU128::new(num, u128::from(episodes)))
                            });
                            let scaled = num
                                .checked_mul(FALLBACK_SCALE)
                                .map(|v| v / u128::from(episodes))
                                .unwrap_or(0);
                            per_request_floor_fallback =
                                per_request_floor_fallback.saturating_add(scaled);
                        }
                        let rep_cnt = replayed_counts.get(route_id).copied().unwrap_or(0);
                        if rep_cnt > 0 {
                            let term = RationalU128::new(
                                u128::from(rep_cnt) * u128::from(passes),
                                u128::from(episodes),
                            );
                            replayed_exact = replayed_exact.and_then(|acc| acc.checked_add(term));
                            let scaled = (u128::from(rep_cnt) * u128::from(passes))
                                .checked_mul(FALLBACK_SCALE)
                                .map(|v| v / u128::from(episodes))
                                .unwrap_or(0);
                            replayed_floor_fallback =
                                replayed_floor_fallback.saturating_add(scaled);
                        }
                        if cohort_w_sum > 0 && w > 0 {
                            let share = RationalU128::new(
                                u128::from(c_acc.total_episodes) * u128::from(w),
                                cohort_w_sum,
                            );
                            let rate = RationalU128::new(u128::from(passes), u128::from(episodes));
                            if let Some(term) = share.checked_mul(rate) {
                                weighted_exact =
                                    weighted_exact.and_then(|acc| acc.checked_add(term));
                            } else {
                                weighted_exact = None;
                            }
                            let scaled = (u128::from(c_acc.total_episodes) * u128::from(w))
                                .checked_mul(u128::from(passes))
                                .and_then(|v| v.checked_mul(FALLBACK_SCALE))
                                .and_then(|v| {
                                    cohort_w_sum
                                        .checked_mul(u128::from(episodes))
                                        .map(|d| v / d)
                                })
                                .unwrap_or(0);
                            weighted_floor_fallback =
                                weighted_floor_fallback.saturating_add(scaled);
                        }
                    }
                }
                let total_ep_u = u128::from(total_episodes);
                let floor_bps = self.config.min_overall_pass_rate_bps;
                let (replayed_below, replayed_bps) = projected_pass_rate_vs_floor(
                    replayed_exact,
                    replayed_floor_fallback,
                    total_ep_u,
                    floor_bps,
                );
                let (per_request_below, per_request_bps) = projected_pass_rate_vs_floor(
                    per_request_exact,
                    per_request_floor_fallback,
                    total_ep_u,
                    floor_bps,
                );
                let (weighted_below, weighted_bps) = projected_pass_rate_vs_floor(
                    weighted_exact,
                    weighted_floor_fallback,
                    total_ep_u,
                    floor_bps,
                );
                if replayed_below || per_request_below || weighted_below {
                    Err(RejectionReason::ProjectedPassRateBelowFloor {
                        projected_bps: replayed_bps.min(per_request_bps).min(weighted_bps),
                        floor_bps,
                    })
                } else {
                    Ok(())
                }
            }
        } else if arm_projection_table.len() <= 1 {
            if min_arm_pass_bps < self.config.min_overall_pass_rate_bps {
                Err(RejectionReason::ProjectedPassRateBelowFloor {
                    projected_bps: min_arm_pass_bps,
                    floor_bps: self.config.min_overall_pass_rate_bps,
                })
            } else {
                Ok(())
            }
        } else {
            Err(RejectionReason::MissingEligibilityEvidence)
        };
        weight_deltas.sort_by(|a, b| a.route_id.cmp(&b.route_id));

        let gate = if total_verified_episodes < self.config.min_total_samples {
            PromotionGate::Rejected(RejectionReason::InsufficientTotalSamples {
                observed: total_verified_episodes,
                required: self.config.min_total_samples,
            })
        } else if overall_pass_rate_bps < self.config.min_overall_pass_rate_bps {
            PromotionGate::Rejected(RejectionReason::PassRateBelowFloor {
                observed_bps: overall_pass_rate_bps,
                floor_bps: self.config.min_overall_pass_rate_bps,
            })
        } else if let Err(reason) = projection_verdict {
            PromotionGate::Rejected(reason)
        } else if utility_regressed {
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        } else if !any_change {
            PromotionGate::Rejected(RejectionReason::NoWeightChange)
        } else {
            PromotionGate::Approved
        };

        let seal = if gate == PromotionGate::Approved {
            Some(ProposalSeal {
                config: self.config,
                base_policy: current_policy.clone(),
                base_version: current_policy.version,
                next_version,
                episodes_analyzed: total_episodes,
                verified_episodes_analyzed: total_verified_episodes,
                overall_pass_rate_bps,
                arm_stats: arm_stats.clone(),
                weight_deltas: weight_deltas.clone(),
            })
        } else {
            None
        };

        Ok(PolicyUpdateProposal {
            base_version: current_policy.version,
            next_version,
            episodes_analyzed: total_episodes,
            verified_episodes_analyzed: total_verified_episodes,
            overall_pass_rate_bps,
            arm_stats,
            weight_deltas,
            gate,
            seal,
        })
    }

    /// Evaluates `episodes` against `current_policy` and atomically returns the promoted
    /// [`RoutingPolicy`] when approved.
    pub fn propose_and_apply(
        &self,
        current_policy: &RoutingPolicy,
        episodes: &[EpisodeRecord],
    ) -> Result<(PolicyUpdateProposal, Option<RoutingPolicy>), OptimizerError> {
        let proposal = self.propose_update(current_policy, episodes)?;
        if proposal.gate == PromotionGate::Approved {
            let promoted = self.apply_proposal(current_policy, &proposal)?;
            Ok((proposal, Some(promoted)))
        } else {
            Ok((proposal, None))
        }
    }

    /// Evaluates cohort-tagged `observations` against `current_policy` and atomically returns
    /// the promoted [`RoutingPolicy`] when approved.
    pub fn propose_and_apply_with_cohorts(
        &self,
        current_policy: &RoutingPolicy,
        observations: &[CohortObservation<'_>],
    ) -> Result<(PolicyUpdateProposal, Option<RoutingPolicy>), OptimizerError> {
        let proposal = self.propose_update_with_cohorts(current_policy, observations)?;
        if proposal.gate == PromotionGate::Approved {
            let promoted = self.apply_proposal(current_policy, &proposal)?;
            Ok((proposal, Some(promoted)))
        } else {
            Ok((proposal, None))
        }
    }

    /// Applies a sealed [`PromotionGate::Approved`] proposal to `current_policy`, advancing version.
    ///
    /// Verifies the private approval seal against `self.config`, `current_policy`, every public
    /// field on `proposal`, and per-arm `min_samples_per_arm` evidence in `arm_stats`, ensuring
    /// caller-mutated or forged proposals cannot bypass optimizer guardrails.
    pub fn apply_proposal(
        &self,
        current_policy: &RoutingPolicy,
        proposal: &PolicyUpdateProposal,
    ) -> Result<RoutingPolicy, OptimizerError> {
        if let PromotionGate::Rejected(reason) = proposal.gate {
            return Err(OptimizerError::ProposalNotApproved(reason));
        }
        if proposal.episodes_analyzed == 0 {
            return Err(OptimizerError::ProposalNotApproved(
                RejectionReason::NoEpisodes,
            ));
        }
        if proposal.verified_episodes_analyzed < self.config.min_total_samples {
            return Err(OptimizerError::ProposalNotApproved(
                RejectionReason::InsufficientTotalSamples {
                    observed: proposal.verified_episodes_analyzed,
                    required: self.config.min_total_samples,
                },
            ));
        }
        if proposal.overall_pass_rate_bps > 10_000 {
            return Err(OptimizerError::InvalidPassRateFloor(
                proposal.overall_pass_rate_bps,
            ));
        }
        if proposal.overall_pass_rate_bps < self.config.min_overall_pass_rate_bps {
            return Err(OptimizerError::ProposalNotApproved(
                RejectionReason::PassRateBelowFloor {
                    observed_bps: proposal.overall_pass_rate_bps,
                    floor_bps: self.config.min_overall_pass_rate_bps,
                },
            ));
        }
        if proposal.base_version != current_policy.version {
            return Err(OptimizerError::PolicyVersionMismatch {
                expected: proposal.base_version,
                actual: current_policy.version,
            });
        }
        let expected_next = current_policy
            .version
            .checked_next()
            .ok_or(OptimizerError::VersionOverflow)?;
        if proposal.next_version != expected_next {
            return Err(OptimizerError::PolicyVersionMismatch {
                expected: expected_next,
                actual: proposal.next_version,
            });
        }
        let mut target_index: BTreeMap<&ValidatedName, (bool, u32)> = BTreeMap::new();
        for target in &current_policy.targets {
            if target_index
                .insert(&target.route_id, (target.enabled, target.weight))
                .is_some()
            {
                return Err(OptimizerError::DuplicatePolicyRoute);
            }
        }
        let Some(seal) = &proposal.seal else {
            return Err(OptimizerError::InvalidProposalDelta);
        };
        if seal.config != self.config
            || seal.base_policy != *current_policy
            || seal.base_version != proposal.base_version
            || seal.next_version != proposal.next_version
            || seal.episodes_analyzed != proposal.episodes_analyzed
            || seal.verified_episodes_analyzed != proposal.verified_episodes_analyzed
            || seal.overall_pass_rate_bps != proposal.overall_pass_rate_bps
            || seal.weight_deltas != proposal.weight_deltas
            || !arm_stats_bit_eq(&seal.arm_stats, &proposal.arm_stats)
        {
            return Err(OptimizerError::InvalidProposalDelta);
        }
        let mut observed_arm_verified: BTreeMap<&ValidatedName, u64> = BTreeMap::new();
        for stat in &proposal.arm_stats {
            if observed_arm_verified
                .insert(&stat.route_id, stat.verified_episodes)
                .is_some()
            {
                return Err(OptimizerError::InvalidProposalDelta);
            }
        }

        let mut updates: BTreeMap<&ValidatedName, u32> = BTreeMap::new();
        let mut any_effective_change = false;
        for delta in &proposal.weight_deltas {
            if delta.new_weight == 0
                || delta.new_weight.abs_diff(delta.old_weight) > self.config.max_step_delta
            {
                return Err(OptimizerError::InvalidProposalDelta);
            }
            let valid_range = if delta.old_weight > self.config.max_weight {
                delta.new_weight >= self.config.max_weight && delta.new_weight <= delta.old_weight
            } else if delta.old_weight < self.config.min_weight {
                delta.new_weight <= self.config.min_weight && delta.new_weight >= delta.old_weight
            } else {
                delta.new_weight >= self.config.min_weight
                    && delta.new_weight <= self.config.max_weight
            };
            if !valid_range {
                return Err(OptimizerError::InvalidProposalDelta);
            }
            let Some(&(enabled, current_weight)) = target_index.get(&delta.route_id) else {
                return Err(OptimizerError::InvalidProposalDelta);
            };
            if !enabled || current_weight == 0 || delta.old_weight != current_weight {
                return Err(OptimizerError::InvalidProposalDelta);
            }
            let Some(&arm_verified) = observed_arm_verified.get(&delta.route_id) else {
                return Err(OptimizerError::InvalidProposalDelta);
            };
            if arm_verified < self.config.min_samples_per_arm {
                return Err(OptimizerError::InvalidProposalDelta);
            }
            if updates.insert(&delta.route_id, delta.new_weight).is_some() {
                return Err(OptimizerError::InvalidProposalDelta);
            }
            if delta.new_weight != delta.old_weight {
                any_effective_change = true;
            }
        }
        if !any_effective_change {
            return Err(OptimizerError::InvalidProposalDelta);
        }
        let mut next = current_policy.clone();
        next.version = proposal.next_version;
        for target in &mut next.targets {
            if let Some(&weight) = updates.get(&target.route_id) {
                target.weight = weight;
            }
        }
        Ok(next)
    }
}

/// Replays `loup`'s exact deterministic weighted route selector (`routing_seed % total_weight`)
/// across eligible targets in `policy_targets` canonical order under `weights`.
fn replay_route<'a>(
    policy_targets: &'a [loup::RouteTarget],
    eligible_routes: &BTreeSet<ValidatedName>,
    weights: &BTreeMap<&ValidatedName, u32>,
    routing_seed: u64,
) -> Option<&'a ValidatedName> {
    let mut total_weight: u128 = 0;
    for target in policy_targets {
        if !eligible_routes.contains(&target.route_id) {
            continue;
        }
        let w = weights.get(&target.route_id).copied().unwrap_or(0);
        if w == 0 {
            continue;
        }
        total_weight += u128::from(w);
    }
    if total_weight == 0 {
        return None;
    }
    let slot = u128::from(routing_seed) % total_weight;
    let mut acc: u128 = 0;
    for target in policy_targets {
        if !eligible_routes.contains(&target.route_id) {
            continue;
        }
        let w = weights.get(&target.route_id).copied().unwrap_or(0);
        if w == 0 {
            continue;
        }
        acc += u128::from(w);
        if slot < acc {
            return Some(&target.route_id);
        }
    }
    None
}

/// Fixed-point scale of the saturating fallback used when an exact projected pass-rate sum
/// overflows `u128`.
const FALLBACK_SCALE: u128 = 10_000_000_000;

/// Compares a projected pass count (exact rational, or `FALLBACK_SCALE` fixed-point fallback
/// when exact accumulation overflowed) over `total_episodes` against `floor_bps`, returning
/// `(below_floor, floored_projected_bps)`.
fn projected_pass_rate_vs_floor(
    exact: Option<RationalU128>,
    fallback: u128,
    total_episodes: u128,
    floor_bps: u32,
) -> (bool, u32) {
    match exact.and_then(|r| r.checked_div_u128(total_episodes)) {
        Some(r) => (r.lt_bps(floor_bps), r.floor_bps()),
        None => {
            let bps = (fallback / (total_episodes.saturating_mul(FALLBACK_SCALE / 10_000)).max(1))
                .min(10_000) as u32;
            (bps < floor_bps, bps)
        }
    }
}

/// Computes `(bps_sum - cost_sum * cost_penalty_per_micro_usd) / episodes` without truncating
/// average cost before applying the penalty.
fn compute_lagrangian_score(
    bps_sum: i128,
    cost_sum: u128,
    episodes: u64,
    cost_penalty_per_micro_usd: i64,
) -> i64 {
    debug_assert!(episodes > 0);
    debug_assert!(cost_penalty_per_micro_usd >= 0);
    let ep_i = i128::from(episodes);
    let pen_u = cost_penalty_per_micro_usd as u128;
    if let Some(cost_pen_u) = cost_sum.checked_mul(pen_u)
        && let Ok(cost_pen_i) = i128::try_from(cost_pen_u)
        && let Some(num) = bps_sum.checked_sub(cost_pen_i)
    {
        return (num / ep_i).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;
    }
    // Exact decomposition when `cost_sum * pen_u` exceeds `i128::MAX`:
    // `cost_sum = q * ep + r` with `r < ep <= u64::MAX` and `pen_u <= i64::MAX`,
    // so `r * pen_u` always fits in `u128` without overflow.
    let ep_u = u128::from(episodes);
    let q = cost_sum / ep_u;
    let r = cost_sum % ep_u;
    let Some(q_pen) = q.checked_mul(pen_u) else {
        return i64::MIN;
    };
    let r_pen = r * pen_u;
    let cost_pen_div = q_pen.saturating_add(r_pen / ep_u);
    let cost_pen_rem = r_pen % ep_u;
    let Ok(cost_pen_div_i) = i128::try_from(cost_pen_div) else {
        return i64::MIN;
    };
    let bps_q = bps_sum / ep_i;
    let bps_r = bps_sum % ep_i;
    let rem_diff = bps_r - (cost_pen_rem as i128);
    let Some(mut whole) = bps_q.checked_sub(cost_pen_div_i) else {
        return i64::MIN;
    };
    if whole < 0 {
        if rem_diff > 0 {
            whole += 1;
        } else {
            whole = whole.saturating_sub((-rem_diff) / ep_i);
        }
    } else if whole > 0 {
        if rem_diff < 0 {
            whole -= 1;
        } else {
            whole = whole.saturating_add(rem_diff / ep_i);
        }
    } else {
        whole = rem_diff / ep_i;
    }
    whole.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

/// Exact reduced signed rational `(bps_sum - cost_sum * penalty) / episodes`, returning `None`
/// when the exact numerator cannot be represented in `i128` without clamping.
fn exact_utility_rational(
    bps_sum: i128,
    cost_sum: u128,
    episodes: u64,
    cost_penalty_per_micro_usd: i64,
) -> Option<(i128, u128)> {
    debug_assert!(episodes > 0);
    debug_assert!(cost_penalty_per_micro_usd >= 0);
    let pen_u = cost_penalty_per_micro_usd as u128;
    let cost_pen_u = cost_sum.checked_mul(pen_u)?;
    let cost_pen_i = i128::try_from(cost_pen_u).ok()?;
    let num = bps_sum.checked_sub(cost_pen_i)?;
    if num == 0 {
        return Some((0, 1));
    }
    let den = u128::from(episodes);
    let g = gcd_u128(num.unsigned_abs(), den);
    let g_i = i128::try_from(g).ok()?;
    Some((num / g_i, den / g))
}

#[derive(Clone, Copy, Debug)]
struct RationalU128 {
    num: u128,
    den: u128,
}

impl RationalU128 {
    const ZERO: Self = Self { num: 0, den: 1 };

    fn new(num: u128, den: u128) -> Self {
        debug_assert!(den > 0);
        if num == 0 {
            return Self::ZERO;
        }
        let g = gcd_u128(num, den);
        Self {
            num: num / g,
            den: den / g,
        }
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(rhs);
        }
        if rhs.num == 0 {
            return Some(self);
        }
        let g = gcd_u128(self.den, rhs.den);
        let lcm = (self.den / g).checked_mul(rhs.den)?;
        let a = self.num.checked_mul(rhs.den / g)?;
        let b = rhs.num.checked_mul(self.den / g)?;
        let sum = a.checked_add(b)?;
        Some(Self::new(sum, lcm))
    }

    fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u128(self.num, rhs.den);
        let g2 = gcd_u128(rhs.num, self.den);
        let num = (self.num / g1).checked_mul(rhs.num / g2)?;
        let den = (self.den / g2).checked_mul(rhs.den / g1)?;
        Some(Self { num, den })
    }

    fn checked_div_u128(self, divisor: u128) -> Option<Self> {
        debug_assert!(divisor > 0);
        if self.num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u128(self.num, divisor);
        let num = self.num / g;
        let den = self.den.checked_mul(divisor / g)?;
        Some(Self { num, den })
    }

    /// Exact comparison `self < floor_bps / 10_000` using 256-bit cross-multiplication.
    fn lt_bps(self, floor_bps: u32) -> bool {
        mul_u128_wide(self.num, 10_000) < mul_u128_wide(u128::from(floor_bps), self.den)
    }

    /// Exact floor of `self * 10_000` clamped to `0..=10_000` without overflow.
    fn floor_bps(self) -> u32 {
        if self.num >= self.den {
            return 10_000;
        }
        if let Some(scaled) = self.num.checked_mul(10_000) {
            return (scaled / self.den) as u32;
        }
        let mut lo: u32 = 0;
        let mut hi: u32 = 10_000;
        while lo < hi {
            let mid = lo + (hi - lo).div_ceil(2);
            if mul_u128_wide(u128::from(mid), self.den) <= mul_u128_wide(self.num, 10_000) {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        lo
    }
}

/// Computes `acc_num/acc_den + (u_num/u_den) * (weight/weight_sum)` as an exact reduced fraction.
fn signed_rational_add(
    acc_num: i128,
    acc_den: u128,
    u_num: i128,
    u_den: u128,
    weight: u128,
    weight_sum: u128,
) -> Option<(i128, u128)> {
    if u_num == 0 || weight == 0 {
        return Some((acc_num, acc_den));
    }
    let g1 = gcd_u128(u_num.unsigned_abs(), weight_sum);
    let g2 = gcd_u128(weight, u_den);
    let g1_i = i128::try_from(g1).ok()?;
    let w_red_i = i128::try_from(weight / g2).ok()?;
    let term_num = (u_num / g1_i).checked_mul(w_red_i)?;
    let term_den = (u_den / g2).checked_mul(weight_sum / g1)?;
    add_signed_reduced(acc_num, acc_den, term_num, term_den)
}

fn add_signed_reduced(a_num: i128, a_den: u128, b_num: i128, b_den: u128) -> Option<(i128, u128)> {
    if b_num == 0 {
        return Some((a_num, a_den));
    }
    if a_num == 0 {
        return Some((b_num, b_den));
    }
    let g = gcd_u128(a_den, b_den);
    let lcm = (a_den / g).checked_mul(b_den)?;
    let scale_a = i128::try_from(b_den / g).ok()?;
    let scale_b = i128::try_from(a_den / g).ok()?;
    let sum = a_num
        .checked_mul(scale_a)?
        .checked_add(b_num.checked_mul(scale_b)?)?;
    if sum == 0 {
        return Some((0, 1));
    }
    let rg = gcd_u128(sum.unsigned_abs(), lcm);
    let rg_i = i128::try_from(rg).ok()?;
    Some((sum / rg_i, lcm / rg))
}

/// Checks whether exact replayed utility delta `sum (delta_cnt * u_num / u_den) < 0`.
/// Fails closed if exact rational accumulation ever overflows `i128`/`u128`.
fn replayed_utility_regressed(deltas: &[(i128, i128, u128)]) -> bool {
    let mut acc_num: i128 = 0;
    let mut acc_den: u128 = 1;
    for &(delta_cnt, u_num, u_den) in deltas {
        if delta_cnt == 0 || u_num == 0 {
            continue;
        }
        let Some((next_num, next_den)) = (|| -> Option<(i128, u128)> {
            let g = gcd_u128(delta_cnt.unsigned_abs(), u_den);
            let g_i = i128::try_from(g).ok()?;
            let d_red = delta_cnt / g_i;
            let den_red = u_den / g;
            let num = d_red.checked_mul(u_num)?;
            add_signed_reduced(acc_num, acc_den, num, den_red)
        })() else {
            return true;
        };
        acc_num = next_num;
        acc_den = next_den;
    }
    acc_num < 0
}

fn expected_exact_utility_fraction(
    items: impl IntoIterator<Item = (u32, Option<(i128, u128)>)>,
) -> Option<(i128, u128)> {
    let mut collected: Vec<(u128, i128, u128)> = Vec::new();
    let mut w_sum: u128 = 0;
    for (w, exact_u) in items {
        let (u_num, u_den) = exact_u?;
        let wu = u128::from(w);
        w_sum = w_sum.checked_add(wu)?;
        collected.push((wu, u_num, u_den));
    }
    if w_sum == 0 {
        return None;
    }
    let mut acc_num: i128 = 0;
    let mut acc_den: u128 = 1;
    for (wu, u_num, u_den) in collected {
        let (next_n, next_d) = signed_rational_add(acc_num, acc_den, u_num, u_den, wu, w_sum)?;
        acc_num = next_n;
        acc_den = next_d;
    }
    Some((acc_num, acc_den))
}

fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

/// Exact overflow-free comparison `num_a / den_a < num_b / den_b` for positive denominators.
fn rational_lt(num_a: i128, den_a: u128, num_b: i128, den_b: u128) -> bool {
    match (num_a.is_negative(), num_b.is_negative()) {
        (true, false) => true,
        (false, true) => false,
        (false, false) => {
            mul_u128_wide(num_a.unsigned_abs(), den_b) < mul_u128_wide(num_b.unsigned_abs(), den_a)
        }
        (true, true) => {
            mul_u128_wide(num_a.unsigned_abs(), den_b) > mul_u128_wide(num_b.unsigned_abs(), den_a)
        }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Checks whether traffic-weighted cohort expected utility strictly decreases:
/// `sum_S n_S * (new_num / new_den - old_num / old_den) < 0`.
///
/// Accumulates exact reduced `i128 / u128` fractions across cohorts where weights shifted; if
/// exact LCM reduction ever overflows `u128`, fails closed whenever any cohort individually regresses.
fn cohort_weighted_utility_regressed(cohorts: &[(u64, i128, u128, i128, u128)]) -> bool {
    let mut acc_num: i128 = 0;
    let mut acc_den: u128 = 1;
    let mut exact_ok = true;
    for &(count, old_num, old_den, new_num, new_den) in cohorts {
        let exact_step = (|| -> Option<(i128, u128)> {
            let old_den_i = i128::try_from(old_den).ok()?;
            let new_den_i = i128::try_from(new_den).ok()?;
            let count_i = i128::from(count);
            let lhs = new_num.checked_mul(old_den_i)?;
            let rhs = old_num.checked_mul(new_den_i)?;
            let diff = lhs.checked_sub(rhs)?;
            if diff == 0 {
                return Some((0, 1));
            }
            let num = diff.checked_mul(count_i)?;
            let den = new_den.checked_mul(old_den)?;
            let g = gcd_u128(num.unsigned_abs(), den);
            let g_i = i128::try_from(g).ok()?;
            Some((num / g_i, den / g))
        })();
        let Some((d_num, d_den)) = exact_step else {
            exact_ok = false;
            break;
        };
        if d_num == 0 {
            continue;
        }
        let added = (|| -> Option<(i128, u128)> {
            let g = gcd_u128(acc_den, d_den);
            let lcm = (acc_den / g).checked_mul(d_den)?;
            let scale_a = i128::try_from(d_den / g).ok()?;
            let scale_d = i128::try_from(acc_den / g).ok()?;
            let next_num = acc_num
                .checked_mul(scale_a)?
                .checked_add(d_num.checked_mul(scale_d)?)?;
            let rg = gcd_u128(next_num.unsigned_abs(), lcm);
            let rg_i = i128::try_from(rg).ok()?;
            Some((next_num / rg_i, lcm / rg))
        })();
        if let Some((n, d)) = added {
            acc_num = n;
            acc_den = d;
        } else {
            exact_ok = false;
            break;
        }
    }
    if exact_ok {
        acc_num < 0
    } else {
        cohorts
            .iter()
            .any(|&(_, old_num, old_den, new_num, new_den)| {
                rational_lt(new_num, new_den, old_num, old_den)
            })
    }
}

fn arm_stats_bit_eq(a: &[RouteArmStats], b: &[RouteArmStats]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|(x, y)| {
        x.route_id == y.route_id
            && x.episodes == y.episodes
            && x.verified_episodes == y.verified_episodes
            && x.verified_passes == y.verified_passes
            && x.exact_bps_sum == y.exact_bps_sum
            && x.mean_reward.to_bits() == y.mean_reward.to_bits()
            && x.pass_rate_bps == y.pass_rate_bps
            && x.total_cost_micro_usd == y.total_cost_micro_usd
            && x.total_tokens == y.total_tokens
            && x.lagrangian_score == y.lagrangian_score
    })
}

/// Compiles the README examples as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(test)]
mod tests {
    use super::*;
    use loup::{
        ChatResponse, Offset, PartitionId, RequestId, RouteTarget, SessionId, TokenUsage,
        VerifierSignal,
    };
    use proptest::prelude::*;

    fn mk_episode(
        id: u64,
        route: &str,
        group: &str,
        bps: i32,
        passed: bool,
        cost: u64,
    ) -> EpisodeRecord {
        EpisodeRecord {
            episode_id: EpisodeId(id),
            partition: PartitionId(0),
            log_offset: Offset(id),
            session: SessionId(1),
            request_id: RequestId(id),
            task_group: Some(ValidatedName::new(group).unwrap()),
            policy_version: PolicyVersion(1),
            route_id: ValidatedName::new(route).unwrap(),
            response: ChatResponse {
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new(route).unwrap(),
                content: alloc::string::String::from("ok"),
                usage: TokenUsage {
                    prompt_tokens: 10,
                    completion_tokens: 20,
                    cached_tokens: 0,
                },
                latency_us: 1_000,
            },
            cost_micro_usd: cost,
            verifiers: alloc::vec![VerifierSignal::new(
                ValidatedName::new("lean-check").unwrap(),
                passed,
                bps,
                5,
                "checked",
            )],
            stages: Vec::new(),
        }
    }

    #[test]
    fn optimizer_promotes_higher_reward_arm_and_respects_safety_gate() {
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("arm-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("arm-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 10,
                    cost_out_micro_usd_per_1k: 20,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("arm-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("arm-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 10,
                    cost_out_micro_usd_per_1k: 20,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let episodes = alloc::vec![
            mk_episode(1, "arm-a", "g1", 10_000, true, 50),
            mk_episode(2, "arm-a", "g1", 9_000, true, 50),
            mk_episode(3, "arm-b", "g1", -5_000, false, 500),
            mk_episode(4, "arm-b", "g1", 8_000, true, 500),
        ];
        let opt = PolicyOptimizer::new(OptimizerConfig::default()).unwrap();
        // Without cohort evidence, mixed failures across 2 arms withhold approval fail-closed
        // because hidden overlapping cohorts could exhibit Simpson's paradox.
        let no_cohort = opt.propose_update(&policy, &episodes).unwrap();
        assert_eq!(
            no_cohort.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );
        // With shared eligibility cohort {arm-a, arm-b} and production routing seeds, conditional
        // replay projection passes and promotes.
        let both_arms: BTreeSet<ValidatedName> = [
            ValidatedName::new("arm-a").unwrap(),
            ValidatedName::new("arm-b").unwrap(),
        ]
        .into_iter()
        .collect();
        let obs: Vec<CohortObservation<'_>> = episodes
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: both_arms.clone(),
                routing_seed: if ep.route_id.as_str() == "arm-a" {
                    idx as u64
                } else {
                    10 + idx as u64
                },
            })
            .collect();
        let prop = opt.propose_update_with_cohorts(&policy, &obs).unwrap();
        assert_eq!(prop.gate, PromotionGate::Approved);
        let updated = opt.apply_proposal(&policy, &prop).unwrap();
        assert_eq!(updated.version, PolicyVersion(2));
        assert!(updated.targets[0].weight > 10);
    }

    #[test]
    fn optimizer_validates_config_duplicate_episodes_and_forged_proposals() {
        assert_eq!(
            PolicyOptimizer::new(OptimizerConfig {
                min_overall_pass_rate_bps: 10_001,
                ..OptimizerConfig::default()
            })
            .unwrap_err(),
            OptimizerError::InvalidPassRateFloor(10_001)
        );
        assert_eq!(
            PolicyOptimizer::new(OptimizerConfig {
                cost_penalty_per_micro_usd: -1,
                ..OptimizerConfig::default()
            })
            .unwrap_err(),
            OptimizerError::NegativeCostPenalty(-1)
        );

        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("z-arm").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("z-arm").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 10,
                    cost_out_micro_usd_per_1k: 20,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("a-arm").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("a-arm").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 10,
                    cost_out_micro_usd_per_1k: 20,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let opt = PolicyOptimizer::new(OptimizerConfig::default()).unwrap();

        // Duplicate episode IDs are rejected rather than double-counted.
        let dup_eps = alloc::vec![
            mk_episode(1, "a-arm", "g1", 10_000, true, 10),
            mk_episode(1, "a-arm", "g1", 10_000, true, 10),
        ];
        assert_eq!(
            opt.propose_update(&policy, &dup_eps).unwrap_err(),
            OptimizerError::DuplicateEpisodeId(EpisodeId(1))
        );

        // Weight deltas are emitted in canonical sorted order regardless of target order;
        // multi-route policies require recorded eligibility & routing seeds to approve.
        let eps = alloc::vec![
            mk_episode(1, "z-arm", "g1", 10_000, true, 10),
            mk_episode(2, "z-arm", "g1", 10_000, true, 10),
            mk_episode(3, "a-arm", "g1", 10_000, true, 10),
            mk_episode(4, "a-arm", "g1", 10_000, true, 10),
        ];
        let no_cohort_100 = opt.propose_update(&policy, &eps).unwrap();
        assert_eq!(
            no_cohort_100.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );
        let za_cohort: BTreeSet<ValidatedName> = [
            ValidatedName::new("z-arm").unwrap(),
            ValidatedName::new("a-arm").unwrap(),
        ]
        .into_iter()
        .collect();
        let za_obs: Vec<CohortObservation<'_>> = eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: za_cohort.clone(),
                routing_seed: if ep.route_id.as_str() == "z-arm" {
                    idx as u64
                } else {
                    10 + idx as u64
                },
            })
            .collect();
        let prop = opt.propose_update_with_cohorts(&policy, &za_obs).unwrap();
        assert_eq!(prop.gate, PromotionGate::Approved);
        assert_eq!(prop.weight_deltas[0].route_id.as_str(), "a-arm");
        assert_eq!(prop.weight_deltas[1].route_id.as_str(), "z-arm");

        // Forged zero-weight delta, excessive step delta, wrong old_weight, and unknown target are all rejected.
        let mut zero_prop = prop.clone();
        zero_prop.weight_deltas[0].new_weight = 0;
        assert_eq!(
            opt.apply_proposal(&policy, &zero_prop).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        let mut huge_step = prop.clone();
        huge_step.weight_deltas[0].new_weight = 50;
        assert_eq!(
            opt.apply_proposal(&policy, &huge_step).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        let mut stale_weight = prop.clone();
        stale_weight.weight_deltas[0].old_weight = 99;
        assert_eq!(
            opt.apply_proposal(&policy, &stale_weight).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        let mut unknown_target = prop.clone();
        unknown_target.weight_deltas[0].route_id = ValidatedName::new("ghost").unwrap();
        assert_eq!(
            opt.apply_proposal(&policy, &unknown_target).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        // Forged Approved proposal with empty, all-noop, or below-floor pass rate is rejected.
        let mut low_pass = prop.clone();
        low_pass.overall_pass_rate_bps = 1_000;
        assert_eq!(
            opt.apply_proposal(&policy, &low_pass).unwrap_err(),
            OptimizerError::ProposalNotApproved(RejectionReason::PassRateBelowFloor {
                observed_bps: 1_000,
                floor_bps: 5_000,
            })
        );
        let mut empty_deltas = prop.clone();
        empty_deltas.weight_deltas.clear();
        assert_eq!(
            opt.apply_proposal(&policy, &empty_deltas).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        // Clearing or tampering with arm_stats, reordering same-version targets, or applying under
        // a different optimizer config is caught by the seal.
        let mut stripped_stats = prop.clone();
        stripped_stats.arm_stats.clear();
        assert_eq!(
            opt.apply_proposal(&policy, &stripped_stats).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        let mut tampered_stat = prop.clone();
        tampered_stat.arm_stats[0].pass_rate_bps = 123;
        assert_eq!(
            opt.apply_proposal(&policy, &tampered_stat).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        let mut reordered_policy = policy.clone();
        reordered_policy.targets.reverse();
        assert_eq!(
            opt.apply_proposal(&reordered_policy, &prop).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        // Zero-weight enabled targets are unselectable in loup and excluded from the eligible cohort.
        let mut zero_weight_policy = policy.clone();
        zero_weight_policy.targets[0].weight = 0;
        let zero_w_eps = alloc::vec![
            mk_episode(30, "z-arm", "g1", 10_000, true, 10),
            mk_episode(31, "z-arm", "g1", 10_000, true, 10),
            mk_episode(32, "z-arm", "g1", 10_000, true, 10),
            mk_episode(33, "z-arm", "g1", 10_000, true, 10),
        ];
        let zero_w_prop = opt
            .propose_update(&zero_weight_policy, &zero_w_eps)
            .unwrap();
        assert_eq!(zero_w_prop.episodes_analyzed, 0);
        assert_eq!(
            zero_w_prop.gate,
            PromotionGate::Rejected(RejectionReason::NoEpisodes)
        );
        let stricter_opt = PolicyOptimizer::new(OptimizerConfig {
            min_samples_per_arm: 10,
            ..OptimizerConfig::default()
        })
        .unwrap();
        assert_eq!(
            stricter_opt.apply_proposal(&policy, &prop).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        // Unsealed synthetic Approved proposal is rejected even when fields look valid.
        let forged_unsealed = PolicyUpdateProposal {
            base_version: PolicyVersion(1),
            next_version: PolicyVersion(2),
            episodes_analyzed: 10,
            verified_episodes_analyzed: 10,
            overall_pass_rate_bps: 10_000,
            arm_stats: Vec::new(),
            weight_deltas: alloc::vec![RouteWeightDelta {
                route_id: ValidatedName::new("a-arm").unwrap(),
                old_weight: 10,
                new_weight: 12,
            }],
            gate: PromotionGate::Approved,
            seal: None,
        };
        assert_eq!(
            opt.apply_proposal(&policy, &forged_unsealed).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );
        // Structural policy mutation (provider/model/rates) on same version & weights is caught.
        let mut mutated_rate_policy = policy.clone();
        mutated_rate_policy.targets[0].cost_in_micro_usd_per_1k += 1;
        assert_eq!(
            opt.apply_proposal(&mutated_rate_policy, &prop).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        let mut noop_deltas = prop;
        for d in &mut noop_deltas.weight_deltas {
            d.new_weight = d.old_weight;
        }
        assert_eq!(
            opt.apply_proposal(&policy, &noop_deltas).unwrap_err(),
            OptimizerError::InvalidProposalDelta
        );

        // Mixed-version and removed-route episodes are excluded from cohort floors and arm scores.
        let mut stale_version_ep = mk_episode(20, "a-arm", "g1", 10_000, true, 10);
        stale_version_ep.policy_version = PolicyVersion(0);
        let removed_route_ep = mk_episode(21, "retired-arm", "g1", 10_000, true, 10);
        let failing_live_1 = mk_episode(22, "a-arm", "g1", -10_000, false, 10);
        let failing_live_2 = mk_episode(23, "a-arm", "g1", -10_000, false, 10);
        let cohort_prop = opt
            .propose_update(
                &policy,
                &[
                    stale_version_ep,
                    removed_route_ep,
                    failing_live_1,
                    failing_live_2,
                ],
            )
            .unwrap();
        assert_eq!(cohort_prop.episodes_analyzed, 2);
        assert_eq!(cohort_prop.overall_pass_rate_bps, 0);
        assert_eq!(
            cohort_prop.gate,
            PromotionGate::Rejected(RejectionReason::InsufficientTotalSamples {
                observed: 2,
                required: 4,
            })
        );

        // Exact integer basis-point accumulation preserves exact zero cancellation and zero
        // centered/RLOO advantages on equal-score groups.
        let cancel_group = compute_group_advantages(
            ValidatedName::new("exact-cancel").unwrap(),
            &[
                RolloutReward {
                    episode_id: EpisodeId(1),
                    score_bps: 1,
                },
                RolloutReward {
                    episode_id: EpisodeId(2),
                    score_bps: 2,
                },
                RolloutReward {
                    episode_id: EpisodeId(3),
                    score_bps: -3,
                },
            ],
        )
        .unwrap();
        assert_eq!(cancel_group.total_bps, 0);
        assert_eq!(cancel_group.exact_bps_sum, ExactSum64::ZERO);
        assert_eq!(cancel_group.mean_reward, 0.0);
        assert_eq!(cancel_group.sum_bounds, (0.0, 0.0));

        let equal_group = compute_group_advantages(
            ValidatedName::new("equal-scores").unwrap(),
            &[
                RolloutReward {
                    episode_id: EpisodeId(1),
                    score_bps: 9,
                },
                RolloutReward {
                    episode_id: EpisodeId(2),
                    score_bps: 9,
                },
                RolloutReward {
                    episode_id: EpisodeId(3),
                    score_bps: 9,
                },
            ],
        )
        .unwrap();
        assert_eq!(equal_group.total_bps, 27);
        assert_eq!(equal_group.exact_sq_dev_numerator, 0);
        assert_eq!(equal_group.exact_sum_sq_dev, ExactSum64::ZERO);
        for adv in &equal_group.advantages {
            assert_eq!(adv.centered_advantage, 0.0);
            assert_eq!(adv.rloo_advantage, 0.0);
        }
        // Exact rational variance numerator for [0, 1] bps is (-1)^2 + (+1)^2 = 2 over (20_000)^2.
        let pair_group = compute_group_advantages(
            ValidatedName::new("pair-01").unwrap(),
            &[
                RolloutReward {
                    episode_id: EpisodeId(1),
                    score_bps: 0,
                },
                RolloutReward {
                    episode_id: EpisodeId(2),
                    score_bps: 1,
                },
            ],
        )
        .unwrap();
        assert_eq!(pair_group.exact_sq_dev_numerator, 2);

        // Unequal weights (90 vs 10) with positive utilities (10_000 vs 9_000) must NOT dilute
        // the stronger arm's selection share or lower normalized expected utility.
        let unequal_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("strong").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("strong").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 90,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("weaker").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("weaker").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let unequal_eps = alloc::vec![
            mk_episode(40, "strong", "g1", 10_000, true, 0),
            mk_episode(41, "strong", "g1", 10_000, true, 0),
            mk_episode(42, "weaker", "g1", 9_000, true, 0),
            mk_episode(43, "weaker", "g1", 9_000, true, 0),
        ];
        let unequal_cohort: BTreeSet<ValidatedName> = [
            ValidatedName::new("strong").unwrap(),
            ValidatedName::new("weaker").unwrap(),
        ]
        .into_iter()
        .collect();
        let unequal_obs: Vec<CohortObservation<'_>> = unequal_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: unequal_cohort.clone(),
                routing_seed: if ep.route_id.as_str() == "strong" {
                    idx as u64
                } else {
                    90 + idx as u64
                },
            })
            .collect();
        let unequal_prop = opt
            .propose_update_with_cohorts(&unequal_policy, &unequal_obs)
            .unwrap();
        assert_eq!(unequal_prop.gate, PromotionGate::Approved);
        let unequal_next = opt.apply_proposal(&unequal_policy, &unequal_prop).unwrap();
        let w_strong = u128::from(unequal_next.targets[0].weight);
        let w_weaker = u128::from(unequal_next.targets[1].weight);
        // Strong arm's selection share must increase above 90/100 (w_strong * 100 > 90 * (w_strong + w_weaker)).
        assert!(w_strong * 100 > 90 * (w_strong + w_weaker));

        // Cost penalty must NOT promote weights whose projected weighted pass rate falls below floor.
        let expensive_pass_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("expensive-pass").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("expensive-pass").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("free-fail").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("free-fail").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let shift_eps = alloc::vec![
            mk_episode(50, "expensive-pass", "g1", 10_000, true, 20_000),
            mk_episode(51, "expensive-pass", "g1", 10_000, true, 20_000),
            mk_episode(52, "free-fail", "g1", 0, false, 0),
            mk_episode(53, "free-fail", "g1", 0, false, 0),
        ];
        // Without cohort evidence, missing eligibility evidence withholds approval fail-closed.
        let no_cohort_shift = opt
            .propose_update(&expensive_pass_policy, &shift_eps)
            .unwrap();
        assert_eq!(
            no_cohort_shift.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );
        // With shared eligibility cohort {expensive-pass, free-fail}, projected pass rate rejects < 5000.
        let shared_cohort: BTreeSet<ValidatedName> = [
            ValidatedName::new("expensive-pass").unwrap(),
            ValidatedName::new("free-fail").unwrap(),
        ]
        .into_iter()
        .collect();
        let shift_obs: Vec<CohortObservation<'_>> = shift_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: shared_cohort.clone(),
                routing_seed: if ep.route_id.as_str() == "expensive-pass" {
                    idx as u64
                } else {
                    10 + idx as u64
                },
            })
            .collect();
        let shift_prop = opt
            .propose_update_with_cohorts(&expensive_pass_policy, &shift_obs)
            .unwrap();
        assert_eq!(shift_prop.overall_pass_rate_bps, 5_000);
        assert!(matches!(
            shift_prop.gate,
            PromotionGate::Rejected(RejectionReason::ProjectedPassRateBelowFloor {
                projected_bps,
                floor_bps: 5_000,
            }) if projected_bps < 5_000
        ));

        // Disjoint eligibility cohorts: A (20% exclusive, w=100, pass=100%) vs {B, C} (80%, w=10/10,
        // B expensive pass=100%, C free fail=0%). Reducing B from 10->1 yields true cohort-weighted
        // projected pass rate 27.27% (2727 bps < 5000 bps) even though naive global weights give 90.99%.
        let cohort_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 100,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-c").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-c").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let mut split_eps = Vec::new();
        for i in 0..2u64 {
            split_eps.push(mk_episode(100 + i, "route-a", "g1", 10_000, true, 0));
        }
        for i in 0..4u64 {
            split_eps.push(mk_episode(110 + i, "route-b", "g1", 10_000, true, 20_000));
        }
        for i in 0..4u64 {
            split_eps.push(mk_episode(120 + i, "route-c", "g1", 0, false, 0));
        }
        let cohort_a: BTreeSet<ValidatedName> = [ValidatedName::new("route-a").unwrap()]
            .into_iter()
            .collect();
        let cohort_bc: BTreeSet<ValidatedName> = [
            ValidatedName::new("route-b").unwrap(),
            ValidatedName::new("route-c").unwrap(),
        ]
        .into_iter()
        .collect();
        let split_obs: Vec<CohortObservation<'_>> = split_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: if ep.route_id.as_str() == "route-a" {
                    cohort_a.clone()
                } else {
                    cohort_bc.clone()
                },
                routing_seed: if ep.route_id.as_str() == "route-a" {
                    idx as u64
                } else if ep.route_id.as_str() == "route-b" {
                    (idx - 2) as u64
                } else {
                    10 + (idx - 6) as u64
                },
            })
            .collect();
        let split_prop = opt
            .propose_update_with_cohorts(&cohort_policy, &split_obs)
            .unwrap();
        assert_eq!(split_prop.overall_pass_rate_bps, 6_000);
        assert_eq!(
            split_prop.gate,
            PromotionGate::Rejected(RejectionReason::ProjectedPassRateBelowFloor {
                projected_bps: 2_727,
                floor_bps: 5_000,
            })
        );

        // Overlapping cohorts (Simpson's paradox): 4 A-only passes plus shared {A, B} with
        // 2 A failures and 2 B passes. Moving weights 10/10 -> 16/5 would look like 7,062 bps
        // under A's global 66.6% pass rate, but conditional per-cohort pass rates project 6,190 bps
        // (< 7,000 bps floor) and must reject.
        let overlap_opt = PolicyOptimizer::new(OptimizerConfig {
            min_total_samples: 4,
            min_samples_per_arm: 2,
            min_overall_pass_rate_bps: 7_000,
            min_weight: 1,
            max_weight: 100,
            max_step_delta: 10,
            cost_penalty_per_micro_usd: 1,
        })
        .unwrap();
        let overlap_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let overlap_eps = alloc::vec![
            mk_episode(300, "route-a", "g1", 10_000, true, 0),
            mk_episode(301, "route-a", "g1", 10_000, true, 0),
            mk_episode(302, "route-a", "g1", 10_000, true, 0),
            mk_episode(303, "route-a", "g1", 10_000, true, 0),
            mk_episode(304, "route-a", "g1", 0, false, 0),
            mk_episode(305, "route-a", "g1", 0, false, 0),
            mk_episode(306, "route-b", "g1", 10_000, true, 15_000),
            mk_episode(307, "route-b", "g1", 10_000, true, 15_000),
        ];
        let cohort_ab: BTreeSet<ValidatedName> = [
            ValidatedName::new("route-a").unwrap(),
            ValidatedName::new("route-b").unwrap(),
        ]
        .into_iter()
        .collect();
        let overlap_obs: Vec<CohortObservation<'_>> = overlap_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: if idx < 4 {
                    cohort_a.clone()
                } else {
                    cohort_ab.clone()
                },
                routing_seed: if ep.route_id.as_str() == "route-b" {
                    16 + (idx as u64 % 2)
                } else {
                    idx as u64 % 2
                },
            })
            .collect();
        let overlap_prop = overlap_opt
            .propose_update_with_cohorts(&overlap_policy, &overlap_obs)
            .unwrap();
        assert_eq!(overlap_prop.overall_pass_rate_bps, 7_500);
        assert_eq!(
            overlap_prop.gate,
            PromotionGate::Rejected(RejectionReason::ProjectedPassRateBelowFloor {
                projected_bps: 6_190,
                floor_bps: 7_000,
            })
        );

        // Cohort-weighted utility non-regression (pooled utility rises while shared-cohort utility
        // falls): A has 4 exclusive passes at 10,000 bps and 2 shared passes at 0 bps; B has 2
        // shared passes at 3,000 bps (all zero cost, equal initial weights 10/10). Proposed weights
        // 16/13 raise pooled utility but drop shared-cohort utility from 1,500 to ~1,345 -> rejected.
        let util_paradox_eps = alloc::vec![
            mk_episode(400, "route-a", "g1", 10_000, true, 0),
            mk_episode(401, "route-a", "g1", 10_000, true, 0),
            mk_episode(402, "route-a", "g1", 10_000, true, 0),
            mk_episode(403, "route-a", "g1", 10_000, true, 0),
            mk_episode(404, "route-a", "g1", 0, true, 0),
            mk_episode(405, "route-a", "g1", 0, true, 0),
            mk_episode(406, "route-b", "g1", 3_000, true, 0),
            mk_episode(407, "route-b", "g1", 3_000, true, 0),
        ];
        let util_paradox_obs: Vec<CohortObservation<'_>> = util_paradox_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: if idx < 4 {
                    cohort_a.clone()
                } else {
                    cohort_ab.clone()
                },
                routing_seed: if ep.route_id.as_str() == "route-b" {
                    10 + (idx as u64 % 2)
                } else {
                    idx as u64 % 2
                },
            })
            .collect();
        let util_paradox_prop = opt
            .propose_update_with_cohorts(&overlap_policy, &util_paradox_obs)
            .unwrap();
        assert_eq!(
            util_paradox_prop.gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );

        // Production selector seed replay regression: weights 2:1 with seeds [3, 7, 11, 15, 19, 23]
        // select passing A 4x (utility 1,000) and failing B 2x (utility 0), proposing 3:1; under
        // 3:1 ALL 6 seeds satisfy seed % 4 == 3 and select failing B -> replayed pass rate 0 bps!
        let seed_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 2,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 1,
                    enabled: true,
                },
            ],
        };
        let seed_values: [u64; 6] = [3, 7, 11, 15, 19, 23];
        let seed_eps: Vec<EpisodeRecord> = seed_values
            .iter()
            .enumerate()
            .map(|(i, &seed)| {
                if seed % 3 < 2 {
                    mk_episode(500 + i as u64, "route-a", "g1", 1_000, true, 0)
                } else {
                    mk_episode(500 + i as u64, "route-b", "g1", 0, false, 0)
                }
            })
            .collect();
        let seed_obs: Vec<CohortObservation<'_>> = seed_eps
            .iter()
            .zip(seed_values.iter())
            .map(|(ep, &routing_seed)| CohortObservation {
                episode: ep,
                eligible_routes: cohort_ab.clone(),
                routing_seed,
            })
            .collect();
        let seed_prop = opt
            .propose_update_with_cohorts(&seed_policy, &seed_obs)
            .unwrap();
        assert_eq!(
            seed_prop.gate,
            PromotionGate::Rejected(RejectionReason::ProjectedPassRateBelowFloor {
                projected_bps: 0,
                floor_bps: 5_000,
            })
        );
        // Even with a 0 bps floor, replayed utility drops from 4,000 to 0 -> UtilityRegression.
        let zero_floor_opt = PolicyOptimizer::new(OptimizerConfig {
            min_overall_pass_rate_bps: 0,
            ..OptimizerConfig::default()
        })
        .unwrap();
        let seed_util_prop = zero_floor_opt
            .propose_update_with_cohorts(&seed_policy, &seed_obs)
            .unwrap();
        assert_eq!(
            seed_util_prop.gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );
        // Inconsistent routing_seed that does not replay to ep.route_id under current_policy
        // withholds approval fail-closed with MissingEligibilityEvidence.
        let mut bogus_seed_obs = seed_obs.clone();
        bogus_seed_obs[0].routing_seed = 2; // 2 % 3 == 2 -> route-b, not route-a
        let bogus_prop = opt
            .propose_update_with_cohorts(&seed_policy, &bogus_seed_obs)
            .unwrap();
        assert_eq!(
            bogus_prop.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );

        // Cost penalty regression: penalty must multiply total cost BEFORE dividing by episodes.
        // Arm A has mean reward 5,000 and costs [0, 1] -> exact score (10_000 - 100_000)/2 = -45_000,
        // NOT 5,000; free arm B scores +1,000, so weight shifts toward free arm B.
        let pen_opt = PolicyOptimizer::new(OptimizerConfig {
            min_total_samples: 4,
            min_samples_per_arm: 2,
            min_overall_pass_rate_bps: 5_000,
            min_weight: 1,
            max_weight: 100,
            max_step_delta: 5,
            cost_penalty_per_micro_usd: 100_000,
        })
        .unwrap();
        let pen_eps = alloc::vec![
            mk_episode(600, "route-a", "g1", 5_000, true, 0),
            mk_episode(601, "route-a", "g1", 5_000, true, 1),
            mk_episode(602, "route-b", "g1", 1_000, true, 0),
            mk_episode(603, "route-b", "g1", 1_000, true, 0),
        ];
        let pen_obs: Vec<CohortObservation<'_>> = pen_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: cohort_ab.clone(),
                routing_seed: if ep.route_id.as_str() == "route-a" {
                    idx as u64
                } else {
                    10 + idx as u64
                },
            })
            .collect();
        let pen_prop = pen_opt
            .propose_update_with_cohorts(&overlap_policy, &pen_obs)
            .unwrap();
        assert_eq!(pen_prop.arm_stats[0].lagrangian_score, -45_000);
        assert_eq!(pen_prop.arm_stats[1].lagrangian_score, 1_000);
        assert_eq!(pen_prop.gate, PromotionGate::Approved);
        assert!(pen_prop.weight_deltas[0].new_weight < pen_prop.weight_deltas[0].old_weight);
        assert!(pen_prop.weight_deltas[1].new_weight > pen_prop.weight_deltas[1].old_weight);

        // Exact rational pass-rate floor regression: with equal proposed weights 10:10 and
        // conditional pass rates 1/3 and 2/3, exact projection is 1/2 == 5,000 bps (must NOT
        // round each arm down to 3,333 and 6,666 and falsely reject at 4,999 bps).
        let exact_floor_opt = PolicyOptimizer::new(OptimizerConfig {
            min_total_samples: 6,
            min_samples_per_arm: 3,
            min_overall_pass_rate_bps: 5_000,
            min_weight: 1,
            max_weight: 100,
            max_step_delta: 1,
            cost_penalty_per_micro_usd: 0,
        })
        .unwrap();
        let exact_floor_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 11,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 9,
                    enabled: true,
                },
            ],
        };
        // Route A: 1/3 pass (mean score -2_000 -> weight 11 -> 10);
        // Route B: 2/3 pass (mean score +2_000 -> weight 9 -> 10).
        // Under old 11:9 (total 20), seeds [0, 1, 2] -> A and [11, 12, 13] -> B;
        // under proposed 10:10 (total 20), seeds [0, 1, 2] -> A and [11, 12, 13] -> B!
        let exact_floor_eps = alloc::vec![
            mk_episode(700, "route-a", "g1", 2_000, true, 0),
            mk_episode(701, "route-a", "g1", -4_000, false, 0),
            mk_episode(702, "route-a", "g1", -4_000, false, 0),
            mk_episode(703, "route-b", "g1", 4_000, true, 0),
            mk_episode(704, "route-b", "g1", 4_000, true, 0),
            mk_episode(705, "route-b", "g1", -2_000, false, 0),
        ];
        let exact_floor_obs: Vec<CohortObservation<'_>> = exact_floor_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: cohort_ab.clone(),
                routing_seed: if idx < 3 {
                    idx as u64
                } else {
                    11 + (idx as u64 - 3)
                },
            })
            .collect();
        let exact_floor_prop = exact_floor_opt
            .propose_update_with_cohorts(&exact_floor_policy, &exact_floor_obs)
            .unwrap();
        assert_eq!(exact_floor_prop.weight_deltas[0].new_weight, 10);
        assert_eq!(exact_floor_prop.weight_deltas[1].new_weight, 10);
        assert_eq!(exact_floor_prop.gate, PromotionGate::Approved);

        // Wide token accounting regression: prompt_tokens = u64::MAX and completion_tokens = 1
        // must contribute u128::from(u64::MAX) + 1 to arm_stats.total_tokens (no u64 saturation).
        let mut wide_tok_ep = mk_episode(800, "route-a", "g1", 10_000, true, 0);
        wide_tok_ep.response.usage.prompt_tokens = u64::MAX;
        wide_tok_ep.response.usage.completion_tokens = 1;
        let wide_tok_prop = opt.propose_update(&overlap_policy, &[wide_tok_ep]).unwrap();
        assert_eq!(
            wide_tok_prop.arm_stats[0].total_tokens,
            u128::from(u64::MAX) + 1
        );

        // Out-of-bounds weight correction utility regression: arms at weights 110 and 100
        // (default max_weight = 100) with utilities 10,000 and 0 and seeds [0, 100, 110, 111]
        // must NOT bypass utility checks when converging 110 -> 100; replayed selection drops
        // stronger arm A from 2x to 1x -> rejected with UtilityRegression.
        let oob_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 110,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 100,
                    enabled: true,
                },
            ],
        };
        let oob_eps = alloc::vec![
            mk_episode(900, "route-a", "g1", 10_000, true, 0),
            mk_episode(901, "route-a", "g1", 10_000, true, 0),
            mk_episode(902, "route-b", "g1", 0, true, 0),
            mk_episode(903, "route-b", "g1", 0, true, 0),
        ];
        let oob_seeds: [u64; 4] = [0, 100, 110, 111];
        let oob_obs: Vec<CohortObservation<'_>> = oob_eps
            .iter()
            .zip(oob_seeds.iter())
            .map(|(ep, &routing_seed)| CohortObservation {
                episode: ep,
                eligible_routes: cohort_ab.clone(),
                routing_seed,
            })
            .collect();
        let oob_prop = opt
            .propose_update_with_cohorts(&oob_policy, &oob_obs)
            .unwrap();
        assert_eq!(
            oob_prop.gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );
        // Even without cohorts, if B cannot step down (min_weight = 100), converging 110 -> 100
        // regresses pooled expected utility and must be rejected (MissingEligibilityEvidence on
        // multi-route without cohorts; UtilityRegression with cohorts).
        let tight_oob_opt = PolicyOptimizer::new(OptimizerConfig {
            min_weight: 100,
            max_weight: 100,
            ..OptimizerConfig::default()
        })
        .unwrap();
        let tight_oob_prop = tight_oob_opt
            .propose_update_with_cohorts(&oob_policy, &oob_obs)
            .unwrap();
        assert_eq!(
            tight_oob_prop.gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );

        // Missing cohort-specific utility evidence regression: 4 passing A-only episodes at
        // utility 1,000 plus 2 passing shared {A, B} episodes ONLY on B at utility 0 under 1:1
        // weights propose 2:1, shifting shared {A, B} traffic onto unobserved A -> must withhold
        // approval with MissingEligibilityEvidence instead of substituting A-only pooled utility.
        let one_to_one_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 1,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 1,
                    enabled: true,
                },
            ],
        };
        let unobs_eps = alloc::vec![
            mk_episode(1000, "route-a", "g1", 1_000, true, 0),
            mk_episode(1001, "route-a", "g1", 1_000, true, 0),
            mk_episode(1002, "route-a", "g1", 1_000, true, 0),
            mk_episode(1003, "route-a", "g1", 1_000, true, 0),
            mk_episode(1004, "route-b", "g1", 0, true, 0),
            mk_episode(1005, "route-b", "g1", 0, true, 0),
        ];
        let unobs_obs: Vec<CohortObservation<'_>> = unobs_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: if idx < 4 {
                    cohort_a.clone()
                } else {
                    cohort_ab.clone()
                },
                routing_seed: if idx < 4 { 0 } else { 1 },
            })
            .collect();
        let unobs_prop = opt
            .propose_update_with_cohorts(&one_to_one_policy, &unobs_obs)
            .unwrap();
        assert_eq!(
            unobs_prop.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );

        // Even when every arm shows 100% pooled pass rate (2 A-only passes at 1,000 and 2 shared
        // B passes at seeds 1 and 3 with score 0 under 1:1 weights), `propose_update` without
        // recorded eligibility & routing seeds must withhold approval fail-closed, AND with
        // cohort evidence it also withholds approval because A has no shared-cohort history.
        let unobs_100_eps = alloc::vec![
            mk_episode(1010, "route-a", "g1", 1_000, true, 0),
            mk_episode(1011, "route-a", "g1", 1_000, true, 0),
            mk_episode(1012, "route-b", "g1", 0, true, 0),
            mk_episode(1013, "route-b", "g1", 0, true, 0),
        ];
        assert_eq!(
            opt.propose_update(&one_to_one_policy, &unobs_100_eps)
                .unwrap()
                .gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );
        let unobs_100_obs = alloc::vec![
            CohortObservation {
                episode: &unobs_100_eps[0],
                eligible_routes: cohort_a.clone(),
                routing_seed: 0,
            },
            CohortObservation {
                episode: &unobs_100_eps[1],
                eligible_routes: cohort_a.clone(),
                routing_seed: 2,
            },
            CohortObservation {
                episode: &unobs_100_eps[2],
                eligible_routes: cohort_ab.clone(),
                routing_seed: 1,
            },
            CohortObservation {
                episode: &unobs_100_eps[3],
                eligible_routes: cohort_ab.clone(),
                routing_seed: 3,
            },
        ];
        assert_eq!(
            opt.propose_update_with_cohorts(&one_to_one_policy, &unobs_100_obs)
                .unwrap()
                .gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );

        // Overflowed exact utility regression: with penalty = i64::MAX and passing costs
        // u64::MAX vs u64::MAX - 1 at weights 20:10, both clamped scores hit i64::MIN and
        // propose 10:1 (shifting share onto the costlier arm); unrepresentable exact utility
        // must fail closed with UtilityRegression rather than treating clamped i64::MIN as a tie.
        let extreme_opt = PolicyOptimizer::new(OptimizerConfig {
            cost_penalty_per_micro_usd: i64::MAX,
            ..OptimizerConfig::default()
        })
        .unwrap();
        let extreme_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("route-a").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-a").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 20,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("route-b").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("route-b").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let extreme_eps = alloc::vec![
            mk_episode(1100, "route-a", "g1", 10_000, true, u64::MAX),
            mk_episode(1101, "route-a", "g1", 10_000, true, u64::MAX),
            mk_episode(1102, "route-b", "g1", 10_000, true, u64::MAX - 1),
            mk_episode(1103, "route-b", "g1", 10_000, true, u64::MAX - 1),
        ];
        let extreme_obs: Vec<CohortObservation<'_>> = extreme_eps
            .iter()
            .enumerate()
            .map(|(idx, ep)| CohortObservation {
                episode: ep,
                eligible_routes: cohort_ab.clone(),
                routing_seed: if idx < 2 { idx as u64 } else { 20 + idx as u64 },
            })
            .collect();
        let extreme_prop = extreme_opt
            .propose_update_with_cohorts(&extreme_policy, &extreme_obs)
            .unwrap();
        assert_eq!(extreme_prop.arm_stats[0].lagrangian_score, i64::MIN);
        assert_eq!(extreme_prop.arm_stats[1].lagrangian_score, i64::MIN);
        assert_eq!(
            extreme_prop.gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );
        // Same fail-closed rejection applies without cohorts too (MissingEligibilityEvidence on
        // multi-route policy without recorded eligibility/seeds).
        let extreme_no_cohort = extreme_opt
            .propose_update(&extreme_policy, &extreme_eps)
            .unwrap();
        assert_eq!(
            extreme_no_cohort.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );

        // Unverified episodes (empty verifier list) must NOT satisfy total or per-arm sample floors,
        // while still counting as failures in the pass-rate denominator.
        let single_arm_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("solo").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("solo").unwrap(),
                max_context_tokens: 8192,
                cost_in_micro_usd_per_1k: 0,
                cost_out_micro_usd_per_1k: 0,
                weight: 10,
                enabled: true,
            }],
        };
        let mut unverified_1 = mk_episode(202, "solo", "g1", 0, false, 0);
        unverified_1.verifiers.clear();
        let mut unverified_2 = mk_episode(203, "solo", "g1", 0, false, 0);
        unverified_2.verifiers.clear();
        let mixed_unverified = alloc::vec![
            mk_episode(200, "solo", "g1", 10_000, true, 0),
            mk_episode(201, "solo", "g1", 10_000, true, 0),
            unverified_1,
            unverified_2,
        ];
        let unverified_prop = opt
            .propose_update(&single_arm_policy, &mixed_unverified)
            .unwrap();
        assert_eq!(unverified_prop.episodes_analyzed, 4);
        assert_eq!(unverified_prop.verified_episodes_analyzed, 2);
        assert_eq!(unverified_prop.overall_pass_rate_bps, 5_000);
        assert_eq!(
            unverified_prop.gate,
            PromotionGate::Rejected(RejectionReason::InsufficientTotalSamples {
                observed: 2,
                required: 4,
            })
        );

        // Cross-group duplicate EpisodeId is rejected by evaluate_episode_groups.
        let cross_dup = alloc::vec![
            mk_episode(7, "a-arm", "g1", 10_000, true, 10),
            mk_episode(7, "z-arm", "g2", 10_000, true, 10),
        ];
        assert_eq!(
            evaluate_episode_groups(&cross_dup).unwrap_err(),
            OptimizerError::DuplicateEpisodeId(EpisodeId(7))
        );
    }

    #[test]
    fn rollout_cut_planner_reduces_peak_reservation_and_checks_multiaxis() {
        let stages = [
            StageBounds::new(10, 12).unwrap(),
            StageBounds::new(10, 12).unwrap(),
            StageBounds::new(10, 12).unwrap(),
        ];
        let legal = [true, true, true, true];
        // 1 block (lump-sum) requires peak = 36; 2+ blocks cut peak down to 32 (actual 20 + upper 12).
        let lump = plan_rollout_cuts(&stages, &legal, 1).unwrap().unwrap();
        assert_eq!(lump.peak, 36);
        assert_eq!(lump.cuts, [0, 3]);

        let split = plan_rollout_cuts(&stages, &legal, 2).unwrap().unwrap();
        assert_eq!(split.peak, 32);
        assert_eq!(split.cuts, [0, 2, 3]);

        let axis0 = &stages[..];
        let axis1 = [
            StageBounds::new(4, 6).unwrap(),
            StageBounds::new(4, 6).unwrap(),
            StageBounds::new(4, 6).unwrap(),
        ];
        // Under tight budgets [32, 14], 1 block is infeasible ([36, 18]), while 2 blocks at [0, 2, 3]
        // yields peaks [max(24, 20+12)=32, max(12, 8+6)=14] -> feasible!
        assert!(
            find_multiaxis_rollout_cuts(&[axis0, &axis1[..]], &legal, [32, 14], 1)
                .unwrap()
                .is_none()
        );
        let multi = find_multiaxis_rollout_cuts(&[axis0, &axis1[..]], &legal, [32, 14], 2)
            .unwrap()
            .unwrap();
        assert_eq!(multi, [0, 2, 3]);

        // Full-span upper sum > u64::MAX still discovers valid 2-block schedule via u128 prefixes.
        let wide_stages = [
            StageBounds::new(0, u64::MAX).unwrap(),
            StageBounds::new(0, 1).unwrap(),
        ];
        let wide_legal = [true, true, true];
        let wide_plan = plan_rollout_cuts(&wide_stages, &wide_legal, 2)
            .unwrap()
            .unwrap();
        assert_eq!(wide_plan.cuts, [0, 1, 2]);
        assert_eq!(wide_plan.peak, u64::MAX);
        let wide_multi = find_multiaxis_rollout_cuts(
            &[&wide_stages[..], &wide_stages[..]],
            &wide_legal,
            [u64::MAX, u64::MAX],
            2,
        )
        .unwrap()
        .unwrap();
        assert_eq!(wide_multi, [0, 1, 2]);

        // Mismatched dimensions fail upfront without allocating.
        assert_eq!(
            plan_rollout_cuts(&wide_stages, &[true, true], 2).unwrap_err(),
            OptimizerError::CostCircuit(CostCircuitError::InvalidCutInput)
        );
        assert_eq!(
            find_multiaxis_rollout_cuts(&[&wide_stages[..], &stages[..]], &wide_legal, [10, 10], 2)
                .unwrap_err(),
            OptimizerError::CostCircuit(CostCircuitError::InvalidCutInput)
        );
    }

    fn two_arm_policy(weight_a: u32, weight_b: u32) -> RoutingPolicy {
        let target = |name: &str, weight: u32| RouteTarget {
            route_id: ValidatedName::new(name).unwrap(),
            provider: ValidatedName::new("mock").unwrap(),
            model: ValidatedName::new(name).unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 0,
            cost_out_micro_usd_per_1k: 0,
            weight,
            enabled: true,
        };
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![target("arm-a", weight_a), target("arm-b", weight_b)],
        }
    }

    fn both_arms() -> BTreeSet<ValidatedName> {
        [
            ValidatedName::new("arm-a").unwrap(),
            ValidatedName::new("arm-b").unwrap(),
        ]
        .into_iter()
        .collect()
    }

    /// Builds one episode per seed under `1:1` weights (`seed % 2 == 0` routes to `arm-a`), passing
    /// exactly the seeds in `passing` with 3,000 bps so both arms score `+1` and the optimizer
    /// proposes the proportional `1:1 -> 2:2` rescale.
    fn proportional_rescale_episodes(passing: &[u64]) -> Vec<EpisodeRecord> {
        (0..4u64)
            .map(|seed| {
                let route = if seed % 2 == 0 { "arm-a" } else { "arm-b" };
                let passed = passing.contains(&seed);
                mk_episode(
                    900 + seed,
                    route,
                    "g1",
                    if passed { 3_000 } else { 0 },
                    passed,
                    0,
                )
            })
            .collect()
    }

    #[test]
    fn proportional_rescale_credits_reassigned_requests_only_from_destination_evidence() {
        let policy = two_arm_policy(1, 1);
        let cohort = both_arms();
        let opt = PolicyOptimizer::new(OptimizerConfig::default()).unwrap();

        // Under 2:2, seeds 1 and 2 swap arms while per-arm counts stay 2:2. Only the swapped
        // requests passed, so both retained assignments are observed failures: per-request
        // projection is (0 + 0 + 1/2 + 1/2) / 4 = 2,500 bps, not the pooled 5,000 bps.
        let swapped_pass = proportional_rescale_episodes(&[1, 2]);
        let obs: Vec<CohortObservation<'_>> = swapped_pass
            .iter()
            .zip(0u64..)
            .map(|(ep, routing_seed)| CohortObservation {
                episode: ep,
                eligible_routes: cohort.clone(),
                routing_seed,
            })
            .collect();
        let prop = opt.propose_update_with_cohorts(&policy, &obs).unwrap();
        assert_eq!(
            prop.weight_deltas
                .iter()
                .map(|d| (d.old_weight, d.new_weight))
                .collect::<Vec<_>>(),
            alloc::vec![(1, 2), (1, 2)]
        );
        assert_eq!(prop.overall_pass_rate_bps, 5_000);
        assert_eq!(
            prop.gate,
            PromotionGate::Rejected(RejectionReason::ProjectedPassRateBelowFloor {
                projected_bps: 2_500,
                floor_bps: 5_000,
            })
        );
        // With no pass-rate floor, the swap still trades two observed 3,000 bps passes for the
        // destination means (1,500 each), a replayed utility regression.
        let zero_floor = PolicyOptimizer::new(OptimizerConfig {
            min_overall_pass_rate_bps: 0,
            ..OptimizerConfig::default()
        })
        .unwrap();
        assert_eq!(
            zero_floor
                .propose_update_with_cohorts(&policy, &obs)
                .unwrap()
                .gate,
            PromotionGate::Rejected(RejectionReason::UtilityRegression)
        );

        // Mirror case: the retained assignments passed and the swapped ones failed. Per-request
        // projection is (1 + 1 + 1/2 + 1/2) / 4 = 7,500 bps; the pooled projections stay at
        // 5,000 bps, so the proposal is approved at the 5,000 bps floor.
        let retained_pass = proportional_rescale_episodes(&[0, 3]);
        let obs: Vec<CohortObservation<'_>> = retained_pass
            .iter()
            .zip(0u64..)
            .map(|(ep, routing_seed)| CohortObservation {
                episode: ep,
                eligible_routes: cohort.clone(),
                routing_seed,
            })
            .collect();
        let prop = opt.propose_update_with_cohorts(&policy, &obs).unwrap();
        assert_eq!(prop.gate, PromotionGate::Approved);
        let next = opt.apply_proposal(&policy, &prop).unwrap();
        assert_eq!(
            next.targets.iter().map(|t| t.weight).collect::<Vec<_>>(),
            alloc::vec![2, 2]
        );
    }

    #[test]
    fn route_swap_into_undersampled_destination_withholds_approval() {
        // Seeds 0..=3 share cohort {arm-a, arm-b}; seeds 4..=7 each sit in a single-route cohort,
        // so every arm has 4 global samples but only 2 in the shared cohort. Every episode passes
        // at 1,500 bps, so both arms score `+1` and the optimizer proposes `1:1 -> 2:2`, which
        // swaps seeds 1 and 2 inside the shared cohort while keeping its per-arm counts at 2:2.
        let policy = two_arm_policy(1, 1);
        let shared = both_arms();
        let solo = |route: &str| -> BTreeSet<ValidatedName> {
            [ValidatedName::new(route).unwrap()].into_iter().collect()
        };
        let eps: Vec<EpisodeRecord> = (0..8u64)
            .map(|seed| {
                let route = if seed % 2 == 0 { "arm-a" } else { "arm-b" };
                mk_episode(900 + seed, route, "g1", 1_500, true, 0)
            })
            .collect();
        let obs: Vec<CohortObservation<'_>> = eps
            .iter()
            .zip(0u64..)
            .map(|(ep, routing_seed)| CohortObservation {
                episode: ep,
                eligible_routes: if routing_seed < 4 {
                    shared.clone()
                } else {
                    solo(ep.route_id.as_str())
                },
                routing_seed,
            })
            .collect();
        let propose = |min_samples_per_arm: u64| {
            PolicyOptimizer::new(OptimizerConfig {
                min_samples_per_arm,
                ..OptimizerConfig::default()
            })
            .unwrap()
            .propose_update_with_cohorts(&policy, &obs)
            .unwrap()
        };

        let sampled = propose(2);
        assert_eq!(sampled.gate, PromotionGate::Approved);
        assert!(sampled.weight_deltas.iter().all(|d| d.new_weight == 2));
        // At 3 samples per arm both arms still move globally, but neither destination has
        // enough shared-cohort evidence to absorb a reassigned request.
        let undersampled = propose(3);
        assert!(undersampled.weight_deltas.iter().all(|d| d.new_weight == 2));
        assert_eq!(
            undersampled.gate,
            PromotionGate::Rejected(RejectionReason::MissingEligibilityEvidence)
        );
    }

    proptest! {
        /// Independent oracle for the per-request replay floor: any approved two-arm proposal
        /// keeps `retained observed passes + sum(reassigned * destination cohort pass fraction)`
        /// at or above the configured floor.
        #[test]
        fn approved_two_arm_proposals_meet_the_per_request_replay_floor(
            weight_a in 1u32..6,
            weight_b in 1u32..6,
            outcomes in proptest::collection::vec((0u64..64, any::<bool>(), 0i32..=10_000), 4..24),
            floor_bps in 0u32..=10_000,
        ) {
            let policy = two_arm_policy(weight_a, weight_b);
            let cohort = both_arms();
            let total_w = u64::from(weight_a + weight_b);
            let route_of = |seed: u64, wa: u64, total: u64| {
                if seed % total < wa { "arm-a" } else { "arm-b" }
            };
            let mut seen = BTreeSet::new();
            let eps: Vec<EpisodeRecord> = outcomes
                .iter()
                .filter(|(seed, _, _)| seen.insert(*seed))
                .map(|&(seed, passed, bps)| {
                    let route = route_of(seed, u64::from(weight_a), total_w);
                    mk_episode(seed, route, "g1", if passed { bps } else { -bps }, passed, 0)
                })
                .collect();
            let obs: Vec<CohortObservation<'_>> = eps
                .iter()
                .map(|ep| CohortObservation {
                    episode: ep,
                    eligible_routes: cohort.clone(),
                    routing_seed: ep.episode_id.0,
                })
                .collect();
            let cfg = OptimizerConfig {
                min_overall_pass_rate_bps: floor_bps,
                ..OptimizerConfig::default()
            };
            let opt = PolicyOptimizer::new(cfg).unwrap();
            let prop = opt.propose_update_with_cohorts(&policy, &obs).unwrap();
            if prop.gate != PromotionGate::Approved {
                return Ok(());
            }
            let new_w = |route: &str| {
                prop.weight_deltas
                    .iter()
                    .find(|d| d.route_id.as_str() == route)
                    .map_or(0, |d| u64::from(d.new_weight))
            };
            let (new_a, new_b) = (new_w("arm-a"), new_w("arm-b"));
            let arm = |route: &str| {
                let on: Vec<&EpisodeRecord> =
                    eps.iter().filter(|ep| ep.route_id.as_str() == route).collect();
                let passes = on.iter().filter(|ep| ep.all_verifiers_passed()).count() as u128;
                (passes, on.len() as u128)
            };
            let (pass_a, n_a) = arm("arm-a");
            let (pass_b, n_b) = arm("arm-b");
            let min_samples = u128::from(cfg.min_samples_per_arm);
            // Projected passes scaled by n_a * n_b (both > 0 whenever a reassignment is credited).
            let scale = n_a.max(1) * n_b.max(1);
            let mut projected_scaled: u128 = 0;
            for ep in &eps {
                let to = route_of(ep.episode_id.0, new_a, new_a + new_b);
                if to == ep.route_id.as_str() {
                    projected_scaled += u128::from(ep.all_verifiers_passed()) * scale;
                } else if to == "arm-a" && n_a >= min_samples {
                    projected_scaled += pass_a * (scale / n_a);
                } else if to == "arm-b" && n_b >= min_samples {
                    projected_scaled += pass_b * (scale / n_b);
                }
            }
            prop_assert!(
                projected_scaled * 10_000 >= u128::from(floor_bps) * eps.len() as u128 * scale
            );
        }

        #[test]
        fn grpo_advantages_are_bit_identical_under_rollout_reversal(
            scores in proptest::collection::vec(-10_000i32..=10_000i32, 2..16),
        ) {
            let group = ValidatedName::new("task-perm").unwrap();
            let fwd: Vec<RolloutReward> = scores
                .iter()
                .enumerate()
                .map(|(i, &s)| RolloutReward {
                    episode_id: EpisodeId(i as u64),
                    score_bps: s,
                })
                .collect();
            let mut rev = fwd.clone();
            rev.reverse();
            let r1 = compute_group_advantages(group.clone(), &fwd).unwrap();
            let r2 = compute_group_advantages(group, &rev).unwrap();
            prop_assert_eq!(r1.total_bps, r2.total_bps);
            prop_assert_eq!(r1.exact_bps_sum, r2.exact_bps_sum);
            prop_assert_eq!(r1.mean_reward.to_bits(), r2.mean_reward.to_bits());
            prop_assert_eq!(r1.exact_sum_sq_dev, r2.exact_sum_sq_dev);
            prop_assert_eq!(r1.advantages.len(), r2.advantages.len());
            for (a, b) in r1.advantages.iter().zip(r2.advantages.iter()) {
                prop_assert_eq!(a.episode_id, b.episode_id);
                prop_assert_eq!(a.centered_advantage.to_bits(), b.centered_advantage.to_bits());
                prop_assert_eq!(a.rloo_advantage.to_bits(), b.rloo_advantage.to_bits());
            }
        }

        #[test]
        fn approved_proposals_always_apply_and_respect_step_delta_even_for_out_of_bounds_weights(
            init_a in 1u32..500,
            init_b in 1u32..500,
            min_w in 1u32..50,
            span in 0u32..100,
            max_step in 1u32..25,
            score_a in -10_000i32..=10_000i32,
            score_b in -10_000i32..=10_000i32,
        ) {
            let max_w = min_w + span;
            let cfg = OptimizerConfig {
                min_total_samples: 2,
                min_samples_per_arm: 1,
                min_overall_pass_rate_bps: 0,
                min_weight: min_w,
                max_weight: max_w,
                max_step_delta: max_step,
                cost_penalty_per_micro_usd: 0,
            };
            let opt = PolicyOptimizer::new(cfg).unwrap();
            let policy = RoutingPolicy {
                version: PolicyVersion(1),
                targets: alloc::vec![
                    RouteTarget {
                        route_id: ValidatedName::new("arm-a").unwrap(),
                        provider: ValidatedName::new("mock").unwrap(),
                        model: ValidatedName::new("arm-a").unwrap(),
                        max_context_tokens: 8192,
                        cost_in_micro_usd_per_1k: 10,
                        cost_out_micro_usd_per_1k: 20,
                        weight: init_a,
                        enabled: true,
                    },
                    RouteTarget {
                        route_id: ValidatedName::new("arm-b").unwrap(),
                        provider: ValidatedName::new("mock").unwrap(),
                        model: ValidatedName::new("arm-b").unwrap(),
                        max_context_tokens: 8192,
                        cost_in_micro_usd_per_1k: 10,
                        cost_out_micro_usd_per_1k: 20,
                        weight: init_b,
                        enabled: true,
                    },
                ],
            };
            let eps = alloc::vec![
                mk_episode(1, "arm-a", "g1", score_a, score_a >= 0, 10),
                mk_episode(2, "arm-b", "g1", score_b, score_b >= 0, 10),
            ];
            let both: BTreeSet<ValidatedName> = [
                ValidatedName::new("arm-a").unwrap(),
                ValidatedName::new("arm-b").unwrap(),
            ]
            .into_iter()
            .collect();
            let obs = alloc::vec![
                CohortObservation {
                    episode: &eps[0],
                    eligible_routes: both.clone(),
                    routing_seed: 0,
                },
                CohortObservation {
                    episode: &eps[1],
                    eligible_routes: both,
                    routing_seed: u64::from(init_a),
                },
            ];
            let prop = opt.propose_update_with_cohorts(&policy, &obs).unwrap();
            if prop.gate == PromotionGate::Approved {
                let next = opt.apply_proposal(&policy, &prop).unwrap();
                prop_assert_eq!(next.version, PolicyVersion(2));
                for (old_t, new_t) in policy.targets.iter().zip(next.targets.iter()) {
                    prop_assert!(new_t.weight.abs_diff(old_t.weight) <= max_step);
                    prop_assert!(new_t.weight >= 1);
                }
            }
        }
    }
}
