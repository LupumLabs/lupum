//! `lupum.lupo`: exact RLVR group advantages, cut planning, and safety-gated policy updates.

use std::collections::BTreeSet;

use lupum::{
    hce::{CutPlan as CoreCutPlan, StageBounds as CoreStageBounds},
    loup::{EpisodeId, EpisodeRecord as CoreEpisodeRecord, ValidatedName},
    lupo::{
        CohortObservation as CoreCohortObservation,
        GroupAdvantageReport as CoreGroupAdvantageReport, OptimizerConfig as CoreOptimizerConfig,
        PolicyOptimizer as CorePolicyOptimizer, PolicyUpdateProposal as CorePolicyUpdateProposal,
        PromotionGate, RolloutAdvantage as CoreRolloutAdvantage,
        RolloutReward as CoreRolloutReward, RouteArmStats as CoreRouteArmStats,
        RouteWeightDelta as CoreRouteWeightDelta,
        compute_group_advantages as core_compute_group_advantages,
        find_multiaxis_rollout_cuts as core_find_multiaxis_rollout_cuts,
        plan_rollout_cuts as core_plan_rollout_cuts,
    },
};
use pyo3::{exceptions::PyValueError, prelude::*};

use crate::{
    convert::{
        extract_bool_seq, extract_class_seq, extract_i32, extract_i64, extract_or, extract_u32,
        extract_u64, extract_usize, map_sequence, parse_name, parse_name_seq, rejection_reason_str,
        value_err,
    },
    types::{EpisodeRecord, RouteTarget, RoutingPolicy, VerifierSignal},
};

/// Single rollout reward observation within a task group.
#[pyclass(frozen, module = "lupum.lupo")]
struct RolloutReward {
    inner: CoreRolloutReward,
}

#[pymethods]
impl RolloutReward {
    #[new]
    fn new(episode_id: &Bound<'_, PyAny>, score_bps: &Bound<'_, PyAny>) -> PyResult<Self> {
        Ok(Self {
            inner: CoreRolloutReward {
                episode_id: EpisodeId(extract_u64(episode_id, "episode_id")?),
                score_bps: extract_i32(score_bps, "score_bps")?,
            },
        })
    }

    #[getter]
    fn episode_id(&self) -> u64 {
        self.inner.episode_id.get()
    }

    #[getter]
    fn score_bps(&self) -> i32 {
        self.inner.score_bps
    }

    fn __repr__(&self) -> String {
        format!(
            "RolloutReward(episode_id={}, score_bps={})",
            self.inner.episode_id.get(),
            self.inner.score_bps
        )
    }
}

/// Centered and leave-one-out advantage for one rollout in a GRPO/RLOO group.
#[pyclass(frozen, module = "lupum.lupo")]
struct RolloutAdvantage {
    inner: CoreRolloutAdvantage,
}

#[pymethods]
impl RolloutAdvantage {
    #[getter]
    fn episode_id(&self) -> u64 {
        self.inner.episode_id.get()
    }

    #[getter]
    fn reward(&self) -> f64 {
        self.inner.reward
    }

    #[getter]
    fn centered_advantage(&self) -> f64 {
        self.inner.centered_advantage
    }

    #[getter]
    fn rloo_advantage(&self) -> f64 {
        self.inner.rloo_advantage
    }

    fn __repr__(&self) -> String {
        format!(
            "RolloutAdvantage(episode_id={}, centered_advantage={}, rloo_advantage={})",
            self.inner.episode_id.get(),
            self.inner.centered_advantage,
            self.inner.rloo_advantage
        )
    }
}

/// Order-independent group reward and advantage summary.
#[pyclass(frozen, module = "lupum.lupo")]
struct GroupAdvantageReport {
    inner: CoreGroupAdvantageReport,
}

#[pymethods]
impl GroupAdvantageReport {
    #[getter]
    fn task_group(&self) -> &str {
        self.inner.task_group.as_str()
    }

    #[getter]
    fn total_bps(&self) -> i128 {
        self.inner.total_bps
    }

    #[getter]
    fn mean_reward(&self) -> f64 {
        self.inner.mean_reward
    }

    #[getter]
    fn sum_bounds(&self) -> (f64, f64) {
        self.inner.sum_bounds
    }

    #[getter]
    fn exact_sq_dev_numerator(&self) -> u128 {
        self.inner.exact_sq_dev_numerator
    }

    #[getter]
    fn exact_sum_sq_dev(&self) -> f64 {
        self.inner.exact_sum_sq_dev.to_f64()
    }

    #[getter]
    fn advantages(&self) -> Vec<RolloutAdvantage> {
        self.inner
            .advantages
            .iter()
            .copied()
            .map(|inner| RolloutAdvantage { inner })
            .collect()
    }

    fn __repr__(&self) -> String {
        format!(
            "GroupAdvantageReport(task_group={:?}, total_bps={}, count={})",
            self.inner.task_group.as_str(),
            self.inner.total_bps,
            self.inner.advantages.len()
        )
    }
}

/// Compute order-independent GRPO/RLOO advantages for a group of rollout rewards.
#[pyfunction]
fn compute_group_advantages(
    task_group: &str,
    rollouts: &Bound<'_, PyAny>,
) -> PyResult<GroupAdvantageReport> {
    let task_group = parse_name(task_group, "task_group")?;
    let rollouts = extract_class_seq(
        rollouts,
        "rollouts",
        "RolloutReward",
        |r: &RolloutReward| r.inner,
    )?;
    let report = core_compute_group_advantages(task_group, &rollouts).map_err(value_err)?;
    Ok(GroupAdvantageReport { inner: report })
}

/// Validated per-stage `(actual, upper)` work bounds enforcing `actual <= upper`.
#[pyclass(frozen, module = "lupum.lupo")]
struct StageBounds {
    inner: CoreStageBounds,
}

#[pymethods]
impl StageBounds {
    #[new]
    fn new(actual: &Bound<'_, PyAny>, upper: &Bound<'_, PyAny>) -> PyResult<Self> {
        let actual = extract_u64(actual, "actual")?;
        let upper = extract_u64(upper, "upper")?;
        let inner = CoreStageBounds::new(actual, upper).map_err(value_err)?;
        Ok(Self { inner })
    }

    #[getter]
    fn actual(&self) -> u64 {
        self.inner.actual()
    }

    #[getter]
    fn upper(&self) -> u64 {
        self.inner.upper()
    }

    fn __repr__(&self) -> String {
        format!(
            "StageBounds(actual={}, upper={})",
            self.inner.actual(),
            self.inner.upper()
        )
    }
}

fn extract_stages(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<CoreStageBounds>> {
    extract_class_seq(obj, name, "StageBounds", |s: &StageBounds| s.inner)
}

/// Optimal scalar pre-commit checkpoint cut plan.
#[pyclass(frozen, module = "lupum.lupo")]
struct CutPlan {
    inner: CoreCutPlan,
}

#[pymethods]
impl CutPlan {
    #[getter]
    fn peak(&self) -> u64 {
        self.inner.peak
    }

    #[getter]
    fn cuts(&self) -> Vec<usize> {
        self.inner.cuts.clone()
    }

    fn __repr__(&self) -> String {
        format!(
            "CutPlan(peak={}, cuts={:?})",
            self.inner.peak, self.inner.cuts
        )
    }
}

/// Plan optimal scalar checkpoint cuts across `stages` into at most `max_blocks` blocks.
#[pyfunction]
fn plan_rollout_cuts(
    stages: &Bound<'_, PyAny>,
    legal: &Bound<'_, PyAny>,
    max_blocks: &Bound<'_, PyAny>,
) -> PyResult<Option<CutPlan>> {
    let stages = extract_stages(stages, "stages")?;
    let legal = extract_bool_seq(legal, "legal")?;
    let max_blocks = extract_usize(max_blocks, "max_blocks")?;
    let plan = core_plan_rollout_cuts(&stages, &legal, max_blocks).map_err(value_err)?;
    Ok(plan.map(|inner| CutPlan { inner }))
}

/// Decide multi-axis checkpoint cut feasibility across 1..=8 simultaneous resource axes.
#[pyfunction]
fn find_multiaxis_rollout_cuts(
    stages_per_axis: &Bound<'_, PyAny>,
    legal: &Bound<'_, PyAny>,
    budgets: &Bound<'_, PyAny>,
    max_blocks: &Bound<'_, PyAny>,
) -> PyResult<Option<Vec<usize>>> {
    let axes = map_sequence(
        stages_per_axis,
        "stages_per_axis",
        "sequences of StageBounds",
        |axis| extract_stages(axis, "each axis in stages_per_axis"),
    )?;
    let legal = extract_bool_seq(legal, "legal")?;
    let budgets = map_sequence(budgets, "budgets", "ints", |b| extract_u64(b, "budgets"))?;
    let max_blocks = extract_usize(max_blocks, "max_blocks")?;

    if axes.len() != budgets.len() {
        return Err(PyValueError::new_err(format!(
            "stages_per_axis length ({}) must equal budgets length ({})",
            axes.len(),
            budgets.len()
        )));
    }

    // The kernel takes a const-generic axis count; dispatch each supported arity.
    macro_rules! dispatch_axes {
        ($n:literal) => {{
            let refs: [&[CoreStageBounds]; $n] = std::array::from_fn(|i| axes[i].as_slice());
            let b: [u64; $n] = std::array::from_fn(|i| budgets[i]);
            core_find_multiaxis_rollout_cuts(&refs, &legal, b, max_blocks).map_err(value_err)
        }};
    }

    match axes.len() {
        1 => dispatch_axes!(1),
        2 => dispatch_axes!(2),
        3 => dispatch_axes!(3),
        4 => dispatch_axes!(4),
        5 => dispatch_axes!(5),
        6 => dispatch_axes!(6),
        7 => dispatch_axes!(7),
        8 => dispatch_axes!(8),
        k => Err(PyValueError::new_err(format!(
            "find_multiaxis_rollout_cuts supports 1..=8 axes, got {k}"
        ))),
    }
}

/// Hyperparameters governing `PolicyOptimizer` safety bounds and Lagrangian tradeoff.
#[pyclass(frozen, module = "lupum.lupo")]
struct OptimizerConfig {
    inner: CoreOptimizerConfig,
}

#[pymethods]
impl OptimizerConfig {
    #[new]
    #[pyo3(signature = (
        *,
        min_total_samples=None,
        min_samples_per_arm=None,
        min_overall_pass_rate_bps=None,
        min_weight=None,
        max_weight=None,
        max_step_delta=None,
        cost_penalty_per_micro_usd=None,
    ))]
    #[allow(clippy::too_many_arguments)]
    fn new(
        min_total_samples: Option<&Bound<'_, PyAny>>,
        min_samples_per_arm: Option<&Bound<'_, PyAny>>,
        min_overall_pass_rate_bps: Option<&Bound<'_, PyAny>>,
        min_weight: Option<&Bound<'_, PyAny>>,
        max_weight: Option<&Bound<'_, PyAny>>,
        max_step_delta: Option<&Bound<'_, PyAny>>,
        cost_penalty_per_micro_usd: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let def = CoreOptimizerConfig::default();
        Ok(Self {
            inner: CoreOptimizerConfig {
                min_total_samples: extract_or(
                    min_total_samples,
                    "min_total_samples",
                    def.min_total_samples,
                    extract_u64,
                )?,
                min_samples_per_arm: extract_or(
                    min_samples_per_arm,
                    "min_samples_per_arm",
                    def.min_samples_per_arm,
                    extract_u64,
                )?,
                min_overall_pass_rate_bps: extract_or(
                    min_overall_pass_rate_bps,
                    "min_overall_pass_rate_bps",
                    def.min_overall_pass_rate_bps,
                    extract_u32,
                )?,
                min_weight: extract_or(min_weight, "min_weight", def.min_weight, extract_u32)?,
                max_weight: extract_or(max_weight, "max_weight", def.max_weight, extract_u32)?,
                max_step_delta: extract_or(
                    max_step_delta,
                    "max_step_delta",
                    def.max_step_delta,
                    extract_u32,
                )?,
                cost_penalty_per_micro_usd: extract_or(
                    cost_penalty_per_micro_usd,
                    "cost_penalty_per_micro_usd",
                    def.cost_penalty_per_micro_usd,
                    extract_i64,
                )?,
            },
        })
    }

    #[getter]
    fn min_total_samples(&self) -> u64 {
        self.inner.min_total_samples
    }

    #[getter]
    fn min_samples_per_arm(&self) -> u64 {
        self.inner.min_samples_per_arm
    }

    #[getter]
    fn min_overall_pass_rate_bps(&self) -> u32 {
        self.inner.min_overall_pass_rate_bps
    }

    #[getter]
    fn min_weight(&self) -> u32 {
        self.inner.min_weight
    }

    #[getter]
    fn max_weight(&self) -> u32 {
        self.inner.max_weight
    }

    #[getter]
    fn max_step_delta(&self) -> u32 {
        self.inner.max_step_delta
    }

    #[getter]
    fn cost_penalty_per_micro_usd(&self) -> i64 {
        self.inner.cost_penalty_per_micro_usd
    }

    fn __repr__(&self) -> String {
        format!(
            "OptimizerConfig(min_total_samples={}, min_overall_pass_rate_bps={}, min_weight={}, max_weight={})",
            self.inner.min_total_samples,
            self.inner.min_overall_pass_rate_bps,
            self.inner.min_weight,
            self.inner.max_weight
        )
    }
}

/// Episode paired with the exact eligible route set and routing seed evaluated by `loup`.
#[pyclass(frozen, module = "lupum.lupo")]
struct CohortObservation {
    episode: CoreEpisodeRecord,
    eligible_routes: BTreeSet<ValidatedName>,
    routing_seed: u64,
}

#[pymethods]
impl CohortObservation {
    #[new]
    fn new(
        episode: &EpisodeRecord,
        eligible_routes: &Bound<'_, PyAny>,
        routing_seed: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        let eligible_routes =
            parse_name_seq(eligible_routes, "eligible_routes", "route id strings")?
                .into_iter()
                .collect();
        Ok(Self {
            episode: episode.inner.clone(),
            eligible_routes,
            routing_seed: extract_u64(routing_seed, "routing_seed")?,
        })
    }

    #[getter]
    fn episode(&self) -> EpisodeRecord {
        self.episode.clone().into()
    }

    #[getter]
    fn eligible_routes(&self) -> Vec<&str> {
        self.eligible_routes
            .iter()
            .map(ValidatedName::as_str)
            .collect()
    }

    #[getter]
    fn routing_seed(&self) -> u64 {
        self.routing_seed
    }

    fn __repr__(&self) -> String {
        format!(
            "CohortObservation(episode_id={}, routing_seed={})",
            self.episode.episode_id.get(),
            self.routing_seed
        )
    }
}

/// Aggregated verified performance for one route arm.
#[pyclass(frozen, module = "lupum.lupo")]
struct RouteArmStats {
    inner: CoreRouteArmStats,
}

#[pymethods]
impl RouteArmStats {
    #[getter]
    fn route_id(&self) -> &str {
        self.inner.route_id.as_str()
    }

    #[getter]
    fn episodes(&self) -> u64 {
        self.inner.episodes
    }

    #[getter]
    fn verified_episodes(&self) -> u64 {
        self.inner.verified_episodes
    }

    #[getter]
    fn verified_passes(&self) -> u64 {
        self.inner.verified_passes
    }

    #[getter]
    fn mean_reward(&self) -> f64 {
        self.inner.mean_reward
    }

    #[getter]
    fn pass_rate_bps(&self) -> u32 {
        self.inner.pass_rate_bps
    }

    #[getter]
    fn total_cost_micro_usd(&self) -> u128 {
        self.inner.total_cost_micro_usd
    }

    #[getter]
    fn total_tokens(&self) -> u128 {
        self.inner.total_tokens
    }

    #[getter]
    fn lagrangian_score(&self) -> i64 {
        self.inner.lagrangian_score
    }

    fn __repr__(&self) -> String {
        format!(
            "RouteArmStats(route_id={:?}, episodes={}, pass_rate_bps={}, lagrangian_score={})",
            self.inner.route_id.as_str(),
            self.inner.episodes,
            self.inner.pass_rate_bps,
            self.inner.lagrangian_score
        )
    }
}

/// Proposed weight update for a single route arm.
#[pyclass(frozen, module = "lupum.lupo")]
struct RouteWeightDelta {
    inner: CoreRouteWeightDelta,
}

#[pymethods]
impl RouteWeightDelta {
    #[getter]
    fn route_id(&self) -> &str {
        self.inner.route_id.as_str()
    }

    #[getter]
    fn old_weight(&self) -> u32 {
        self.inner.old_weight
    }

    #[getter]
    fn new_weight(&self) -> u32 {
        self.inner.new_weight
    }

    fn __repr__(&self) -> String {
        format!(
            "RouteWeightDelta(route_id={:?}, {} -> {})",
            self.inner.route_id.as_str(),
            self.inner.old_weight,
            self.inner.new_weight
        )
    }
}

/// Auditable, sealed routing-policy update produced by `PolicyOptimizer`.
#[pyclass(frozen, module = "lupum.lupo")]
struct PolicyUpdateProposal {
    inner: CorePolicyUpdateProposal,
}

#[pymethods]
impl PolicyUpdateProposal {
    #[getter]
    fn base_version(&self) -> u64 {
        self.inner.base_version.get()
    }

    #[getter]
    fn next_version(&self) -> u64 {
        self.inner.next_version.get()
    }

    #[getter]
    fn episodes_analyzed(&self) -> u64 {
        self.inner.episodes_analyzed
    }

    #[getter]
    fn verified_episodes_analyzed(&self) -> u64 {
        self.inner.verified_episodes_analyzed
    }

    #[getter]
    fn overall_pass_rate_bps(&self) -> u32 {
        self.inner.overall_pass_rate_bps
    }

    #[getter]
    fn approved(&self) -> bool {
        matches!(self.inner.gate, PromotionGate::Approved)
    }

    #[getter]
    fn rejection_reason(&self) -> Option<String> {
        match self.inner.gate {
            PromotionGate::Approved => None,
            PromotionGate::Rejected(reason) => Some(rejection_reason_str(reason)),
        }
    }

    #[getter]
    fn arm_stats(&self) -> Vec<RouteArmStats> {
        self.inner
            .arm_stats
            .iter()
            .cloned()
            .map(|inner| RouteArmStats { inner })
            .collect()
    }

    #[getter]
    fn weight_deltas(&self) -> Vec<RouteWeightDelta> {
        self.inner
            .weight_deltas
            .iter()
            .cloned()
            .map(|inner| RouteWeightDelta { inner })
            .collect()
    }

    fn __repr__(&self) -> String {
        format!(
            "PolicyUpdateProposal(base_version={}, next_version={}, approved={})",
            self.inner.base_version.get(),
            self.inner.next_version.get(),
            self.approved()
        )
    }
}

/// Deterministic RLVR policy optimizer computing safety-gated route weight updates.
#[pyclass(frozen, module = "lupum.lupo")]
struct PolicyOptimizer {
    inner: CorePolicyOptimizer,
}

#[pymethods]
impl PolicyOptimizer {
    #[new]
    #[pyo3(signature = (config=None))]
    fn new(config: Option<&OptimizerConfig>) -> PyResult<Self> {
        let cfg = config.map(|c| c.inner).unwrap_or_default();
        let inner = CorePolicyOptimizer::new(cfg).map_err(value_err)?;
        Ok(Self { inner })
    }

    fn propose_update(
        &self,
        current_policy: &RoutingPolicy,
        episodes: &Bound<'_, PyAny>,
    ) -> PyResult<PolicyUpdateProposal> {
        let episodes = extract_class_seq(
            episodes,
            "episodes",
            "EpisodeRecord",
            |e: &EpisodeRecord| e.inner.clone(),
        )?;
        let proposal = self
            .inner
            .propose_update(&current_policy.inner, &episodes)
            .map_err(value_err)?;
        Ok(PolicyUpdateProposal { inner: proposal })
    }

    fn propose_update_with_cohorts(
        &self,
        current_policy: &RoutingPolicy,
        observations: &Bound<'_, PyAny>,
    ) -> PyResult<PolicyUpdateProposal> {
        // Holding the frozen instances lets the kernel borrow their episodes without copying.
        let observations =
            map_sequence(observations, "observations", "CohortObservation", |item| {
                Ok(item.cast::<CohortObservation>()?.clone())
            })?;
        let cohorts: Vec<CoreCohortObservation<'_>> = observations
            .iter()
            .map(|obs| {
                let obs = obs.get();
                CoreCohortObservation {
                    episode: &obs.episode,
                    eligible_routes: obs.eligible_routes.clone(),
                    routing_seed: obs.routing_seed,
                }
            })
            .collect();
        let proposal = self
            .inner
            .propose_update_with_cohorts(&current_policy.inner, &cohorts)
            .map_err(value_err)?;
        Ok(PolicyUpdateProposal { inner: proposal })
    }

    fn apply_proposal(
        &self,
        current_policy: &RoutingPolicy,
        proposal: &PolicyUpdateProposal,
    ) -> PyResult<RoutingPolicy> {
        let next = self
            .inner
            .apply_proposal(&current_policy.inner, &proposal.inner)
            .map_err(value_err)?;
        Ok(RoutingPolicy { inner: next })
    }

    fn __repr__(&self) -> &'static str {
        "PolicyOptimizer()"
    }
}

/// Populates `lupum._native.lupo`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<RolloutReward>()?;
    module.add_class::<RolloutAdvantage>()?;
    module.add_class::<GroupAdvantageReport>()?;
    module.add_function(wrap_pyfunction!(compute_group_advantages, module)?)?;
    module.add_class::<StageBounds>()?;
    module.add_class::<CutPlan>()?;
    module.add_function(wrap_pyfunction!(plan_rollout_cuts, module)?)?;
    module.add_function(wrap_pyfunction!(find_multiaxis_rollout_cuts, module)?)?;
    module.add_class::<OptimizerConfig>()?;
    module.add_class::<RouteTarget>()?;
    module.add_class::<RoutingPolicy>()?;
    module.add_class::<VerifierSignal>()?;
    module.add_class::<EpisodeRecord>()?;
    module.add_class::<CohortObservation>()?;
    module.add_class::<RouteArmStats>()?;
    module.add_class::<RouteWeightDelta>()?;
    module.add_class::<PolicyUpdateProposal>()?;
    module.add_class::<PolicyOptimizer>()?;
    Ok(())
}
