import pytest

from lupum import lupo


def test_group_advantages_are_order_independent_and_exact() -> None:
    r1 = lupo.RolloutReward(1, 10_000)
    r2 = lupo.RolloutReward(2, 0)
    r3 = lupo.RolloutReward(3, -10_000)

    rep_a = lupo.compute_group_advantages("lean", [r1, r2, r3])
    rep_b = lupo.compute_group_advantages("lean", [r3, r1, r2])

    assert rep_a.total_bps == 0
    assert rep_a.mean_reward == 0.0
    assert rep_a.sum_bounds == (0.0, 0.0)
    assert rep_a.exact_sq_dev_numerator == rep_b.exact_sq_dev_numerator
    assert [a.episode_id for a in rep_a.advantages] == [1, 2, 3]
    assert [a.centered_advantage for a in rep_a.advantages] == [
        a.centered_advantage for a in rep_b.advantages
    ]


def test_scalar_and_multiaxis_cut_planners() -> None:
    stages = [
        lupo.StageBounds(2, 10),
        lupo.StageBounds(2, 10),
        lupo.StageBounds(2, 10),
    ]
    legal = [True, True, True, True]
    plan = lupo.plan_rollout_cuts(stages, legal, max_blocks=3)
    assert plan is not None
    assert plan.peak == 14
    assert plan.cuts == [0, 1, 2, 3]

    axis2 = [
        lupo.StageBounds(1, 5),
        lupo.StageBounds(1, 5),
        lupo.StageBounds(1, 5),
    ]
    cuts = lupo.find_multiaxis_rollout_cuts(
        [stages, axis2], legal, budgets=[14, 7], max_blocks=3
    )
    assert cuts == [0, 1, 2, 3]

    assert (
        lupo.find_multiaxis_rollout_cuts(
            [stages, axis2], legal, budgets=[5, 7], max_blocks=3
        )
        is None
    )


def make_episode(
    episode_id: int, route_id: str, cost_micro_usd: int, score_bps: int
) -> lupo.EpisodeRecord:
    return lupo.EpisodeRecord(
        episode_id=episode_id,
        partition=0,
        log_offset=episode_id,
        session_id=1,
        request_id=episode_id,
        policy_version=1,
        route_id=route_id,
        provider="mock",
        model="model",
        content="",
        prompt_tokens=0,
        completion_tokens=0,
        cost_micro_usd=cost_micro_usd,
        verifiers=[lupo.VerifierSignal("v", True, score_bps)],
    )


def test_policy_optimizer_cohort_replay_and_sealed_apply() -> None:
    fast = lupo.RouteTarget("fast", "mock", "fast-v1", 4096, weight=5)
    slow = lupo.RouteTarget("slow", "mock", "slow-v1", 4096, weight=5)
    policy = lupo.RoutingPolicy(1, [fast, slow])

    # Seeds 0..4 route to "fast" (slot < 5), seeds 5..9 route to "slow" (5 <= slot < 10).
    obs = []
    for i in range(4):
        ep = make_episode(i + 1, "fast", cost_micro_usd=100, score_bps=10_000)
        obs.append(lupo.CohortObservation(ep, ["fast", "slow"], routing_seed=i))
    for i in range(4):
        ep = make_episode(10 + i, "slow", cost_micro_usd=5000, score_bps=2_000)
        obs.append(lupo.CohortObservation(ep, ["fast", "slow"], routing_seed=5 + i))

    opt = lupo.PolicyOptimizer(
        lupo.OptimizerConfig(
            min_total_samples=4,
            min_samples_per_arm=2,
            min_overall_pass_rate_bps=5000,
            min_weight=1,
            max_weight=100,
            max_step_delta=5,
            cost_penalty_per_micro_usd=1,
        )
    )

    # Without cohorts, multi-route policy withholds fail-closed.
    uncohorted = opt.propose_update(policy, [o.episode for o in obs])
    assert uncohorted.approved is False
    assert uncohorted.rejection_reason == "missing_eligibility_evidence"
    with pytest.raises(ValueError, match="unapproved"):
        opt.apply_proposal(policy, uncohorted)

    # With exact cohorts, proposal is approved and promoted cleanly.
    proposal = opt.propose_update_with_cohorts(policy, obs)
    assert proposal.approved is True
    assert proposal.rejection_reason is None
    assert proposal.base_version == 1
    assert proposal.next_version == 2

    promoted = opt.apply_proposal(policy, proposal)
    assert promoted.version == 2
    weights = {t.route_id: t.weight for t in promoted.targets}
    assert weights["fast"] > 5
    assert weights["slow"] < 5

    # Stale policy version is rejected by the proposal seal.
    with pytest.raises(ValueError):
        opt.apply_proposal(promoted, proposal)


def test_boundary_validation_rejects_invalid_inputs() -> None:
    with pytest.raises(ValueError):
        lupo.StageBounds(10, 5)
    with pytest.raises(TypeError):
        lupo.RolloutReward(True, 100)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lupo.PolicyOptimizer(lupo.OptimizerConfig(min_weight=0))
    with pytest.raises(ValueError):
        lupo.PolicyOptimizer(lupo.OptimizerConfig(cost_penalty_per_micro_usd=-1))
