import pytest

from lupum import loup


def test_dual_lane_credits_non_starvation_and_atomic_consume() -> None:
    credits = loup.DualLaneCredits(control=2, data=3)
    assert credits.control == 2
    assert credits.data == 3

    credits.consume("data", 3)
    assert credits.data == 0
    assert credits.control == 2

    with pytest.raises(ValueError, match="Data"):
        credits.consume("data", 1)

    # Multi-unit consume fails atomically without partial deduction.
    with pytest.raises(ValueError, match="Control"):
        credits.consume("control", 3)
    assert credits.control == 2

    credits.consume("control")
    assert credits.control == 1
    credits.grant("control", 100)
    assert credits.control == 2

    with pytest.raises(ValueError):
        loup.DualLaneCredits(control=0, data=4)


def test_hysteresis_watermarks_band_invariants() -> None:
    wm = loup.HysteresisWatermarks(low_lag=4, high_lag=12)
    assert wm.low_lag == 4
    assert wm.high_lag == 12
    assert wm.transition("live_push", 11) == "live_push"
    assert wm.transition("live_push", 12) == "cold_replay"
    assert wm.transition("cold_replay", 5) == "cold_replay"
    assert wm.transition("cold_replay", 4) == "live_push"

    with pytest.raises(ValueError):
        loup.HysteresisWatermarks(low_lag=10, high_lag=10)
    with pytest.raises(ValueError):
        wm.transition("bogus", 0)  # type: ignore[arg-type]


def test_lease_token_validity() -> None:
    lease = loup.LeaseToken(epoch=3, generation=1, holder=42, expires_at=100)
    assert lease.epoch == 3
    assert lease.generation == 1
    assert lease.holder == 42
    assert lease.expires_at == 100
    assert lease.is_valid_at(3, 99) is True
    assert lease.is_valid_at(3, 100) is False
    assert lease.is_valid_at(4, 10) is False


def test_routing_policy_selection_and_token_bound() -> None:
    fast = loup.RouteTarget(
        route_id="fast",
        provider="mock",
        model="fast-v1",
        max_context_tokens=4096,
        cost_in_micro_usd_per_1k=100,
        cost_out_micro_usd_per_1k=200,
        weight=3,
    )
    deep = loup.RouteTarget(
        route_id="deep",
        provider="mock",
        model="deep-v1",
        max_context_tokens=32768,
        cost_in_micro_usd_per_1k=1000,
        cost_out_micro_usd_per_1k=2000,
        weight=1,
    )
    policy = loup.RoutingPolicy(version=7, targets=[fast, deep])
    messages = [("user", "prove lemma foo")]
    bound = loup.RoutingPolicy.byte_level_token_upper_bound(messages)
    assert bound == 16 + len("prove lemma foo") + 16

    decision = policy.select(
        session_id=1,
        request_id=2,
        messages=messages,
        max_output_tokens=256,
        prompt_tokens_upper_bound=bound,
        routing_seed=11,
        task_group="lean-proofs",
    )
    assert decision.policy_version == 7
    assert decision.primary.route_id in {"fast", "deep"}
    assert len(decision.fallbacks) == 1
    assert decision.estimated_cost_micro_usd == decision.primary.estimate_cost_micro_usd(
        bound, 256
    )

    hinted = policy.select(
        session_id=1,
        request_id=3,
        messages=messages,
        max_output_tokens=256,
        prompt_tokens_upper_bound=bound,
        route_hint="deep-v1",
    )
    assert hinted.primary.route_id == "deep"
    assert hinted.fallbacks == []


def test_episode_record_and_verifier_clamping() -> None:
    v1 = loup.VerifierSignal("lean-check", True, 25_000, cost_work=3, detail="ok")
    v2 = loup.VerifierSignal("lint", True, 5_000, cost_work=1)
    assert v1.score_bps == 10_000
    assert v2.score_bps == 5_000

    ep = loup.EpisodeRecord(
        episode_id=10,
        partition=0,
        log_offset=5,
        session_id=1,
        request_id=2,
        policy_version=1,
        route_id="fast",
        provider="mock",
        model="fast-v1",
        content="qed",
        prompt_tokens=40,
        completion_tokens=10,
        cost_micro_usd=500,
        verifiers=[v1, v2],
        task_group="proofs",
    )
    assert ep.all_verifiers_passed is True
    assert ep.mean_score_bps == 7500
    assert ep.total_tokens == 50
    assert ep.provider == "mock"
    assert ep.model == "fast-v1"
    assert [v.detail for v in ep.verifiers] == ["ok", ""]


def test_boundary_validation_rejects_bool_as_int_and_bad_names() -> None:
    with pytest.raises(TypeError):
        loup.DualLaneCredits(control=True, data=1)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        loup.VerifierSignal("check", 1, 5000)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        loup.RouteTarget("bad name!", "mock", "m1", 1024)
    with pytest.raises(TypeError):
        loup.RoutingPolicy.byte_level_token_upper_bound("not-a-sequence-of-pairs")  # type: ignore[arg-type]
