"""Shared domain classes are single type objects that flow across every submodule."""

import pytest

import lupum
from lupum import _native, loopem, loup, lupo


def test_shared_classes_are_identical_across_submodules() -> None:
    assert loup.RouteTarget is lupo.RouteTarget is loopem.RouteTarget is lupum.RouteInfo
    assert loup.RoutingPolicy is lupo.RoutingPolicy is loopem.RoutingPolicy
    assert loup.VerifierSignal is lupo.VerifierSignal is loopem.VerifierSignal
    assert loup.VerifierSignal is lupum.VerifierResult
    assert loup.EpisodeRecord is lupo.EpisodeRecord is loopem.EpisodeRecord
    assert loup.EpisodeRecord is lupum.EpisodeRecord
    assert loup.LeaseToken is loopem.LeaseToken
    for cls in (loup.RouteTarget, loup.RoutingPolicy, loup.VerifierSignal, loup.EpisodeRecord):
        assert cls.__module__ == "lupum.loup"


def test_native_submodules_are_importable_by_qualified_name() -> None:
    from lupum._native.lupo import PolicyOptimizer

    assert PolicyOptimizer is lupo.PolicyOptimizer
    for name in ("loup", "lupe", "lupo", "loopem", "lupi"):
        module = getattr(_native, name)
        assert module.__name__ == f"lupum._native.{name}"
        assert getattr(lupum, name).__all__


def test_gateway_values_feed_lupo_optimizer() -> None:
    gw = lupum.Gateway.local_defaults()
    for i in range(4):
        gw.execute_message(
            session_id=3,
            request_id=i,
            messages=[("user", f"step {i}")],
            route_hint="local-fast" if i < 2 else "local-deep",
            task_group="shared",
        )
    metrics = gw.metrics()
    policy = lupo.RoutingPolicy(metrics.policy_version, metrics.routes)
    episodes = gw.list_episodes(limit=10)
    assert all(isinstance(ep, lupo.EpisodeRecord) for ep in episodes)

    proposal = lupo.PolicyOptimizer().propose_update(policy, episodes)
    assert proposal.episodes_analyzed == 4

    cohort = lupo.CohortObservation(episodes[0], ["local-fast", "local-deep"], routing_seed=0)
    assert cohort.episode.episode_id == episodes[0].episode_id


def test_gateway_episode_settles_loopem_turn() -> None:
    gw = lupum.Gateway.local_defaults()
    metrics = gw.metrics()
    policy = loopem.RoutingPolicy(metrics.policy_version, metrics.routes)

    alloc = loopem.SessionRequestAllocator(partition=metrics.partition)
    lease = loopem.LeaseToken(epoch=1, generation=1, holder=21, expires_at=1_000)
    kernel = alloc.start_kernel(loopem.AutopilotConfig(), 21, 0, 0, lease, "prove lemma")

    cmd = kernel.next_command(current_epoch=1, active_lease=lease, now_tick=1)
    assert cmd.kind == "dispatch_turn"
    assert cmd.request_id is not None and cmd.messages is not None
    selection = kernel.reserve_turn_route(policy)

    outcome = gw.execute_message(
        session_id=21,
        request_id=cmd.request_id,
        messages=cmd.messages,
        route_hint=selection.route_id,
        max_output_tokens=selection.max_output_tokens,
    )
    kernel.observe_episode(outcome.episode)
    assert kernel.episode_ids == [outcome.episode.episode_id]


def test_episode_types_are_rejected_across_unrelated_classes() -> None:
    policy = loup.RoutingPolicy(1, [loup.RouteTarget("fast", "mock", "fast-v1", 4096)])
    with pytest.raises(TypeError):
        lupo.PolicyOptimizer().propose_update(policy, [loup.VerifierSignal("v", True, 1)])  # type: ignore[list-item]
    with pytest.raises(TypeError):
        loup.RoutingPolicy(1, "fast")  # type: ignore[arg-type]
