import pytest

from lupum import loopem


def make_policy() -> loopem.RoutingPolicy:
    return loopem.RoutingPolicy(
        version=1,
        targets=[
            loopem.RouteTarget(
                route_id="fast",
                provider="mock",
                model="fast-v1",
                max_context_tokens=4096,
                cost_in_micro_usd_per_1k=100,
                cost_out_micro_usd_per_1k=200,
                weight=1,
            )
        ],
    )


def test_full_autopilot_lifecycle_with_allocator_and_billing_reconciliation() -> None:
    alloc = loopem.SessionRequestAllocator(partition=0)
    lease = loopem.LeaseToken(epoch=1, generation=1, holder=7, expires_at=100)
    cfg = loopem.AutopilotConfig(
        max_turns=3,
        max_total_tokens=4000,
        max_total_cost_micro_usd=100_000,
        max_consecutive_failures=2,
        max_output_tokens_per_turn=256,
    )

    kernel = alloc.start_kernel(
        cfg,
        session_id=7,
        first_request_id=0,
        run_start_offset=10,
        lease=lease,
        goal="prove theorem x",
    )
    assert alloc.has_active_reservation(7) is True
    assert kernel.state == "ready"
    assert kernel.is_terminal is False

    # Concurrent reservation on the same session must fail.
    with pytest.raises(ValueError, match="active request-id reservation"):
        alloc.start_kernel(cfg, 7, 10, 10, lease, "overlapping")

    cmd = kernel.next_command(current_epoch=1, active_lease=lease, now_tick=10)
    assert cmd.kind == "dispatch_turn"
    assert cmd.request_id == 0
    assert cmd.messages is not None and len(cmd.messages) == 2

    sel = kernel.reserve_turn_route(make_policy())
    assert sel.route_id == "fast"
    assert sel.max_output_tokens > 0

    # Settle passing episode with estimated spend -> pauses in awaiting_billing_settlement.
    ep = loopem.EpisodeRecord(
        episode_id=101,
        partition=0,
        log_offset=10,
        session_id=7,
        request_id=0,
        policy_version=1,
        route_id="fast",
        provider="mock",
        model="fast-v1",
        content="qed",
        prompt_tokens=60,
        completion_tokens=20,
        cost_micro_usd=500,
        verifiers=[loopem.VerifierSignal("lean", True, 10_000)],
    )
    pending = kernel.observe_episode(ep, spend_basis="estimated")
    assert pending is not None
    assert pending.kind == "billing_settlement_pending"
    assert pending.pending_attempts == 1
    assert kernel.state == "awaiting_billing_settlement"
    assert kernel.is_billing_settled is False

    # Cannot release allocator reservation while billing is unsettled.
    with pytest.raises(ValueError):
        alloc.release_kernel(kernel)

    # Reconcile measured spend -> transitions to completed and unlocks allocator.
    next_state = kernel.reconcile_spend(0, 7, 0, measured_tokens=80, measured_cost_micro_usd=450)
    assert next_state == "completed"
    assert kernel.is_terminal is True
    assert kernel.is_billing_settled is True
    assert kernel.spend_status.kind == "measured"
    assert kernel.spend_status.tokens == 80
    assert kernel.spend_status.cost_micro_usd == 450
    assert kernel.episode_ids == [101]

    alloc.release_kernel(kernel)
    assert alloc.has_active_reservation(7) is False


def test_lease_expiry_and_indeterminate_spend_reconciliation() -> None:
    alloc = loopem.SessionRequestAllocator(partition=2)
    lease = loopem.LeaseToken(epoch=3, generation=1, holder=9, expires_at=50)
    cfg = loopem.AutopilotConfig(max_turns=2, max_total_tokens=2000)

    k1 = alloc.start_kernel(cfg, 9, 0, 0, lease, "check expiry")
    halted = k1.next_command(current_epoch=3, active_lease=lease, now_tick=50)
    assert halted.kind == "halt"
    assert halted.halt_reason is not None and halted.halt_reason.startswith("lease_expired")
    assert k1.is_terminal is True
    alloc.release_kernel(k1)

    # Indeterminate dispatch failure blocks release until spend is reconciled.
    k2 = alloc.start_kernel(cfg, 9, 2, 0, lease, "timeout test")
    cmd = k2.next_command(current_epoch=3, active_lease=lease, now_tick=10)
    assert cmd.kind == "dispatch_turn"
    assert cmd.request_id == 2
    halt2 = k2.observe_dispatch_failure(2, 9, 2, "indeterminate_spend")
    assert halt2 is not None and halt2.kind == "halt"
    assert k2.spend_status.kind == "unresolved"
    assert k2.spend_status.unresolved_request_id == 2
    assert k2.is_billing_settled is False
    with pytest.raises(ValueError):
        alloc.release_kernel(k2)

    k2.reconcile_spend(2, 9, 2, measured_tokens=100, measured_cost_micro_usd=300)
    assert k2.is_billing_settled is True
    assert k2.spend_status.kind == "measured"
    alloc.release_kernel(k2)


def test_direct_kernel_instantiation_blocked_and_bool_rejected() -> None:
    with pytest.raises(TypeError):
        loopem.AutopilotKernel()  # type: ignore[call-arg]
    with pytest.raises(TypeError):
        loopem.SessionRequestAllocator(True)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        loopem.SessionRequestAllocator(0).start_kernel(
            loopem.AutopilotConfig(),
            1,
            0,
            0,
            loopem.LeaseToken(1, 1, 1, 10),
            "   ",
        )
