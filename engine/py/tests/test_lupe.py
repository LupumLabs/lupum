import pytest

from lupum import lupe


def test_executor_admits_bills_and_completes_plan() -> None:
    s0 = lupe.ExecutionStep.model_turn(
        session_id=1,
        request_id=1,
        messages=[("user", "solve")],
        max_output_tokens=128,
        read_words=8,
        route_hint="fast",
    )
    s1 = lupe.ExecutionStep.tool_call("cargo-check", "{}", read_words=10, peak_work=20)
    s2 = lupe.ExecutionStep.verify_check("lean-check", read_words=4)

    exec_kernel = lupe.LupeExecutor([s0, s1, s2], lupe.WorkBudget(50, 10, 10))
    assert exec_kernel.remaining_steps == 3
    assert exec_kernel.plan_signature.delta == (8 + 2) + (10 + 2) + (4 + 1)
    assert exec_kernel.plan_signature.peak >= exec_kernel.plan_signature.delta

    out0 = exec_kernel.admit_next()
    assert out0.kind == "ready"
    assert out0.step_index == 0
    assert out0.step is not None and out0.step.kind == "model_turn"
    assert exec_kernel.remaining_steps == 2

    # Second admission while step 0 is in flight must fail.
    with pytest.raises(ValueError, match="in flight"):
        exec_kernel.admit_next()

    r0 = exec_kernel.complete_step(0, "certified", summary="draft ok")
    assert r0.step_index == 0
    assert r0.verdict_kind == "certified"
    assert r0.verdict_detail is None

    out1 = exec_kernel.admit_next()
    assert out1.kind == "ready"
    assert out1.step_index == 1
    exec_kernel.complete_step(1, "refuted", detail="type error", summary="failed check")

    out2 = exec_kernel.admit_next()
    assert out2.kind == "ready"
    assert out2.step_index == 2
    exec_kernel.complete_step(2, "certified", summary="verified")

    done = exec_kernel.admit_next()
    assert done.kind == "finished"
    assert len(exec_kernel.receipts) == 3
    assert exec_kernel.usage.read_words == 22
    assert exec_kernel.usage.rounds == 3
    assert exec_kernel.usage.actions == 2


def test_pre_commit_budget_peak_and_cancellation_gates() -> None:
    step_a = lupe.ExecutionStep.tool_call("check", "{}", read_words=10, peak_work=12)
    step_b = lupe.ExecutionStep.tool_call("check", "{}", read_words=10, peak_work=12)
    exec_budget = lupe.LupeExecutor([step_a, step_b], lupe.WorkBudget(15, 10, 10))

    assert exec_budget.admit_next().kind == "ready"
    exec_budget.complete_step(0, "certified")

    refused = exec_budget.admit_next()
    assert refused.kind == "budget_refused"
    assert refused.exceeded_resource == "read_words"
    assert refused.exceeded_requested == 10
    assert refused.exceeded_remaining == 5

    # Peak work refusal before billing.
    peak_step = lupe.ExecutionStep.tool_call("heavy", "{}", read_words=5, peak_work=100)
    exec_peak = lupe.LupeExecutor([peak_step], lupe.WorkBudget(10, 10, 10))
    peak_refused = exec_peak.admit_next()
    assert peak_refused.kind == "peak_work_refused"
    assert peak_refused.required_peak == 100
    assert peak_refused.remaining_total_work == 30
    assert exec_peak.usage.read_words == 0

    # Cancellation halts before billing.
    exec_cancel = lupe.LupeExecutor([peak_step], lupe.WorkBudget.unbounded())
    cancelled = exec_cancel.admit_next(cancelled=True)
    assert cancelled.kind == "cancelled"
    assert cancelled.usage.read_words == 0


def test_boundary_validation_errors() -> None:
    with pytest.raises(ValueError):
        lupe.LupeExecutor([], lupe.WorkBudget.unbounded())
    with pytest.raises(TypeError):
        lupe.WorkBudget(True, 1, 1)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        lupe.LupeExecutor(
            [lupe.ExecutionStep.verify_check("v", 1)],
            lupe.WorkBudget.unbounded(),
        ).admit_next(cancelled=1)  # type: ignore[arg-type]
