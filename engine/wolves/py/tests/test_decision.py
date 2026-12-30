"""A decision lists every violation, and none of them holds untrusted text."""

import json

import pytest

from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    PolicyDecision,
    PolicyGrant,
    PolicyRequest,
    ToolPolicy,
    evaluate_policy,
)

GRANT = PolicyGrant(
    "agent:lead",
    capabilities=[Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
    max_egress_classification=DataClassification.INTERNAL,
    tool_policy=ToolPolicy.allow_only(["search", "read"], max_arg_bytes=1024),
    budget=BudgetCeiling(max_cost_micro_usd=1000, max_tool_calls=4),
)


def request(**changes):
    given = dict(
        required_capabilities=[Capability.TOOL_INVOKE],
        data_classification=DataClassification.INTERNAL,
        is_external_egress=False,
        tool_name="read",
        tool_arg_bytes=10,
        tool_call_count=1,
    )
    return PolicyRequest(**{**given, **changes})


def test_a_decision_lists_every_violation_and_has_no_truth_value():
    allowed = evaluate_policy(GRANT, request())
    assert allowed.is_allowed and allowed.violations == ()
    assert json.loads(allowed.to_json()) == {"decision": "allow"}

    secret = "sk-proj-abc"
    denied = evaluate_policy(
        GRANT,
        request(
            data_classification=DataClassification.CONFIDENTIAL,
            is_external_egress=True,
            tool_name=secret,
            tool_arg_bytes=1025,
            tool_call_count=5,
        ),
    )
    assert not denied.is_allowed
    assert [violation.kind for violation in denied.violations] == [
        "classification_exceeds_egress_ceiling",
        "confidential_egress_requires_masking",
        "tool_denied",
        "tool_args_too_large",
        "tool_call_limit_exceeded",
    ]
    assert json.loads(denied.violations[3].to_json()) == {
        "kind": "tool_args_too_large",
        "actual_bytes": 1025,
        "max_bytes": 1024,
    }
    assert str(denied.violations[2]) == "requested tool is denied by policy"
    assert secret not in repr(denied) + "".join(map(str, denied.violations))
    assert secret not in repr(request(tool_name=secret))
    for decision in (allowed, denied):
        with pytest.raises(TypeError, match="is_allowed"):
            bool(decision)


def test_a_bare_grant_permits_nothing():
    for name in ("model_route", "tool_invoke", "data_egress", "storage_write", "policy_mutate"):
        needs = PolicyRequest([Capability(name)], DataClassification.PUBLIC, False)
        assert not evaluate_policy(PolicyGrant("nobody"), needs).is_allowed


def test_without_a_ceiling_only_public_data_leaves():
    grant = PolicyGrant("a", capabilities=[Capability.DATA_EGRESS])
    for level, leaves in ((DataClassification.PUBLIC, True), (DataClassification.INTERNAL, False)):
        out = PolicyRequest([Capability.DATA_EGRESS], level, is_external_egress=True)
        assert evaluate_policy(grant, out).is_allowed == leaves


def test_a_request_holds_what_it_was_given():
    asked = request(sensitive_masking_active=True, estimated_tokens=9)
    assert asked == request(sensitive_masking_active=True, estimated_tokens=9) != request()
    assert asked.required_capabilities == {Capability.TOOL_INVOKE}
    assert (asked.tool_name, asked.tool_arg_bytes, asked.tool_call_count) == ("read", 10, 1)
    assert (asked.estimated_tokens, asked.estimated_cost_micro_usd) == (9, None)
    # It keeps the name and does not copy it, because untrusted text may be long.
    name = "n" * 1_000_000
    assert request(tool_name=name).tool_name is name
    assert request(tool_name=name) != request() != request(tool_name=None)
    assert request() != "read"


def test_a_long_tool_name_is_denied_and_not_encoded(not_encoded):
    def ask(name):
        denied = evaluate_policy(GRANT, request(tool_name=name))
        return [violation.kind for violation in denied.violations]

    assert not_encoded(ask) == ask("n" * 129) == ask("not a name") == ask("") == ["tool_denied"]
    assert not_encoded(lambda name: request(tool_name=name) == request(tool_name=name + "a")) is False
    assert ask("read") == [] and ask(None) == ["tool_name_missing"]


def test_no_argument_names_a_stranger(stranger, unnamed):
    unnamed(evaluate_policy, GRANT, stranger)
    unnamed(request, tool_name=stranger)
    unnamed(request, tool_call_count=stranger)


def test_a_ceiling_on_spending_needs_an_estimate():
    grant = PolicyGrant(
        "a",
        capabilities=[Capability.MODEL_ROUTE],
        budget=BudgetCeiling(max_cost_micro_usd=10, max_tokens=5),
    )

    def kinds(**estimates):
        asked = PolicyRequest(
            [Capability.MODEL_ROUTE], DataClassification.PUBLIC, False, **estimates
        )
        return [violation.kind for violation in evaluate_policy(grant, asked).violations]

    assert kinds(estimated_cost_micro_usd=10, estimated_tokens=5) == []
    assert kinds(estimated_cost_micro_usd=11, estimated_tokens=6) == [
        "cost_ceiling_exceeded",
        "token_ceiling_exceeded",
    ]
    assert kinds() == ["missing_cost_estimate", "missing_token_estimate"]


def test_what_a_request_describes_needs_its_capability():
    for described, needed in (
        ({"is_external_egress": True}, "data_egress"),
        ({"tool_name": "read"}, "tool_invoke"),
        ({"tool_name": "read", "tool_arg_bytes": 1}, "tool_invoke"),
        ({"tool_name": "read", "tool_call_count": 1}, "tool_invoke"),
    ):
        fields = {"is_external_egress": False, **described}
        asked = PolicyRequest([], DataClassification.PUBLIC, **fields)
        tools = ToolPolicy.allow_only(["read"])
        [violation] = evaluate_policy(PolicyGrant("a", tool_policy=tools), asked).violations
        assert json.loads(violation.to_json()) == {
            "kind": "missing_capabilities",
            "missing": [needed],
        }


def test_a_request_is_checked(ranged):
    ranged(lambda count: request(tool_call_count=count), 1, 2**32 - 1)
    ranged(lambda tokens: request(estimated_tokens=tokens), 0, 2**32 - 1)
    for changes in (
        {"is_external_egress": 1},
        {"is_external_egress": None},
        {"required_capabilities": ["tool_invoke"]},
        {"tool_name": b"read"},
    ):
        with pytest.raises(TypeError):
            request(**changes)
    with pytest.raises(TypeError):
        evaluate_policy(GRANT, None)
    with pytest.raises(TypeError):
        PolicyDecision()


def test_decisions_leave_nothing_behind(steady):
    asked = request(tool_name="rm")
    steady(lambda: evaluate_policy(GRANT, asked).violations, GRANT, asked)
