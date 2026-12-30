"""Grants hold what they were given, and only narrow."""

import copy
import itertools
import json

import pytest

from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    InvalidInput,
    PolicyGrant,
    ToolPolicy,
    WolvesError,
)

GRANT = PolicyGrant(
    "agent:lead",
    capabilities=[Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
    max_egress_classification=DataClassification.INTERNAL,
    tool_policy=ToolPolicy.allow_only(["search", "read"], max_arg_bytes=1024),
    budget=BudgetCeiling(max_cost_micro_usd=1000, max_tool_calls=4),
)
# What `serde_json` writes for the same grant in Rust.
GRANT_JSON = {
    "principal": "agent:lead",
    "capabilities": ["tool_invoke", "data_egress"],
    "max_egress_classification": "internal",
    "tool_policy": {
        "mode": {"mode": "allow_list", "tools": ["read", "search"]},
        "max_arg_bytes": 1024,
    },
    "budget": {"max_cost_micro_usd": 1000, "max_tokens": None, "max_tool_calls": 4},
}


def test_a_grant_holds_what_it_was_given():
    assert json.loads(GRANT.to_json()) == GRANT_JSON
    assert PolicyGrant.from_json(GRANT.to_json()) == GRANT
    assert PolicyGrant.from_json(GRANT.to_json().encode()) == GRANT
    assert GRANT.principal == "agent:lead"
    assert GRANT.capabilities == {Capability.TOOL_INVOKE, Capability.DATA_EGRESS}
    assert GRANT.tool_policy.tools == {"read", "search"}
    assert GRANT.budget.max_tokens is None
    assert repr(GRANT) == f"PolicyGrant({GRANT.to_json()})"
    assert copy.copy(GRANT) is copy.deepcopy(GRANT) is GRANT


def test_a_bare_grant_permits_nothing():
    grant = PolicyGrant("nobody")
    assert grant.capabilities == frozenset()
    assert grant.max_egress_classification == DataClassification.PUBLIC
    assert grant.tool_policy == ToolPolicy.deny_all()


EVERY = [
    Capability(name)
    for name in (
        "model_route",
        "tool_invoke",
        "data_egress",
        "storage_read",
        "storage_write",
        "policy_mutate",
        "agent_loop",
        "domain_plugin",
    )
]


def test_names_round_trip_and_order_is_that_of_sensitivity():
    assert len(set(EVERY)) == 8
    assert Capability("tool_invoke") is not None
    assert Capability("tool_invoke") == Capability.TOOL_INVOKE
    assert Capability.TOOL_INVOKE.value == "tool_invoke"
    names = ["public", "internal", "confidential", "restricted"]
    levels = [DataClassification(name) for name in names]
    assert sorted(reversed(levels)) == levels
    assert [level.value for level in levels] == names
    with pytest.raises(InvalidInput) as refused:
        Capability("sk-proj-abc")
    assert refused.value.code == "unknown_name"
    assert "sk-proj" not in str(refused.value)


def test_attenuation_is_the_meet_and_keeps_the_narrower_principal():
    worker = PolicyGrant(
        "agent:worker",
        capabilities=EVERY,
        max_egress_classification=DataClassification.RESTRICTED,
        tool_policy=ToolPolicy.deny_only(["search"], max_arg_bytes=2048),
        budget=BudgetCeiling(max_tokens=7),
    )
    both = GRANT.attenuate(worker)
    assert both.principal == "agent:worker"
    assert both.capabilities == GRANT.capabilities
    assert both.max_egress_classification == DataClassification.INTERNAL
    assert both.tool_policy == ToolPolicy.allow_only(["read"], max_arg_bytes=1024)
    assert both.budget == BudgetCeiling(max_cost_micro_usd=1000, max_tokens=7, max_tool_calls=4)


@pytest.mark.parametrize(
    ("build", "code"),
    [
        (lambda: PolicyGrant(""), "empty"),
        (lambda: PolicyGrant("a" * 129), "too_long"),
        (lambda: PolicyGrant("sk proj"), "invalid_character"),
        (lambda: PolicyGrant("\ud800"), "not_unicode"),
        (lambda: ToolPolicy.allow_only(["sk proj"]), "invalid_tool_name"),
        (lambda: ToolPolicy.allow_only([], max_arg_bytes=0), "out_of_range"),
        (lambda: ToolPolicy.allow_only(f"t{i}" for i in itertools.count()), "too_many"),
        (lambda: PolicyGrant("a", capabilities=itertools.repeat(Capability.AGENT_LOOP)), "too_many"),
        (lambda: BudgetCeiling(max_tool_calls=65536), "out_of_range"),
        (lambda: BudgetCeiling(max_tokens=-1), "out_of_range"),
        (lambda: BudgetCeiling(max_cost_micro_usd=1 << 200), "out_of_range"),
        (lambda: PolicyGrant.from_json("{"), "malformed_json"),
        (lambda: PolicyGrant.from_json(b"\xff"), "malformed_json"),
        (lambda: PolicyGrant.from_json('{"sk proj":1}'), "malformed_json"),
    ],
)
def test_refusals_have_a_code_and_do_not_quote(build, code):
    with pytest.raises(InvalidInput) as refused:
        build()
    assert refused.value.code == code
    assert isinstance(refused.value, WolvesError) and isinstance(refused.value, ValueError)
    assert "proj" not in str(refused.value)


def test_an_iterable_is_read_to_one_past_its_limit():
    names = iter([f"t{index}" for index in range(300)])
    assert len(ToolPolicy.allow_only(itertools.islice(names, 256)).tools) == 256
    names = iter(range(300))
    with pytest.raises(InvalidInput) as refused:
        ToolPolicy.deny_only(f"t{index}" for index in names)
    assert refused.value.code == "too_many"
    assert next(names) == 257


def test_a_long_name_is_refused_before_it_is_kept():
    asked = []

    def names():
        for _ in range(256):
            asked.append(1)
            yield "n" * 1_000_000

    with pytest.raises(InvalidInput) as refused:
        ToolPolicy.allow_only(names())
    assert refused.value.code == "too_long" and len(asked) == 1


@pytest.mark.parametrize(
    "call",
    [
        PolicyGrant,
        Capability,
        DataClassification,
        lambda name: ToolPolicy.allow_only([name]),
        lambda name: ToolPolicy.deny_only([name]),
    ],
)
def test_long_text_is_refused_before_it_is_encoded(not_encoded, call):
    assert not_encoded(call) == "too_long"
    # The size of a text shows whether it was encoded.
    with pytest.raises(AssertionError):
        not_encoded(call, characters=8)


@pytest.mark.parametrize("name", ["", "n" * 129, "n" * 128 + "\u00e9", "\u00e9" * 128, "a b"])
def test_no_policy_allows_what_is_not_a_name(not_encoded, name):
    for policy in (ToolPolicy.deny_all(), ToolPolicy.allow_only(["a"]), ToolPolicy.deny_only(["a"])):
        assert not policy.is_tool_allowed(name)
        assert not_encoded(policy.is_tool_allowed) is False
    assert ToolPolicy.deny_only([]).is_tool_allowed("n" * 128)


@pytest.mark.parametrize("kind", [str, str.encode])
def test_json_is_measured_before_it_is_parsed(kind):
    text = GRANT.to_json().ljust(131072)
    assert PolicyGrant.from_json(kind(text)) == GRANT
    for longer in (text + " ", text + "}"):
        with pytest.raises(InvalidInput) as refused:
            PolicyGrant.from_json(kind(longer))
        assert refused.value.code == "too_long"


def test_json_text_that_is_not_ascii_is_refused_before_it_is_encoded(not_encoded):
    # Within the limit in characters, and past it in bytes.
    for characters in (1, 65537, 131072):
        assert not_encoded(PolicyGrant.from_json, characters) == "malformed_json"
    assert not_encoded(PolicyGrant.from_json, 131073) == "too_long"
    with pytest.raises(InvalidInput) as refused:
        PolicyGrant.from_json("\ud800")
    assert refused.value.code == "malformed_json"


def test_no_argument_names_a_stranger(stranger, unnamed):
    policy = ToolPolicy.deny_all()
    unnamed(PolicyGrant, "a", capabilities=[stranger])
    unnamed(PolicyGrant, "a", tool_policy=stranger)
    unnamed(PolicyGrant, "a", budget=stranger)
    unnamed(PolicyGrant, "a", max_egress_classification=stranger)
    unnamed(ToolPolicy.allow_only, ["a"], max_arg_bytes=stranger)
    unnamed(policy.attenuate, stranger)
    unnamed(policy.is_tool_allowed, stranger)
    unnamed(PolicyGrant("a").attenuate, stranger)


def test_every_grant_is_accepted_as_json():
    names = [f"{index:x<128}" for index in range(256)]
    long = PolicyGrant("p" * 128, capabilities=EVERY, tool_policy=ToolPolicy.deny_only(names))
    short = PolicyGrant("p", capabilities=EVERY, tool_policy=ToolPolicy.allow_only(names))
    empty = PolicyGrant("p" * 128, capabilities=EVERY, tool_policy=ToolPolicy.deny_only([]))
    for grant in (long, short, long.attenuate(long), short.attenuate(empty), empty.attenuate(long)):
        assert len(grant.tool_policy.tools) == 256
        assert PolicyGrant.from_json(grant.to_json()) == grant


def test_no_policy_has_more_tools_than_its_limit():
    some = ToolPolicy.deny_only(f"a{index}" for index in range(200))
    others = ToolPolicy.deny_only(f"b{index}" for index in range(57))
    decoded = json.loads(PolicyGrant("p", tool_policy=some).to_json())
    decoded["tool_policy"]["mode"]["tools"] += others.tools
    for build in (
        lambda: some.attenuate(others),
        lambda: PolicyGrant("p", tool_policy=some).attenuate(PolicyGrant("q", tool_policy=others)),
        lambda: PolicyGrant.from_json(json.dumps(decoded)),
    ):
        with pytest.raises(InvalidInput) as refused:
            build()
        assert refused.value.code == "too_many"
    # In JSON, repeats are bounded by its size and count once, as in Rust.
    decoded["tool_policy"]["mode"]["tools"] = ["read"] * 10_000
    assert PolicyGrant.from_json(json.dumps(decoded)).tool_policy.tools == {"read"}
    fewer = ToolPolicy.deny_only(sorted(others.tools)[1:])
    assert len(some.attenuate(fewer).tools) == 256


@pytest.mark.parametrize(
    ("build", "least", "most"),
    [
        (lambda n: ToolPolicy.allow_only([], max_arg_bytes=n), 1, 1024 * 1024),
        (lambda n: ToolPolicy.deny_only([], max_arg_bytes=n), 1, 1024 * 1024),
        (lambda n: BudgetCeiling(max_tool_calls=n), 0, 2**16 - 1),
        (lambda n: BudgetCeiling(max_tokens=n), 0, 2**32 - 1),
        (lambda n: BudgetCeiling(max_cost_micro_usd=n), 0, 2**64 - 1),
    ],
)
def test_a_refused_number_is_told_the_range(ranged, build, least, most):
    ranged(build, least, most)


def test_a_refused_number_is_not_quoted():
    for build in (
        lambda: ToolPolicy.allow_only([], max_arg_bytes=1234567890),
        lambda: BudgetCeiling(max_tool_calls=1234567890),
    ):
        with pytest.raises(InvalidInput) as refused:
            build()
        assert refused.value.code == "out_of_range" and "1234567890" not in str(refused.value)


class Text(str):
    pass


@pytest.mark.parametrize(
    "build",
    [
        lambda: PolicyGrant(Text("a")),
        lambda: PolicyGrant(b"a"),
        lambda: ToolPolicy.allow_only("read"),
        lambda: ToolPolicy.allow_only(1),
        lambda: ToolPolicy.allow_only(["a"], 5),
        lambda: PolicyGrant("a", capabilities=["tool_invoke"]),
        lambda: BudgetCeiling(max_tokens=True),
        lambda: BudgetCeiling(max_tokens=1.0),
        lambda: PolicyGrant("a", max_egress_classification="public"),
        lambda: PolicyGrant("a", budget=None),
        lambda: PolicyGrant.from_json({}),
        lambda: DataClassification.PUBLIC < 1,
    ],
)
def test_a_wrong_type_is_a_type_error(build):
    with pytest.raises(TypeError):
        build()


def test_an_error_while_iterating_is_the_callers_own():
    def tools():
        yield "read"
        raise KeyError("mine")

    with pytest.raises(KeyError, match="mine"):
        ToolPolicy.allow_only(tools())


def test_an_error_of_an_iterable_is_the_callers_own():
    class Mine(TypeError):
        pass

    class Tools:
        def __iter__(self):
            raise Mine("mine")

    with pytest.raises(Mine, match="mine"):
        ToolPolicy.allow_only(Tools())

    class Old:
        def __getitem__(self, index):
            return ["read", "write"][index]

    assert ToolPolicy.allow_only(Old()).tools == {"read", "write"}


def test_the_defaults_of_a_grant():
    grant = PolicyGrant("a")
    assert grant.capabilities == frozenset()
    assert grant.tool_policy == ToolPolicy.deny_all()
    assert grant.max_egress_classification == DataClassification.PUBLIC
    assert grant.budget == BudgetCeiling()
    assert (grant.budget.max_cost_micro_usd, grant.budget.max_tokens) == (None, None)
    assert grant.budget.max_tool_calls is None


def test_only_a_classification_has_an_order():
    with pytest.raises(TypeError):
        Capability.TOOL_INVOKE < Capability.DATA_EGRESS
    with pytest.raises(TypeError):
        GRANT < GRANT


def test_grants_leave_nothing_behind(steady):
    tools = ["read"]

    def work():
        ToolPolicy.allow_only(tools).tools
        PolicyGrant.from_json(GRANT.to_json()).attenuate(GRANT)
        with pytest.raises(InvalidInput):
            PolicyGrant("a b")

    steady(work, GRANT, tools, tools[0])
