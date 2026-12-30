"""Bounds narrow from hop to hop, and what a peer claims is checked against its parent."""

import contextlib
import json

import pytest

import wolves

from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    FlowDenied,
    Integrity,
    InvalidInput,
    PolicyGrant,
    Reach,
    ToolPolicy,
    WolvesError,
)
from wolves.lineage import Clearance, Lineage, Trail
from wolves.relay import Bounds, Relay, RelayClaim, RelayRefused
from wolves.scope import LeaseTable, ScopeSet

SINK = Clearance(DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, [], Reach.EXTERNAL)
PAGE = Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"])


def bounds(principal, *, writes=("src",), clearance=SINK, floor=Lineage.PRISTINE, **grant):
    given = {
        "capabilities": [Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
        "max_egress_classification": DataClassification.INTERNAL,
        "tool_policy": ToolPolicy.allow_only(["read", "search"], max_arg_bytes=1024),
        "budget": BudgetCeiling(max_tool_calls=8),
        **grant,
    }
    return Bounds(
        PolicyGrant(principal, **given),
        writes=ScopeSet(writes),
        clearance=clearance,
        floor=floor,
    )


LEAD = Relay.root(bounds("agent:lead"))
WORKER = bounds(
    "agent:worker",
    writes=["src/a", "docs"],
    tool_policy=ToolPolicy.allow_only(["read", "write"], max_arg_bytes=4096),
    budget=BudgetCeiling(max_tokens=100),
)


def test_delegation_is_the_meet_and_carries_what_was_read():
    trail = LEAD.start_trail()
    trail.raise_(PAGE)
    relay = LEAD.delegate(trail, WORKER)
    assert (LEAD.issuer, relay.issuer, relay.bounds.principal) == (
        "agent:lead",
        "agent:lead",
        "agent:worker",
    )
    assert relay.bounds.is_within(LEAD.bounds) and relay.bounds.is_within(WORKER)
    assert relay.bounds.grant.tool_policy == ToolPolicy.allow_only(["read"], max_arg_bytes=1024)
    assert relay.bounds.grant.budget == BudgetCeiling(max_tokens=100, max_tool_calls=8)
    assert relay.bounds.writes.scopes == ("src/a",)
    # The worker starts from what the lead has read, however often it is passed on.
    assert relay.bounds.floor == PAGE and relay.start_trail().current == PAGE
    again = relay.delegate(relay.start_trail(), bounds("agent:third"))
    assert again.bounds.floor == PAGE and again.bounds.is_within(relay.bounds)

    table = LeaseTable()
    table.grant(relay.bounds.write_lease())
    assert table.permits("agent:worker", "src/a/x") and not table.permits("agent:worker", "docs/x")


WIDER = {
    "capabilities": {"capabilities": [Capability.MODEL_ROUTE]},
    "egress": {"max_egress_classification": DataClassification.CONFIDENTIAL},
    "tools": {"tool_policy": ToolPolicy.allow_only(["read", "rm"], max_arg_bytes=1024)},
    "budget": {"budget": BudgetCeiling()},
    "writes": {"writes": ["src", "docs"]},
    "clearance": {
        "clearance": Clearance(
            DataClassification.RESTRICTED, Integrity.UNTRUSTED, [], Reach.LOCAL
        )
    },
}


@pytest.mark.parametrize("axis", WIDER)
def test_each_axis_is_compared_and_a_forged_claim_names_it(axis):
    wide = bounds("agent:worker", **WIDER[axis])
    assert wide.excess_over(LEAD.bounds) == (axis,) and not wide.is_within(LEAD.bounds)
    forged = {"issuer": "agent:lead", "bounds": json.loads(wide.to_json())}
    assert forged == json.loads(Relay.root(wide).to_json()) | {"issuer": "agent:lead"}
    claim = RelayClaim.from_json(json.dumps(forged))
    with pytest.raises(RelayRefused) as refused:
        claim.admit(LEAD, LEAD.start_trail())
    error = refused.value
    assert isinstance(error, WolvesError) and not isinstance(error, ValueError)
    assert (error.code, error.axes) == ("exceeds_parent", (axis,))


def test_an_honest_claim_becomes_the_same_relay():
    trail = LEAD.start_trail()
    relay = LEAD.delegate(trail, WORKER)
    sent = relay.to_json()
    for text in (sent, sent.encode()):
        claim = RelayClaim.from_json(text)
        assert (claim.issuer, claim.principal) == ("agent:lead", "agent:worker")
        assert claim.admit(LEAD, trail) == relay
        assert claim.to_json() == sent
    assert repr(claim) == "RelayClaim(issuer=agent:lead, principal=agent:worker)"
    assert not hasattr(claim, "bounds")
    # Whatever is read is a claim. Neither a relay nor bounds can be had without a parent.
    assert not hasattr(Relay, "from_json") and not hasattr(Bounds, "from_json")
    assert json.loads(sent)["bounds"] == json.loads(relay.bounds.to_json())
    assert repr(relay) == "Relay(issuer=agent:lead, principal=agent:worker)"
    assert repr(relay.bounds) == "Bounds(principal=agent:worker)"
    # What `serde_json` writes for the same value in Rust.
    assert json.loads(sent) == {
        "issuer": "agent:lead",
        "bounds": {
            "grant": {
                "principal": "agent:worker",
                "capabilities": ["tool_invoke", "data_egress"],
                "max_egress_classification": "internal",
                "tool_policy": {
                    "mode": {"mode": "allow_list", "tools": ["read"]},
                    "max_arg_bytes": 1024,
                },
                "budget": {"max_cost_micro_usd": None, "max_tokens": 100, "max_tool_calls": 8},
            },
            "writes": ["src/a"],
            "clearance": {
                "max_confidentiality": "confidential",
                "min_integrity": "untrusted",
                "barred_sources": [],
                "reach": "external",
            },
            "floor": {"confidentiality": "public", "integrity": "trusted", "sources": []},
        },
    }


def claimed(floor=(), barred=()):
    clearance = Clearance(
        DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, barred, Reach.EXTERNAL
    )
    read = Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, floor)
    request = bounds("agent:worker", clearance=clearance, floor=read)
    return RelayClaim.from_json(LEAD.delegate(LEAD.start_trail(), request).to_json())


def test_a_claim_names_its_sources():
    trail = LEAD.start_trail()
    relay = claimed(["mail", "web"], ["drive"]).admit(LEAD, trail)
    assert relay.bounds.floor.sources == ("mail", "web")
    assert relay.bounds.clearance.barred_sources == ("drive",)
    stranger = Relay.root(bounds("agent:other"))
    with pytest.raises(RelayRefused) as refused:
        claimed(["web"]).admit(stranger, trail)
    assert (refused.value.code, refused.value.axes) == ("wrong_issuer", ())

    # What the delegator barred is refused here as well, and nothing else is.
    for source, is_barred in (("drive", True), ("web", False)):
        written = Lineage(DataClassification.PUBLIC, Integrity.TRUSTED, [source])
        with pytest.raises(FlowDenied) if is_barred else contextlib.nullcontext():
            relay.bounds.clearance.admit(written)


def test_a_host_passes_on_what_it_was_told():
    claim = claimed(["mail", "web"], ["drive", "web"])
    relay = claim.admit(LEAD, LEAD.start_trail())
    assert relay.to_json() == claim.to_json()
    # Every source is that, and not none.
    relay = claimed(None, None).admit(LEAD, LEAD.start_trail())
    assert relay.bounds.floor.sources is relay.bounds.clearance.barred_sources is None
    assert json.loads(relay.to_json())["bounds"]["floor"]["sources"] is None


def test_numbers_of_an_older_relay_are_refused_and_never_misread():
    text = claimed(["web"], ["drive"]).to_json()
    for name in ("web", "drive"):
        with pytest.raises(InvalidInput) as refused:
            RelayClaim.from_json(text.replace(f'"{name}"', "1"))
        assert refused.value.code == "malformed_json"


def test_more_sources_than_bounds_name_are_every_source():
    names = [f"s{number:03}" for number in range(128)]
    relay = claimed(names[:127], names[:127]).admit(LEAD, LEAD.start_trail())
    assert len(relay.bounds.floor.sources) == len(relay.bounds.clearance.barred_sources) == 127
    # What has been read rises, and a list that the host wrote is refused.
    assert claimed(names).admit(LEAD, LEAD.start_trail()).bounds.floor.sources is None
    with pytest.raises(InvalidInput, match="^more than 127 barred sources$") as refused:
        claimed(barred=names)
    assert refused.value.code == "too_many"
    # Both together bar one too many.
    lead = Relay.root(relay.bounds)
    strict = Clearance(
        DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, names[127:], Reach.EXTERNAL
    )
    worker = lead.delegate(lead.start_trail(), bounds("agent:third", clearance=strict))
    assert worker.bounds.clearance.barred_sources is None and worker.bounds.is_within(lead.bounds)


def test_each_trail_starts_at_the_floor():
    """A second one knows nothing of what the first has read, so a session keeps the one that it has."""
    first = LEAD.start_trail()
    first.raise_(PAGE)
    assert LEAD.start_trail().current == LEAD.bounds.floor != first.current
    assert LEAD.start_trail() is not first and not hasattr(LEAD, "trail")


def test_a_floor_that_was_left_out_is_put_back():
    trail = LEAD.start_trail()
    stale = RelayClaim.from_json(LEAD.delegate(trail, WORKER).to_json())
    trail.raise_(PAGE)
    assert stale.admit(LEAD, trail).bounds.floor == PAGE


@pytest.mark.parametrize(
    ("text", "code"),
    [
        ("", "malformed_json"),
        ("[]", "malformed_json"),
        ('{"issuer":"sk-proj-1"}', "malformed_json"),
        (b"\xff\xfe", "malformed_json"),
        ("[" * 100_000, "malformed_json"),
        (" " * (128 * 1024 + 1), "too_long"),
        (b" " * (128 * 1024 + 1), "too_long"),
    ],
)
def test_hostile_claims_are_refused_without_their_text(text, code):
    with pytest.raises(InvalidInput) as refused:
        RelayClaim.from_json(text)
    assert refused.value.code == code
    assert "sk-proj" not in str(refused.value)


def test_no_argument_names_a_stranger(stranger, unnamed):
    trail = LEAD.start_trail()
    claim = claimed()
    unnamed(LEAD.delegate, stranger, WORKER)
    unnamed(LEAD.delegate, trail, stranger)
    unnamed(claim.admit, stranger, trail)
    unnamed(claim.admit, LEAD, stranger)
    unnamed(bounds, "agent:worker", clearance=stranger)
    unnamed(bounds, "agent:worker", floor=stranger)


def test_what_goes_by_numbers_is_refused():
    """The names of these types are those of the crate root too, so the error says which ones it wants."""
    root = wolves.Clearance(DataClassification.PUBLIC, Integrity.TRUSTED, [], Reach.LOCAL)
    trail = wolves.Trail(wolves.Spoor.PRISTINE)
    for name, call in (
        ("Clearance", lambda: bounds("agent:worker", clearance=root)),
        ("Lineage", lambda: bounds("agent:worker", floor=wolves.Spoor.PRISTINE)),
        ("Trail", lambda: LEAD.delegate(trail, WORKER)),
        ("Trail", lambda: claimed().admit(LEAD, trail)),
    ):
        with pytest.raises(TypeError, match=rf"^expected a wolves\.lineage\.{name}\b"):
            call()


def test_bounds_are_limited():
    names = [f"tool{index}" for index in range(200)]
    left = bounds("a", tool_policy=ToolPolicy.deny_only(names))
    right = bounds("b", tool_policy=ToolPolicy.deny_only(name + "x" for name in names))
    for build in (lambda: left.attenuate(right), lambda: Relay.root(left).delegate(Trail(PAGE), right)):
        with pytest.raises(InvalidInput) as refused:
            build()
        assert refused.value.code == "too_many"
    with pytest.raises(TypeError):
        Relay(left)
    with pytest.raises(TypeError):
        RelayClaim()
    with pytest.raises(TypeError):
        LEAD.delegate(Lineage.PRISTINE, WORKER)


def test_claims_leave_nothing_behind(steady):
    trail = LEAD.start_trail()
    text = claimed(["s1"]).to_json()
    stranger = Relay.root(bounds("agent:other"))

    def work():
        claim = RelayClaim.from_json(text)
        claim.admit(LEAD, trail).to_json()
        with pytest.raises(RelayRefused):
            claim.admit(stranger, trail)

    steady(work, LEAD, trail, text)
