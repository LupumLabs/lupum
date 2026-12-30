"""Rust and Python write one JSON for equal values, and refuse any other text alike."""

import datetime
import json
import pathlib
import random

import pytest

import wolves
import wolves.gang
from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    Integrity,
    InvalidInput,
    PolicyGrant,
    Reach,
    Severity,
    ToolPolicy,
    lineage,
)
from wolves.assessment import Assessment, Finding, GatePolicy, Waiver
from wolves.date import DateWindow
from wolves.lineage import Lineage
from wolves.relay import Bounds, Relay, RelayClaim
from wolves.scope import LeaseTable, ScopeSet, WriteLease
from wolves.stack import ExceptionEntry, LicenseClass, OwnershipEntry, PackageEntry, StackLedger

# Shared with `tests/wire.rs`.
GOLDEN = (pathlib.Path(__file__).parents[2] / "tests" / "wire.golden").read_text().splitlines()
SIGNED = {
    "window": DateWindow(datetime.date(2026, 6, 1), datetime.date(2026, 6, 30)),
    "approver": "will",
}


def table(*leases):
    leased = LeaseTable()
    for lease in leases:
        leased.grant(lease)
    return leased


def grant(principal):
    return PolicyGrant(
        principal,
        capabilities=[Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
        max_egress_classification=DataClassification.INTERNAL,
        tool_policy=ToolPolicy.allow_only(["search", "read"], max_arg_bytes=1024),
        budget=BudgetCeiling(max_cost_micro_usd=1000, max_tokens=100, max_tool_calls=4),
    )


def claim():
    clearance = lineage.Clearance(
        DataClassification.INTERNAL, Integrity.UNTRUSTED, ["web"], Reach.EXTERNAL
    )

    def bounds(principal, floor):
        writes = ScopeSet(["engine", "docs"])
        return Bounds(grant(principal), writes=writes, clearance=clearance, floor=floor)

    read = Lineage(DataClassification.INTERNAL, Integrity.TRUSTED, ["mail"])
    lead = Relay.root(bounds("lead", read))
    relay = lead.delegate(lead.start_trail(), bounds("worker", Lineage.PRISTINE))
    return RelayClaim.from_json(relay.to_json())


LINT = Finding("clippy::all", Severity.HIGH, path="src/lib.rs", line=7)
REVIEW = Finding("review", Severity.LOW)
WAIVER = Waiver("clippy::all", scope="src", max_severity=Severity.HIGH, **SIGNED)
LEASE = WriteLease("ada", ScopeSet(["src", "docs"]))
PACKAGE = PackageEntry("wolves", LicenseClass.PERMISSIVE, ["serde"])
OWNER = OwnershipEntry("policy", "wolves")
VALUES = [
    grant("worker"),
    SIGNED["window"],
    ScopeSet(["src/lib.rs", "docs"]),
    LEASE,
    table(WriteLease("bea", ScopeSet(["py"])), LEASE),
    LINT,
    REVIEW,
    Assessment([REVIEW, LINT], complete=True),
    WAIVER,
    GatePolicy(tolerated=Severity.LOW, waivable=Severity.HIGH, waivers=[WAIVER]),
    PACKAGE,
    OWNER,
    ExceptionEntry.license("wolves", "serde", **SIGNED),
    ExceptionEntry.ownership("policy", "wolves", **SIGNED),
    StackLedger([PACKAGE], ownership=[OWNER]),
    Lineage(DataClassification.INTERNAL, Integrity.UNTRUSTED, ["web", "mail"]),
    Lineage(DataClassification.PUBLIC, Integrity.TRUSTED, None),
    lineage.Clearance(
        DataClassification.INTERNAL, Integrity.UNTRUSTED, ["web", "mail"], Reach.EXTERNAL
    ),
    lineage.Clearance.STRICTEST,
    claim(),
]
LINES = [(type(value), value.to_json()) for value in VALUES]
# The decoder of a grant is older than the others, and also reads a list in place of an object.
STRICT = [line for line in LINES if line[0] is not PolicyGrant]
# These are compared by what they write.
WITHOUT_EQUALITY = (LeaseTable, RelayClaim)


def refusal(read, text):
    with pytest.raises(InvalidInput) as refused:
        read(text)
    assert "proj" not in str(refused.value)
    return refused.value.code


def test_python_writes_what_rust_writes():
    assert [f"{cls.__name__} {text}" for cls, text in LINES] == GOLDEN
    modules = [wolves, *(getattr(wolves, name) for name in ("date", "lineage", "relay", "stack"))]
    modules += [wolves.assessment, wolves.gang, wolves.scope]
    readers = {
        value
        for module in modules
        for value in vars(module).values()
        if isinstance(value, type) and hasattr(value, "from_json")
    }
    assert readers == {cls for cls, _ in LINES}


@pytest.mark.parametrize("value", VALUES, ids=lambda value: type(value).__name__)
def test_a_value_reads_what_it_writes(value):
    text = value.to_json()
    for given in (text, text.encode(), json.dumps(json.loads(text), indent=2)):
        again = type(value).from_json(given)
        assert again.to_json() == text
        assert isinstance(value, WITHOUT_EQUALITY) or again == value


@pytest.mark.parametrize(("cls", "text"), STRICT, ids=lambda part: getattr(part, "__name__", ""))
def test_no_other_text_is_read(cls, text):
    read = cls.from_json
    for end in range(len(text)):
        assert refusal(read, text[:end]) == "malformed_json"
    for wrong in (f"{text}{text}", f"[{text}]", f"{text} sk-proj", '"sk-proj"', "null", "NaN"):
        assert refusal(read, wrong) == "malformed_json"
    assert refusal(read, text.replace('"', '"\u00e9', 1)) == "malformed_json"
    for wrong in (json.loads(text), bytearray(text.encode()), None):
        with pytest.raises(TypeError):
            read(wrong)

    value = json.loads(text)
    if isinstance(value, dict):
        assert refusal(read, json.dumps(list(value.values()))) == "malformed_json"
        assert refusal(read, json.dumps({**value, "sk-proj": 1})) == "malformed_json"
        for field in value.items():
            twice = f"{text[:-1]},{json.dumps(dict([field]))[1:]}"
            assert refusal(read, twice) == "malformed_json"


@pytest.mark.parametrize(("cls", "text"), LINES, ids=lambda part: getattr(part, "__name__", ""))
def test_damaged_text_is_refused_or_read_as_what_it_says(cls, text):
    numbers = random.Random(text)
    parts = ["", "null", "0", "-1", "1e9", '"', '"/"', "[]", "{}", ",", ":", "\\u0000", "\x00", "a"]
    read = 0
    for _ in range(1_000):
        start = numbers.randrange(len(text))
        damaged = text[:start] + numbers.choice(parts) + text[start + numbers.randrange(4) :]
        try:
            value = cls.from_json(damaged)
        except InvalidInput as refused:
            assert refused.code == "malformed_json"
            continue
        read += 1
        assert cls.from_json(value.to_json()).to_json() == value.to_json()
    assert read < 1_000


def fields(value, at=()):
    """The path to each field of each object within `value`."""
    if isinstance(value, dict):
        for name, inner in value.items():
            yield (*at, name)
            yield from fields(inner, (*at, name))
    elif isinstance(value, list):
        for index, inner in enumerate(value):
            yield from fields(inner, (*at, index))


def test_only_what_is_optional_may_be_left_out():
    optional = set()
    for cls, text in LINES:
        for path in fields(json.loads(text)):
            value = json.loads(text)
            *outer, name = path
            holder = value
            for key in outer:
                holder = holder[key]
            del holder[name]
            try:
                read = cls.from_json(json.dumps(value))
            except InvalidInput as refused:
                assert refused.code == "malformed_json"
                continue
            holder[name] = [] if name == "waivers" else None
            assert read.to_json() == cls.from_json(json.dumps(value)).to_json()
            optional.add((cls.__name__, name))
    ceilings = ("max_cost_micro_usd", "max_tokens", "max_tool_calls")
    assert optional == {
        *(("PolicyGrant", name) for name in ceilings),
        *(("RelayClaim", name) for name in ceilings),
        *((name, field) for name in ("Finding", "Assessment") for field in ("location", "line")),
        ("GatePolicy", "tolerated"),
        ("GatePolicy", "waivers"),
        # Not `waivable`, because this gate has waivers.
    }
    assert GatePolicy.from_json("{}") == GatePolicy()


def test_leases_that_could_not_be_granted_are_not_read():
    lease = '{"holder":"%s","scopes":["%s"]}'
    for leases in ([("ada", "src"), ("bea", "SRC/a")], [("ada", "src"), ("ada", "docs")]):
        text = f"[{','.join(lease % given for given in leases)}]"
        assert refusal(LeaseTable.from_json, text) == "malformed_json"


def test_the_largest_table_fits_its_json_limit():
    def crowded(holder):
        # The longest path has 1024 bytes, in segments of at most 255.
        start = f"{holder:0>4}" + "a" * 251 + ("/" + "b" * 255) * 2 + "/" + "c" * 251
        return ScopeSet(f"{start}/{index:0>4}" for index in range(64))

    full = table(*(WriteLease(f"{index:h>128}", crowded(index)) for index in range(256)))
    text = full.to_json()
    assert 16_000_000 < len(text) <= 17 * 1024 * 1024
    assert LeaseTable.from_json(text).to_json() == text


def test_text_is_read_up_to_its_limit():
    limits = {LeaseTable: 17 * 1024 * 1024}
    limits.update(dict.fromkeys((lineage.Clearance, Lineage, PolicyGrant, RelayClaim), 128 * 1024))
    for cls, text in LINES:
        longest = text.encode().ljust(limits.get(cls, 2 * 1024 * 1024))
        assert cls.from_json(longest).to_json() == text
        assert refusal(cls.from_json, longest + b" ") == "too_long"
