"""A ledger is what the caller declares, and an audit lists what is wrong with it."""

import datetime
import itertools
import json

import pytest

from wolves import InvalidInput, Severity
from wolves.assessment import GatePolicy, Outcome
from wolves.date import DateWindow
from wolves.stack import (
    ExceptionEntry,
    LicenseClass,
    OwnershipEntry,
    PackageEntry,
    StackLedger,
    render_brief,
)

L = LicenseClass


def day(number):
    return datetime.date(2026, 6, number)


def excused(first, last):
    return {"window": DateWindow(day(first), day(last)), "approver": "will"}


# The ledger and the brief of the Rust tests.
TROUBLED = StackLedger(
    [
        PackageEntry("app", L.PERMISSIVE, ["core", "gpl", "agpl", "gone"]),
        PackageEntry("core", L.PERMISSIVE, ["util"]),
        PackageEntry("util", L.PERMISSIVE, ["core"]),
        PackageEntry("gpl", L.STRONG_COPYLEFT, ["vendored"]),
        PackageEntry("agpl", L.NETWORK_COPYLEFT, ["gpl", "agpl"]),
        PackageEntry("vendored", L.UNKNOWN, ["agpl"]),
    ],
    ownership=[
        OwnershipEntry("auth", "core"),
        OwnershipEntry("auth", "util"),
        OwnershipEntry("search", "app"),
        OwnershipEntry("search", "missing"),
    ],
    exceptions=[
        ExceptionEntry.license("app", "agpl", **excused(10, 20)),
        ExceptionEntry.ownership("auth", "util", **excused(10, 12)),
    ],
)
BRIEF = """\
stack on 2026-06-12
findings: 7
- P1 stack.contested-domain at search (2 owners)
- P1 stack.dependency-cycle at agpl (packages: 3)
- P1 stack.dependency-cycle at core (packages: 2)
- P1 stack.incompatible-license at app/gpl (permissive on strong_copyleft)
- P1 stack.undeclared-dependency at app/gone
- P1 stack.undeclared-owner at search/missing
- P2 stack.unknown-license at vendored
exceptions: 2 in force, 0 not
- ownership auth/util until 2026-06-12 by will
- license app/agpl until 2026-06-20 by will
owners: 4
- auth: core
- auth: util
- search: app
- search: missing
packages: 6
- agpl: network_copyleft, dependencies: 2
- app: permissive, dependencies: 4
- core: permissive, dependencies: 1
- gpl: strong_copyleft, dependencies: 1
- util: permissive, dependencies: 1
- vendored: unknown, dependencies: 1
"""


def test_the_brief_is_the_one_that_rust_renders():
    assert render_brief(TROUBLED, day(12)) == BRIEF
    assert "exceptions: 1 in force, 1 not\n" in render_brief(TROUBLED, day(13))


def test_an_audit_lists_and_a_gate_judges():
    findings = TROUBLED.audit(day(12))
    assert [f"- {finding}" for finding in findings] == [
        line for line in BRIEF.splitlines() if " stack." in line
    ]
    assert [finding.severity for finding in findings][-1] == Severity.MEDIUM
    expired = TROUBLED.audit(day(30))

    def contested(found):
        return {f.to_finding().path for f in found if f.kind == "contested_domain"}

    assert (contested(findings), contested(expired)) == ({"search"}, {"auth", "search"})
    edge = next(finding for finding in expired if str(finding.to_finding().path) == "app/agpl")
    assert json.loads(edge.to_json()) == {
        "kind": "incompatible_license",
        "dependent": "app",
        "dependency": "agpl",
        "licenses": ["permissive", "network_copyleft"],
    }
    assert edge.rule == edge.to_finding().rule == "stack.incompatible-license"

    assessment = TROUBLED.assess(day(12))
    assert assessment.complete
    assert set(assessment.findings) == {finding.to_finding() for finding in findings}
    assert GatePolicy().evaluate(assessment, day(12)).outcome == Outcome.BLOCK
    unknown = StackLedger([PackageEntry("a", L.UNKNOWN)]).assess(day(1))
    assert GatePolicy(tolerated=Severity.MEDIUM).evaluate(unknown, day(1)).passes
    assert not GatePolicy(tolerated=Severity.LOW).evaluate(unknown, day(1)).passes


def test_licenses_follow_one_table():
    known = [L.PERMISSIVE, L.WEAK_COPYLEFT, L.STRONG_COPYLEFT, L.NETWORK_COPYLEFT]
    for (i, a), (j, b) in itertools.product(enumerate(known), repeat=2):
        assert a.may_depend_on(b) == (i >= j)
    assert L.PROPRIETARY.may_depend_on(L.PROPRIETARY) and L.PROPRIETARY.may_depend_on(L.PERMISSIVE)
    for license in (*known, L.PROPRIETARY, L.UNKNOWN):
        assert not license.may_depend_on(L.UNKNOWN) and not L.UNKNOWN.may_depend_on(license)


def test_ledgers_do_not_depend_on_order_and_round_trip():
    again = StackLedger(
        reversed(TROUBLED.packages),
        ownership=TROUBLED.ownership[::-1] * 2,
        exceptions=TROUBLED.exceptions[::-1] * 2,
    )
    assert again == TROUBLED and render_brief(again, day(12)) == BRIEF
    assert StackLedger.from_json(TROUBLED.to_json()) == TROUBLED
    entry = TROUBLED.exceptions[-1]
    assert {(e.kind, e.subject) for e in TROUBLED.exceptions} == {
        ("license", ("app", "agpl")),
        ("ownership", ("auth", "util")),
    }
    assert entry.approver == "will" and entry.window.first == day(10)
    assert TROUBLED.packages[1].dependencies == ("agpl", "core", "gone", "gpl")


def test_a_ledger_is_not_read_past_its_limit_on_dependencies():
    full = [f"d{index}" for index in range(512)]

    def packages(count):
        for index in range(count):
            yield PackageEntry(f"p{index}", L.PERMISSIVE, full)

    def watched():
        yield from packages(17)
        pytest.fail("read past the limit")

    assert len(StackLedger(packages(16)).packages) == 16
    with pytest.raises(InvalidInput) as refused:
        StackLedger(watched())
    assert refused.value.code == "too_many"
    # Repeats in one entry count once, as they do in the kernel.
    again, last = (PackageEntry(name, L.PERMISSIVE, ["d0"] * 512) for name in ("again", "last"))
    assert len(StackLedger([*packages(15), again, last]).packages) == 17


def test_an_audit_that_is_too_long_passes_no_gate():
    def ledger(packages):
        gone = [f"gone{index}" for index in range(128)]
        return StackLedger(
            PackageEntry(f"p{index}", L.PERMISSIVE, gone) for index in range(packages)
        )

    anything = GatePolicy(tolerated=Severity.CRITICAL)
    for packages, complete in ((8, True), (9, False)):
        declared = ledger(packages)
        assert len(declared.audit(day(1))) == packages * 128
        assessment = declared.assess(day(1))
        assert (len(assessment.findings), assessment.complete) == (1024, complete)
        assert anything.evaluate(assessment, day(1)).passes == complete


def test_the_largest_ledger_fits_a_brief():
    names = [f"@scope/{'p' * 100}{index}" for index in range(512)]
    ledger = StackLedger(
        [PackageEntry(name, L.UNKNOWN) for name in names],
        ownership=[OwnershipEntry(f"d{index}", name) for index, name in enumerate(names)],
    )
    brief = render_brief(ledger, day(1))
    assert brief.isascii() and len(brief) <= 4096
    assert "findings: 512\n" in brief and "packages: 512\n" in brief


@pytest.mark.parametrize(
    ("build", "code"),
    [
        (lambda: PackageEntry("", L.PERMISSIVE), "invalid_package_name"),
        (lambda: PackageEntry("sk proj", L.PERMISSIVE), "invalid_package_name"),
        (lambda: PackageEntry("a/b", L.PERMISSIVE), "invalid_package_name"),
        (lambda: PackageEntry("a", L.PERMISSIVE, ["../proj"]), "invalid_package_name"),
        (lambda: PackageEntry("a", L.PERMISSIVE, itertools.repeat("b")), "too_many"),
        (lambda: OwnershipEntry("@a/b", "a"), "invalid_domain"),
        (lambda: StackLedger([PackageEntry("a", L.PERMISSIVE)] * 2), "duplicate_package"),
        (lambda: StackLedger(itertools.repeat(PackageEntry("a", L.PERMISSIVE))), "too_many"),
        (
            lambda: StackLedger([], ownership=itertools.repeat(OwnershipEntry("d", "a"))),
            "too_many",
        ),
        (lambda: LicenseClass("MIT"), "unknown_name"),
        (lambda: StackLedger.from_json('{"packages":["sk-proj"]}'), "malformed_json"),
    ],
)
def test_refusals_have_a_code_and_do_not_quote(build, code):
    with pytest.raises(InvalidInput) as refused:
        build()
    assert refused.value.code == code and "proj" not in str(refused.value)


def test_a_wrong_type_is_a_type_error():
    for build in (
        lambda: PackageEntry("a", "permissive"),
        lambda: PackageEntry("a", L.PERMISSIVE, "b"),
        lambda: StackLedger(),
        lambda: StackLedger(["a"]),
        lambda: ExceptionEntry(),
        lambda: ExceptionEntry.license("a", "b", window=(day(1), day(2)), approver="will"),
        lambda: TROUBLED.audit("2026-06-12"),
        lambda: render_brief(TROUBLED, datetime.datetime(2026, 6, 12)),
    ):
        with pytest.raises(TypeError):
            build()


def test_long_text_is_refused_before_it_is_encoded(not_encoded):
    for call in (
        lambda text: PackageEntry(text, L.PERMISSIVE),
        lambda text: PackageEntry("a", L.PERMISSIVE, [text]),
        lambda text: OwnershipEntry(text, "a"),
        lambda text: OwnershipEntry("a", text),
        L,
        StackLedger.from_json,
    ):
        assert not_encoded(call) == "too_long"


def test_no_argument_names_a_stranger(stranger, unnamed):
    unnamed(StackLedger, [stranger])
    unnamed(StackLedger, [], ownership=[stranger])
    unnamed(StackLedger, [], exceptions=[stranger])
    unnamed(StackLedger([]).assess, stranger)
    unnamed(render_brief, StackLedger([]), stranger)


def test_ledgers_leave_nothing_behind(steady):
    today = day(12)

    def work():
        TROUBLED.audit(today)
        TROUBLED.assess(today)
        render_brief(TROUBLED, today)
        StackLedger.from_json(TROUBLED.to_json())

    steady(work, TROUBLED, today)


def test_the_largest_ledger_fits_its_json_limit():
    names = [f"{index:p<128}" for index in range(512)]
    window = DateWindow(day(1), day(2))
    ledger = StackLedger(
        [
            PackageEntry(name, L.NETWORK_COPYLEFT, names if index < 16 else ())
            for index, name in enumerate(names)
        ],
        ownership=[OwnershipEntry(f"{index:d<64}", name) for index, name in enumerate(names)],
        exceptions=[
            ExceptionEntry.license(name, name, window=window, approver="a" * 128)
            for name in names[:256]
        ],
    )
    assert StackLedger.from_json(ledger.to_json()) == ledger
    with pytest.raises(InvalidInput) as refused:
        StackLedger.from_json(b" " * (2 * 1024 * 1024 + 1))
    assert refused.value.code == "too_long"
