"""A gate passes only what is complete and tolerated, or waived by name, place, and day."""

import datetime
import itertools
import json
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

import wolves
from wolves import InvalidInput, Severity
from wolves.assessment import Assessment, Finding, GatePolicy, Outcome, Verdict, Waiver
from wolves.date import DateWindow


def day(number):
    return datetime.date(2026, 6, number)


WINDOW = DateWindow(day(2), day(5))
LINT = Finding("lint.unused", Severity.LOW, path="src/a.py", line=3)
RACE = Finding("race.lease", Severity.HIGH, path="src/lease.py")
WAIVER = Waiver(
    "race.lease", scope="src", max_severity=Severity.HIGH, window=WINDOW, approver="will"
)


def test_findings_have_one_order_and_one_form():
    assessment = Assessment([LINT, RACE, LINT], complete=True)
    assert assessment.findings == (RACE, LINT)
    assert Assessment.from_json(assessment.to_json()) == assessment
    # What `serde_json` writes for the same value in Rust.
    assert json.loads(assessment.to_json()) == {
        "completion": "complete",
        "findings": [
            {
                "rule": "race.lease",
                "severity": "high",
                "location": {"path": "src/lease.py", "line": None},
            },
            {
                "rule": "lint.unused",
                "severity": "low",
                "location": {"path": "src/a.py", "line": 3},
            },
        ],
    }
    assert str(LINT) == "note lint.unused at src/a.py:3"
    assert (LINT.path, LINT.line, RACE.line) == ("src/a.py", 3, None)
    assert Finding("a", Severity.LOW).path is None


def test_a_gate_fails_closed():
    strict = GatePolicy()
    assert strict.evaluate(Assessment([], complete=True), day(1)).outcome == Outcome.PASS
    halted = strict.evaluate(Assessment([], complete=False), day(1))
    assert halted.outcome == Outcome.BLOCK and not halted.passes and halted.blocking == ()
    everything = GatePolicy(tolerated=Severity.CRITICAL)
    assert everything.evaluate(Assessment([RACE], complete=True), day(1)).passes
    assert not everything.evaluate(Assessment([RACE], complete=False), day(1)).passes


def test_a_waiver_holds_for_its_days_place_and_severity():
    gate = GatePolicy(tolerated=Severity.LOW, waivable=Severity.HIGH, waivers=[WAIVER])
    assessment = Assessment([LINT, RACE], complete=True)
    for number in range(1, 8):
        verdict = gate.evaluate(assessment, day(number))
        assert verdict.passes == (2 <= number <= 5) == WINDOW.contains(day(number))
        assert verdict.outcome == (Outcome.PASS_WITH_WAIVERS if verdict.passes else Outcome.BLOCK)
        assert (verdict.waived, verdict.blocking) == ((1, ()) if verdict.passes else (0, (RACE,)))
    assert WAIVER.covers(RACE, day(3)) and not WAIVER.covers(LINT, day(3))
    worse = Finding("race.lease", Severity.CRITICAL, path="src/lease.py")
    outside = Finding("race.lease", Severity.HIGH, path="srcs/lease.py")
    nowhere = Finding("race.lease", Severity.HIGH)
    for finding in (worse, outside, nowhere):
        assert not WAIVER.covers(finding, day(3))
    capped = GatePolicy(waivable=Severity.MEDIUM, waivers=[WAIVER])
    assert not capped.evaluate(Assessment([RACE], complete=True), day(3)).passes
    assert GatePolicy.from_json(gate.to_json()) == gate
    assert json.loads(gate.to_json())["waivers"] == [
        {
            "rule": "race.lease",
            "scope": "src",
            "max_severity": "high",
            "window": {"first": "2026-06-02", "last": "2026-06-05"},
            "approver": "will",
        }
    ]


def test_neither_a_verdict_nor_an_outcome_is_a_truth_value():
    for complete, tolerated in itertools.product([True, False], [None, Severity.CRITICAL]):
        gate = GatePolicy(tolerated=tolerated)
        verdict = gate.evaluate(Assessment([RACE], complete=complete), day(1))
        assert json.loads(verdict.to_json())["outcome"] == verdict.outcome.value
        with pytest.raises(TypeError, match="use passes"):
            bool(verdict)
        with pytest.raises(TypeError, match="compare it"):
            bool(verdict.outcome)
    with pytest.raises(TypeError):
        Verdict()


def test_severities_have_priorities():
    levels = [Severity(name) for name in ("low", "medium", "high", "critical")]
    assert [level.priority for level in levels] == ["note", "P2", "P1", "P0"]
    assert [Severity.from_priority(level.priority) for level in levels] == levels == sorted(levels)
    with pytest.raises(InvalidInput):
        Severity.from_priority("p0")


def test_without_datetime_the_import_fails_and_nothing_panics():
    code = textwrap.dedent("""
        import sys
        sys.path.insert(0, sys.argv[1])
        sys.modules["datetime"] = None
        try:
            import wolves
        except ImportError as error:
            assert "datetime" in str(error), str(error)
        else:
            raise AssertionError("wolves loaded without datetime")
        del sys.modules["datetime"]
        import datetime
        from wolves.date import DateWindow
        day = datetime.date(2026, 6, 1)
        # It keeps the class that it loaded with.
        sys.modules["datetime"] = None
        assert DateWindow(day, day).first == day
    """)
    root = Path(wolves.__file__).parents[1]
    subprocess.run([sys.executable, "-I", "-c", code, str(root)], check=True, timeout=30)


def test_days_are_dates_without_a_time():
    assert (WINDOW.first, WINDOW.last) == (day(2), day(5))
    assert DateWindow(datetime.date.min, datetime.date.max).contains(day(1))
    midnight = datetime.datetime(2026, 6, 3)
    for build in (
        lambda: DateWindow(midnight, day(5)),
        lambda: WINDOW.contains(midnight),
        lambda: WINDOW.contains("2026-06-03"),
        lambda: GatePolicy().evaluate(Assessment([], complete=True), None),
        lambda: GatePolicy().evaluate(Assessment([], complete=True), midnight),
    ):
        with pytest.raises(TypeError):
            build()


@pytest.mark.parametrize(
    ("build", "code"),
    [
        (lambda: Finding("", Severity.LOW), "empty"),
        (lambda: Finding("r" * 129, Severity.LOW), "too_long"),
        (lambda: Finding("sk proj", Severity.LOW), "invalid_character"),
        (lambda: Finding("r", Severity.LOW, line=3), "line_without_path"),
        (lambda: Finding("r", Severity.LOW, path="/etc"), "empty_segment"),
        (lambda: Assessment(itertools.repeat(LINT), complete=True), "too_many"),
        (lambda: DateWindow(day(2), day(1)), "inverted_window"),
        (lambda: GatePolicy(waivers=[WAIVER]), "waivers_without_waivable"),
        (
            lambda: GatePolicy(waivable=Severity.LOW, waivers=itertools.repeat(WAIVER)),
            "too_many",
        ),
        (lambda: Assessment.from_json('{"completion":"complete"}'), "malformed_json"),
        (lambda: GatePolicy.from_json('{"sk proj":[]}'), "malformed_json"),
    ],
)
def test_refusals_have_a_code_and_do_not_quote(build, code):
    with pytest.raises(InvalidInput) as refused:
        build()
    assert refused.value.code == code and "proj" not in str(refused.value)


def test_lines_count_from_one(ranged):
    ranged(lambda line: Finding("r", Severity.LOW, path="a", line=line), 1, 2**32 - 1)


@pytest.mark.parametrize(
    "build",
    [
        lambda: Assessment([]),
        lambda: Assessment([], complete=1),
        lambda: Assessment([], complete=None),
        lambda: Assessment(["lint.unused"], complete=True),
        lambda: Finding("r", "high"),
        lambda: GatePolicy(tolerated="low"),
        lambda: GatePolicy(waivers=None),
    ],
)
def test_a_wrong_type_is_a_type_error(build):
    with pytest.raises(TypeError):
        build()


def test_long_text_is_refused_before_it_is_encoded(not_encoded):
    for call in (
        lambda text: Finding(text, Severity.LOW),
        lambda text: Finding("r", Severity.LOW, path=text),
        Severity,
        Severity.from_priority,
        Assessment.from_json,
        GatePolicy.from_json,
    ):
        assert not_encoded(call) == "too_long"


def test_no_argument_names_a_stranger(stranger, unnamed):
    unnamed(DateWindow, datetime.date(2026, 1, 1), stranger)
    unnamed(Finding, "r", stranger)
    unnamed(Assessment, [stranger], complete=True)
    unnamed(Assessment, [], complete=stranger)
    unnamed(GatePolicy, waivable=stranger)
    unnamed(GatePolicy, waivers=[stranger])
    unnamed(GatePolicy().evaluate, Assessment([], complete=True), stranger)


def test_gates_leave_nothing_behind(steady):
    gate = GatePolicy(waivable=Severity.HIGH, waivers=[WAIVER])
    today = day(3)

    def work():
        gate.evaluate(Assessment([LINT, RACE], complete=True), today).blocking
        WINDOW.first

    steady(work, gate, LINT, RACE, today)


def test_the_largest_values_fit_their_json_limit():
    path = "/".join(["p" * 255] * 4)
    findings = [
        Finding(f"{index:r<128}", Severity.CRITICAL, path=path, line=2**32 - 1)
        for index in range(1024)
    ]
    assessment = Assessment(findings, complete=False)
    assert Assessment.from_json(assessment.to_json()) == assessment
    waivers = [
        Waiver(
            f"{index:r<128}",
            scope=path,
            max_severity=Severity.CRITICAL,
            window=WINDOW,
            approver="a" * 128,
        )
        for index in range(256)
    ]
    gate = GatePolicy(waivable=Severity.CRITICAL, waivers=waivers)
    assert GatePolicy.from_json(gate.to_json()) == gate
    for decode in (Assessment.from_json, GatePolicy.from_json):
        with pytest.raises(InvalidInput) as refused:
            decode(" " * (2 * 1024 * 1024 + 1))
        assert refused.value.code == "too_long"
