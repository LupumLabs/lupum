"""`python -m wolves` answers with its exit status, and never takes a failure for a pass."""

from importlib import metadata
import json
import os
import subprocess
import sys

import pytest

from wolves import Severity
from wolves.assessment import Assessment, Finding, GatePolicy, Waiver
from wolves.stack import LicenseClass, PackageEntry, StackLedger, render_brief

from test_stack import BRIEF, TROUBLED, day
from test_wire import SIGNED

ON = ("--today", "2026-06-12")
CLEAN = StackLedger([PackageEntry("app", LicenseClass.PERMISSIVE)])
LINT = Finding("lint", Severity.LOW, path="src/a.py", line=3)
RACE = Finding("race", Severity.HIGH, path="src/b.py")
WAIVER = Waiver("race", scope="src", max_severity=Severity.HIGH, **SIGNED)
LENIENT = GatePolicy(tolerated=Severity.LOW, waivable=Severity.HIGH, waivers=[WAIVER])


def wolves(*arguments, **options):
    done = subprocess.run(
        [sys.executable, "-m", "wolves", *map(str, arguments)],
        capture_output="stdout" not in options,
        text=True,
        timeout=60,
        **options,
    )
    assert "Traceback" not in (done.stderr or "")
    return done


@pytest.fixture
def file(tmp_path):
    def write(value, name="value.json"):
        path = tmp_path / name
        text = value if isinstance(value, (str, bytes)) else value.to_json()
        path.write_bytes(text if isinstance(text, bytes) else text.encode())
        return path

    return write


def test_audit_lists_what_is_wrong(file):
    done = wolves("audit", file(TROUBLED), *ON)
    findings = [f"{finding}\n" for finding in TROUBLED.audit(day(12))]
    assert (done.returncode, done.stdout) == (1, "".join([*findings, "findings: 7\n"]))
    done = wolves("audit", file(CLEAN), *ON)
    assert (done.returncode, done.stdout, done.stderr) == (0, "findings: 0\n", "")


def test_the_day_decides_what_is_excused(file):
    ledger = file(TROUBLED)
    counts = {
        number: wolves("audit", ledger, "--today", day(number)).stdout.splitlines()[-1]
        for number in (12, 13, 21)
    }
    assert counts == {
        number: f"findings: {len(TROUBLED.audit(day(number)))}" for number in counts
    }
    assert len(set(counts.values())) > 1


def test_brief_is_the_brief_of_the_library(file):
    done = wolves("brief", file(TROUBLED), *ON)
    assert done.returncode == 0 and done.stdout.startswith(BRIEF)
    assert done.stdout == render_brief(TROUBLED, day(12))


def test_an_audit_can_be_piped_to_a_gate(file):
    for ledger, status in ((TROUBLED, 1), (CLEAN, 0)):
        audit = wolves("audit", file(ledger), *ON, "--json")
        assert Assessment.from_json(audit.stdout.strip()) == ledger.assess(day(12))
        assert audit.returncode == status
        assert wolves("gate", "-", *ON, input=audit.stdout).returncode == status
    assert wolves("gate", "-", *ON, input="").returncode == 2


def test_a_gate_judges_by_its_policy_and_its_day(file):
    both = file(Assessment([LINT, RACE], complete=True))
    policy = file(LENIENT, "policy.json")
    done = wolves("gate", both, *ON)
    assert (done.returncode, done.stdout) == (1, f"{RACE}\n{LINT}\nblock: 2 blocking, 0 waived\n")
    done = wolves("gate", both, *ON, "--policy", policy)
    assert (done.returncode, done.stdout) == (0, "pass_with_waivers: 0 blocking, 1 waived\n")
    done = wolves("gate", both, "--today", "2026-07-01", "--policy", policy, "--json")
    verdict = LENIENT.evaluate(Assessment([LINT, RACE], complete=True), day(1).replace(month=7))
    assert (done.returncode, done.stdout) == (1, f"{verdict.to_json()}\n")
    assert json.loads(done.stdout)["outcome"] == "block"


def test_an_incomplete_assessment_does_not_pass(file):
    done = wolves("gate", file(Assessment([], complete=False)), *ON)
    assert done.returncode == 1
    assert done.stdout == "the assessment is incomplete\nblock: 0 blocking, 0 waived\n"


def test_what_cannot_be_read_is_neither_a_pass_nor_a_finding(file, tmp_path):
    good, bad = file(Assessment([], complete=True)), file('{"sk-proj":1}', "bad.json")
    long = file(b" " * (2 * 1024 * 1024 + 1), "long.json")
    for arguments, message in (
        (("audit", tmp_path / "none.json"), "none.json: "),
        (("audit", tmp_path), f"{tmp_path.name}: "),
        (("audit", bad), "bad.json: refused at line 1, column 10"),
        (("brief", good), "value.json: refused at line 1"),
        (("gate", good, "--policy", bad), "bad.json: refused at line 1, column 10"),
        (("gate", good, "--policy", tmp_path / "none.json"), "none.json: "),
        (("gate", "-", "--policy", "-"), "only one file"),
        (("audit", long), "long.json: "),
    ):
        done = wolves(*arguments, *ON)
        assert (done.returncode, done.stdout) == (2, "")
        assert done.stderr.startswith("wolves: ") and message in done.stderr
        assert "sk-proj" not in done.stderr and done.stderr.count("\n") == 1


def test_a_file_is_never_judged_by_its_start(file):
    whole = Assessment([], complete=True).to_json().ljust(2 * 1024 * 1024)
    assert wolves("gate", file(whole), *ON).returncode == 0
    for longer in (f"{whole} ", f"{whole}!"):
        done = wolves("gate", file(longer), *ON)
        assert done.returncode == 2 and "longer than 2097152" in done.stderr, done.stderr


def test_what_was_not_asked_for_is_refused(file):
    good = file(Assessment([], complete=True))
    for arguments in (
        (),
        ("judge", good, *ON),
        ("gate", good),
        ("gate", *ON),
        ("gate", good, "--today", "20260612"),
        ("gate", good, "--today", "2026-W24-5"),
        ("gate", good, "--today", "2026-06-31"),
        ("gate", good, "--today", "today"),
        ("gate", good, *ON, "--pol", good),
        ("gate", good, *ON, *ON),
        ("gate", good, *ON, "--policy", good, "--policy", good),
        ("gate", "--help", *ON),
        ("gate", good, *ON, "--help"),
        ("gate", good, *ON, "-h"),
        ("--help", "gate", good, *ON),
        ("judge", "--help"),
        ("--today", "-h"),
        ("--help", "--help"),
        ("gate", "--help", "--help"),
        ("gate", good, *ON, "--json", "--json"),
        ("audit", good, *ON, "--json", "--json"),
        ("brief", good, *ON, "--json"),
        ("audit", good, *ON, "--policy", good),
    ):
        done = wolves(*arguments)
        assert (done.returncode, done.stdout) == (2, "") and "usage: wolves" in done.stderr


def test_help_is_given_when_it_is_all_that_is_asked(file):
    for arguments in (("--help",), ("-h",), ("audit", "--help"), ("gate", "-h")):
        done = wolves(*arguments)
        assert (done.returncode, done.stderr) == (0, "") and "usage: wolves" in done.stdout


def test_a_file_may_have_any_name(file, tmp_path):
    file(Assessment([], complete=True), "--help")
    done = wolves("gate", *ON, "./--help", cwd=tmp_path)
    assert (done.returncode, done.stdout) == (0, "pass: 0 blocking, 0 waived\n")
    done = wolves("audit", "\x1b[2J\n\u00e9", *ON)
    assert done.returncode == 2 and done.stderr.startswith("wolves: \\x1b[2J\\n\\xe9: ")


def test_endless_input_is_read_to_its_limit():
    with subprocess.Popen(
        [sys.executable, "-c", "while True: print(' ' * 65536)"],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    ) as endless:
        done = wolves("audit", "-", *ON, stdin=endless.stdout)
        endless.stdout.close()
        endless.kill()
    assert (done.returncode, done.stdout) == (2, "") and done.stderr.startswith("wolves: -: ")


@pytest.mark.skipif(os.name != "posix", reason="needs a pipe that does not block")
@pytest.mark.parametrize("so_far", ["", Assessment([], complete=True).to_json()])
def test_input_that_has_not_ended_is_not_judged(so_far):
    reading, writing = os.pipe()
    os.set_blocking(reading, False)
    os.write(writing, so_far.encode())
    try:
        done = wolves("gate", "-", *ON, stdin=reading)
        assert (done.returncode, done.stdout) == (2, "") and "not its end" in done.stderr
        os.write(writing, so_far.encode())
    finally:
        os.close(writing)
    if so_far:
        assert wolves("gate", "-", *ON, stdin=reading).returncode == 0
    os.close(reading)


@pytest.mark.skipif(os.name != "posix", reason="closes descriptors as a shell does")
def test_an_answer_that_nobody_gets_is_no_pass(file):
    good = file(Assessment([], complete=True))
    call = [sys.executable, "-m", "wolves", "gate"]

    def shell(redirected, path=good):
        script = f'"$@" {redirected}'
        words = ["sh", "-c", script, "sh", *call, str(path), *ON]
        return subprocess.run(words, capture_output=True, text=True, timeout=60)

    assert shell("").returncode == 0
    for redirected, path in ((">&-", good), ("<&-", "-")):
        done = shell(redirected, path)
        assert done.returncode == 2 and done.stderr.count("\n") == 1, done.stderr
    reading, writing = os.pipe()
    os.close(reading)
    done = wolves("gate", good, *ON, stdout=writing, stderr=subprocess.PIPE)
    os.close(writing)
    assert done.returncode == 2 and done.stderr.startswith("wolves: cannot write: ")


@pytest.mark.skipif(os.name != "posix", reason="closes descriptors as a shell does")
@pytest.mark.parametrize("flags", [[], ["-u"]], ids=["buffered", "unbuffered"])
def test_the_status_does_not_depend_on_who_reads_the_error(tmp_path, flags):
    reading, writing = os.pipe()
    os.close(reading)
    for arguments in (["audit", str(tmp_path / "none.json"), *ON], ["judge"], ["audit"]):
        call = [sys.executable, *flags, "-m", "wolves", *arguments]
        broken = subprocess.run(call, stdout=subprocess.PIPE, stderr=writing, timeout=60)
        closed = subprocess.run(
            ["sh", "-c", '"$@" 2>&-', "sh", *call], stdout=subprocess.PIPE, timeout=60
        )
        for done in (broken, closed):
            assert (done.returncode, done.stdout) == (2, b"")
    os.close(writing)


def test_the_package_installs_the_command(capfd):
    (script,) = metadata.distribution("wolves").entry_points
    assert (script.group, script.name) == ("console_scripts", "wolves")
    assert script.load()(["brief", os.devnull, *ON]) == 2
    assert "refused at line 1" in capfd.readouterr().err
