"""Judges files, as in `wolves audit ledger.json --today 2026-06-01`.

The exit status is 0 if nothing is wrong, 1 if something is, and 2 if that is not known, because the
command or a file could not be read or the answer not written. The caller says what day it is, so the
same files always give the same answer.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime
import sys
from collections.abc import Callable, Sequence
from typing import NoReturn, TypeVar

from . import WolvesError
from .assessment import Assessment, GatePolicy
from .stack import StackLedger, render_brief

__all__ = ["main"]

T = TypeVar("T")
Command = Callable[[argparse.Namespace], tuple[int, str]]

# What `from_json` reads at most. It refuses anything longer.
MOST = 2 * 1024 * 1024


class Refused(Exception):
    """A file that gives no answer."""


def unknown(why: str, usage: str = "") -> int:
    """Says why nothing was judged. The status does not depend on whether anybody can read that."""
    # The name of a file may have any characters, so what is not plain text is escaped.
    line = b"wolves: " + why.encode("unicode_escape") + b"\n" + usage.encode()
    # Not `print`, which turns to the standard output if there is no standard error.
    with contextlib.suppress(OSError), open(2, "wb", buffering=0, closefd=False) as errors:
        errors.write(line)
    return 2


class Parser(argparse.ArgumentParser):
    def error(self, message: str) -> NoReturn:
        sys.exit(unknown(message, self.format_usage()))


class Once(argparse.Action):
    """An option that is not to be given twice, where the last one would count."""

    def __call__(
        self,
        parser: argparse.ArgumentParser,
        namespace: argparse.Namespace,
        values: object,
        option_string: str | None = None,
    ) -> None:
        if getattr(namespace, self.dest) is not None:
            parser.error(f"{option_string} is given twice")
        # A flag has no value of its own.
        setattr(namespace, self.dest, True if self.nargs == 0 else values)


def day(text: str) -> datetime.date:
    """Reads `YYYY-MM-DD`. Later versions of Python take other forms as well."""
    parsed = datetime.date.fromisoformat(text)
    if parsed.isoformat() != text:
        raise ValueError
    return parsed


def read(path: str, decode: Callable[[bytes], T]) -> T:
    standard = path == "-"
    text = bytearray()
    try:
        with open(0 if standard else path, "rb", buffering=0, closefd=not standard) as file:
            # Only empty bytes are the end. An input that does not block gives `None` until more comes,
            # and what came before may look whole.
            while len(text) <= MOST and (some := file.read(65_536)) != b"":
                if some is None:
                    raise Refused(f"{path}: no more input is ready, and this is not its end")
                text += some
    except OSError as error:
        raise Refused(f"{path}: {error.strerror}") from None
    try:
        return decode(bytes(text))
    except WolvesError as error:
        raise Refused(f"{path}: {error}") from None


def audit(arguments: argparse.Namespace) -> tuple[int, str]:
    ledger = read(arguments.ledger, StackLedger.from_json)
    if arguments.json:
        assessment = ledger.assess(arguments.today)
        return (1 if assessment.findings else 0), f"{assessment.to_json()}\n"
    findings = ledger.audit(arguments.today)
    lines = [*map(str, findings), f"findings: {len(findings)}"]
    return (1 if findings else 0), "\n".join([*lines, ""])


def brief(arguments: argparse.Namespace) -> tuple[int, str]:
    return 0, render_brief(read(arguments.ledger, StackLedger.from_json), arguments.today)


def gate(arguments: argparse.Namespace) -> tuple[int, str]:
    if arguments.assessment == arguments.policy == "-":
        raise Refused("only one file can be the standard input")
    policy = GatePolicy()
    if arguments.policy is not None:
        policy = read(arguments.policy, GatePolicy.from_json)
    verdict = policy.evaluate(read(arguments.assessment, Assessment.from_json), arguments.today)
    if arguments.json:
        text = verdict.to_json()
    else:
        lines = [str(finding) for finding in verdict.blocking]
        if not verdict.complete:
            lines.append("the assessment is incomplete")
        counts = f"{len(verdict.blocking)} blocking, {verdict.waived} waived"
        text = "\n".join([*lines, f"{verdict.outcome.value}: {counts}"])
    return (0 if verdict.passes else 1), f"{text}\n"


COMMANDS: dict[str, tuple[Command, str, str]] = {
    "audit": (audit, "ledger", "List what is wrong with a stack ledger."),
    "brief": (brief, "ledger", "Sum up a stack ledger in 4 KiB at most."),
    "gate": (gate, "assessment", "Judge an assessment, such as that of audit --json."),
}


def parser(*, helps: bool) -> Parser:
    whole = Parser(
        add_help=helps,
        prog="wolves",
        description="Judge files of JSON. The file - is the standard input.",
        epilog="exit status: 0 if nothing is wrong, 1 if something is, 2 if that is not known",
        allow_abbrev=False,
    )
    commands = whole.add_subparsers(required=True, metavar="command")
    for name, (run, file, text) in COMMANDS.items():
        one = commands.add_parser(
            name, add_help=helps, help=text, description=text, allow_abbrev=False
        )
        one.set_defaults(run=run)
        one.add_argument(file)
        one.add_argument("--today", required=True, action=Once, type=day, metavar="YYYY-MM-DD")
        if run is gate:
            text = "a gate policy. Without one, any finding blocks."
            one.add_argument("--policy", action=Once, help=text)
        if run is not brief:
            one.add_argument("--json", action=Once, nargs=0, help="write the result as JSON")
    return whole


def main(argv: Sequence[str] | None = None) -> int:
    """Runs one command and returns its exit status."""
    given = sys.argv[1:] if argv is None else [*argv]
    # Help has the status 0. Next to anything else, `--help` may be meant as the name of a file.
    about = given[1:] if given and given[0] in COMMANDS else given
    arguments = parser(helps=about in (["-h"], ["--help"])).parse_args(given)
    run: Command = arguments.run
    try:
        status, text = run(arguments)
    except Refused as refused:
        return unknown(str(refused))
    try:
        # Not `print`, which stays silent if there is no standard output.
        with open(1, "wb", closefd=False) as output:
            output.write(text.encode())
    except OSError as error:
        return unknown(f"cannot write: {error.strerror}")
    return status


if __name__ == "__main__":
    sys.exit(main())
