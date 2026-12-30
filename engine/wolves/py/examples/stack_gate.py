"""Judge the declared stack of a build on two days, before and after an exception ends.

Run it with `python examples/stack_gate.py`. A build would end with the status 1 if `build_passes` says
no. For files, a shell without `pipefail` does that with

    today=$(date -u +%F)
    wolves audit ledger.json --today "$today" --json | wolves gate - --policy policy.json --today "$today"
"""

import datetime

from wolves import Severity
from wolves.assessment import GatePolicy
from wolves.date import DateWindow
from wolves.stack import ExceptionEntry, LicenseClass, PackageEntry, StackLedger, render_brief

LEDGER = StackLedger(
    [
        PackageEntry("app", LicenseClass.PERMISSIVE, ["parser", "plots"]),
        PackageEntry("parser", LicenseClass.PERMISSIVE),
        PackageEntry("plots", LicenseClass.NETWORK_COPYLEFT),
    ],
    exceptions=[
        ExceptionEntry.license(
            "app",
            "plots",
            window=DateWindow(datetime.date(2026, 6, 1), datetime.date(2026, 6, 30)),
            approver="will",
        )
    ],
)
POLICY = GatePolicy(tolerated=Severity.LOW)


def build_passes(ledger: str, policy: str, today: datetime.date) -> bool:
    """Judge what the repository declares, on a day that the caller names."""
    stack = StackLedger.from_json(ledger)
    verdict = GatePolicy.from_json(policy).evaluate(stack.assess(today), today)
    print(f"{today}: {verdict.outcome.value}")
    if not verdict.passes:
        print(render_brief(stack, today))
    return verdict.passes


def main() -> None:
    ledger, policy = LEDGER.to_json(), POLICY.to_json()
    in_june = build_passes(ledger, policy, datetime.date(2026, 6, 30))
    in_july = build_passes(ledger, policy, datetime.date(2026, 7, 1))
    assert in_june and not in_july


if __name__ == "__main__":
    main()
