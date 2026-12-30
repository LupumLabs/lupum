"""One change, made by several agents, from delegation to the gate.

A lead hands work to a coder in another process and to a clerk in this one. The kernel decides what
each may do. This script plays the host: it keeps the state, knows the day, and acts on the answers.

Run it with `python examples/agent_governance.py`.
"""

from __future__ import annotations

import datetime
import json

from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    FlowDenied,
    Integrity,
    PolicyDecision,
    PolicyGrant,
    PolicyRequest,
    Reach,
    Severity,
    ToolPolicy,
    evaluate_policy,
)
from wolves.assessment import Assessment, Finding, GatePolicy, Outcome, Verdict, Waiver
from wolves.date import DateWindow
from wolves.lineage import Clearance, Lineage, Trail
from wolves.relay import Bounds, Relay, RelayClaim, RelayRefused
from wolves.scope import LeaseConflict, LeaseTable, ScopeSet
from wolves.stack import (
    ExceptionEntry,
    LicenseClass,
    OwnershipEntry,
    PackageEntry,
    StackLedger,
    render_brief,
)

TODAY = datetime.date(2026, 6, 14)


def bounds(principal: str, tools: list[str], writes: list[str], calls: int) -> Bounds:
    """What a principal asks for. It gets no more than its delegator has."""
    grant = PolicyGrant(
        principal,
        capabilities=[Capability.TOOL_INVOKE, Capability.DATA_EGRESS, Capability.STORAGE_WRITE],
        max_egress_classification=DataClassification.CONFIDENTIAL,
        tool_policy=ToolPolicy.allow_only(tools),
        budget=BudgetCeiling(max_tool_calls=calls),
    )
    clearance = Clearance(
        DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, [], Reach.EXTERNAL
    )
    return Bounds(grant, writes=ScopeSet(writes), clearance=clearance, floor=Lineage.PRISTINE)


def may_call(relay: Relay, tool: str) -> bool:
    """Whether the grant allows a first call, with internal data that stays on this host."""
    request = PolicyRequest(
        [Capability.TOOL_INVOKE],
        DataClassification.INTERNAL,
        is_external_egress=False,
        tool_name=tool,
        tool_arg_bytes=64,
        tool_call_count=1,
    )
    return evaluate_policy(relay.bounds.grant, request).is_allowed


def decide_mail(relay: Relay, *, masked: bool) -> PolicyDecision:
    """What the grant says to a mail. It takes confidential data off this host."""
    request = PolicyRequest(
        [Capability.TOOL_INVOKE],
        DataClassification.CONFIDENTIAL,
        is_external_egress=True,
        sensitive_masking_active=masked,
        tool_name="send_mail",
        tool_arg_bytes=64,
        tool_call_count=1,
    )
    return evaluate_policy(relay.bounds.grant, request)


def delegate_to_another_process(lead: Relay, trail: Trail) -> Relay:
    print("1. A claim from a peer is checked, not believed")
    coder = lead.delegate(trail, bounds("agent:coder", ["edit", "deploy"], ["src/engine"], 99))
    assert may_call(coder, "edit") and not may_call(coder, "deploy")

    # What travels is text, and the other side admits it under the parent that it holds itself.
    text = coder.to_json()
    assert RelayClaim.from_json(text).admit(lead, trail) == coder

    forged = json.loads(text)
    forged["bounds"]["writes"] = ["/"]
    forged["bounds"]["grant"]["budget"]["max_tool_calls"] = None
    try:
        RelayClaim.from_json(json.dumps(forged)).admit(lead, trail)
    except RelayRefused as refused:
        print(f"   {refused}")
        assert refused.axes == ("budget", "writes")
    else:
        raise AssertionError("a peer widened its own bounds")
    return coder


def block_the_lethal_trifecta(lead: Relay, trail: Trail) -> Relay:
    print("2. Private data, untrusted content, and a way out: any two, not all three")
    # Only colleagues write to this mailbox. Mail from anybody else would be untrusted.
    mail = Lineage(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, ["mailbox"])
    page = Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"])
    # A post is public and may repeat a page. A mail may be private, so no page may shape it.
    post = Clearance(DataClassification.PUBLIC, Integrity.UNTRUSTED, [], Reach.EXTERNAL)
    send = Clearance(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, [], Reach.EXTERNAL)
    note = Clearance(DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, [], Reach.LOCAL)
    post.admit(page)
    send.admit(mail)
    note.admit(page.join(mail))

    trail.raise_(page)
    clerk = lead.delegate(trail, bounds("agent:clerk", ["read_mail", "send_mail"], ["docs"], 5))
    # The clerk never saw the page. The one who told it what to do has.
    inbox = clerk.start_trail()
    inbox.raise_(mail)
    unmasked = decide_mail(clerk, masked=False)
    assert [v.kind for v in unmasked.violations] == ["confidential_egress_requires_masking"]
    # With masking the grant allows the mail. The trail does not.
    assert decide_mail(clerk, masked=True).is_allowed
    for name, sink in (("post", post), ("send_mail", send)):
        try:
            sink.attenuate(clerk.bounds.clearance).admit(inbox.current)
        except FlowDenied as denied:
            print(f"   {name}: {denied}")
        else:
            raise AssertionError(f"{name} would have leaked the mailbox")
    return clerk


def keep_writers_apart(lead: Relay, trail: Trail, coder: Relay, clerk: Relay) -> None:
    print("3. One writer for each place")
    leases = LeaseTable()
    leases.grant(coder.bounds.write_lease())
    leases.grant(clerk.bounds.write_lease())
    tidier = lead.delegate(trail, bounds("agent:tidier", ["edit"], ["src"], 5))
    # It knows what the lead has read since, and the coder does not.
    assert tidier.bounds.floor.sources == ("web",) and coder.bounds.floor.sources == ()
    try:
        leases.grant(tidier.bounds.write_lease())
    except LeaseConflict as conflict:
        print(f"   {conflict.requested} overlaps {conflict.held}, held by {conflict.holder}")
    else:
        raise AssertionError("two agents may write to the same file")
    assert leases.permits("agent:coder", "src/engine/lib.rs")
    assert not leases.permits("agent:tidier", "src/engine/lib.rs")


def gate_the_change() -> None:
    print("4. One gate for the stack and the review\n")
    until_the_14th = DateWindow(datetime.date(2026, 6, 1), TODAY)
    ledger = StackLedger(
        [
            PackageEntry("gateway", LicenseClass.PERMISSIVE, ["policy", "scanner"]),
            PackageEntry("policy", LicenseClass.PERMISSIVE),
            PackageEntry("scanner", LicenseClass.NETWORK_COPYLEFT, ["policy"]),
        ],
        ownership=[OwnershipEntry("secret-scanning", "scanner")],
        exceptions=[
            ExceptionEntry.license(
                "gateway", "scanner", window=until_the_14th, approver="lead@example"
            )
        ],
    )
    print(render_brief(ledger, TODAY))

    race = Finding("review.data-race", Severity.from_priority("P1"), path="gateway/src/lib.rs")
    gate = GatePolicy(
        waivable=Severity.HIGH,
        waivers=[
            Waiver(
                "review.data-race",
                scope="gateway",
                max_severity=Severity.HIGH,
                # Longer than the exception of the ledger.
                window=DateWindow(datetime.date(2026, 6, 1), datetime.date(2026, 6, 30)),
                approver="lead@example",
            )
        ],
    )

    def judge(day: datetime.date, *, review_finished: bool) -> Verdict:
        stack = ledger.assess(day)
        both = Assessment(
            [*stack.findings, race], complete=stack.complete and review_finished
        )
        return gate.evaluate(both, day)

    tomorrow = TODAY + datetime.timedelta(days=1)
    for what, verdict, outcome, blocking in (
        ("today", judge(TODAY, review_finished=True), Outcome.PASS_WITH_WAIVERS, 0),
        ("today, review cut short", judge(TODAY, review_finished=False), Outcome.BLOCK, 0),
        ("tomorrow, exception over", judge(tomorrow, review_finished=True), Outcome.BLOCK, 1),
    ):
        print(f"   {what}: {verdict.outcome.value}, {len(verdict.blocking)} blocking")
        assert (verdict.outcome, len(verdict.blocking)) == (outcome, blocking)


def main() -> None:
    # The host trusts these bounds, because it wrote them. All others derive from them.
    tools = ["search", "read_mail", "send_mail", "edit"]
    lead = Relay.root(bounds("agent:lead", tools, ["src", "docs"], 40))
    # One trail for the whole session of the lead. A second one would forget what it has read.
    trail = lead.start_trail()
    coder = delegate_to_another_process(lead, trail)
    clerk = block_the_lethal_trifecta(lead, trail)
    keep_writers_apart(lead, trail, coder, clerk)
    gate_the_change()


if __name__ == "__main__":
    main()
