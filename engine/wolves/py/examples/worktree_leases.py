"""Let agents work in parallel worktrees, each under a lease that no other one overlaps.

Run it with `python examples/worktree_leases.py`.
"""

from wolves import (
    Capability,
    DataClassification,
    Integrity,
    PolicyGrant,
    Reach,
    WolvesError,
)
from wolves.lineage import Clearance, Lineage, Trail
from wolves.relay import Bounds, Relay, RelayClaim
from wolves.scope import LeaseTable, ScopeSet


def bounds(principal: str, *writes: str) -> Bounds:
    """What an agent may do at most, which is to write below `writes`."""
    clearance = Clearance(DataClassification.INTERNAL, Integrity.TRUSTED, [], Reach.LOCAL)
    grant = PolicyGrant(principal, capabilities=[Capability.STORAGE_WRITE])
    return Bounds(grant, writes=ScopeSet(writes), clearance=clearance, floor=Lineage.PRISTINE)


def lease(table: LeaseTable, lead: Relay, trail: Trail, claim: str) -> str:
    """Lease a worker what the lead says it gave that worker.

    The host took `claim` from the connection of the lead, after it made sure who that is. The kernel
    checks only that the lead had this much to give. So a host never takes a claim from the worker.
    """
    try:
        relay = RelayClaim.from_json(claim).admit(lead, trail)
        table.grant(relay.bounds.write_lease())
    except WolvesError as refused:  # It is malformed, exceeds the lead, or meets another lease.
        return f"refused: {refused}"
    return f"{relay.bounds.principal} writes {', '.join(relay.bounds.writes.scopes)}"


def main() -> None:
    table = LeaseTable()
    lead = Relay.root(bounds("lead", "src", "docs"))
    trail = lead.start_trail()  # Everything that the lead reads raises this one.

    def claim(worker: str, *writes: str) -> str:
        """What the lead sends to the host when it gives work to a worker."""
        return lead.delegate(trail, bounds(worker, *writes)).to_json()

    print(lease(table, lead, trail, claim("ada", "src/parser", "ci")))
    assert not table.permits("ada", "ci/build.yml")  # The lead has no `ci` to give.
    print(lease(table, lead, trail, claim("bea", "docs")))
    # A file system may ignore case, so a lease does.
    late = claim("cid", "src/Parser/lexer.rs")
    print(lease(table, lead, trail, late))
    assert not table.permits("cid", "src/Parser/lexer.rs")
    table.release("ada")
    print(lease(table, lead, trail, late))
    # Whatever a lead writes itself, it cannot give away more than it has.
    forged = claim("dan", "docs/api").replace('"docs/api"', '"/"')
    print(lease(table, lead, trail, forged))
    print(lease(table, lead, trail, "not a claim"))
    assert [held.holder for held in table.leases] == ["bea", "cid"]


if __name__ == "__main__":
    main()
