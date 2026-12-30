"""Stand between a model and its tools, such as those of an MCP server, and judge each call by what the
session has read before.

This is only about where data flows. Whether the principal may call the tool at all is for
`evaluate_policy`.

Run it with `python examples/tool_firewall.py`.
"""

from wolves import Clearance, DataClassification, FlowDenied, Integrity, Reach, Spoor, Trail

PUBLIC, SECRET = DataClassification.PUBLIC, DataClassification.CONFIDENTIAL
TRUSTED, UNTRUSTED = Integrity.TRUSTED, Integrity.UNTRUSTED

# For each tool, what its result carries, and what a session may have read that calls it. The notes
# are the user's own. A mailbox would be untrusted, because anybody can write to it.
TOOLS = {
    "read_notes": (Spoor(SECRET, TRUSTED), Clearance(SECRET, UNTRUSTED, [], Reach.LOCAL)),
    "fetch_page": (Spoor(PUBLIC, UNTRUSTED), Clearance(PUBLIC, UNTRUSTED, [], Reach.EXTERNAL)),
    "send_mail": (Spoor.PRISTINE, Clearance(SECRET, TRUSTED, [], Reach.EXTERNAL)),
}


def call(trail: Trail, tool: str) -> str:
    """Forward one call, or say why not."""
    if tool not in TOOLS:
        return "refused: unknown tool"
    result, clearance = TOOLS[tool]
    try:
        clearance.admit(trail.current)
    except FlowDenied as denied:
        return f"refused: {denied}"
    # Before the tool runs, because one that fails may still have shown the model something.
    trail.raise_(result)
    return "forwarded"  # Here the host calls the tool.


def main() -> None:
    trail = Trail(Spoor.PRISTINE)
    for tool in ("read_notes", "send_mail", "fetch_page", "format_disk"):
        print(f"private session: {tool}: {call(trail, tool)}")
    # A page may hold instructions, so nothing is sent on its word.
    trail = Trail(Spoor.PRISTINE)
    answers = [call(trail, tool) for tool in ("fetch_page", "read_notes", "send_mail")]
    print(f"web session: send_mail: {answers[-1]}")
    assert answers[:2] == ["forwarded", "forwarded"] and answers[2].startswith("refused")


if __name__ == "__main__":
    main()
