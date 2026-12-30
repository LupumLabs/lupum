# Wolves for Python

Policy for agents and their tools, as pure functions. This package is the Rust crate [`wolves`](https://crates.io/crates/wolves) with a Python API. It does no I/O, reads no clock, and starts no thread. The caller stores the state and acts on the answers.

## Install

```sh
pip install wolves
```

Requires a standard GIL build of CPython 3.10 or newer. Prebuilt wheels need no Rust toolchain and no other Python package. From `py/` in the repository, `pip install .` builds the native extension, for which Rust 1.98 is required.

## Quick start

A grant says what a principal may do. By default it has no capability and may call no tool. Two defaults are not a refusal: without a ceiling for egress, `DATA_EGRESS` lets public data leave, and without a budget, spending has no limit.

```python
from wolves import Capability, PolicyGrant, ToolPolicy

grant = PolicyGrant(
    "agent:reviewer",
    capabilities=[Capability.TOOL_INVOKE],
    tool_policy=ToolPolicy.allow_only(["read_file"]),
)
assert not grant.tool_policy.is_tool_allowed("delete_file")
```

Passing a grant on can only narrow it.

```python
helper = PolicyGrant(
    "agent:helper",
    capabilities=[Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
    tool_policy=ToolPolicy.allow_only(["read_file", "send_mail"]),
)
passed_on = grant.attenuate(helper)
assert passed_on.capabilities == {Capability.TOOL_INVOKE}
assert passed_on.tool_policy.tools == {"read_file"}
```

A decision judges one operation, and lists every reason against it.

```python
from wolves import DataClassification, PolicyRequest, evaluate_policy

request = PolicyRequest(
    [Capability.TOOL_INVOKE],
    DataClassification.INTERNAL,
    is_external_egress=False,
    tool_name="delete_file",
    tool_arg_bytes=64,
    tool_call_count=1,
)
decision = evaluate_policy(passed_on, request)
assert not decision.is_allowed
assert [violation.kind for violation in decision.violations] == ["tool_denied"]
```

A trail remembers what a session has read, and only rises. A sink that may not see it refuses, and says every reason.

```python
from wolves import FlowDenied, Integrity, Reach
from wolves.lineage import Clearance, Lineage, Trail

session = Trail(Lineage.PRISTINE)
session.raise_(Lineage(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, ["notes"]))
session.raise_(Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"]))

mail = Clearance(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, ["web"], Reach.EXTERNAL)
try:
    mail.admit(session.current)
except FlowDenied as denied:
    assert "integrity" in str(denied) and "1 barred source(s)" in str(denied)
    assert '"sources":["web"]' in denied.violations[1].to_json()
else:
    raise AssertionError("an injected instruction could have sent the mail")
```

A clearance judges only where data may flow. Whether the principal may do the operation at all is for `evaluate_policy`, so ask both. `Reach.EXTERNAL` is no permission to send data out. It marks a sink that gets less, and sending takes `Capability.DATA_EGRESS` in the grant.

The text of a refusal has no names, because a peer may have chosen them. A list of more than 512 names is refused wherever one is given or read. Only a join of two lineages never fails. If it has more names than that, it descends from every source, and `sources` is `None`.

`wolves` itself has a `Spoor`, a `Trail`, and a `Clearance` that know sources by number, as in 0.1.3. They are for decisions of your own inside of one process. A number means something only within one registry, so the other modules, such as `wolves.affordance` and `wolves.relay`, go by names, and so does whatever leaves the process. A host that uses only names needs no numbers. One that has numbers translates with a registry, which learns the names that are new to it.

```python
import wolves
from wolves.lineage import SourceRegistry

sources = SourceRegistry(["calendar", "web"])
received = Lineage.from_json(
    '{"confidentiality":"internal","integrity":"untrusted","sources":["mailbox","web"]}'
)
sources.learn(received.sources or ())  # None is every source, which has no names to learn.
trail = wolves.Trail(wolves.Spoor.PRISTINE)  # The one by number.
trail.raise_(sources.resolve(received))
assert sources.describe(trail.current) == received
```

Without `learn`, the lineage would be passed on as every source, because the name `mailbox` would be lost. It would still be refused wherever it should be. The same happens once a registry has 127 names, so give the names that your own sinks bar to the constructor, and learn only from whom you have authenticated.

A trail helps only if it is raised every time. A `Parcel` keeps a value and its lineage together, and whoever opens it has to bring a trail, which rises first.

```python
from wolves.lineage import Parcel

web = Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"])
page = Parcel(web, "three short words")
count = page.map(lambda text: len(text.split()))  # Nobody has seen the page.
assert count.lineage == web

session = Trail(Lineage.PRISTINE)
assert count.open(session) == 3
assert session.current == web
```

Python cannot lock a value up, and nothing is encrypted. A `Parcel` only makes it hard to read something and forget to say so.

The function that is given to `map` gets the value itself, and no trail rises. So give only functions that neither keep the value nor show it to anybody. What else they put into the result has to have the same lineage, or go in by `zip`, which joins the lineages.

If the function raises an `Exception`, that is dropped, because its text may quote the value and would end up in a log. The parcel then has no value, and `open` raises a `WolvesError` with the code `work_failed`. Other exceptions, such as `KeyboardInterrupt`, go straight through.

To know why it failed, let the function return a code or a text that it makes from the value alone:

```python
def number(text):
    try:
        return int(text), None
    except ValueError:
        return None, "not a number"

assert page.map(number).open(session) == (None, "not a number")
```

Never return the exception itself. It refers to whatever the caller was handling at the time, and the lineage of the parcel knows nothing of that.

Before a tool gets anything, a host asks whether the agent may use it, and whether what the agent has read may go there. `Means` keep a tool together with what it accepts, so to send something is to ask both, about exactly what is sent.

```python
from wolves.affordance import Means, Unsent

notes = []  # Stands for the client of a tool.
accepts = Clearance(
    DataClassification.INTERNAL, Integrity.UNTRUSTED, ["payroll"], Reach.LOCAL
)
means = Means("notes.add", accepts, Lineage.PRISTINE, notes)
writer = PolicyGrant(
    "agent:writer",
    capabilities=[Capability.TOOL_INVOKE],
    tool_policy=ToolPolicy.allow_only(["notes.add"]),
)

def add(notes, text):
    notes.append(text)
    return len(notes)

session = Trail(Lineage.PRISTINE)
here = means.affords(writer, session, call=1)
assert here.is_open  # An agent can look before it acts.
assert here.send("buy bread", add).open(session) == 1

session.raise_(Lineage(DataClassification.INTERNAL, Integrity.TRUSTED, ["payroll"]))
try:
    means.affords(writer, session, call=2).send("buy milk", add)
except Unsent as unsent:
    session.raise_(unsent.parcel.lineage)  # Before the agent is told.
    assert "1 barred source" in str(unsent)
    letter = unsent.parcel  # Still closed, with the lineage that was judged.
assert notes == ["buy bread"]
```

What the agent says goes as it is, and has the lineage of its trail. What comes from elsewhere, such as a page that it has not read, goes in its `Parcel`.

This takes the place of the check that a host makes by hand, and adds no rule to it. What a call costs is not asked, so a host with a ceiling for cost or tokens still asks about those itself.

The function that sends gets the client and the bare letter, and is the end of the way. What it returns is the answer, which must not let the client out, neither the object nor a copy: whoever has it can reach the tool without being asked anything. If it raises an `Exception`, the tool may have been touched, so that is an answer without a value, as with `map`. Before it has touched anything, it can hand the letter back with `raise Unsent`.

The lineage of the answer knows of the letter, the trail, and the tool. So your function goes by nothing else, neither in what it returns nor in whether it hands the letter back. If it needs more, such as what is in another parcel, send the letter in a parcel that has the lineage of that, too. Python cannot check this.

How a send ends is something read, too. It depends on the letter, such as its length, maybe on what another `send` within the delivery refused, and maybe on what only the tool knows, such as whether it is busy. So before you tell an agent of an `Unsent`, raise the agent's trail by `unsent.parcel.lineage`, which has the first two, and before you tell of an answer, by the lineage of the parcel that you sent, if it was one. If a delivery decided by what only its tool knows, raise it by the `emits` of that tool as well. Before you send the letter to another tool instead, raise `unsent.parcel` by that `emits`. The same tool can be tried again as it is.

If `unsent.is_handed_back` is false, something was in the way. That does not say that your function never ran, because it can have passed on what another `send` refused.

`await here.send_async(letter, deliver)` does the same for an `async def`. Nothing happens before it is awaited, and the trail counts as it is then. To cancel a call that is under way tells the tool so. So whether the host does that must not depend on what the agent has read since. Await or close each call before you let go of it. If Python has to end one on its own, it reports what your function raises then, and that can have the letter in it.

The source has examples that run as they are:

- `examples/tool_firewall.py` stands between a model and its tools.
- `examples/worktree_leases.py` leases parts of a repository to agents, so that no two of them collide.
- `examples/stack_gate.py` lets a build pass until an exception to a license rule ends.
- `examples/agent_governance.py` is longer, and goes from delegation to a gate.

## Command line

```sh
wolves audit ledger.json --today 2026-06-01
wolves brief ledger.json --today 2026-06-01
wolves gate assessment.json --policy policy.json --today 2026-06-01
```

`audit` lists what is wrong with a `StackLedger`, `brief` sums it up in 4 KiB at most, and `gate` judges an `Assessment`. The files are what `to_json` writes, of 2 MiB at most. Put `./` before a name that starts with `-`.

The exit status is 0 if nothing is wrong, 1 if something is, and 2 if that is not known, because a file could not be read or the answer not written. `brief` only informs, so it does not use 1. The command reads no clock, so say what day it is, as in `--today "$(date -u +%F)"`.

To apply a policy to a ledger, pipe `audit --json` into `gate -`. The status is then that of `gate`, which is 2 if `audit` wrote nothing. A shell with `pipefail` also reports the 1 of `audit`, even if the policy excuses what it found.

`python -m wolves` is the same command, but Python then also imports from the current directory. Use `wolves` where that holds files that somebody else wrote, as in a checkout to be judged.

## Modules

|Module |What it holds
|---|---
|`wolves` |Capabilities, grants, and decisions, and the trails and clearances that know sources by number
|`wolves.lineage` |What a value descends from, by name, trails and clearances that go by that, and parcels that keep a value together with it
|`wolves.affordance` |What a tool offers an agent, and sending something there
|`wolves.scope` |Scopes, write leases, and a table in which no two holders overlap
|`wolves.gang` |Names and texts for steering a gang of agents, without the messages and calls, which only Rust has so far
|`wolves.date` |Windows of days
|`wolves.assessment` |Findings, waivers, gates, and verdicts
|`wolves.relay` |Bounds that narrow with each delegation, and claims from peers
|`wolves.stack` |Ledgers of packages, licenses, and owners, their audit, and a brief of 4 KiB at most

The modules and their names are those of the Rust crate, whose documentation describes the rules in full. Only the package itself is not: it has what Python offers of `policy`, `security`, and `lineage::compact`, and `evaluate_policy` is `policy::evaluate` there. That is not all of the three. A principal is a `str` here, sources are numbers, and the report of a scanner is missing, so `evaluate_policy` takes none. Only this package has `wolves.date`, `wolves.assessment`, and `wolves.stack`. Their rules are in `py/stack/README.adoc` of the source archive.

## What to expect

- **Decisions are not truth values.** `bool()` of a `PolicyDecision`, `Verdict`, or `Outcome` raises `TypeError`, because `if decision:` would be true for a refusal. Ask `is_allowed` or `passes`.
- **Refusals have a code.** Every refusal is a `WolvesError` with a stable `code`. Constructors and decoders raise `InvalidInput`, which is a `ValueError` too. The message of a refusal never quotes the input.
- **Arguments are exact.** Names are `str` and numbers are `int`. Subclasses, and `bool` in place of `int`, raise `TypeError`. Every iterable has a limit and is read to one past it, and JSON has a limit in bytes.
- **Misuse is a `TypeError`.** For an argument of the wrong type it says what was expected. For an unknown keyword, and for an object that is not iterable, it is the one that any Python function raises, which names the keyword or the type. So do not pass untrusted names as keywords, as in `PolicyGrant(**data)`.
- **The caller says what day it is.** Days are `datetime.date`. A `datetime.datetime` raises `TypeError`, because its day depends on a time zone.
- **Values are immutable** and compare by what they hold.
- **JSON is the same as in Rust.** `to_json` writes what Rust writes. A word, such as a `Capability` or a `Severity`, has no `to_json`, and its `value` is how JSON spells it. Nothing in `wolves.gang` has `to_json` either: there a name is stored as its `str`, and a text as its `text` or `data`. `from_json` takes `str` or `bytes`. Hand it the text as it came, because `json.loads` drops repeated fields. A `dict` of your own goes through `json.dumps`. A verdict and other conclusions cannot be read back, so judge again.
- **Text is read strictly.** An unknown or repeated field is refused, and so is a missing one, unless it is optional. Left out, a ceiling of a budget is no limit, a `Finding` has no place or no line, and a `GatePolicy` tolerates or waives nothing.
- **A `repr` shows what a value holds,** which includes the names of principals and tools. A name may look like a secret, so decide where it is logged. A `PolicyRequest` shows only whether it has a tool name, and a text of `wolves.gang` only how long it is.
- **State has an identity.** A `Trail` of either kind, a `LeaseTable`, and a `SourceRegistry` change, and none can be copied or pickled. Neither can a `Parcel`, a `Means`, or an `Affordance`, each of which is equal only to itself.
- **What is in a parcel is not copied.** `Parcel.open` returns the very object that went in, so put in what nobody changes.
- **A relay limits, and does not meter or authenticate.** A budget is a ceiling, so two delegates may each spend up to that of their parent. A claim says who issued it, and the caller checks that by its own means.
- **One interpreter.** The extension loads in the main interpreter only.

## From 0.1.3

What `wolves.relay` says of sources is new in 0.1.4. A relay had numbers for them, and each program counts them for itself, so in another program it could bar the wrong source. Now it has their names.

- `Bounds` take a `Clearance` and, as their floor, a `Lineage` of `wolves.lineage`, and give them back.
- `relay.trail()` is `relay.start_trail()`, because each call starts another one. Keep the first for the whole session. It is a `Trail` of `wolves.lineage`, and so is the one that `delegate` and `admit` take.
- `claim.admit(parent, trail)` takes no function any more that turns one number into another.

A relay that 0.1.3 has written with numbered sources is refused with `InvalidInput`, and never misread. Write it anew.

## License

[MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
