# Changes

## 0.1.4

The Rust crate and the Python package have one version number. The 0.1.3 of the two are not the same: the one on PyPI already has `scope`, `date`, `assessment`, `relay`, and `stack`.

### Python: what stops working

What `wolves.relay` says of sources. A relay had numbers for them, and each program counts them for itself. So a relay that went to another program could bar the wrong source there. Now it has their names, and takes the types of `wolves.lineage`.

| In 0.1.3 | In 0.1.4 |
|---|---|
| `Bounds(…, clearance=…, floor=…)` with a `Clearance` and a `Spoor` of `wolves` | with a `Clearance` and a `Lineage` of `wolves.lineage` |
| `bounds.clearance`, `bounds.floor` | the same two. Their sources are a sorted `tuple` of names, or `None` for every source, and this `Clearance` has no `ceiling` |
| `relay.trail()` | `relay.start_trail()`, which says that each call starts another one. It is a `Trail` of `wolves.lineage`: `raise_` takes a `Lineage` and returns the one from before, or `None` if nothing rose, and there is no `raiser` |
| `relay.delegate(trail, request)` with a `Trail` of `wolves` | with one of `wolves.lineage` |
| `claim.admit(parent, trail, sources)`, where `sources` turns one number into another | `claim.admit(parent, trail)` |

```python
from wolves import DataClassification, Integrity
from wolves.lineage import Lineage
from wolves.relay import RelayClaim

trail = lead.start_trail()  # Once for each session.
trail.raise_(Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"]))
sent = lead.delegate(trail, request).to_json()
relay = RelayClaim.from_json(sent).admit(lead, trail)
```

All other calls are as they were, `relay.to_json()` and `bounds.to_json()` too. Whoever passes a type that goes by numbers gets a `TypeError` that says which one is expected. A program that keeps its numbers turns them into names with a `SourceRegistry`: by `describe` for a `Spoor`, and by `names_of` for what a `Clearance` bars.

A relay that 0.1.3 has written, and that has numbered sources, is refused and never misread: `from_json` raises `InvalidInput`. Write it anew. One without sources is read as before.

### Rust: what stops working

Nothing. All that 0.1.3 had is there as it was, and the published `beowulf`, `lupum-plugin`, and `wolfgang-mcp` 0.1.3 pass their own tests with it.

### Rust: where things are now

The docs show seven modules, and no flat list of names at the crate root. The old paths work as before, without a warning, and go with 0.2.0.

| In 0.1.3 | Now |
|---|---|
| `wolves::PolicyGrant`, and all else of `capability` and `decision` | `wolves::policy` |
| `wolves::evaluate_policy` | `wolves::policy::evaluate` |
| `wolves::SecurityReport`, `wolves::Severity`, and other findings and verdicts | `wolves::security` |
| `wolves::Integrity`, `wolves::Reach` | `wolves::lineage` |
| `wolves::Spoor`, `wolves::Trail`, and all else of `spoor`, which goes by numbers | `wolves::lineage::compact` |
| `wolves::WolfgangConfig`, `WolfgangConfigError`, `MaskReport`, and the limits of a scan | nowhere in the docs. They move to `beowulf` |

### New

- `gang`: words for steering a gang of agents, and calls that ask an engine over any connection, such as `ada.claim(task, ["src"]).await?`. What takes longer is held in hand and waited for later, and a note tells an agent something without having it answer. The engine is a program of its own, and not in here. Python has the names and the texts so far, and not the messages and calls.
- `affordance`: what a tool offers an agent from where it now stands, and the reasons if something cannot go.
- `lineage`: what a value descends from, by the names of its sources. A `Parcel` keeps a value together with its lineage, and whoever takes it out raises a trail first. All other modules take the `Trail` of `lineage`. The one that 0.1.3 had, which counts sources by number, is for decisions inside of one process. In Rust that is `lineage::compact::Trail`, and in Python `wolves.Trail`.
- `scope` and `relay` are in the Rust crate too, and `scope` has a `LeaseTable`.
- Python: the command `wolves`, readers for all that a host stores, and `Spoor.TOP`.
