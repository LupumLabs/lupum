"""Runs tests/fixtures/conformance.json, as Rust, Node.js and Ruby do."""

import json
import os
import re
from collections import Counter
from contextlib import closing
from pathlib import Path

import rhapsode
from rhapsode import RhapsodeError, Text

FIXTURES = Path(__file__).parents[2] / "tests/fixtures"
SCRIPT = (FIXTURES / "conformance.json").read_text("utf-8")
FRAMES = json.loads((FIXTURES / "frames.json").read_text("utf-8"))
KEYS = {"on", "do", "args", "with", "is", "frame", "refused"}
DurableText = getattr(rhapsode, "DurableText", ())  # Windows has none.

# How the script writes each record.
RECORDS = {
    "Scope": ("object", "domain", "generation"),
    "Header": ("family", "kind", "scope"),
    "ElementId": ("station", "counter"),
    "CollectionLimits": ("max_live", "max_stations", "max_runs", "max_keys", "max_versions"),
    "Version": ("element", "value"),
    "Empty": ("kind",),
    "One": ("kind", "element", "value"),
    "Concurrent": ("kind", "versions"),
    "ViewVersion": ("document", "station", "revision"),
    "Receipt": ("operation", "station", "debit", "first_counter"),
}
CODES = re.search(r"^_ErrorCode.*?^\]", Path(rhapsode.__file__).with_name("_native.pyi").read_text("utf-8"), re.M | re.S)[0]


class Mismatch(Exception):
    """A step did not show what it states. No other error passes for a noticed mistake."""


def agree(shown, stated):
    # As JSON, because True == 1.
    if json.dumps(shown, sort_keys=True) != json.dumps(stated, sort_keys=True):
        raise Mismatch(f"{shown}, not {stated}")


def integer(value):
    return int(value, 16) if isinstance(value, str) else value


def latin(text):
    return text.encode("latin-1")


def plain(value, owner=None, name=None):
    """What the script would say of a value. Integers that JavaScript would round are hexadecimal."""
    if isinstance(value, rhapsode.ElementId):
        assert value.scope == owner.scope
    names = RECORDS.get(type(value).__name__)
    if names:
        return [plain(getattr(value, name), owner, name) for name in names]
    if isinstance(value, tuple):
        return [plain(item, owner) for item in value]
    if isinstance(value, bytes):
        return value.decode("latin-1")
    # The script writes values and keys as text, but no collection may return them so.
    assert type(value) is not str or name in ("family", "kind", "resource")
    return hex(value) if type(value) is int and value >= 2**53 else value


def seen(result, owner):
    """The value and the frame that a call returned."""
    if isinstance(result, bytes):
        return None, result
    if isinstance(result, str) and isinstance(owner, (Text, DurableText)):
        return result, None
    if isinstance(result, rhapsode.Applied):
        return plain(result.events, owner), result.change
    return plain(result, owner), None


class Stage:
    def __init__(self, directory, defaults, frames):
        self.directory, self.defaults, self.frames = directory, defaults, frames
        self.replicas, self.opened, self.made = {}, [], set()

    def check(self, step):
        """A step shows what it states: no more, no less."""
        agree(sorted(step.keys() - KEYS), [])
        before = self.state() if "refused" in step else None
        value = frame = refused = None
        owner = self.replicas.get(step.get("on"))
        try:
            value, frame = self.perform(owner, **step)
        except RhapsodeError as error:
            refused = {name: field if name == "code" else plain(field, owner, name) for name, field in vars(error).items()}
            assert f'"{error.code}"' in CODES, f"_ErrorCode lacks {error.code}"
            # The store's own error names its path.
            assert error.__cause__ is None and str(self.directory) not in str(error)
        agree([value, refused], [step.get("is"), step.get("refused")])
        assert frame is None or type(frame) is bytes  # No call takes a lookalike back.
        if frame != (self.frames[step["frame"]] if "frame" in step else None):
            raise Mismatch(f"another frame: {frame}")
        self.made.update({step.get("frame")} - {None})
        if before is not None and before != self.state():
            raise Mismatch("a refusal changed something")

    def state(self):
        """What a refusal must leave alone, here and on disk."""
        stores = {store: saved(store / "checkpoint") for store in self.directory.iterdir()}
        stores = {store: checkpoint for store, checkpoint in stores.items() if checkpoint is not None}
        return [self.held(owner) for owner in self.replicas.values()], stores

    def held(self, owner):
        own = {Text: "text", DurableText: "view_version"}.get(type(owner), "limits")
        return [held(owner, name) for name in ("snapshot", "claim", own)]

    def close(self):
        """Closes every writer that was opened, displaced ones too."""
        for writer in self.opened:
            writer.close()

    def perform(self, owner, do, on=None, args=(), **stated):
        options = {name: self.option(name, value) for name, value in stated.get("with", {}).items()}
        match do, *args:
            case "new", kind, scope, station:
                scope = rhapsode.Scope(*map(integer, scope)) if isinstance(scope, list) else integer(scope)
                self.replicas[on] = getattr(rhapsode, kind)(scope, exclusive_station=station, **options)
            case "restore", kind, frame, station:
                restore = getattr(rhapsode, kind).restore
                self.replicas[on] = restore(self.frames[frame], exclusive_station=station, **options)
            case ("create" | "open"), store, station:
                if options.get("max_checkpoint_bytes") == "stored":
                    options["max_checkpoint_bytes"] = (self.store(store) / "checkpoint").stat().st_size
                manifest = self.defaults | options
                max_bytes = manifest.pop("max_checkpoint_bytes")
                manifest["quotas"] = dict(manifest["quotas"])
                manifest = rhapsode.Manifest(manifest.pop("document"), **manifest)
                self.replicas[on] = getattr(DurableText, do)(
                    self.store(store), manifest, exclusive_station=station, max_checkpoint_bytes=max_bytes
                )
                self.opened.append(self.replicas[on])
            case "same", one, other:
                # Both must show their history. Two like refusals would prove nothing.
                one, other = (
                    [getattr(self.replicas[name], show)() for show in ("snapshot", "claim")]
                    for name in (one, other)
                )
                return one == other, None
            case "borrow", scenario, frame:
                return None, bytes.fromhex(FRAMES[scenario][frame])
            case "peek", frame:
                return plain(rhapsode.peek(self.frames[frame])), None
            case "each", :
                assert not isinstance(owner, rhapsode.ObservedMap) or tuple(owner) == owner.keys()
                return plain(owner.items() if isinstance(owner, rhapsode.ObservedMap) else tuple(owner), owner), None
            case "forge", _, _:
                return None, self.frames[stated["frame"]]  # The Rust runner forges it.
            case "files", store:
                return sorted(path.name for path in self.store(store).iterdir()), None
            case "store", store:
                return None, (self.store(store) / "checkpoint").read_bytes()
            case "store", store, None:
                (self.store(store) / "checkpoint").unlink()
            case "store", store, frame:
                (self.store(store) / "checkpoint").write_bytes(self.frames[frame])
            case ("receive" | "changes_since"), frame:
                return call(owner, do, self.frames[frame], **options)
            case "apply_batch", edits:
                edits = [(kind, *map(latin, item)) for kind, *item in edits]
                return call(owner, do, edits, **options)
            case _ if isinstance(owner, DurableText) and args:
                operation, view, *rest = args
                return call(owner, do, operation, rhapsode.ViewVersion(*map(integer, view)), *rest)
            case _:
                return call(owner, do, *(args if isinstance(owner, Text) else map(latin, args)), **options)
        return None, None

    def option(self, name, value):
        if name == "limits":
            return rhapsode.CollectionLimits(**value)
        return {"base": self.frames.get, "document": integer}.get(name, lambda same: same)(value)

    def store(self, name):
        path = self.directory / name
        path.mkdir(mode=0o700, exist_ok=True)
        return path


def call(owner, name, *args, **options):
    if name == "has":
        return args[0] in owner, None
    member = len(owner) if name in ("length", "size") else getattr(owner, name)
    return seen(member(*args, **options) if callable(member) else member, owner)


def held(owner, name):
    try:
        return call(owner, name)
    except RhapsodeError as error:
        if error.code != "Closed":  # Only a closed writer shows nothing.
            raise
        return error.code


def saved(checkpoint):
    try:
        return checkpoint.read_bytes()
    except FileNotFoundError:
        return None


def makes(step):
    """The type of the owner or store that a step makes, if any."""
    if step["do"] in ("new", "restore"):
        return step["args"][0]
    return "DurableText" if step["do"] in ("create", "open", "files", "store") else None


def written():
    """How often each group holds each step. Counted in the text, so that no loop can pass over one."""
    tally, group = Counter(), None
    for key, name in re.findall(r'"(scenario|do)": "(\w+)', SCRIPT):
        group = name if key == "scenario" else group
        tally[group, key if key == "scenario" else name] += 1
    return tally


def test_every_scenario_shows_what_it_states(tmp_path):
    script, ran, passed_over = json.loads(SCRIPT), Counter(), Counter()
    failures = []
    for index, scenario in enumerate(script["scenarios"] + script["mistakes"]):
        name, steps = scenario["scenario"], scenario["steps"]
        group = name.split(":")[0]
        assert {makes(step) for step in steps} <= {None, script["groups"][group]}, name
        if not hasattr(rhapsode, script["groups"][group]):
            passed_over.update([(group, "scenario"), *((group, step["do"]) for step in steps)])
            continue
        ran[group, "scenario"] += 1
        (tmp_path / str(index)).mkdir()
        frames = {key: bytes.fromhex(frame) for key, frame in FRAMES[name].items()}
        with closing(Stage(tmp_path / str(index), script["defaults"], frames)) as stage:
            for step in steps:
                ran[group, step["do"]] += 1
                right = scenario in script["scenarios"] or step is not steps[-1]
                try:
                    stage.check(step)
                    shown, reason = True, "not noticed"
                except Mismatch as error:
                    shown, reason = False, error
                if shown is not right:
                    failures.append(f"{name}: {step}: {reason}")
                    break
            else:
                assert stage.made == frames.keys(), name
    assert not failures, "\n".join(failures)
    here = Counter({key: count for key, count in written().items() if key[0] != "durable" or os.name == "posix"})
    assert (ran, passed_over) == (here, written() - here)
