"""A lineage names its sources, also outside of the process, and never says less than it knew."""

import copy
import json
import pickle

import pytest

import wolves
from wolves import (
    DataClassification,
    FlowDenied,
    Integrity,
    InvalidInput,
    Reach,
    Spoor,
)
from wolves.lineage import Clearance, Lineage, SourceRegistry, Trail

PUBLIC, INTERNAL = DataClassification.PUBLIC, DataClassification.INTERNAL
TRUSTED, UNTRUSTED = Integrity.TRUSTED, Integrity.UNTRUSTED
HOST = SourceRegistry(["web", "mail", "web"])


def test_a_registry_numbers_names_in_order():
    assert HOST.names == ("mail", "web") and SourceRegistry().names == ()
    assert (HOST.id("mail"), HOST.id("web"), HOST.id("drive")) == (0, 1, None)
    assert (HOST.name(1), HOST.name(2)) == ("web", None)
    assert HOST.select(["web", "web"]) == {1} and HOST.select([]) == frozenset()
    assert repr(HOST) == "SourceRegistry(2 names)"


def test_a_registry_has_an_identity_and_no_copy():
    for clone in (copy.copy, copy.deepcopy, pickle.dumps):
        with pytest.raises(TypeError):
            clone(HOST)
    assert HOST != SourceRegistry(["mail", "web"])
    with pytest.raises(TypeError):
        type("Registry", (SourceRegistry,), {})


def test_a_learned_name_can_be_passed_on():
    ours = SourceRegistry(["mail", "web"])
    read = Lineage(INTERNAL, TRUSTED, ["web", "drive", "calendar"])
    early = ours.resolve(read)
    assert ours.describe(early).sources is None

    assert ours.learn(read.sources) and ours.learn([])
    assert ours.names == ("mail", "web", "calendar", "drive")
    assert (ours.id("web"), ours.name(3)) == (1, "drive")
    assert ours.describe(ours.resolve(read)) == read
    # What was resolved before still counts the name.
    assert ours.resolve(read).flows_to(early) and ours.describe(early).sources is None


def test_a_registry_learns_all_of_the_names_or_none():
    ours = SourceRegistry(["mail", "web"])
    names = [f"s{number:03}" for number in range(126)]
    assert not ours.learn(names) and ours.names == ("mail", "web")
    assert ours.learn(names[:125] * 2 + ["web"])
    assert len(ours.names) == 127 and not ours.learn(["stranger"])
    stranger = ours.resolve(Lineage(PUBLIC, TRUSTED, ["stranger"]))
    assert stranger.sources == {127} and ours.names_of(stranger.sources) is None
    assert ours.learn(["web"] * 512)
    for refused, code in [(["web"] * 513, "too_many"), (["dns", "sk proj"], "invalid_character")]:
        with pytest.raises(InvalidInput) as error:
            ours.learn(refused)
        assert error.value.code == code


def test_names_may_come_from_code_that_uses_the_registry():
    ours = SourceRegistry(["web"])

    def names():
        assert ours.learn(["mail"]) and ours.id("mail") == 1
        yield "mail"

    assert ours.learn(names()) and ours.names == ("web", "mail")
    assert ours.select(names()) == {1}


def test_a_denial_is_explained_by_name():
    ours = SourceRegistry(["web"])
    ours.learn(["mail"])
    sink = wolves.Clearance(INTERNAL, UNTRUSTED, ours.select(["web", "mail"]), Reach.LOCAL)
    with pytest.raises(FlowDenied) as denied:
        sink.admit(ours.resolve(Lineage(PUBLIC, TRUSTED, ["mail", "web"])))
    (violation,) = denied.value.violations
    assert ours.names_of(json.loads(violation.to_json())["sources"]) == ("mail", "web")
    assert ours.names_of([]) == () and ours.names_of([0, 2]) is None


def test_a_lineage_travels_by_name():
    read = Spoor(INTERNAL, UNTRUSTED, HOST.select(["web"]))
    sent = HOST.describe(read).to_json()
    assert json.loads(sent) == {
        "confidentiality": "internal",
        "integrity": "untrusted",
        "sources": ["web"],
    }
    peer = SourceRegistry(["calendar", "drive", "web"])
    lineage = Lineage.from_json(sent)
    assert lineage == Lineage(INTERNAL, UNTRUSTED, ["web"]) and hash(lineage) == hash(
        HOST.describe(read)
    )
    assert peer.resolve(lineage) == Spoor(INTERNAL, UNTRUSTED, [2])
    assert repr(lineage) == f"Lineage({sent})"


@pytest.mark.parametrize("size", [0, 1, 126, 127])
def test_a_source_without_a_name_stays_a_source(size):
    registry = SourceRegistry(f"t{number:03}" for number in range(size))
    spoor = registry.resolve(Lineage(PUBLIC, TRUSTED, ["stranger"]))
    assert spoor.sources == set(range(size, 128))
    assert registry.describe(spoor).sources is None
    assert registry.resolve(Lineage.TOP) == Spoor.TOP


def test_lineages_only_rise():
    mail, web = (Lineage(PUBLIC, TRUSTED, [name]) for name in ("mail", "web"))
    both = mail.join(web)
    assert both.sources == ("mail", "web") and both.join(mail) == both
    assert mail.flows_to(both) and web.flows_to(both) and not both.flows_to(mail)
    assert Lineage.PRISTINE.flows_to(mail) and both.flows_to(Lineage.TOP)
    assert Lineage.PRISTINE.sources == () and Lineage.TOP.sources is None

    many = Lineage(PUBLIC, TRUSTED, (f"s{number}" for number in range(512)))
    assert len(many.sources) == 512 and many.join(Lineage(PUBLIC, TRUSTED, ["s0"])) == many
    more = many.join(mail)
    assert more.sources is None and more.confidentiality == PUBLIC
    assert more == Lineage(PUBLIC, TRUSTED, None) == Lineage.from_json(more.to_json())


def test_a_trail_only_rises_and_says_what_it_was():
    trail = Trail(Lineage(PUBLIC, TRUSTED, ["mail"]))
    first = trail.current
    assert trail.raise_(Lineage.PRISTINE) is None and trail.raise_(first) is None
    assert trail.raise_(Lineage(INTERNAL, UNTRUSTED, ["web"])) == first
    assert trail.current == Lineage(INTERNAL, UNTRUSTED, ["mail", "web"])
    assert repr(trail) == f"Trail({trail.current.to_json()})"

    for clone in (copy.copy, copy.deepcopy, pickle.dumps):
        with pytest.raises(TypeError):
            clone(trail)
    with pytest.raises(AttributeError):
        trail.current = first
    with pytest.raises(TypeError):
        type("Session", (Trail,), {})


def test_a_clearance_bars_names_that_no_registry_has():
    sink = Clearance(INTERNAL, UNTRUSTED, ["web", "stranger"], Reach.LOCAL)
    assert sink.barred_sources == ("stranger", "web")
    assert (sink.max_confidentiality, sink.min_integrity, sink.reach) == (
        INTERNAL,
        UNTRUSTED,
        Reach.LOCAL,
    )
    sink.admit(Lineage(INTERNAL, UNTRUSTED, ["mail"]))
    with pytest.raises(FlowDenied) as denied:
        sink.admit(Lineage(DataClassification.CONFIDENTIAL, TRUSTED, ["mail", "web"]))
    assert denied.value.code == "flow_denied"
    level, barred = denied.value.violations
    assert level.kind == "confidentiality_above_clearance"
    assert json.loads(barred.to_json()) == {"kind": "barred_sources", "sources": ["web"]}
    # A peer may have chosen the name, so no text that a log gets by default has it.
    assert str(barred) == "1 barred source(s) in provenance"
    assert repr(barred) == f"FlowViolation({barred})"
    assert str(denied.value) == f"flow denied: {level}; {barred}"


def test_the_meet_of_two_clearances_admits_what_both_do():
    web = Clearance(INTERNAL, UNTRUSTED, ["web"], Reach.LOCAL)
    mail = Clearance(PUBLIC, UNTRUSTED, ["mail"], Reach.EXTERNAL)
    assert web.attenuate(mail) == Clearance(PUBLIC, UNTRUSTED, ["mail", "web"], Reach.EXTERNAL)
    assert web.attenuate(Clearance.STRICTEST) == Clearance.STRICTEST
    assert Clearance.STRICTEST.barred_sources is None
    Clearance.STRICTEST.admit(Lineage.PRISTINE)
    many = Clearance(PUBLIC, TRUSTED, (f"s{number}" for number in range(512)), Reach.LOCAL)
    assert many.attenuate(web).barred_sources is None


def endless(name):
    while True:
        yield name


@pytest.mark.parametrize(
    ("call", "code"),
    [
        (lambda: SourceRegistry([""]), "empty"),
        (lambda: SourceRegistry(["sk-proj-1" * 8]), "too_long"),
        (lambda: SourceRegistry(["Sk-proj"]), "invalid_character"),
        (lambda: SourceRegistry(endless("a")), "too_many"),
        (lambda: Lineage(PUBLIC, TRUSTED, endless("a")), "too_many"),
        (
            lambda: Clearance(PUBLIC, TRUSTED, endless("a"), Reach.LOCAL),
            "too_many",
        ),
        (lambda: HOST.select(endless("web")), "too_many"),
        (lambda: HOST.select(["web", "sk-proj"]), "unknown_source"),
        (lambda: HOST.id("sk proj"), "invalid_character"),
        (lambda: HOST.name(128), "out_of_range"),
        (lambda: HOST.names_of([0, 128]), "out_of_range"),
        (lambda: Lineage.from_json('{"sources":["sk-proj"]}'), "malformed_json"),
        (lambda: Lineage.from_json('["public","trusted",["sk-proj"]]'), "malformed_json"),
        (lambda: Lineage.from_json(" " * (128 * 1024 + 1)), "too_long"),
    ],
)
def test_refusals_have_a_code_and_not_the_name(call, code):
    with pytest.raises(InvalidInput) as refused:
        call()
    assert refused.value.code == code
    assert "proj" not in str(refused.value)


def test_a_registry_is_full_at_127_names():
    names = [f"s{number}" for number in range(127)]
    assert len(SourceRegistry(names).names) == 127
    with pytest.raises(InvalidInput):
        SourceRegistry([*names, "one-more"])


def test_a_sink_bars_by_name():
    sink = wolves.Clearance(INTERNAL, UNTRUSTED, HOST.select(["web"]), Reach.LOCAL)
    sink.admit(HOST.resolve(Lineage(INTERNAL, UNTRUSTED, ["mail", "drive"])))
    with pytest.raises(FlowDenied) as denied:
        sink.admit(HOST.resolve(Lineage(PUBLIC, TRUSTED, ["mail", "web"])))
    assert [violation.kind for violation in denied.value.violations] == ["barred_sources"]


def test_lineages_leave_nothing_behind(steady):
    lineage = Lineage(INTERNAL, UNTRUSTED, ["mail", "drive"])

    def work():
        HOST.describe(HOST.resolve(lineage)).join(lineage).to_json()
        with pytest.raises(InvalidInput):
            HOST.select(["drive"])
        registry = SourceRegistry(["web"])
        registry.learn(lineage.sources)
        registry.names_of([0, 1])
        trail = Trail(Lineage.PRISTINE)
        trail.raise_(lineage)
        with pytest.raises(FlowDenied):
            Clearance.STRICTEST.admit(trail.current)

    steady(work, HOST, lineage)
