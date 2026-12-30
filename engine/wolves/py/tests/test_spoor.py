"""Labels only rise, and a sink that may not see one refuses it."""

import contextlib
import copy
import itertools
import json
import pickle

import pytest

from wolves import (
    Clearance,
    DataClassification,
    FlowDenied,
    Integrity,
    InvalidInput,
    Raiser,
    Reach,
    Spoor,
    Trail,
    WolvesError,
)

MAIL = Spoor(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, [2])
PAGE = Spoor(DataClassification.PUBLIC, Integrity.UNTRUSTED, [3])
WEB = Clearance(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, [7], Reach.EXTERNAL)


def test_a_trail_only_rises():
    trail = Trail(Spoor.PRISTINE)
    rise = trail.raise_(MAIL)
    assert (rise.before, rise.after, rise.changed) == (Spoor.PRISTINE, MAIL, True)
    assert not trail.raise_(MAIL).changed
    assert trail.raise_(PAGE).after == MAIL.join(PAGE) == trail.current
    assert trail.current.sources == {2, 3}
    for spoor in (Spoor.PRISTINE, MAIL, PAGE):
        assert spoor.flows_to(trail.current)
        trail.raise_(spoor)
        assert trail.current == MAIL.join(PAGE)


def test_nothing_but_raising_changes_a_trail():
    trail = Trail(MAIL)
    for name in ("current", "floor", "extra"):
        with pytest.raises(AttributeError):
            setattr(trail, name, Spoor.PRISTINE)
    with pytest.raises(AttributeError):
        del trail.current
    with pytest.raises(TypeError):
        type("Low", (Trail,), {})
    for clone in (copy.copy, copy.deepcopy, pickle.dumps):
        with pytest.raises(TypeError):
            clone(trail)
    with contextlib.suppress(TypeError):
        trail.__init__(Spoor.PRISTINE)
    assert trail.current == MAIL


def test_a_raiser_raises_and_does_not_lead_to_the_trail():
    trail = Trail(Spoor.PRISTINE)
    raiser = trail.raiser()
    raiser.raise_(PAGE)
    assert raiser.current == trail.current == PAGE
    assert {name for name in dir(raiser) if not name.startswith("_")} == {"current", "raise_"}
    with pytest.raises(TypeError):
        Raiser(trail)
    # It keeps the trail alive, and the trail does not know of it.
    del trail
    raiser.raise_(MAIL)
    assert raiser.current == PAGE.join(MAIL)


def test_a_denied_flow_raises_with_every_reason():
    assert WEB.admit(Spoor.PRISTINE) is None
    tainted = Spoor(DataClassification.RESTRICTED, Integrity.UNTRUSTED, [1, 7])
    with pytest.raises(FlowDenied) as denied:
        WEB.admit(tainted)
    error = denied.value
    assert isinstance(error, WolvesError) and error.code == "flow_denied"
    assert WEB.barred_sources == {7}
    assert [violation.kind for violation in error.violations] == [
        "confidentiality_above_clearance",
        "restricted_beyond_boundary",
        "integrity_below_clearance",
        "barred_sources",
    ]
    for violation in error.violations:
        assert json.loads(violation.to_json())["kind"] == violation.kind
        assert str(violation) in str(error)


def test_what_is_admitted_is_what_flows_to_the_ceiling():
    levels = [DataClassification(n) for n in ("public", "internal", "confidential", "restricted")]
    trust = [Integrity.TRUSTED, Integrity.UNTRUSTED]
    sources = [(), (1,), (1, 2)]
    labels = [Spoor(*label) for label in itertools.product(levels, trust, sources)]
    assert len(set(labels)) == len(labels)
    clearances = [
        Clearance(*bounds)
        for bounds in itertools.product(levels, trust, sources, [Reach.LOCAL, Reach.EXTERNAL])
    ]

    def admits(clearance, label):
        try:
            clearance.admit(label)
        except FlowDenied:
            return False
        return True

    for clearance in clearances:
        for label in labels:
            assert admits(clearance, label) == label.flows_to(clearance.ceiling)
    for a, b in itertools.product(clearances[::5], clearances[::7]):
        both = a.attenuate(b)
        for label in labels:
            assert admits(both, label) == (admits(a, label) and admits(b, label))
    assert Clearance.STRICTEST.attenuate(WEB) == Clearance.STRICTEST


def test_values_are_values():
    again = Spoor(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, {2})
    assert again == MAIL and hash(again) == hash(MAIL) and again != PAGE
    assert MAIL != "mail" and not MAIL == None  # noqa: E711
    assert json.loads(MAIL.to_json()) == {
        "confidentiality": "confidential",
        "integrity": "trusted",
        "sources": [2],
    }
    assert copy.deepcopy({"label": MAIL})["label"] is MAIL
    with pytest.raises(AttributeError):
        MAIL.sources = ()


@pytest.mark.parametrize(
    ("sources", "code"),
    [([128], "out_of_range"), ([-1], "out_of_range"), (itertools.repeat(1), "too_many")],
)
def test_sources_are_bounded(sources, code):
    with pytest.raises(InvalidInput) as refused:
        Spoor(DataClassification.PUBLIC, Integrity.TRUSTED, sources)
    assert refused.value.code == code


def test_a_refused_source_is_told_the_range(ranged):
    ranged(lambda source: Spoor(DataClassification.PUBLIC, Integrity.TRUSTED, [source]), 0, 127)
    with pytest.raises(TypeError, match="^expected an iterable, not one str"):
        Spoor(DataClassification.PUBLIC, Integrity.TRUSTED, "1")


def test_no_argument_names_a_stranger(stranger, unnamed):
    trail = Trail(MAIL)
    for call in (trail.raise_, trail.raiser().raise_, MAIL.join, WEB.admit, WEB.attenuate):
        unnamed(call, stranger)
    unnamed(Spoor, DataClassification.PUBLIC, Integrity.TRUSTED, [stranger])


def test_labels_are_not_ordered():
    # They are only partly ordered, and `flows_to` says how.
    with pytest.raises(TypeError):
        MAIL < PAGE


def test_flows_leave_nothing_behind(steady):
    trail = Trail(Spoor.PRISTINE)

    def work():
        trail.raiser().raise_(PAGE).after
        with pytest.raises(FlowDenied):
            WEB.admit(trail.current)

    steady(work, trail, PAGE, WEB)
