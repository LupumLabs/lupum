"""Collections at the Python boundary. test_conformance.py covers their behaviour."""

import gc
import inspect
import sys
from concurrent.futures import ThreadPoolExecutor

import pytest

from rhapsode import (
    CollectionLimits,
    Concurrent,
    Empty,
    MultiValueRegister,
    ObservedMap,
    ObservedSet,
    One,
    Read,
    RhapsodeError,
    Scope,
    peek,
)

STATION = (1 << 32) - 1
CAPS = {
    "max_live": 16_384,
    "max_stations": 4_096,
    "max_runs": 65_536,
    "max_keys": 16_384,
    "max_versions": 16_384,
}

# One edit adds x, and the other ends it.
families = pytest.mark.parametrize(
    "family,edits",
    [
        (MultiValueRegister, (("assign", b"x"), ("clear",))),
        (ObservedSet, (("insert", b"x"), ("remove", b"x"))),
        (ObservedMap, (("put", b"x", b"1"), ("remove", b"x"))),
    ],
)


class IntSubclass(int):
    pass


class BytesSubclass(bytes):
    pass


def edit(owner, name, *args):
    return getattr(owner, name)(*args)


@pytest.mark.parametrize(
    "family,write,read,versions",
    [
        (MultiValueRegister, ("assign",), ("read",), ("versions",)),
        (ObservedMap, ("put", b"k"), ("get", b"k"), ("versions", b"k")),
    ],
)
def test_a_read_names_a_value_only_if_there_is_one(family, write, read, versions):
    a, b = (family(1, exclusive_station=station) for station in (1, 2))
    empty, assigned, other = edit(a, *read), edit(a, *write, b"x"), edit(b, *write, b"y")
    one = edit(a, *read)
    assert a.receive(other.change) is b.receive(assigned.change) is True
    several = edit(a, *read)
    # Records that say the same are equal.
    assert (several, edit(a, *versions)) == (edit(b, *read), edit(b, *versions))
    assert several != one
    assert [(read.kind, read.versions) for read in (empty, one, several)] == [
        ("empty", 0),
        ("one", 1),
        ("concurrent", 2),
    ]
    assert all(isinstance(read, Read) and hash(read) is not None for read in (empty, one, several))
    match empty, one, several:
        case Empty(), One(element, value), Concurrent(2):
            assert (element, value) == (assigned.events[0], b"x")
        case _:
            pytest.fail("no match")
    # Neither of these has a value to mistake for the winner.
    assert not hasattr(empty, "value") and not hasattr(several, "value")


def test_records_show_what_they_are_but_not_what_was_stored():
    secret, limits = b"secret", CollectionLimits(max_runs=3)
    fields = ObservedMap(Scope(1, 2, 3), exclusive_station=4)
    applied = fields.put(secret, secret)
    element = "ElementId(scope=Scope(object=1, domain=2, generation=3), station=4, counter=1)"
    (version,), one = fields.versions(secret), fields.get(secret)
    assert [repr(shown) for shown in (applied.events[0], version, one, fields.get(b""))] == [
        element,
        f"Version(element={element}, value=<6 bytes>)",
        f"One(element={element}, value=<6 bytes>)",
        "Empty()",
    ]
    assert repr(applied) == f"Applied(change=<{len(applied.change)} bytes>, events=<1 events>)"
    assert repr(peek(applied.change)) == f"Header(family='map', kind='change', scope={fields.scope!r})"
    assert eval(repr(fields.scope)) == fields.scope and eval(repr(limits)) == limits
    assert len({limits, CollectionLimits(max_runs=3)}) == 1


def test_a_refusal_has_every_field():
    with pytest.raises(RhapsodeError) as exc:
        ObservedMap(1, exclusive_station=1).receive(b"")
    assert vars(exc.value) == {"code": "InvalidFormat"}
    names = [name for name in vars(RhapsodeError) if not name.startswith("_")]
    assert len(names) == 13 and {getattr(exc.value, name) for name in names} == {None}
    # Only a refusal has a code, so no other error may seem to.
    assert not hasattr(RhapsodeError("made"), "code")


@pytest.mark.parametrize("family,write", [(ObservedSet, ("insert", b"k")), (ObservedMap, ("put", b"k", b"v"))])
def test_a_set_and_a_map_are_containers(family, write):
    owner = family(1, exclusive_station=1)
    assert not owner
    edit(owner, *write)
    edit(owner, *write)
    assert b"k" in owner and b"other" not in owner
    assert len(owner) == 1
    with pytest.raises(TypeError):
        "k" in owner


def test_a_map_keeps_each_value_apart():
    a, b = (ObservedMap(1, exclusive_station=station) for station in (1, 2))
    first = a.put(b"title", b"draft")
    assert b.receive(first.change) is True and b.receive(first.change) is False
    # A put in place of another is two events, and the last one is that of the value.
    second = a.put(b"title", b"final")
    assert [event.counter for event in second.events] == [2, 3]
    assert a.get(b"title").element == second.events[-1]
    other = b.put(b"title", b"review")
    a.put(b"\xff", b"")
    assert a.receive(other.change)
    assert (a.keys(), len(a)) == ((b"title", b"\xff"), 2)
    assert [(v.element, v.value) for v in a.versions(b"title")] == [
        (second.events[-1], b"final"),
        (other.events[-1], b"review"),
    ]
    assert a.versions(b"\xff")[0].value == b"" and a.versions(b"absent") == ()
    # A removal ends what its writer has seen, and no more.
    b.remove(b"title")
    assert b"title" not in b
    assert b.receive(a.changes_since(b.claim())) and b.get(b"title").value == b"final"
    assert a.remove(b"absent").events == ()


def test_a_map_is_not_indexed():
    # A put returns the change to send, and a get can find several values.
    titles = ObservedMap(1, exclusive_station=1)
    titles.put(b"k", b"v")
    with pytest.raises(TypeError):
        titles[b"k"]
    with pytest.raises(TypeError):
        titles[b"k"] = b"w"
    with pytest.raises(TypeError):
        del titles[b"k"]


def test_a_key_and_its_value_fit_one_item():
    a, b = (ObservedMap(1, exclusive_station=station) for station in (1, 2))
    for key in (b"", bytes(1_000), bytes(4_092)):
        value = bytes(4_092 - len(key))
        assert b.receive(a.put(key, value).change)
        assert b.get(key).value == value
        assert b.receive(a.apply_batch([("put", key, value)]).change)
        before = a.snapshot(), a.claim()
        for call in (
            lambda: a.put(key, value + b"\0"),
            lambda: a.apply_batch([("put", b"k", b"v"), ("put", key, value + b"\0")]),
        ):
            with pytest.raises(ValueError):
                call()
        assert (a.snapshot(), a.claim()) == before
    # No such key can be there, and to ask is no mistake.
    longest = bytes(4_096)
    assert a.get(longest).kind == "empty" and longest not in a and not a.remove(longest).events
    for call in (a.get, a.__contains__, a.versions, a.remove):
        with pytest.raises(ValueError):
            call(longest + b"\0")


@families
def test_records_are_values(family, edits):
    a, b = (family(1, exclusive_station=station) for station in (1, 2))
    applied = a.apply_batch([edits[0], edits[0]])
    assert type(applied.events) is tuple and type(applied.change) is bytes
    assert type(a.snapshot()) is type(a.claim()) is type(a.changes_since(b.claim())) is bytes
    first, second = applied.events
    assert first != second and len({first, second, a.scope, b.scope}) == 3
    assert a.scope == first.scope == Scope(1, 0, 0) == Scope(object=1, domain=0, generation=0)
    assert family(a.scope, exclusive_station=3).scope == a.scope
    assert a.limits == CollectionLimits() != CollectionLimits(max_live=1)
    for record, field in (
        (first, "counter"),
        (first.scope, "domain"),
        (applied, "change"),
        (a.limits, "max_live"),
        (a, "limits"),
    ):
        with pytest.raises(AttributeError):
            setattr(record, field, 0)


@families
def test_integers_are_exact_and_in_range(family, edits):
    a = family(1, exclusive_station=0)
    for wrong in (True, 1.0, IntSubclass(2)):
        for call in (
            lambda: family(wrong, exclusive_station=0),
            lambda: family(1, exclusive_station=wrong),
            lambda: Scope(wrong, 0, 0),
            lambda: Scope(1, wrong, 0),
            lambda: Scope(1, 0, wrong),
            *(lambda name=name: CollectionLimits(**{name: wrong}) for name in CAPS),
            *(lambda name=name: a.set_limits(**{name: wrong}) for name in CAPS),
        ):
            with pytest.raises(TypeError):
                call()
    for call in (
        lambda: family(-1, exclusive_station=1),
        lambda: family(1 << 128, exclusive_station=1),
        lambda: family(1, exclusive_station=STATION + 1),
        lambda: Scope(1 << 128, 0, 0),
        lambda: Scope(0, 1 << 128, 0),
        lambda: Scope(0, 0, 1 << 64),
    ):
        with pytest.raises(OverflowError):
            call()
    with pytest.raises(TypeError):
        family((1, 0, 0), exclusive_station=1)
    with pytest.raises(TypeError):
        family(1, 2)
    with pytest.raises(TypeError):
        family(1, exclusive_station=0, limits={})


@families
def test_hard_caps(family, edits):
    a = family(1, exclusive_station=0)
    for field, cap in CAPS.items():
        a.set_limits(**{field: cap})
        assert getattr(a.limits, field) == getattr(CollectionLimits(**{field: cap}), field) == cap
        for call in (CollectionLimits, a.set_limits):
            with pytest.raises(ValueError):
                call(**{field: cap + 1})
    assert a.limits == CollectionLimits(**CAPS)
    write, *_ = edits[0]
    with pytest.raises(ValueError):
        getattr(a, write)(*[bytes(4_097)] * (len(edits[0]) - 1))
    # The map has its own test, since a key and its value share this.
    if family is not ObservedMap:
        with ThreadPoolExecutor(1) as pool:
            result = pool.submit(getattr(a, write), bytes(4_096)).result()
        assert result.events[0].counter == 1


@families
def test_frames_are_capped_before_they_are_read(family, edits):
    a = family(1, exclusive_station=0)
    longest = bytes(70_336_571)
    for call in (a.receive, a.changes_since, lambda frame: family.restore(frame, exclusive_station=0)):
        with pytest.raises(RhapsodeError) as exc:
            call(longest)
        assert exc.value.code == "InvalidFormat"
        with pytest.raises(ValueError):
            call(longest + b"\0")


def test_iteration_shows_what_was_there_at_its_start():
    tags, fields = ObservedSet(1, exclusive_station=1), ObservedMap(1, exclusive_station=1)
    for key in (b"b", b"a"):
        tags.insert(key)
        fields.put(key, key * 2)
    over = iter(tags), iter(fields), iter(fields.items())
    for key in (b"a", b"c"):
        tags.remove(key) if key in tags else tags.insert(key)
        fields.remove(key) if key in fields else fields.put(key, b"")
    assert [list(keys) for keys in over[:2]] == [[b"a", b"b"]] * 2
    assert [(key, read.value) for key, read in over[2]] == [(b"a", b"aa"), (b"b", b"bb")]
    assert (list(tags), dict(fields.items())) == ([b"b", b"c"], {key: fields.get(key) for key in fields})


def test_peek_reads_the_start_of_any_frame():
    # Records have no type here, but a frame of a Rust peer can hold them. Nothing is verified.
    scope = (1 << 128) - 1, 7, (1 << 64) - 1
    header = b"RHAP\x01\x05\x04" + b"".join(part.to_bytes(size, "big") for part, size in zip(scope, (16, 16, 8)))
    for frame in (header, header + b"damaged"):
        told = peek(frame)
        assert (told.family, told.kind, told.scope) == ("records", "abridged_claim", Scope(*scope))
        assert {told, peek(header)} == {told}
    for wrong in (b"", header[:-1], b"\0" + header):
        with pytest.raises(RhapsodeError) as exc:
            peek(wrong)
        assert exc.value.code == "InvalidFormat"
    for wrong in (bytearray(header), BytesSubclass(header), None):
        with pytest.raises(TypeError):
            peek(wrong)


def test_the_signature_tells_the_defaults():
    told = {name: given.default for name, given in inspect.signature(CollectionLimits).parameters.items()}
    assert told == {name: getattr(CollectionLimits(), name) for name in CAPS}


@families
def test_bytes_and_edits_are_exact(family, edits):
    # No edit is tried before all are read, so having no room for one never shows.
    a = family(1, exclusive_station=0, limits=CollectionLimits(max_live=0))
    before = a.snapshot()
    write, *items = edits[0]
    for wrong in (bytearray(), memoryview(b"x"), BytesSubclass(before), [1], 1, None, ""):
        for call in (a.receive, a.changes_since):
            with pytest.raises(TypeError):
                call(wrong)
        for at in range(len(items)):
            with pytest.raises(TypeError):
                edit(a, write, *items[:at], wrong, *items[at + 1 :])
        with pytest.raises(TypeError):
            family.restore(wrong, exclusive_station=0)
    for wrong in (
        ("bad",),
        ("a longer tag", b"x"),
        (),
        ("clear", None),
        (write, bytearray(), *items[1:]),
        (write, *items[1:]),
        (*edits[0], b""),
        list(edits[0]),
    ):
        with pytest.raises(TypeError):
            a.apply_batch([*edits, wrong])
    with pytest.raises(TypeError):
        a.apply_batch(iter(edits))
    assert a.snapshot() == before
    assert a.apply_batch(()).events == a.apply_batch(edits).events[1:] == ()


@families
def test_a_refused_edit_leaves_no_trace(family, edits):
    a = family(1, exclusive_station=3)
    add, end = edits
    assert [event.counter for event in (*edit(a, *add).events, *edit(a, *end).events)] == [1, 2]
    a.set_limits(max_live=0)
    before = a.snapshot(), a.claim()
    for call in (lambda: edit(a, *add), lambda: a.apply_batch([add, end, add])):
        with pytest.raises(RhapsodeError) as exc:
            call()
        assert (exc.value.resource, exc.value.limit, exc.value.required) == ("live", 0, 1)
    with pytest.raises(ValueError):
        a.apply_batch([add, end, (*add[:-1], bytes(4_097))])
    assert (a.snapshot(), a.claim()) == before
    a.set_limits(max_live=1)
    assert [event.counter for event in edit(a, *add).events] == [3]


@families
def test_a_batch_has_no_ceiling_of_its_own(family, edits):
    a, b = (family(1, exclusive_station=station) for station in (1, 2))
    write, *items = edits[0]
    keys = [b"%04d" % at for at in range(3_000)]
    applied = a.apply_batch([(write, key, *items[1:]) for key in keys])
    assert [event.counter for event in applied.events] == list(range(1, 3_001))
    assert b.receive(applied.change) and b.snapshot() == a.snapshot()
    if family is MultiValueRegister:
        assert (b.read().element, b.read().value) == (applied.events[-1], keys[-1])
    else:
        assert b.keys() == tuple(keys)


@families
def test_nothing_enters_an_edit_that_is_under_way(family, edits):
    # Python 3.10 and 3.11 collect garbage, and so run any code, while a receipt is built.
    a = family(1, exclusive_station=1)
    applied, refused = [], []

    def enter(phase, _):
        try:
            applied.append(a.apply_batch([edits[0]]))
        except RuntimeError as error:
            refused.append(error)

    thresholds = gc.get_threshold()
    gc.callbacks.append(enter)
    try:
        gc.set_threshold(1)
        applied.append(a.apply_batch([edits[0]] * 50))
    finally:
        gc.set_threshold(*thresholds)
        gc.callbacks.remove(enter)
    assert refused or sys.version_info >= (3, 12)
    counters = sorted(event.counter for receipt in applied for event in receipt.events)
    assert counters == list(range(1, len(counters) + 1))
