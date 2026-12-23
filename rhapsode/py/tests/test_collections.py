"""Scoped byte collections, bounded admission and canonical Rhapsody v1 records."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from struct import pack

import pytest

from rhapsode import Limits, MultiValueRegister, ObservedSet, RhapsodeError

OBJECT = (1 << 128) - 1
DOMAIN = 1 << 100
GENERATION = (1 << 64) - 1
STATION = (1 << 32) - 1

families = pytest.mark.parametrize(
    "family,edits",
    [
        (MultiValueRegister, (("assign", b"x"), ("clear",))),
        (ObservedSet, (("insert", b"x"), ("remove", b"x"))),
    ],
)


@contextmanager
def refused(code):
    with pytest.raises(RhapsodeError) as exc:
        yield exc
    assert exc.value.code == "ERR_RHAPSODE_" + code


def test_concurrent_equal_assignments_and_resolution():
    a = MultiValueRegister(
        OBJECT, domain=DOMAIN, generation=GENERATION, exclusive_station=0
    )
    b = MultiValueRegister.restore(a.snapshot(), exclusive_station=STATION)
    assert a.read().kind == "empty" and a.read().versions == 0
    x, y = a.assign(b"x"), b.assign(b"x")
    (first,) = x.events
    assert (first.station, first.counter) == (0, 1)
    assert first.identity == a.identity == b.identity
    assert (a.identity.object_id, a.identity.domain, a.identity.generation) == (
        OBJECT,
        DOMAIN,
        GENERATION,
    )
    assert b.receive(x.change).changed and not b.receive(x.change).changed
    assert a.receive(y.change).identity == a.identity
    read = a.read()
    assert read.kind == "concurrent" and read.versions == 2
    assert read.element is None and read.value is None
    assert a.versions() == b.versions()
    assert [v.element.station for v in a.versions()] == [0, STATION]
    assert [v.value for v in a.versions()] == [b"x", b"x"]
    resolved = a.assign(b"")
    b.receive(resolved.change)
    assert b.read().kind == "one" and b.read().versions == 1
    assert b.read().value == b"" and b.read().element == resolved.events[0]
    b.receive(a.clear().change)
    b.receive(y.change)
    assert b.read().kind == "empty" and b.versions() == ()


def test_observed_removal_preserves_concurrent_addition_and_byte_order():
    a = ObservedSet(3, exclusive_station=1)
    b = ObservedSet(3, exclusive_station=2)
    x = a.insert(b"k")
    b.receive(x.change)
    y = b.insert(b"k")
    assert len(b) == b.size == 1
    assert b.additions(b"k") == x.events + y.events
    remove = a.remove(b"k")
    a.receive(y.change)
    b.receive(remove.change)
    b.receive(x.change)
    assert a.additions(b"k") == y.events and b.snapshot() == a.snapshot()
    a.apply_batch([("insert", b"k\0"), ("insert", b""), ("remove", b"absent")])
    assert a.has(b"k") and b"k" in a and b"absent" not in a
    assert a.keys() == (b"", b"k", b"k\0")


@families
def test_restore_bounded_sync_and_writer_frontier(family, edits):
    a = family(1, exclusive_station=1)
    b = family(1, exclusive_station=2)
    a.apply_batch(edits[:1])
    before = a.snapshot()
    restored = family.restore(before, exclusive_station=1)
    assert restored.writer_station == 1
    assert restored.apply_batch(edits[:1]).events[0].counter == 2
    delta = restored.changes_since(b.claim())
    full = restored.changes_since(b.claim(), delta_dot_visits=0)
    assert delta.mode == "delta" and full.mode == "full_state"
    with refused("LIMIT_EXCEEDED"):
        restored.changes_since(
            b.claim(), delta_dot_visits=0, output=Limits(live_bindings=0)
        )
    assert b.receive(delta.change).changed and not b.receive(full.change).changed
    c = family(1, exclusive_station=3)
    c.receive(restored.snapshot())
    assert b.snapshot() == c.snapshot() == restored.snapshot()
    with refused("WRITER_AHEAD") as err:
        a.receive(restored.snapshot())
    assert (err.value.station, err.value.held, err.value.incoming) == (1, 1, 2)
    with refused("WIRE"):
        family.restore(delta.change, exclusive_station=7)
    other = family(1, exclusive_station=7, generation=1)
    with refused("IDENTITY_MISMATCH") as err:
        a.receive(other.snapshot())
    assert err.value.expected == a.identity and err.value.received == other.identity
    with refused("IDENTITY_MISMATCH"):
        a.changes_since(other.claim())
    for invalid in [a.claim(), b"", before[:-1], before + b"x", b"RHAP\x01\xff\x01"]:
        with refused("WIRE"):
            a.receive(invalid)
    assert a.snapshot() == before


@families
def test_batch_and_receive_refusals_preserve_limits_and_next_id(family, edits):
    a = family(0, exclusive_station=0, limits=Limits(live_bindings=0))
    b = family(0, exclusive_station=1)
    change = b.apply_batch(edits[:1]).change
    before = a.snapshot()
    with refused("LIMIT_EXCEEDED") as err:
        a.apply_batch(edits)
    assert (err.value.resource, err.value.limit, err.value.required) == (
        "live_bindings",
        0,
        1,
    )
    with refused("LIMIT_EXCEEDED") as err:
        a.apply_batch(edits, max_operations=1)
    assert (err.value.resource, err.value.limit, err.value.required) == (
        "batch_operations",
        1,
        2,
    )
    with refused("LIMIT_EXCEEDED"):
        a.receive(change)
    with refused("LIMIT_EXCEEDED"):
        family.restore(b.snapshot(), exclusive_station=2, limits=a.limits)
    for invalid in [("bad",), (), ("clear", None), (edits[0][0], bytearray())]:
        with pytest.raises(TypeError):
            a.apply_batch([*edits, invalid])
    assert a.snapshot() == before
    a.set_limits(live_bindings=1, context_exceptions=3)
    assert a.limits == Limits(live_bindings=1, context_exceptions=3)
    assert a.apply_batch([], max_operations=0).events == ()
    receipt = a.apply_batch(edits)
    assert [e.counter for e in receipt.events] == [1, 2]
    assert a.receive(change).changed
    with refused("LIMIT_EXCEEDED"):
        a.set_limits(context_stations=0)
    assert a.limits.context_stations == 1024
    assert type(receipt.events) is tuple and type(receipt.change) is bytes
    with pytest.raises(AttributeError):
        receipt.events[0].counter = 0
    with pytest.raises(AttributeError):
        receipt.change = b""
    with pytest.raises(AttributeError):
        a.limits.live_bindings = 2


@families
def test_conflicting_retained_binding(family, edits):
    a = family(1, exclusive_station=2)
    b = family(1, exclusive_station=2)
    first = a.apply_batch(edits[:1])
    before = a.snapshot()
    with refused("BINDING_CONFLICT") as err:
        a.receive(b.apply_batch([(edits[0][0], b"other")]).change)
    assert err.value.element == first.events[0] and a.snapshot() == before


@families
def test_strict_arguments_and_hard_caps(family, edits):
    class Number(int):
        pass

    for value in [True, 1.0, Number(2)]:
        with pytest.raises(TypeError):
            family(value, exclusive_station=0)
        with pytest.raises(TypeError):
            family(1, exclusive_station=value)
        with pytest.raises(TypeError):
            Limits(context_exceptions=value)
    for value in [-1, 1 << 128]:
        with pytest.raises(OverflowError):
            family(value, exclusive_station=1)
    with pytest.raises(OverflowError):
        family(1, exclusive_station=STATION + 1)
    with pytest.raises(OverflowError):
        family(1, generation=GENERATION + 1, exclusive_station=0)
    with pytest.raises(TypeError):
        family(1, 2)
    with pytest.raises(TypeError):
        family(1, exclusive_station=0, limits={})
    a = family(1, exclusive_station=0)
    for field, cap in [
        ("live_bindings", 16384),
        ("context_stations", 4096),
        ("context_exceptions", 65536),
    ]:
        with pytest.raises(ValueError):
            a.set_limits(**{field: cap + 1})
    with pytest.raises(ValueError):
        a.changes_since(a.claim(), delta_dot_visits=1_048_577)
    with pytest.raises(ValueError):
        a.apply_batch([], max_operations=1025)
    with refused("LIMIT_EXCEEDED"):
        a.apply_batch([None] * 1025)
    with pytest.raises(TypeError):
        a.apply_batch(iter(edits))
    write = getattr(a, edits[0][0])
    for invalid in [bytearray(), memoryview(b"x"), [1], 1, None, ""]:
        with pytest.raises(TypeError):
            write(invalid)
        with pytest.raises(TypeError):
            a.receive(invalid)
    with pytest.raises(ValueError):
        write(bytes(4097))
    with ThreadPoolExecutor(max_workers=1) as pool:
        result = pool.submit(write, bytes(4096)).result()
    assert result.events[0].counter == 1
    assert type(a.snapshot()) is bytes and type(a.claim()) is bytes


@families
def test_v1_dense_prefix_counter_exhaustion(family, edits):
    # A single compact station row at u64::MAX, with no surviving bindings.
    tag = 1 if family is MultiValueRegister else 2
    frame = (
        b"RHAP"
        + bytes((1, tag, 3))
        + bytes(40)
        + pack(">BIIQII", 1, 1, 7, GENERATION, 0, 0)
    )
    a = family.restore(frame, exclusive_station=7)
    assert a.snapshot() == frame
    with refused("COUNTER_EXHAUSTED") as err:
        a.apply_batch(edits)
    assert err.value.station == 7
    assert a.snapshot() == frame


def test_golden_frames_match_every_binding():
    path = Path(__file__).parents[2] / "tests/fixtures/collections-v1.txt"
    if not path.is_file():
        pytest.skip("requires the repository fixtures")
    lines = path.read_text(encoding="utf-8").splitlines()
    golden = dict(line.split(" ", 1) for line in lines if not line.startswith("#"))

    def pair(family):
        scope = {"domain": 7, "generation": 3}
        object_id = 0x000102030405060708090A0B0C0D0E0F
        return [family(object_id, **scope, exclusive_station=s) for s in (0x10111213, 7)]

    ada, bea = pair(MultiValueRegister)
    frames = {"register-assign": ada.assign(b"draft").change}
    frames["register-concurrent"] = bea.assign(b"\xff\0").change
    ada.receive(frames["register-concurrent"])
    bea.receive(frames["register-assign"])
    frames["register-claim"] = bea.claim()
    batch = ada.apply_batch([("clear",), ("assign", b"")])
    frames["register-batch"] = batch.change
    frames["register-delta"] = ada.changes_since(frames["register-claim"]).change
    frames["register-snapshot"] = ada.snapshot()
    frames["register-latest"] = ada.assign(b"final").change

    ada, bea = pair(ObservedSet)
    frames["set-insert"] = ada.insert(b"k").change
    bea.receive(frames["set-insert"])
    frames["set-concurrent"] = bea.insert(b"k").change
    batch = ada.apply_batch([("remove", b"k"), ("insert", b"k\0"), ("insert", b"")])
    frames["set-batch"] = batch.change
    frames["set-claim"] = bea.claim()
    frames["set-delta"] = ada.changes_since(frames["set-claim"]).change
    ada.receive(frames["set-concurrent"])
    frames["set-snapshot"] = ada.snapshot()
    assert {name: frame.hex() for name, frame in frames.items()} == golden


def test_lost_middle_assignment_leaves_no_superseded_version():
    source = MultiValueRegister(1, exclusive_station=0)
    peer = MultiValueRegister(
        1, exclusive_station=1, limits=Limits(context_exceptions=0)
    )
    peer.receive(source.assign(b"a").change)
    source.assign(b"b")
    peer.receive(source.assign(b"c").change)
    assert peer.read().value == b"c"
    assert source.snapshot() == peer.snapshot()


def test_sparse_set_change_refused_but_compact_state_fits():
    source = ObservedSet(1, exclusive_station=0)
    peer = ObservedSet(1, exclusive_station=1, limits=Limits(context_exceptions=0))
    source.insert(b"a")
    source.insert(b"b")
    change = source.insert(b"c").change
    with refused("LIMIT_EXCEEDED") as err:
        peer.receive(change)
    assert err.value.resource == "context_exceptions" and err.value.limit == 0
    assert peer.keys() == ()
    full = source.changes_since(peer.claim(), delta_dot_visits=0, output=peer.limits)
    peer.receive(full.change)
    assert source.snapshot() == peer.snapshot()


def test_family_and_wire_coverage_checks():
    a = MultiValueRegister(0, exclusive_station=0)
    b = ObservedSet(0, exclusive_station=1)
    assigned = a.assign(b"x")
    with refused("WIRE"):
        b.receive(assigned.change)
    with refused("WIRE"):
        a.changes_since(b.claim())
    with refused("WIRE"):
        MultiValueRegister.restore(b.snapshot(), exclusive_station=1)
    # One live binding follows an empty context. No dot can be admitted.
    frame = b"RHAP\x01\x01\x01" + bytes(40) + pack(">BIIIQI", 1, 0, 1, 0, 1, 1) + b"x"
    with refused("UNCOVERED_BINDING") as err:
        a.receive(frame)
    assert err.value.element == assigned.events[0]
    assert a.read().value == b"x"
