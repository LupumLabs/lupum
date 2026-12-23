from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from rhapsode import RhapsodeError, Text


def test_scalar_offsets_and_refused_edits():
    doc = Text((1 << 128) - 1, exclusive_station=(1 << 32) - 1)
    doc.insert(0, "🐺\0e\u0301")
    assert len(doc) == 4
    doc.replace(1, 2, "☕")
    assert doc.text() == "🐺☕e\u0301"
    before = doc.snapshot()
    with pytest.raises(UnicodeError):
        doc.replace(0, 1, "\udfff")
    with pytest.raises(RhapsodeError) as exc:
        doc.delete(3, 2)
    assert exc.value.code == "ERR_RHAPSODE_INVALID_RANGE"
    assert (exc.value.start, exc.value.end, exc.value.length) == (3, 2, 4)
    assert doc.snapshot() == before
    assert Text.restore(before, exclusive_station=0).document == (1 << 128) - 1


def test_concurrent_insertion_survives_removal_and_duplicate_delivery():
    alice = Text(10, exclusive_station=1)
    alice.insert(0, "ab")
    original = alice.snapshot()
    bob = Text.restore(original, exclusive_station=2)
    alice.delete(0, 2)
    with ThreadPoolExecutor(1) as pool:
        pool.submit(bob.insert, 1, "c").result()
    a, b = alice.snapshot(), bob.snapshot()
    alice.receive(b)
    bob.receive(a)
    alice.receive(b)
    bob.receive(original)
    assert alice.text() == "c"
    assert alice.snapshot() == bob.snapshot()


def test_deleted_positions_still_charge_capacity():
    doc = Text(7, exclusive_station=0, max_retained=1)
    doc.insert(0, "x")
    doc.delete(0, 1)
    before = doc.snapshot()
    peer = Text(7, exclusive_station=1)
    peer.insert(0, "y")
    with pytest.raises(RhapsodeError) as exc:
        doc.receive(peer.snapshot())
    assert exc.value.code == "ERR_RHAPSODE_CAPACITY"
    assert (exc.value.limit, exc.value.required) == (1, 2)
    with pytest.raises(RhapsodeError):
        doc.insert(0, "z")
    assert before == doc.snapshot()
    recovered = Text.restore(before, exclusive_station=2, max_retained=2)
    recovered.receive(peer.snapshot())
    assert recovered.text() == "y"


def test_receive_checks_authority_and_frame_before_mutation():
    doc = Text(7, exclusive_station=0)
    before = doc.snapshot()
    peer = Text(7, exclusive_station=0)
    peer.insert(0, "x")
    frame = peer.snapshot()
    with pytest.raises(RhapsodeError) as exc:
        doc.receive(frame)
    assert exc.value.code == "ERR_RHAPSODE_WRITER_AHEAD"
    assert (exc.value.station, exc.value.held, exc.value.incoming) == (0, 0, 1)
    for data, kind in [
        (Text(8, exclusive_station=1).snapshot(), "DOCUMENT_MISMATCH"),
        (frame[1:], "WIRE"),
        (frame[:-1] + bytes([frame[-1] ^ 1]), "CHECKSUM_MISMATCH"),
    ]:
        with pytest.raises(RhapsodeError) as exc:
            doc.receive(data)
        assert exc.value.code == "ERR_RHAPSODE_" + kind
    assert doc.snapshot() == before


def test_no_numeric_coercion_or_silent_limit_clamping():
    class Derived(int):
        pass

    for wrong in (True, Derived(0), 0.0):
        with pytest.raises(TypeError):
            Text(1, exclusive_station=wrong)
    with pytest.raises(OverflowError):
        Text(1 << 128, exclusive_station=1)
    with pytest.raises(OverflowError):
        Text(1, exclusive_station=-1)
    with pytest.raises(ValueError):
        Text(1, exclusive_station=1, max_retained=1_000_001)

    class Frame(bytes):
        pass

    doc = Text(1, exclusive_station=1)
    with pytest.raises(TypeError):
        Text.restore(Frame(doc.snapshot()), exclusive_station=2)
    with pytest.raises(TypeError):
        doc.receive(bytearray(doc.snapshot()))
    with pytest.raises(ValueError):
        doc.insert(0, "a" * 1_000_001)
    assert not doc


def test_v1_snapshot_from_node_preserves_non_bmp_character_and_dot():
    frame = bytes.fromhex(
        "52484150534e5001000102030405060708090a0b0c0d0e0f0000003c"
        "010000000000000001101112130000000000000001000100000000000000000001000010111213"
        "010000000110111213000000000000000100000000"
        "000000011011121300000000000000010001f43a53f0ccee"
    )
    doc = Text.restore(frame, exclusive_station=5)
    assert doc.document == 0x000102030405060708090A0B0C0D0E0F
    assert doc.text() == "🐺"
    assert doc.snapshot() == frame


def test_golden_frames_match_every_binding():
    path = Path(__file__).parents[2] / "tests/fixtures/text-v1.txt"
    if not path.is_file():
        pytest.skip("requires the repository fixtures")
    lines = path.read_text(encoding="utf-8").splitlines()
    golden = dict(line.split(" ", 1) for line in lines if not line.startswith("#"))
    document = 0x000102030405060708090A0B0C0D0E0F
    ada, bea = Text(document, exclusive_station=0x10111213), Text(document, exclusive_station=7)
    frames = {"insert": ada.insert(0, "a🐺")}
    bea.receive(frames["insert"])
    frames["replace"] = ada.replace(1, 2, "e\u0301")
    frames["concurrent"] = bea.insert(0, "☕ ")
    bea.receive(frames["replace"])
    ada.receive(frames["concurrent"])
    assert ada.text() == bea.text() == "☕ ae\u0301"
    frames["claim"] = bea.claim()
    frames["current"] = ada.changes_since(frames["claim"])
    frames["fresh-claim"] = Text(document, exclusive_station=0).claim()
    frames["history"] = ada.changes_since(frames["fresh-claim"])
    frames["snapshot"] = ada.snapshot()
    assert {name: frame.hex() for name, frame in frames.items()} == golden


def test_early_changes_are_refused_until_a_claim_fetches_their_history():
    ada, bea = Text(9, exclusive_station=1), Text(9, exclusive_station=2)
    ada.insert(0, "ab")
    late = ada.delete(0, 1)
    before = bea.snapshot()
    with pytest.raises(RhapsodeError) as exc:
        bea.receive(late)
    assert exc.value.code == "ERR_RHAPSODE_PREMATURE"
    assert (exc.value.station, exc.value.counter) == (1, 1)
    assert bea.snapshot() == before
    bea.receive(ada.changes_since(bea.claim()))
    bea.receive(late)
    assert bea.text() == "b"
    assert bea.snapshot() == ada.snapshot()


def test_claims_and_changes_are_distinct_checked_frames():
    doc = Text(9, exclusive_station=1)
    change, claim = doc.insert(0, "x"), doc.claim()
    before = doc.snapshot()
    foreign = Text(8, exclusive_station=1).claim()
    small = Text(9, exclusive_station=2, max_retained=0)
    for call, frame, kind in [
        (doc.receive, claim, "WIRE"),
        (doc.changes_since, change, "WIRE"),
        (doc.changes_since, before, "WIRE"),
        (doc.changes_since, foreign, "DOCUMENT_MISMATCH"),
        (doc.changes_since, claim[:-1] + bytes([claim[-1] ^ 1]), "CHECKSUM_MISMATCH"),
        (doc.receive, change[:-1] + bytes([change[-1] ^ 1]), "CHECKSUM_MISMATCH"),
        (small.changes_since, before, "WIRE"),
        (small.changes_since, claim, "CAPACITY"),
        (small.receive, change, "CAPACITY"),
    ]:
        with pytest.raises(RhapsodeError) as exc:
            call(frame)
        assert exc.value.code == "ERR_RHAPSODE_" + kind
    with pytest.raises(TypeError):
        doc.changes_since(bytearray(claim))
    assert doc.snapshot() == before
