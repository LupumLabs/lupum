"""Text at the Python boundary. test_conformance.py covers its behaviour."""

from concurrent.futures import ThreadPoolExecutor

import pytest

from rhapsode import RhapsodeError, Text


class IntSubclass(int):
    pass


class BytesSubclass(bytes):
    pass


class StrSubclass(str):
    pass


def test_integers_are_exact_and_in_range():
    for wrong in (True, IntSubclass(0), 0.0):
        for call in (
            lambda: Text(wrong, exclusive_station=1),
            lambda: Text(1, exclusive_station=wrong),
            lambda: Text(1, exclusive_station=1, max_retained=wrong),
            lambda: Text(1, exclusive_station=1).insert(wrong, ""),
        ):
            with pytest.raises(TypeError):
                call()
    for document, station in ((1 << 128, 1), (-1, 1), (1, -1), (1, 1 << 32)):
        with pytest.raises(OverflowError):
            Text(document, exclusive_station=station)
    # A larger cap is refused rather than lowered.
    with pytest.raises(ValueError):
        Text(1, exclusive_station=1, max_retained=Text.MAX_RETAINED + 1)


def test_frames_are_exact_bytes():
    doc = Text(1, exclusive_station=1)
    frame, claim = doc.snapshot(), doc.claim()
    assert type(frame) is type(claim) is type(doc.insert(0, "")) is bytes
    for wrong in (BytesSubclass, bytearray, memoryview):
        for call, given in (
            (lambda frame: Text.restore(frame, exclusive_station=2), frame),
            (doc.receive, frame),
            (doc.changes_since, claim),
        ):
            with pytest.raises(TypeError):
                call(wrong(given))
    with pytest.raises(RhapsodeError):
        doc.changes_since(bytes(28_000_035))
    with pytest.raises(ValueError):
        doc.changes_since(bytes(28_000_036))


def test_text_is_exact_and_well_formed():
    doc = Text((1 << 128) - 1, exclusive_station=1)
    assert not doc
    doc.insert(0, "🐺\0e\u0301")
    assert len(doc) == 4 and doc.document == (1 << 128) - 1
    before = doc.snapshot()
    with pytest.raises(UnicodeError):
        doc.replace(0, 1, "\udfff")
    with pytest.raises(TypeError):
        doc.insert(0, StrSubclass("a"))
    with pytest.raises(ValueError):
        doc.insert(0, "a" * 1_000_001)
    assert doc.snapshot() == before


def test_an_owner_works_from_another_thread():
    doc = Text(1, exclusive_station=1)
    with ThreadPoolExecutor(1) as pool:
        pool.submit(doc.insert, 0, "a").result()
    assert doc.text() == "a"
