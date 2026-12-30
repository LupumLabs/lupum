"""Checkpoints at the Python boundary. test_conformance.py covers their behaviour."""

import os
from contextlib import contextmanager

import pytest

from rhapsode import RhapsodeError, Text

if os.name != "posix":
    pytest.skip("Unix checkpoint store", allow_module_level=True)

from rhapsode import DurableText, Manifest, Receipt, ViewVersion

DOCUMENT = (1 << 128) - 1


class IntSubclass(int):
    pass


def manifest(document=DOCUMENT, **changes):
    return Manifest(document, **{"quotas": {0: 8, 1: 8}, "operation_limit": 10, "max_retained": 16, **changes})


OPTIONS = {"exclusive_station": 0, "max_checkpoint_bytes": 1 << 20}


@contextmanager
def refused(code):
    with pytest.raises(RhapsodeError) as exc:
        yield exc
    assert exc.value.code == code


def test_views_and_receipts_are_values(tmp_path):
    # A directory may be a path or a str.
    with DurableText.create(tmp_path, manifest(), **OPTIONS) as writer:
        view = writer.view_version()
        accepted = writer.insert(1, view, 0, "a")
        assert type(writer.snapshot()) is type(writer.claim()) is bytes
    with DurableText.open(str(tmp_path), manifest(quotas={1: 8, 0: 8}), **OPTIONS) as writer:
        found, repeated = writer.receipt(1, view, 0, 0, "a"), writer.insert(1, view, 0, "a")
    assert {type(record) for record in (accepted, found, repeated)} == {Receipt}
    assert {accepted, found, repeated} == {accepted}
    assert type(view) is ViewVersion
    assert {view, ViewVersion(document=DOCUMENT, station=0, revision=0)} == {view}
    for record, field in ((view, "revision"), (accepted, "debit")):
        with pytest.raises(AttributeError):
            setattr(record, field, 1)


def test_records_show_no_stored_text(tmp_path):
    base = Text(DOCUMENT, exclusive_station=1, max_retained=32)
    base.insert(0, "private")
    shared = manifest(base=base.snapshot(), max_retained=32)
    with DurableText.create(tmp_path, shared, **OPTIONS) as writer:
        view = writer.view_version()
        receipts = [writer.insert(1, view, 7, "!"), writer.delete(2, writer.view_version(), 0, 8)]
    assert eval(repr(view)) == view
    assert repr(shared) == f"Manifest(document={DOCUMENT}, quotas=<2 stations>, operation_limit=10, max_retained=32)"
    assert [repr(receipt) for receipt in receipts] == [
        "Receipt(operation=1, station=0, debit=1, first_counter=1)",
        "Receipt(operation=2, station=0, debit=0, first_counter=None)",
    ]


def test_the_context_manager_passes_exceptions_on_and_closes(tmp_path):
    writer = DurableText.create(tmp_path, manifest(), **OPTIONS)
    with pytest.raises(LookupError):
        with writer as entered:
            assert entered is writer
            raise LookupError
    for call in (writer.text, writer.__enter__):
        with refused("Closed"):
            call()


def test_edit_arguments_are_exact(tmp_path):
    with DurableText.create(tmp_path, manifest(), **OPTIONS) as writer:
        view = writer.view_version()
        for calls, error in (
            ([(wrong, view, 0, "a") for wrong in (True, 1.0, None)], TypeError),
            ([(1, (DOCUMENT, 0, 0), 0, "a")], TypeError),
            ([(1 << 32, view, 0, "a")], OverflowError),
            ([(0, view, 0, "a")], ValueError),
            ([(1, view, 0, "\ud800")], UnicodeEncodeError),
            ([(1, view, 0, "x" * 1_000_001)], ValueError),
        ):
            for operation, view_version, offset, text in calls:
                with pytest.raises(error):
                    writer.insert(operation, view_version, offset, text)
                with pytest.raises(error):
                    writer.receipt(operation, view_version, offset, offset, text)
        with pytest.raises(TypeError):
            writer.receive(bytearray(writer.snapshot()))
        with pytest.raises(ValueError):
            writer.changes_since(bytes(28_000_036))
        assert writer.view_version() == view
    for scope in ((1 << 128, 0, 0), (DOCUMENT, 1 << 32, 0), (DOCUMENT, 0, 1 << 64)):
        with pytest.raises(OverflowError):
            ViewVersion(*scope)


def test_manifests_are_checked_values():
    held = manifest()
    assert (held.document, held.quotas, held.operation_limit, held.max_retained) == (DOCUMENT, {0: 8, 1: 8}, 10, 16)
    held.quotas[2] = 8
    history = Text(DOCUMENT, exclusive_station=1)
    empty = history.snapshot()
    history.insert(0, "x")
    assert held == manifest() == manifest(quotas={1: 8, 0: 8}) == manifest(base=empty)
    for other in (
        {"document": 1},
        {"quotas": {0: 8}},
        {"operation_limit": 9},
        {"max_retained": 17},
        {"max_retained": 17, "base": history.snapshot()},
    ):
        assert manifest(**other) != held
    assert Manifest(1, quotas={0: 1}, operation_limit=1).max_retained == 100_000
    with pytest.raises(AttributeError):
        held.document = 1
    for changes, error in (
        ({"document": 1 << 128}, OverflowError),
        ({"max_retained": 1_000_001}, ValueError),
        ({"quotas": {}}, "RosterSize"),
        ({"quotas": dict.fromkeys(range(65_537), 0)}, "RosterSize"),
        ({"quotas": {0: True}}, TypeError),
        ({"quotas": {IntSubclass(0): 1}}, TypeError),
        ({"quotas": [(0, 1)]}, TypeError),
        ({"quotas": {1 << 32: 0}}, OverflowError),
        ({"base": bytearray(empty)}, TypeError),
        ({"base": Text(1, exclusive_station=1).snapshot()}, "DocumentMismatch"),
    ):
        with refused(error) if isinstance(error, str) else pytest.raises(error):
            manifest(**changes)


@pytest.mark.parametrize("start", [DurableText.create, DurableText.open])
def test_arguments_are_checked_before_the_directory_is_touched(tmp_path, start):
    for changes, error in (
        ({"exclusive_station": -1}, OverflowError),
        ({"exclusive_station": 2}, "NotEnrolled"),
        ({"max_checkpoint_bytes": 0}, ValueError),
        ({"max_checkpoint_bytes": (256 << 20) + 1}, ValueError),
    ):
        with refused(error) if isinstance(error, str) else pytest.raises(error):
            start(tmp_path, manifest(), **{**OPTIONS, **changes})
    for directory in ("", "\0", "a" * 4_097, "é" * 2_049):
        with pytest.raises(ValueError):
            start(directory, manifest(), **OPTIONS)
    with pytest.raises(TypeError):
        start(os.fsencode(tmp_path), manifest(), **OPTIONS)
    with pytest.raises(TypeError):
        start(tmp_path, {0: 8, 1: 8}, **OPTIONS)
    assert not list(tmp_path.iterdir())


def test_errors_show_neither_paths_nor_text(tmp_path):
    @contextmanager
    def redacted(code):
        with refused(code) as exc:
            yield
        assert str(tmp_path) not in str(exc.value)
        assert "private" not in str(exc.value)
        assert exc.value.__cause__ is None

    checkpoint = tmp_path / "checkpoint"
    with redacted("OpenFailed"):
        DurableText.open(tmp_path / "private", manifest(), **OPTIONS)
    with DurableText.create(tmp_path, manifest(), **OPTIONS) as writer:
        view = writer.view_version()
        bounded = {**OPTIONS, "max_checkpoint_bytes": checkpoint.stat().st_size}
        with DurableText.open(tmp_path, manifest(), **bounded) as limited:
            with redacted("OutcomeUnknown"):
                limited.insert(1, view, 0, "private")
        writer.insert(1, view, 0, "private")
        with redacted("OperationReused"):
            writer.insert(1, view, 0, "private2")
        whole = checkpoint.read_bytes()
        checkpoint.write_bytes(whole[:-1] + bytes([whole[-1] ^ 1]))
        with redacted("ChecksumMismatch"):
            DurableText.open(tmp_path, manifest(), **OPTIONS)
        saved = checkpoint.rename(tmp_path / "private")
        checkpoint.symlink_to(saved)
        with redacted("LoadFailed"):
            writer.reload()
