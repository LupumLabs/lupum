"""Unix checkpoint ownership, admission and retry decisions."""

import os
from contextlib import contextmanager

import pytest

from rhapsode import RhapsodeError, Text

if os.name != "posix":
    pytest.skip("Unix checkpoint store", allow_module_level=True)

from rhapsode import DurableText, Receipt, ViewVersion


DOCUMENT = (1 << 128) - 1


def options(**changes):
    return {
        "document": DOCUMENT,
        "exclusive_station": 0,
        "max_retained": 16,
        "quotas": [(0, 8), (1, 8)],
        "operation_limit": 10,
        "max_checkpoint_bytes": 1 << 20,
        **changes,
    }


@contextmanager
def refused(code):
    with pytest.raises(RhapsodeError) as exc:
        yield exc
    assert exc.value.code == "ERR_RHAPSODE_" + code


def test_scalar_decisions_survive_close_and_reopen(tmp_path):
    value = "🎼e\u0301"
    with DurableText.create(tmp_path, **options()) as writer:
        view = writer.view_version()
        assert view == ViewVersion(document=DOCUMENT, station=0, revision=0)
        assert writer.receipt(1, view, 0, 0, value) is None
        accepted = writer.insert(1, view, 0, value)
        assert isinstance(accepted, Receipt)
        assert (accepted.operation, accepted.station) == (1, 0)
        assert (accepted.debit, accepted.first_counter) == (3, 1)
        with pytest.raises(AttributeError):
            view.revision = 1
        with pytest.raises(AttributeError):
            accepted.debit = 0

        next_view = writer.view_version()
        writer.replace(2, next_view, 1, 3, "é")
        assert writer.text() == "🎼é"
        deletion = writer.delete(3, writer.view_version(), 0, 2)
        assert (deletion.debit, deletion.first_counter) == (0, None)
        frame = writer.snapshot()
        claim = writer.claim()
        assert type(frame) is type(claim) is bytes

    writer.close()
    for call in (
        writer.__enter__,
        writer.view_version,
        writer.text,
        writer.snapshot,
        writer.claim,
        lambda: writer.changes_since(claim),
        writer.reload,
        lambda: writer.receive(frame),
        lambda: writer.receipt(1, view, 0, 0, value),
        lambda: writer.insert(1, view, 0, value),
    ):
        with refused("CLOSED"):
            call()

    saved = ViewVersion(DOCUMENT, 0, 0)
    assert {saved, view} == {view}
    with DurableText.open(str(tmp_path), **options(quotas=((1, 8), (0, 8)))) as resumed:
        assert resumed.text() == ""
        assert resumed.snapshot() == frame
        assert resumed.receipt(1, saved, 0, 0, value) == accepted
        assert {resumed.insert(1, saved, 0, value), accepted} == {accepted}
        assert resumed.view_version().revision == 3
        for intent in (
            (next_view, 0, 0, value),
            (saved, 0, 1, value),
            (saved, 0, 0, "🎼é"),
        ):
            with refused("INTENT_CONFLICT"):
                resumed.receipt(1, *intent)
            with refused("INTENT_CONFLICT"):
                resumed.replace(1, *intent)
        assert resumed.insert(4, resumed.view_version(), 0, "!").first_counter == 5


def test_context_manager_propagates_exception_and_closes(tmp_path):
    writer = DurableText.create(tmp_path, **options())
    with pytest.raises(LookupError):
        with writer as entered:
            assert entered is writer
            raise LookupError
    with refused("CLOSED"):
        writer.text()


def test_stale_handle_resolves_the_winner_only_after_reload(tmp_path):
    with refused("MISSING_CHECKPOINT"):
        DurableText.open(tmp_path, **options())
    with DurableText.create(tmp_path, **options()) as writer:
        with refused("ALREADY_INITIALIZED"):
            DurableText.create(tmp_path, **options())
        for changes in ({"exclusive_station": 1}, {"operation_limit": 11}):
            with refused("IDENTITY_MISMATCH"):
                DurableText.open(tmp_path, **options(**changes))
        with DurableText.open(tmp_path, **options()) as stale:
            view = stale.view_version()
            accepted = writer.insert(1, view, 0, "A")
            with refused("STALE"):
                stale.insert(1, view, 0, "B")
            assert stale.text() == ""
            with refused("INACTIVE"):
                stale.receipt(1, view, 0, 0, "A")
            with refused("INACTIVE"):
                stale.insert(1, view, 0, "B")
            stale.reload()
            assert stale.text() == "A"
            assert stale.receipt(1, view, 0, 0, "A") == accepted
            with refused("INTENT_CONFLICT"):
                stale.receipt(1, view, 0, 0, "B")
            with refused("VIEW_CHANGED"):
                stale.insert(2, view, 0, "B")


def test_refusals_preserve_next_operation_and_remaining_quota(tmp_path):
    config = options(quotas=[[0, 1]], operation_limit=2)
    with DurableText.create(tmp_path, **config) as writer:
        view = writer.view_version()
        with refused("OUT_OF_ORDER"):
            writer.insert(2, view, 0, "a")
        with refused("INVALID_RANGE"):
            writer.insert(1, view, 1, "a")
        with refused("NO_RIGHTS"):
            writer.insert(1, view, 0, "ab")
        with refused("VIEW_AUTHORITY"):
            writer.insert(1, ViewVersion(DOCUMENT, 1, 0), 0, "a")
        with refused("VIEW_AUTHORITY"):
            writer.receipt(1, ViewVersion(1, 0, 0), 0, 0, "a")
        with pytest.raises(ValueError):
            writer.insert(0, view, 0, "a")
        for invalid in (True, 1.0, None):
            with pytest.raises(TypeError):
                writer.insert(invalid, view, 0, "a")
        with pytest.raises(TypeError):
            writer.insert(1, (DOCUMENT, 0, 0), 0, "a")
        with pytest.raises(OverflowError):
            ViewVersion(DOCUMENT, 0, 1 << 64)
        with pytest.raises(OverflowError):
            writer.insert(1 << 32, view, 0, "a")
        with pytest.raises(UnicodeEncodeError):
            writer.insert(1, view, 0, "\ud800")
        with pytest.raises(ValueError):
            writer.receipt(1, view, 0, 0, "x" * 1_000_001)
        assert writer.view_version() == view
        accepted = writer.insert(1, view, 0, "a")
        with refused("NO_RIGHTS"):
            writer.insert(2, writer.view_version(), 0, "a")
        writer.delete(2, writer.view_version(), 0, 1)
        with refused("JOURNAL_FULL"):
            writer.delete(3, writer.view_version(), 0, 0)
        assert writer.insert(1, view, 0, "a") == accepted
        assert writer.text() == ""


def test_zero_debit_edit_consumes_a_journal_slot(tmp_path):
    station = (1 << 32) - 1
    config = options(
        exclusive_station=station,
        quotas=[(station, 0)],
        max_retained=0,
        operation_limit=1,
    )
    with DurableText.create(tmp_path, **config) as writer:
        view = writer.view_version()
        accepted = writer.replace(1, view, 0, 0, "")
        assert accepted.station == station
        assert (accepted.debit, accepted.first_counter) == (0, None)
    with DurableText.open(tmp_path, **config) as resumed:
        assert resumed.receipt(1, view, 0, 0, "") == accepted
        with refused("JOURNAL_FULL"):
            resumed.delete(2, resumed.view_version(), 0, 0)


def test_shared_base_and_peer_history_do_not_share_decisions(tmp_path):
    seed = Text(DOCUMENT, exclusive_station=0)
    seed.insert(0, "base")
    shared = options(base=seed.snapshot(), quotas=[(0, 1), (1, 1)], max_retained=6)
    peer_path = tmp_path / "peer"
    peer_path.mkdir()
    with (
        DurableText.create(tmp_path, **shared) as local,
        DurableText.create(peer_path, **{**shared, "exclusive_station": 1}) as peer,
    ):
        prior = local.view_version()
        peer.insert(1, peer.view_version(), 4, "!")
        local.receive(peer.snapshot())
        local.receive(peer.snapshot())
        assert local.view_version().revision == 1
        assert local.text() == "base!"
        assert local.receipt(1, prior, 0, 0, "x") is None
        with refused("VIEW_CHANGED"):
            local.insert(1, prior, 0, "x")
        assert local.insert(1, local.view_version(), 0, "x").first_counter == 5
        peer.receive(local.snapshot())
        assert local.snapshot() == peer.snapshot()

    with DurableText.open(tmp_path, **shared) as resumed:
        assert resumed.text() == "xbase!"
        with refused("NO_RIGHTS"):
            resumed.insert(2, resumed.view_version(), 0, "x")
        with refused("DOCUMENT_MISMATCH"):
            resumed.receive(Text(1, exclusive_station=0).snapshot())
        for station, text, code in (
            (2, "a", "STATION"),
            (1, "ab", "QUOTA"),
            (1, "a", "BASE"),
        ):
            incompatible = Text(DOCUMENT, exclusive_station=station)
            incompatible.insert(0, text)
            with refused(code):
                resumed.receive(incompatible.snapshot())
        with refused("WIRE"):
            resumed.receive(b"")
        assert resumed.view_version().revision == 2


def test_changes_commit_and_fence_like_snapshots(tmp_path):
    slots = [tmp_path / name for name in ("local", "peer")]
    for path in slots:
        path.mkdir()
    with (
        DurableText.create(slots[0], **options()) as local,
        DurableText.create(slots[1], **options(exclusive_station=1)) as peer,
    ):
        peer.insert(1, peer.view_version(), 0, "ab")
        first, held = peer.changes_since(local.claim()), peer.claim()
        peer.delete(2, peer.view_version(), 0, 1)
        second = peer.changes_since(held)
        with refused("PREMATURE"):
            local.receive(second)
        assert local.view_version().revision == 0
        local.receive(first)
        local.receive(first)
        assert (local.text(), local.view_version().revision) == ("ab", 1)
        local.receive(second)
        assert local.snapshot() == peer.snapshot()

        ahead = Text(DOCUMENT, exclusive_station=0)
        with refused("WRITER_AHEAD"):
            local.receive(ahead.insert(0, "x"))
        with refused("WRITER_AHEAD"):
            local.changes_since(ahead.claim())
        with refused("INACTIVE"):
            local.insert(1, local.view_version(), 0, "b")
    with DurableText.open(slots[0], **options()) as resumed:
        assert resumed.text() == "b"


@pytest.mark.parametrize("witness", [
    lambda writer, ahead, _: writer.receive(ahead.snapshot()),
    lambda writer, _, change: writer.receive(change),
    lambda writer, ahead, _: writer.changes_since(ahead.claim()),
], ids=["snapshot", "change", "claim"])
def test_witnessed_local_prefix_must_be_recovered_before_allocation(tmp_path, witness):
    with DurableText.create(tmp_path, **options()) as writer:
        ahead = Text(DOCUMENT, exclusive_station=0)
        change = ahead.insert(0, "a")
        with refused("WRITER_AHEAD"):
            witness(writer, ahead, change)
        with refused("RECOVERY_BEHIND"):
            writer.reload()
        with refused("INACTIVE"):
            writer.insert(1, writer.view_version(), 0, "b")
        with DurableText.open(tmp_path, **options()) as recovered:
            recovered.insert(1, recovered.view_version(), 0, "a")
        writer.reload()
        assert writer.insert(2, writer.view_version(), 1, "b").first_counter == 2


@pytest.mark.parametrize("start", [DurableText.create, DurableText.open])
def test_validate_before_even_installing_the_lock(tmp_path, start):
    class IntSubclass(int):
        pass

    seed = Text(DOCUMENT, exclusive_station=1)
    seed.insert(0, "x")
    other = Text(1, exclusive_station=0)
    for changes, error in (
        ({"exclusive_station": -1}, OverflowError),
        ({"exclusive_station": 2}, "UNKNOWN_WRITER"),
        ({"document": 1 << 128}, OverflowError),
        ({"max_checkpoint_bytes": 0}, ValueError),
        ({"max_checkpoint_bytes": (256 << 20) + 1}, ValueError),
        ({"max_retained": 1_000_001}, ValueError),
        ({"quotas": []}, "ROSTER_SIZE"),
        ({"quotas": [(0, 0)] * 65_537}, "ROSTER_SIZE"),
        ({"quotas": [(0, 1), (0, 2)]}, "DUPLICATE_STATION"),
        ({"quotas": [(0, 1, 2)]}, TypeError),
        ({"quotas": [(0, True)]}, TypeError),
        ({"quotas": [(IntSubclass(0), 1)]}, TypeError),
        ({"quotas": [(1 << 32, 0)]}, OverflowError),
        ({"operation_limit": 1_000_001}, "OPERATION_LIMIT"),
        ({"base": other.snapshot()}, "DOCUMENT_MISMATCH"),
        ({"base": seed.snapshot(), "quotas": [(0, 1)]}, "BASE_STATION"),
        ({"base": b""}, "WIRE"),
        ({"base": bytearray(seed.snapshot())}, TypeError),
    ):
        with refused(error) if isinstance(error, str) else pytest.raises(error):
            start(tmp_path, **options(**changes))
        assert not list(tmp_path.iterdir())
    for changes, required in (({"quotas": [(0, 17)]}, 17), ({"base": seed.snapshot()}, 17)):
        with refused("CAPACITY") as exc:
            start(tmp_path, **options(**changes))
        assert (exc.value.limit, exc.value.required) == (16, required)
        assert not list(tmp_path.iterdir())
    for directory in ("", "\0", "a" * 4097, "é" * 2049):
        with pytest.raises(ValueError):
            start(directory, **options())


def test_uncertain_commit_and_failed_load_retain_view_and_redact_errors(tmp_path):
    checkpoint = tmp_path / "checkpoint"

    @contextmanager
    def redacted(code):
        with refused(code) as exc:
            yield
        assert str(tmp_path) not in str(exc.value)
        assert "private" not in str(exc.value)
        assert exc.value.__cause__ is None

    with redacted("STORE_OPEN"):
        DurableText.open(tmp_path / "private", **options())
    with DurableText.create(tmp_path, **options()) as writer:
        bounded = options(max_checkpoint_bytes=checkpoint.stat().st_size)
        with DurableText.open(tmp_path, **bounded) as limited:
            view = limited.view_version()
            with redacted("OUTCOME_UNKNOWN"):
                limited.insert(1, view, 0, "private")
            with refused("INACTIVE"):
                limited.receipt(1, view, 0, 0, "private")
            limited.reload()
            assert limited.receipt(1, view, 0, 0, "private") is None
            writer.insert(1, view, 0, "private")
            with redacted("LOAD"):
                limited.reload()
            assert limited.text() == ""
            with redacted("INTENT_CONFLICT"):
                writer.insert(1, view, 0, "private2")
    corrupt = bytearray(checkpoint.read_bytes())
    corrupt[-1] ^= 1
    checkpoint.write_bytes(corrupt)
    with redacted("CHECKSUM_MISMATCH"):
        DurableText.open(tmp_path, **options())
