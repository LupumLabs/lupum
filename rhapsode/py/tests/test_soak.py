"""Cross-binding error parity, 28 MB claim ceiling, and GC/refusal soak checks."""

import gc
import os
import subprocess
import zlib
from contextlib import contextmanager

import pytest

from rhapsode import (
    CollectionLimits,
    MultiValueRegister,
    ObservedMap,
    ObservedSet,
    RhapsodeError,
    Scope,
    Text,
    peek,
)

CLAIM_MAX_BYTES = 28_000_035
COLLECTION_FRAME_MAX_BYTES = 70_336_571


def envelope(version: int, family: int, kind: int, body: bytes = b"") -> bytes:
    payload = b"RHAP" + bytes([version, family, kind]) + body
    return payload + zlib.crc32(payload).to_bytes(4, "big")


@contextmanager
def refused(code: str, **fields: object):
    with pytest.raises(RhapsodeError) as exc:
        yield exc
    err = exc.value
    assert err.code == code
    for name, expected in fields.items():
        assert getattr(err, name) == expected


def _rss_mib() -> int | None:
    try:
        out = subprocess.check_output(["ps", "-o", "rss=", "-p", str(os.getpid())], text=True)
        return int(out.strip()) // 1024
    except (OSError, subprocess.SubprocessError, ValueError):
        return None


def _open_fds() -> int | None:
    for fd_dir in ("/dev/fd", "/proc/self/fd"):
        if os.path.isdir(fd_dir):
            try:
                return len(os.listdir(fd_dir))
            except OSError:
                return None
    return None


def test_error_code_limit_and_claim_ceiling_parity(tmp_path):
    doc = Text(1, exclusive_station=1, max_retained=4)
    other_doc = Text(2, exclusive_station=2)
    other_doc.insert(0, "x")
    s = ObservedSet(1, exclusive_station=1)

    # Frame errors across receive and peek.
    with refused("InvalidFormat", limit=None, required=None):
        doc.receive(b"")
    with refused("InvalidFormat"):
        peek(b"RH")
    damaged = bytearray(doc.snapshot())
    damaged[-1] ^= 1
    with refused("ChecksumMismatch"):
        doc.receive(bytes(damaged))
    with refused("UnknownVersion"):
        doc.receive(envelope(2, 4, 1))
    with refused("UnknownVersion"):
        peek(envelope(2, 4, 1))
    with refused("UnknownFamily"):
        doc.receive(envelope(1, 0x7F, 1))
    with refused("UnknownFamily"):
        peek(envelope(1, 0x7F, 1))
    with refused("UnknownKind"):
        doc.receive(envelope(1, 4, 0x7F))
    with refused("UnknownKind"):
        peek(envelope(1, 4, 0x7F))
    with refused("Unexpected"):
        doc.receive(doc.claim())
    with refused("Unexpected"):
        doc.receive(s.snapshot())

    # 28 MB claim ceiling on Text and collection frame ceiling on ObservedSet.
    with refused("InvalidFormat"):
        doc.changes_since(bytes(CLAIM_MAX_BYTES))
    with pytest.raises(ValueError):
        doc.changes_since(bytes(CLAIM_MAX_BYTES + 1))
    with refused("InvalidFormat"):
        s.receive(bytes(COLLECTION_FRAME_MAX_BYTES))
    with pytest.raises(ValueError):
        s.receive(bytes(COLLECTION_FRAME_MAX_BYTES + 1))

    # Text errors and structured fields.
    with refused("InvalidRange", start=0, end=2, length=0, limit=None):
        doc.delete(0, 2)
    with refused("LimitExceeded", limit=4, required=5, resource=None):
        doc.insert(0, "12345")
    with refused("DocumentMismatch"):
        doc.receive(other_doc.snapshot())

    p1 = Text(1, exclusive_station=10)
    p2 = Text(1, exclusive_station=20)
    c1 = p1.insert(0, "a")
    gap = bytearray(p1.snapshot())
    gap[38] = 2
    gap[-4:] = zlib.crc32(gap[:-4]).to_bytes(4, "big")
    with refused("HistoryGap", station=10):
        Text.restore(bytes(gap), exclusive_station=2)
    p2.receive(c1)
    anchored = p2.insert(1, "c")
    with refused("Premature", station=20, counter=1):
        doc.receive(anchored)

    dup_a = Text(1, exclusive_station=30).insert(0, "a")
    dup_b = Text(1, exclusive_station=30).insert(0, "b")
    doc.receive(dup_a)
    with refused("Conflict"):
        doc.receive(dup_b)

    ahead = Text(1, exclusive_station=1).insert(0, "z")
    with refused("WriterBehind", station=1, held=0, incoming=1):
        doc.receive(ahead)

    # Collection errors across all 5 LimitExceeded resources plus scope/conflict/behind.
    s1 = ObservedSet(Scope(1, 0, 0), exclusive_station=1)
    s2 = ObservedSet(Scope(2, 0, 0), exclusive_station=2)
    with refused("ScopeMismatch", expected=s1.scope, received=s2.scope):
        s1.receive(s2.snapshot())

    ahead_set = ObservedSet(Scope(1, 0, 0), exclusive_station=1).insert(b"x").change
    with refused("WriterBehind", station=1, held=0, incoming=1):
        s1.receive(ahead_set)

    ca = ObservedMap(1, exclusive_station=5).put(b"k", b"a")
    cb = ObservedMap(1, exclusive_station=5).put(b"k", b"b").change
    m = ObservedMap(1, exclusive_station=6)
    m.receive(ca.change)
    with refused("Conflict", element=ca.events[0]):
        m.receive(cb)

    for resource, caps in (
        ("stations", {"max_stations": 0}),
        ("runs", {"max_stations": 1, "max_runs": 0}),
        ("live", {"max_stations": 1, "max_runs": 1, "max_live": 0}),
        ("keys", {"max_stations": 1, "max_runs": 1, "max_live": 1, "max_keys": 0}),
        ("versions", {"max_stations": 1, "max_runs": 1, "max_live": 1, "max_keys": 1, "max_versions": 0}),
    ):
        bounded = ObservedMap(1, exclusive_station=1, limits=CollectionLimits(**caps))
        with refused("LimitExceeded", resource=resource, limit=0, required=1):
            bounded.put(b"k", b"v")

    if os.name != "posix":
        return

    from rhapsode import DurableText, Manifest, ViewVersion

    with refused("RosterSize"):
        Manifest(1, quotas={}, operation_limit=4, max_retained=8)
    with refused("OperationLimit"):
        Manifest(1, quotas={0: 4}, operation_limit=1_000_001, max_retained=8)
    seed = Text(1, exclusive_station=1)
    seed.insert(0, "abc")
    with refused("LimitExceeded", limit=2, required=3):
        Manifest(1, quotas={0: 4, 1: 4}, operation_limit=4, max_retained=2, base=seed.snapshot())
    with refused("DocumentMismatch"):
        Manifest(2, quotas={0: 4, 1: 4}, operation_limit=4, max_retained=8, base=seed.snapshot())

    small = Manifest(1, quotas={0: 2, 1: 1}, operation_limit=2, max_retained=8)
    empty_dir = tmp_path / "empty"
    empty_dir.mkdir()
    opts = {"exclusive_station": 0, "max_checkpoint_bytes": 1 << 20}
    with refused("MissingCheckpoint"):
        DurableText.open(empty_dir, small, **opts)
    with refused("OpenFailed"):
        DurableText.open(empty_dir / "missing", small, **opts)
    with refused("NotEnrolled"):
        DurableText.create(empty_dir, small, exclusive_station=9, max_checkpoint_bytes=1 << 20)

    live_dir = tmp_path / "live"
    live_dir.mkdir()
    with DurableText.create(live_dir, small, **opts) as writer:
        with refused("AlreadyInitialized"):
            DurableText.create(live_dir, small, **opts)
        other_manifest = Manifest(1, quotas={0: 3, 1: 1}, operation_limit=2, max_retained=8)
        with refused("ManifestMismatch"):
            DurableText.open(live_dir, other_manifest, **opts)

        # 28 MB claim ceiling on DurableText.changes_since.
        with refused("InvalidFormat"):
            writer.changes_since(bytes(CLAIM_MAX_BYTES))
        with pytest.raises(ValueError):
            writer.changes_since(bytes(CLAIM_MAX_BYTES + 1))

        v0 = writer.view_version()
        with refused("ViewMismatch"):
            writer.insert(1, ViewVersion(2, 0, 0), 0, "a")
        with refused("QuotaExhausted"):
            writer.insert(1, v0, 0, "abc")

        with DurableText.open(live_dir, small, **opts) as stale:
            with refused("OutOfOrder"):
                writer.insert(2, v0, 0, "a")
            writer.insert(1, v0, 0, "a")
            with refused("Stale"):
                stale.insert(1, v0, 0, "a")

        with DurableText.open(live_dir, small, **opts) as behind:
            with refused("ViewChanged"):
                writer.insert(2, v0, 0, "b")
            with refused("OperationReused"):
                writer.insert(1, v0, 0, "b")
            writer.insert(2, writer.view_version(), 1, "b")
            with refused("JournalFull"):
                writer.insert(3, writer.view_version(), 2, "")

            over_quota = Text(1, exclusive_station=1).insert(0, "ab")
            with refused("QuotaExceeded"):
                writer.receive(over_quota)
            unenrolled = Text(1, exclusive_station=9).insert(0, "a")
            with refused("NotEnrolled"):
                writer.receive(unenrolled)

            with refused("WriterBehind", station=0, held=1, incoming=2):
                behind.receive(writer.snapshot())
            with refused("Inactive"):
                behind.insert(2, behind.view_version(), 0, "")

        ckpt = live_dir / "checkpoint"
        moved = live_dir / "moved"
        ckpt.rename(moved)
        ckpt.symlink_to(moved)
        with refused("LoadFailed"):
            writer.reload()

    with refused("Closed"):
        writer.text()


def test_gc_and_repeated_refusal_soak(tmp_path):
    text = Text(1, exclusive_station=1, max_retained=64)
    reg = MultiValueRegister(1, exclusive_station=1)
    set_ = ObservedSet(1, exclusive_station=1)
    map_ = ObservedMap(1, exclusive_station=1)
    bounded_map = ObservedMap(
        1,
        exclusive_station=2,
        limits=CollectionLimits(max_stations=1, max_runs=1, max_live=1, max_keys=1, max_versions=0),
    )
    text_before = (text.snapshot(), text.claim())
    bounded_before = (bounded_map.snapshot(), bounded_map.claim())
    bad_frame = b"RHAP\x01\x04\x01" + bytes(64)
    other_set = ObservedSet(2, exclusive_station=3).snapshot()

    durable = None
    ViewVersion = None
    if os.name == "posix":
        from rhapsode import DurableText, Manifest, ViewVersion as _ViewVersion

        ViewVersion = _ViewVersion
        soak_dir = tmp_path / "soak"
        soak_dir.mkdir()
        manifest = Manifest(1, quotas={0: 10_000, 1: 10_000}, operation_limit=500, max_retained=20_000)
        durable = DurableText.create(soak_dir, manifest, exclusive_station=0, max_checkpoint_bytes=4 << 20)

    op = 0

    def run_rounds(count: int):
        nonlocal op
        for i in range(count):
            k = f"k{i % 8}".encode()
            v = f"v{i}".encode()
            reg.assign(v)
            set_.insert(k)
            map_.put(k, v)
            snap = map_.snapshot()
            hdr = peek(snap)
            assert hdr.family == "map" and hdr.kind == "snapshot"

            with refused("InvalidRange", start=0, end=5, length=0):
                text.delete(0, 5)
            with refused("LimitExceeded", limit=64, required=65):
                text.insert(0, "x" * 65)
            with refused("ChecksumMismatch"):
                text.receive(bad_frame)
            with refused("ScopeMismatch"):
                set_.receive(other_set)
            with refused("LimitExceeded", resource="versions", limit=0, required=1):
                bounded_map.put(k, v)

            if durable is not None and ViewVersion is not None:
                view = durable.view_version()
                if i % 10 == 0:
                    op += 1
                    durable.insert(op, view, len(durable), "a")
                with refused("ViewMismatch"):
                    durable.insert(op + 1, ViewVersion(2, 0, 0), 0, "b")
                with refused("ChecksumMismatch"):
                    durable.changes_since(bad_frame)

            if i % 40 == 0:
                gc.collect()
        gc.collect()

    saved_thresholds = gc.get_threshold()
    try:
        gc.set_threshold(100, 5, 5)
        run_rounds(40)
        before_rss = _rss_mib() if os.name == "posix" else None
        before_fds = _open_fds() if os.name == "posix" else None
        run_rounds(400)
        if os.name == "posix":
            after_rss = _rss_mib()
            after_fds = _open_fds()
            if before_rss is not None and after_rss is not None:
                assert after_rss - before_rss <= 24, f"RSS grew by {after_rss - before_rss} MiB"
            if before_fds is not None and after_fds is not None:
                assert after_fds - before_fds <= 4, f"FDs grew from {before_fds} to {after_fds}"
            assert durable is not None and len(durable) == 44
        assert (text.snapshot(), text.claim()) == text_before
        assert (bounded_map.snapshot(), bounded_map.claim()) == bounded_before
        assert len(set_.keys()) == 8
        assert len(map_.keys()) == 8
    finally:
        gc.set_threshold(*saved_thresholds)
        if durable is not None:
            durable.close()


def test_multithreaded_parallel_progress_and_shared_borrow_safety(tmp_path):
    import sys

    # Run inside a child process with a hard parent timeout so any native deadlock or
    # GIL hang terminates cleanly rather than blocking interpreter shutdown.
    script = r"""
import os
import pathlib
import sys
import threading

from rhapsode import ObservedMap, ObservedSet, Text

tmp = pathlib.Path(sys.argv[1])

# 1. Independent Text, ObservedSet, ObservedMap, and DurableText instances execute
# concurrently across threads and converge cleanly.
barrier = threading.Barrier(4)
results = {}
errors = []

def worker(idx: int):
    try:
        doc = Text(100, exclusive_station=idx + 1, max_retained=5_000)
        s = ObservedSet(100, exclusive_station=idx + 1)
        m = ObservedMap(100, exclusive_station=idx + 1)
        durable = None
        if os.name == "posix":
            from rhapsode import DurableText, Manifest

            slot = tmp / f"thread-{idx}"
            slot.mkdir()
            manifest = Manifest(
                document=100,
                quotas={idx + 1: 200},
                operation_limit=100,
                max_retained=500,
            )
            durable = DurableText.create(
                str(slot), manifest, exclusive_station=idx + 1, max_checkpoint_bytes=1 << 20
            )
        try:
            barrier.wait(timeout=10)
            for step in range(40):
                doc.insert(len(doc), f"{idx}")
                s.insert(f"k{idx}-{step}".encode())
                m.put(f"m{idx}-{step % 8}".encode(), f"v{step}".encode())
                if durable is not None and step < 10:
                    durable.insert(step + 1, durable.view_version(), len(durable), "a")
            results[idx] = (
                doc.snapshot(),
                s.snapshot(),
                m.snapshot(),
                durable.text() if durable is not None else None,
            )
        finally:
            if durable is not None:
                durable.close()
    except BaseException as exc:
        errors.append(exc)

threads = [threading.Thread(target=worker, args=(i,)) for i in range(4)]
for t in threads:
    t.start()
for t in threads:
    t.join(timeout=20)
    assert not t.is_alive(), "worker thread timed out"
assert not errors, f"parallel worker errors: {errors!r}"
assert len(results) == 4

merged_text = Text(100, exclusive_station=99, max_retained=5_000)
merged_set = ObservedSet(100, exclusive_station=99)
merged_map = ObservedMap(100, exclusive_station=99)
for idx in range(4):
    t_snap, s_snap, m_snap, d_text = results[idx]
    merged_text.receive(t_snap)
    merged_set.receive(s_snap)
    merged_map.receive(m_snap)
    if os.name == "posix":
        assert d_text == "a" * 10
assert len(merged_text) == 4 * 40
assert len(merged_set.keys()) == 4 * 40
assert len(merged_map.keys()) == 4 * 8

# 2. Concurrent mutable borrows on a shared Text and shared ObservedMap must either
# succeed cleanly or raise PyO3's borrow-conflict RuntimeError without losing writes.
shared_text = Text(200, exclusive_station=1, max_retained=10_000)
shared_map = ObservedMap(200, exclusive_station=1)
lock = threading.Lock()
text_successes = 0
expected_map: dict[bytes, bytes] = {}
shared_errors = []
start = threading.Barrier(2)

def contender(tid: int):
    global text_successes
    try:
        start.wait(timeout=10)
        for i in range(200):
            try:
                shared_text.insert(0, "a")
                with lock:
                    text_successes += 1
            except RuntimeError as exc:
                if "already borrowed" not in str(exc).lower():
                    raise
            key = f"k{tid}-{i}".encode()
            val = f"v{tid}-{i}".encode()
            try:
                shared_map.put(key, val)
                with lock:
                    expected_map[key] = val
            except RuntimeError as exc:
                if "already borrowed" not in str(exc).lower():
                    raise
    except BaseException as exc:
        shared_errors.append(exc)

contenders = [threading.Thread(target=contender, args=(i,)) for i in range(2)]
for t in contenders:
    t.start()
for t in contenders:
    t.join(timeout=20)
    assert not t.is_alive(), "contender thread timed out"
assert not shared_errors, f"unexpected error under shared contention: {shared_errors!r}"
assert text_successes > 0 and len(shared_text) == text_successes
assert shared_text.text() == "a" * text_successes
restored = Text.restore(shared_text.snapshot(), exclusive_station=2, max_retained=10_000)
assert restored.text() == shared_text.text()

assert len(expected_map) > 0
assert set(shared_map.keys()) == set(expected_map)
restored_map = ObservedMap.restore(shared_map.snapshot(), exclusive_station=2)
assert set(restored_map.keys()) == set(expected_map)
for k, v in expected_map.items():
    assert shared_map.get(k).value == v
    assert restored_map.get(k).value == v
"""
    child_env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    proc = subprocess.run(
        [sys.executable, "-c", script, str(tmp_path)],
        capture_output=True,
        text=True,
        env=child_env,
        timeout=30,
        check=False,
    )
    assert proc.returncode == 0, f"concurrency child failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"


def test_sliced_memoryview_bytearray_refusal_and_astral_offsets(tmp_path):
    # Exact-bytes contract: sliced memoryview and bytearray must be refused with TypeError
    # without mutating state, while bytes(mv[a:b]) round-trips across every decoder.
    def pad(frame: bytes) -> tuple[memoryview, bytearray]:
        raw = b"\xaa\xaa\xaa" + frame + b"\xbb\xbb"
        return memoryview(raw)[3:-2], bytearray(raw)[3:-2]

    src = Text(300, exclusive_station=1)
    change = src.insert(0, "a🦀b🌍c")
    snap = src.snapshot()
    clm = src.claim()
    dst = Text(300, exclusive_station=2)
    dst_before = dst.snapshot()

    for frame in (change, snap):
        mv, ba = pad(frame)
        for bad in (mv, ba):
            with pytest.raises(TypeError):
                dst.receive(bad)
            with pytest.raises(TypeError):
                peek(bad)
        assert dst.snapshot() == dst_before
        assert peek(bytes(mv)).family == "text"
    mv_clm, ba_clm = pad(clm)
    for bad in (mv_clm, ba_clm):
        with pytest.raises(TypeError):
            src.changes_since(bad)
    assert src.changes_since(bytes(mv_clm)) == src.changes_since(clm)
    mv_snap, ba_snap = pad(snap)
    for bad in (mv_snap, ba_snap):
        with pytest.raises(TypeError):
            Text.restore(bad, exclusive_station=3)
    assert Text.restore(bytes(mv_snap), exclusive_station=3).text() == "a🦀b🌍c"

    # Astral scalar offsets on Text: "a🦀b🌍c" has 5 Unicode scalars (indices 0..5).
    assert len(src) == 5
    src.replace(1, 2, "🦉")
    assert src.text() == "a🦉b🌍c"
    src.delete(2, 4)
    assert src.text() == "a🦉c"
    before_surrogate = src.snapshot()
    with pytest.raises(UnicodeEncodeError):
        src.insert(1, "\ud800")
    assert src.snapshot() == before_surrogate

    # Collection decoders also reject sliced memoryview/bytearray and round-trip bytes(mv).
    for cls, make in (
        (MultiValueRegister, lambda r: r.assign(b"val")),
        (ObservedSet, lambda s: s.insert(b"key")),
        (ObservedMap, lambda m: m.put(b"k", b"v")),
    ):
        a = cls(301, exclusive_station=1)
        b = cls(301, exclusive_station=2)
        make(a)
        a_snap = a.snapshot()
        mv_a, ba_a = pad(a_snap)
        for bad in (mv_a, ba_a):
            with pytest.raises(TypeError):
                b.receive(bad)
            with pytest.raises(TypeError):
                cls.restore(bad, exclusive_station=3)
        assert b.receive(bytes(mv_a)) is True
        assert cls.restore(bytes(mv_a), exclusive_station=3).snapshot() == a_snap

    if os.name == "posix":
        from rhapsode import DurableText, Manifest

        slot = tmp_path / "astral-durable"
        slot.mkdir()
        manifest = Manifest(document=302, quotas={1: 32, 2: 32}, operation_limit=16, max_retained=64)
        writer = DurableText.create(
            str(slot), manifest, exclusive_station=1, max_checkpoint_bytes=1 << 20
        )
        try:
            v0 = writer.view_version()
            writer.insert(1, v0, 0, "a🦀b🌍c")
            assert len(writer) == 5
            v1 = writer.view_version()
            writer.replace(2, v1, 1, 2, "🦉")
            assert writer.text() == "a🦉b🌍c"
            v2 = writer.view_version()
            writer.delete(3, v2, 2, 4)
            assert writer.text() == "a🦉c"
            v3 = writer.view_version()
            with pytest.raises(UnicodeEncodeError):
                writer.insert(4, v3, 1, "\ud800")
            assert writer.view_version() == v3
            assert writer.text() == "a🦉c"

            peer = Text(302, exclusive_station=2)
            peer_chg = peer.insert(0, "é")
            mv_p, ba_p = pad(peer_chg)
            for bad in (mv_p, ba_p):
                with pytest.raises(TypeError):
                    writer.receive(bad)
            assert writer.receive(bytes(mv_p)) is True
            assert "é" in writer.text()
        finally:
            writer.close()
