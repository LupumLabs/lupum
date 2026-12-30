"""Tests for S1-S4a usability APIs in Python bindings."""

import sys

import pytest

import rhapsode
from rhapsode import (
    Concurrent,
    Empty,
    LineCol,
    ObservedMap,
    ObservedSet,
    One,
    RhapsodeError,
    Text,
    TextDelete,
    TextInsert,
)


def apply_deltas(before: str, deltas) -> str:
    chars = list(before)
    for op in deltas:
        if isinstance(op, TextDelete):
            del chars[op.start : op.end]
        elif isinstance(op, TextInsert):
            chars[op.offset : op.offset] = list(op.text)
        else:
            raise AssertionError(f"unexpected delta: {op!r}")
    return "".join(chars)


def test_text_slice_receive_delta_anchor_coords_and_compact():
    a = Text(101, exclusive_station=1)
    b = Text(101, exclusive_station=2)

    c1 = a.insert(0, "a🚀\nb🦀")
    deltas = b.receive_delta(c1)
    assert apply_deltas("", deltas) == "a🚀\nb🦀"
    assert b.slice(1, 4) == "🚀\nb"
    assert b.receive_delta(c1) == ()

    # Anchor with left vs right bias across concurrent edit and tombstone.
    left = b.anchor_at(1, "left")
    right = b.anchor_at(1, "right")
    assert len(left) == 38
    c_mid = a.insert(1, "XY")
    b.receive_delta(c_mid)
    assert b.resolve_anchor(left) == 1
    assert b.resolve_anchor(right) == 3

    # Mixed delete + insert delta replay and anchor resolution after deleting the anchored char.
    on_rocket = b.anchor_at(3, "right")
    a.delete(2, 4)  # delete "Y🚀"
    a.insert(2, "Z")
    mixed = a.changes_since(b.claim())
    before_mixed = b.text()
    mixed_deltas = b.receive_delta(mixed)
    assert any(isinstance(op, TextDelete) for op in mixed_deltas)
    assert any(isinstance(op, TextInsert) for op in mixed_deltas)
    assert apply_deltas(before_mixed, mixed_deltas) == b.text()
    assert b.text() == "aXZ\nb🦀"
    assert b.resolve_anchor(on_rocket) == 3

    # Coordinates including surrogate-pair and UTF-8 boundary refusals.
    assert b.utf16_len() == 7
    assert b.utf8_len() == 9
    assert b.line_count() == 2
    assert b.scalar_to_utf16(6) == 7
    assert b.utf16_to_scalar(7) == 6
    with pytest.raises(RhapsodeError) as exc:
        b.utf16_to_scalar(6)  # inside 🦀 (UTF-16 5..7)
    assert exc.value.code == "InvalidUtf16Boundary"
    with pytest.raises(RhapsodeError) as exc:
        b.utf8_to_scalar(6)  # inside 🦀 (UTF-8 5..9)
    assert exc.value.code == "InvalidUtf8Boundary"
    assert b.offset_to_line_col(4) == LineCol(1, 0)
    assert b.line_col_to_offset(1, 2) == 6

    # Compact generation rollover and cross-generation anchor rejection.
    with pytest.raises(RhapsodeError) as exc:
        b.compact_snapshot(101, seed_station=0)
    assert exc.value.code == "SameDocument"

    base_g2 = b.compact_snapshot(102, seed_station=1)
    g2 = Text.restore(base_g2, exclusive_station=2)
    assert g2.text() == b.text()
    with pytest.raises(RhapsodeError) as exc:
        g2.resolve_anchor(left)
    assert exc.value.code == "DocumentMismatch"

    # Bad bias (including oversized non-ASCII rejected before UTF-8 conversion) and bad anchor bytes.
    with pytest.raises(ValueError):
        b.anchor_at(0, "middle")
    with pytest.raises(ValueError):
        b.anchor_at(0, "🚀" * 100_000)
    with pytest.raises(RhapsodeError) as exc:
        b.resolve_anchor(b"bad")
    assert exc.value.code == "InvalidFormat"


def test_collections_receive_delta():
    sa = ObservedSet(201, exclusive_station=1)
    sb = ObservedSet(201, exclusive_station=2)
    # Genuine concurrent insertions of the same key do not flip membership.
    c_sa = sa.insert(b"k").change
    c_sb = sb.insert(b"k").change
    assert not sb.receive_delta(c_sa)
    assert not sa.receive_delta(c_sb)
    assert b"k" in sa and b"k" in sb

    # Removing both additions flips membership to removed.
    d2 = sb.receive_delta(sa.remove(b"k").change)
    assert bool(d2)
    assert d2.removed == (b"k",)
    assert d2.added == ()

    # Inserting a fresh key reports added.
    d_add = sb.receive_delta(sa.insert(b"fresh").change)
    assert d_add.added == (b"fresh",)
    assert d_add.removed == ()

    ma = ObservedMap(202, exclusive_station=1)
    mb = ObservedMap(202, exclusive_station=2)
    mb.put(b"k", b"v1")
    md = mb.receive_delta(ma.put(b"k", b"v2").change)
    assert bool(md)
    assert len(md.changes) == 1
    assert md.changes[0].key == b"k"
    assert isinstance(md.changes[0].change, Concurrent)
    assert md.changes[0].change.versions == 2

    ma.receive(mb.changes_since(ma.claim()))
    md2 = mb.receive_delta(ma.put(b"k", b"win").change)
    assert isinstance(md2.changes[0].change, One)
    assert md2.changes[0].change.value == b"win"

    md3 = mb.receive_delta(ma.remove(b"k").change)
    assert isinstance(md3.changes[0].change, Empty)


def test_receive_delta_refusals_leave_state_unchanged():
    t_small = Text(401, exclusive_station=1, max_retained=3)
    t_other = Text(402, exclusive_station=2)
    t_big = Text(401, exclusive_station=3)
    with pytest.raises(RhapsodeError) as exc:
        t_small.receive_delta(b"not-a-frame")
    assert exc.value.code == "InvalidFormat"
    with pytest.raises(RhapsodeError) as exc:
        t_small.receive_delta(t_other.insert(0, "a"))
    assert exc.value.code == "DocumentMismatch"
    with pytest.raises(RhapsodeError) as exc:
        t_small.receive_delta(t_big.insert(0, "toolong"))
    assert exc.value.code == "LimitExceeded"
    assert t_small.text() == ""

    tight = rhapsode.CollectionLimits(max_keys=1)
    s_small = ObservedSet(403, exclusive_station=1, limits=tight)
    s_other = ObservedSet(404, exclusive_station=2)
    s_big = ObservedSet(403, exclusive_station=3)
    with pytest.raises(RhapsodeError) as exc:
        s_small.receive_delta(b"bad")
    assert exc.value.code == "InvalidFormat"
    with pytest.raises(RhapsodeError) as exc:
        s_small.receive_delta(s_other.insert(b"x").change)
    assert exc.value.code == "ScopeMismatch"
    with pytest.raises(RhapsodeError) as exc:
        s_small.receive_delta(s_big.apply_batch([("insert", b"a"), ("insert", b"b")]).change)
    assert exc.value.code == "LimitExceeded"
    assert len(s_small) == 0

    m_small = ObservedMap(405, exclusive_station=1, limits=tight)
    m_other = ObservedMap(406, exclusive_station=2)
    m_big = ObservedMap(405, exclusive_station=3)
    with pytest.raises(RhapsodeError) as exc:
        m_small.receive_delta(m_other.put(b"x", b"1").change)
    assert exc.value.code == "ScopeMismatch"
    with pytest.raises(RhapsodeError) as exc:
        m_small.receive_delta(
            m_big.apply_batch([("put", b"a", b"1"), ("put", b"b", b"2")]).change
        )
    assert exc.value.code == "LimitExceeded"
    assert len(m_small) == 0


@pytest.mark.skipif(sys.platform == "win32", reason="DurableText is Unix-only")
def test_durable_text_usability(tmp_path):
    from rhapsode import DurableText, Manifest

    manifest = Manifest(301, quotas={1: 100, 2: 100}, operation_limit=16)
    peer = Text(301, exclusive_station=2)
    c1 = peer.insert(0, "hi🚀\nend")
    with DurableText.create(tmp_path, manifest, exclusive_station=1, max_checkpoint_bytes=1 << 20) as dt:
        deltas = dt.receive_delta(c1)
        assert apply_deltas("", deltas) == "hi🚀\nend"
        assert dt.slice(2, 5) == "🚀\ne"
        anchor = dt.anchor_at(3, "right")
        assert dt.resolve_anchor(anchor) == 3
        assert dt.utf16_len() == 8
        assert dt.line_count() == 2
        assert dt.offset_to_line_col(4) == LineCol(1, 0)
        assert dt.line_col_to_offset(1, 3) == 7
        base_g2 = dt.compact_snapshot(302, seed_station=0)
        assert Text.restore(base_g2, exclusive_station=2).text() == "hi🚀\nend"

    # Reopen checkpoint and confirm persisted text + duplicate frame yields empty delta.
    with DurableText.open(tmp_path, manifest, exclusive_station=1, max_checkpoint_bytes=1 << 20) as dt2:
        assert dt2.text() == "hi🚀\nend"
        assert dt2.receive_delta(c1) == ()
