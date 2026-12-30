"""Edits whose change is lost, in a library that loses every one."""

import importlib
import json
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest

import rhapsode


@pytest.fixture(scope="module")
def unreported(tmp_path_factory):
    if not (shutil.which("uv") and shutil.which("cargo")):
        pytest.skip("requires uv and cargo")
    folder = tmp_path_factory.mktemp("unreported")
    package = Path(__file__).parents[1]
    metadata = subprocess.check_output(["cargo", "metadata", "--no-deps", "--format-version=1"], cwd=package)
    # A target folder of its own, so that no other build can take this library for the usual one.
    target = Path(json.loads(metadata)["target_directory"], "unreported")
    try:
        target.mkdir(parents=True, exist_ok=True)
    except OSError:  # A checkout elsewhere may lack the volume that Cargo is configured with.
        target = folder / "target"
    build = ["uv", "--no-config", "build", "-q", "--wheel", "--python", sys.executable, "--out-dir", folder]
    lossy = ["-C", "maturin.build-args=-- --cfg unreported_edits"]
    subprocess.run([*build, *lossy, package], env=os.environ | {"CARGO_TARGET_DIR": str(target)}, check=True)
    (wheel,) = folder.glob("*.whl")
    zipfile.ZipFile(wheel).extractall(folder)
    (folder / "rhapsode").rename(folder / "unreported")
    with pytest.MonkeyPatch.context() as patch:
        patch.syspath_prepend(folder)
        yield importlib.import_module("unreported")


def refused(error, call, *args):
    with pytest.raises(error) as exc:
        call(*args)
    return dict(vars(exc.value))


def test_an_edit_of_a_text_stands_without_its_change_which_a_claim_fetches(unreported):
    Text, error = unreported.Text, unreported.RhapsodeError
    ada, bea = (Text(1, exclusive_station=station) for station in (1, 2))
    lost = {"code": "ChangeUnavailable"}
    assert refused(error, ada.insert, 0, "a") == lost
    assert ada.text() == "a"
    older = Text.restore(ada.snapshot(), exclusive_station=1)
    assert refused(error, ada.insert, 1, "b") == lost
    assert ada.text() == "ab"
    # The second edit took the next counter.
    ahead = {"code": "WriterBehind", "station": 1, "held": 1, "incoming": 2}
    assert refused(error, older.receive, ada.snapshot()) == ahead
    bea.receive(ada.changes_since(bea.claim()))
    assert bea.snapshot() == ada.snapshot()


@pytest.mark.parametrize(
    "family,edits",
    [
        ("MultiValueRegister", (("assign", b"x"), ("clear",))),
        ("ObservedSet", (("insert", b"x"), ("remove", b"x"))),
        ("ObservedMap", (("put", b"x", b"1"), ("remove", b"x"))),
    ],
)
def test_an_edit_of_a_collection_is_not_made_without_its_receipt(unreported, family, edits):
    usual = getattr(rhapsode, family)(1, exclusive_station=1)
    usual.apply_batch(edits[:1])
    owner = getattr(unreported, family).restore(usual.snapshot(), exclusive_station=1)
    before = owner.snapshot(), owner.claim()
    lost = {"code": "BufferUnavailable"}
    for name, *args in (*edits, ("apply_batch", edits)):
        assert refused(unreported.RhapsodeError, getattr(owner, name), *args) == lost
        # No event was made either, for a claim tells of all.
        assert (owner.snapshot(), owner.claim()) == before


def test_receive_delta_reports_delta_unavailable_after_merge(unreported, tmp_path):
    lost = {"code": "DeltaUnavailable"}

    # Text
    src = rhapsode.Text(11, exclusive_station=1)
    c1 = src.insert(0, "hello")
    dst = unreported.Text(11, exclusive_station=2)
    assert refused(unreported.RhapsodeError, dst.receive_delta, c1) == lost
    assert dst.text() == "hello"

    # ObservedSet
    sa = rhapsode.ObservedSet(12, exclusive_station=1)
    sc = sa.insert(b"k").change
    sb = unreported.ObservedSet(12, exclusive_station=2)
    assert refused(unreported.RhapsodeError, sb.receive_delta, sc) == lost
    assert b"k" in sb

    # ObservedMap
    ma = rhapsode.ObservedMap(13, exclusive_station=1)
    mc = ma.put(b"k", b"v").change
    mb = unreported.ObservedMap(13, exclusive_station=2)
    assert refused(unreported.RhapsodeError, mb.receive_delta, mc) == lost
    assert isinstance(mb.get(b"k"), unreported.One)

    # DurableText (Unix only)
    if hasattr(unreported, "DurableText"):
        m = unreported.Manifest(14, quotas={1: 100, 2: 100}, operation_limit=8)
        peer = rhapsode.Text(14, exclusive_station=2)
        pc = peer.insert(0, "persisted")
        with unreported.DurableText.create(
            tmp_path, m, exclusive_station=1, max_checkpoint_bytes=1 << 20
        ) as dt:
            assert refused(unreported.RhapsodeError, dt.receive_delta, pc) == lost
            assert dt.text() == "persisted"
