"""Tests for the polisd Python SDK: wire codecs, errors, and UnixDoor/Client loopback."""

from __future__ import annotations

import json
import os
import socket
import sys
import tempfile
import threading
import time
from pathlib import Path

import pytest

import polisd


def _canonical(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


def _private_state_dir() -> tempfile.TemporaryDirectory[str]:
    # Keep socket paths well under 103 bytes on both Linux and macOS.
    tmp = tempfile.TemporaryDirectory(prefix="pdpy-", dir="/tmp")
    os.chmod(tmp.name, 0o700)
    return tmp


def _start_mock_daemon(
    state_dir: str,
    responses: list[bytes | None],
    *,
    delay_secs: float = 0.0,
) -> tuple[socket.socket, list[bytes], threading.Thread]:
    sock_path = os.path.join(state_dir, "serve.sock")
    server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    server.bind(sock_path)
    server.listen(8)
    server.settimeout(5.0)
    received: list[bytes] = []

    def run() -> None:
        try:
            for reply in responses:
                conn, _ = server.accept()
                try:
                    conn.settimeout(5.0)
                    chunks: list[bytes] = []
                    while True:
                        chunk = conn.recv(65536)
                        if not chunk:
                            break
                        chunks.append(chunk)
                    received.append(b"".join(chunks))
                    if delay_secs > 0.0:
                        time.sleep(delay_secs)
                    if reply is not None:
                        try:
                            conn.sendall(reply)
                        except (BrokenPipeError, ConnectionResetError):
                            pass
                finally:
                    conn.close()
        finally:
            server.close()

    thread = threading.Thread(target=run, daemon=True)
    thread.start()
    return server, received, thread


def test_constants_and_name_validation() -> None:
    assert polisd.SCHEMA == "polis.local.v2"
    assert polisd.MAX_REQUEST_BYTES == 1 << 20
    assert polisd.MAX_ANSWER_BYTES == 4 << 20
    assert polisd.MAX_PRINCIPAL_BYTES == 64
    assert polisd.MAX_TOPIC_BYTES == 59
    assert polisd.MAX_KEY_BYTES == 128

    p = polisd.Principal("coder-1.local:ok_0")
    assert p.value == "coder-1.local:ok_0"
    assert str(p) == "coder-1.local:ok_0"
    assert p == polisd.Principal("coder-1.local:ok_0")
    assert hash(p) == hash(polisd.Principal("coder-1.local:ok_0"))

    t = polisd.Topic("release.notes")
    assert t.value == "release.notes"
    assert "release.notes" not in repr(t)

    k = polisd.Idempotency("k" * 128)
    assert len(k.value) == 128
    assert "kkkk" not in repr(k)

    for bad in ["", "Upper", "has space", "slash/no", "line\nbreak"]:
        with pytest.raises(polisd.ProtocolError) as exc_p:
            polisd.Principal(bad)
        assert exc_p.value.code == "principal"
        with pytest.raises(polisd.ProtocolError):
            polisd.Topic(bad)
        with pytest.raises(polisd.ProtocolError) as exc_k:
            polisd.Idempotency(bad)
        assert exc_k.value.code == "identity"

    with pytest.raises(polisd.ProtocolError):
        polisd.Topic("x" * 60)
    with pytest.raises(polisd.ProtocolError):
        polisd.Principal("x" * 65)
    with pytest.raises(polisd.ProtocolError):
        polisd.Idempotency("x" * 129)


def test_nice_handles_and_audience() -> None:
    assert polisd.Nice.MIN == -20
    assert polisd.Nice.MAX == 19
    n = polisd.Nice(-5)
    assert int(n) == -5
    assert n == polisd.Nice.parse("-5")
    assert polisd.Nice(-20) < polisd.Nice(0) < polisd.Nice(19)

    with pytest.raises(TypeError):
        polisd.Nice(True)  # type: ignore[arg-type]
    with pytest.raises(polisd.ProtocolError):
        polisd.Nice(20)
    with pytest.raises(polisd.ProtocolError):
        polisd.Nice(-21)

    tr = polisd.ThreadRef("local:42")
    cur = polisd.Cursor("c-1_A:9")
    assert tr.value == "local:42"
    assert cur.value == "c-1_A:9"
    assert "local:42" not in repr(tr)
    assert "c-1_A:9" not in repr(cur)

    aud_all = polisd.Audience.all()
    assert aud_all.is_all
    assert aud_all.recipients is None
    assert aud_all.includes("anyone")

    aud_scoped = polisd.Audience.scoped(["zoe", polisd.Principal("ada")])
    assert not aud_scoped.is_all
    assert [p.value for p in (aud_scoped.recipients or [])] == ["ada", "zoe"]
    assert aud_scoped.includes("ada")
    assert not aud_scoped.includes("bob")
    assert aud_scoped == polisd.Audience.from_csv("zoe,ada")

    with pytest.raises(polisd.ProtocolError):
        polisd.Audience.scoped([])
    with pytest.raises(polisd.ProtocolError):
        polisd.Audience.scoped(["ada", "ada"])


def test_write_envelope_and_reply_roundtrip() -> None:
    note = polisd.Write.note(
        to="rival",
        topic="build",
        body="Ready?",
        nice=-3,
    )
    retry = polisd.Retry.key("build-42")
    env = note.prepare("maker", retry)
    expected = (
        b'{"as":"maker","effect":"write","key":"build-42",'
        b'"payload":{"body":"Ready?","nice":-3,"to":["rival"],"topic":"build"},'
        b'"requires":["core.priority"],"schema":"polis.local.v2","verb":"post"}'
    )
    assert env.encode() == expected
    assert env.caller == polisd.Principal("maker")
    assert env.verb == "post"
    assert env.effect == "write"
    assert env.requires == ["core.priority"]
    assert env.identity == retry
    assert "Ready?" not in repr(env)

    decoded_env = polisd.Envelope.decode(expected)
    assert decoded_env == env
    decoded_write = polisd.Write.decode(decoded_env)
    assert decoded_write == note
    assert decoded_write.to_dict()["topic"] == "build"

    done_bytes = _canonical(
        {
            "schema": "polis.local.v2",
            "priority": -3,
            "ok": {
                "done": {
                    "thread": "local:9",
                    "entry": 1,
                    "state": "note",
                    "kairos": 7,
                    "faults": ["secondary warn"],
                }
            },
        }
    )
    reply = polisd.Reply.decode(env, done_bytes)
    assert reply.kind == "done"
    assert reply.receipt is not None
    assert reply.receipt.thread == "local:9"
    assert reply.receipt.entry == 1
    assert reply.receipt.sealed is True
    assert reply.receipt.state == "note"
    assert reply.receipt.faults == ["secondary warn"]
    assert "secondary warn" not in repr(reply.receipt)

    # Correlated priority mismatch is rejected.
    bad_priority = _canonical(
        {
            "schema": "polis.local.v2",
            "priority": 0,
            "ok": {
                "done": {
                    "thread": "local:9",
                    "entry": 1,
                    "state": "note",
                    "kairos": 0,
                }
            },
        }
    )
    with pytest.raises(polisd.ProtocolError) as exc:
        polisd.Reply.decode(env, bad_priority)
    assert exc.value.code == "answer"


def test_query_extension_and_refusal_codecs() -> None:
    q = polisd.Query.inbox(
        only=[polisd.Principal("ada"), polisd.ThreadRef("local:1")],
        min_signal="ask",
        notices=True,
        receipt=True,
    )
    env = q.prepare("coder")
    assert env.requires == ["core.announce.read", "core.priority.read"]
    assert polisd.Query.decode(env) == q

    caps = polisd.Capabilities(["core.announce.read", "core.priority.read"])
    assert caps.supports(env)
    assert "core.priority.read" in caps
    assert len(caps) == 2

    ext = polisd.Extension.for_verb("status", "polis.docket.status", "read").with_requirement(
        "core.announce.read"
    )
    assert ext.verb == "status"
    assert ext.requires == ["core.announce.read", "polis.docket.status"]
    ext_env = polisd.Envelope.for_extension("coder", ext, {"notices": True})
    assert polisd.Envelope.decode(ext_env.encode(), slots=[ext]) == ext_env
    with pytest.raises(polisd.ProtocolError) as exc_ext:
        polisd.Envelope.decode(ext_env.encode())
    assert exc_ext.value.code == "operation"

    ref = polisd.Refusal("busy", "try again soon")
    decoded_ref = polisd.Reply.decode(env, ref.encode())
    assert decoded_ref.kind == "refused"
    assert decoded_ref.refusal == ref
    assert decoded_ref.refusal is not None
    assert decoded_ref.refusal.code == "busy"
    assert decoded_ref.refusal.text == "try again soon"


def test_all_write_and_query_variants_and_replay_correlation() -> None:
    req_id = polisd.Retry.request("22" * 16)
    key_id = polisd.Retry.key("k-1")

    ack = polisd.Write.ack("local:1", 3, "acknowledged")
    ack_env = ack.prepare("coder", key_id)
    assert polisd.Write.decode(ack_env) == ack

    hb = polisd.Write.heartbeat("still alive", thread="local:1")
    hb_env = hb.prepare("coder", req_id)
    assert polisd.Write.decode(hb_env) == hb

    read_w = polisd.Write.read(77)
    read_env = read_w.prepare("coder", req_id)
    assert polisd.Write.decode(read_env) == read_w
    assert polisd.Reply.decode(read_env, _canonical({"schema": "polis.local.v2", "ok": {"read": {}}})).kind == "read"
    with pytest.raises(polisd.ProtocolError) as read_id_err:
        read_w.prepare("coder", key_id)
    assert read_id_err.value.code == "identity"

    ann = polisd.Write.announce("status", polisd.Audience.all(), "deploy live", nice=-1, for_seconds=60)
    ann_env = ann.prepare("coder", key_id)
    assert polisd.Write.decode(ann_env) == ann

    clr = polisd.Write.clear("status", "local:1", 3)
    clr_env = clr.prepare("coder", key_id)
    assert polisd.Write.decode(clr_env) == clr
    clr_reply = polisd.Reply.decode(
        clr_env,
        _canonical(
            {
                "schema": "polis.local.v2",
                "priority": "ack",
                "ok": {"done": {"thread": "local:1", "entry": 4, "state": "closed", "kairos": 2}},
            }
        ),
    )
    assert clr_reply.kind == "done"

    rc = polisd.Query.resolve_clear("k-1", "status")
    rc_env = rc.prepare("coder")
    assert polisd.Query.decode(rc_env) == rc
    rc_reply = polisd.Reply.decode(
        rc_env,
        _canonical(
            {
                "schema": "polis.local.v2",
                "ok": {"clear_target": {"thread": "local:1", "topic": "status", "source": 3}},
            }
        ),
    )
    assert rc_reply.kind == "clear_target"
    assert rc_reply.clear_target == {"thread": "local:1", "entry": 3}

    board_env = polisd.Query.board(topic="status", expired=True, seals=True, before="c:1").prepare("coder")
    assert polisd.Query.decode(board_env).kind == "board"

    insp_env = polisd.Query.inspect("local:1", tail=5, seals=True).prepare("coder")
    assert polisd.Query.decode(insp_env).kind == "inspect"

    pending_env = polisd.Query.inbox(delivery="pending", receipt=True).prepare("coder")
    assert pending_env.requires == ["core.announce.wait", "core.priority.read"]

    watch_env = polisd.Query.watch(focus=True, urgent=True).prepare("coder")
    assert watch_env.effect == "stream"
    assert polisd.Query.decode(watch_env).kind == "watch"

    resume_env = polisd.Query.resume(max_bytes=1024, thread="local:1").prepare("coder")
    assert polisd.Query.decode(resume_env).kind == "resume"

    # Duplicate Request replay requires matching top-level replayed field.
    post_env = polisd.Write.post("local:1", "hello", reply=3).prepare("coder", req_id)
    replayed = polisd.Reply.decode(
        post_env,
        _canonical(
            {
                "schema": "polis.local.v2",
                "priority": 0,
                "replayed": "22" * 16,
                "ok": {
                    "done": {
                        "thread": "local:1",
                        "entry": 4,
                        "state": "closed",
                        "kairos": 0,
                        "duplicate": True,
                    }
                },
            }
        ),
    )
    assert replayed.receipt is not None
    assert replayed.receipt.duplicate is True


@pytest.mark.skipif(sys.platform not in ("linux", "darwin"), reason="UnixDoor requires Linux/macOS")
def test_unix_door_and_client_loopback_end_to_end() -> None:
    with _private_state_dir() as state_dir:
        stat = os.stat(state_dir)
        expected_prefix = f"{stat.st_dev}:{stat.st_ino} ".encode("ascii")

        caps_reply = (
            _canonical(
                {
                    "schema": "polis.local.v2",
                    "ok": {
                        "capabilities": [
                            "core.announce",
                            "core.priority",
                            "core.priority.read",
                        ]
                    },
                }
            )
            + b"\n"
        )
        inbox_reply = (
            _canonical(
                {
                    "schema": "polis.local.v2",
                    "ok": {
                        "inbox": {
                            "cursor": "c:10",
                            "items": [{"thread": "local:1", "entry": 2}],
                            "list": 1,
                            "wake": False,
                        }
                    },
                }
            )
            + b"\n"
        )
        post_reply = (
            _canonical(
                {
                    "schema": "polis.local.v2",
                    "priority": -5,
                    "ok": {
                        "done": {
                            "entry": 3,
                            "kairos": 6,
                            "state": "note",
                            "thread": "local:1",
                        }
                    },
                }
            )
            + b"\n"
        )
        refusal_reply = polisd.Refusal("busy", "daemon busy").encode() + b"\n"

        _srv, received, thread = _start_mock_daemon(
            state_dir,
            [caps_reply, inbox_reply, post_reply, refusal_reply],
        )

        door = polisd.UnixDoor.open(Path(state_dir))
        with polisd.Client.connect(door, "coder", timeout_secs=5.0) as client:
            assert client.caller == polisd.Principal("coder")
            assert "core.priority" in client.capabilities

            page = client.query(polisd.Query.inbox(), timeout_secs=5.0)
            assert page.kind == "data"
            assert page.data == {
                "cursor": "c:10",
                "items": [{"thread": "local:1", "entry": 2}],
                "list": 1,
                "wake": False,
            }

            post = polisd.Write.post("local:1", "Loopback verified", nice=-5)
            retry = polisd.Retry.request(bytes([0xAB] * 16))
            done = client.write(post, retry, timeout_secs=5.0)
            assert done.kind == "done"
            assert done.receipt is not None
            assert done.receipt.thread == "local:1"
            assert done.receipt.entry == 3

            # Structured peer refusal raises RefusalError, not DeliveryError.
            with pytest.raises(polisd.RefusalError) as ref_exc:
                client.write(post, retry, timeout_secs=5.0)
            assert ref_exc.value.code == "busy"
            assert ref_exc.value.text == "daemon busy"

        thread.join(timeout=5.0)
        assert len(received) == 4
        for raw, verb in zip(received, ["capabilities", "inbox", "post", "post"], strict=True):
            assert raw.startswith(expected_prefix)
            assert raw.endswith(b"\n")
            decoded = json.loads(raw[len(expected_prefix) : -1])
            assert decoded["schema"] == "polis.local.v2"
            assert decoded["as"] == "coder"
            assert decoded["verb"] == verb


@pytest.mark.skipif(sys.platform not in ("linux", "darwin"), reason="UnixDoor requires Linux/macOS")
def test_not_taken_vs_unanswered_delivery_errors() -> None:
    with _private_state_dir() as state_dir:
        # 1. Missing socket -> NotTakenError(fault="offline").
        door = polisd.UnixDoor.open(state_dir)
        with pytest.raises(polisd.NotTakenError) as offline_exc:
            door.listens(timeout_secs=1.0)
        assert isinstance(offline_exc.value, polisd.DeliveryError)
        assert offline_exc.value.not_taken is True
        assert offline_exc.value.unanswered is False
        assert offline_exc.value.fault == "offline"

        # 2. Relaxed directory mode -> NotTakenError(fault="identity").
        os.chmod(state_dir, 0o755)
        with pytest.raises(polisd.NotTakenError) as mode_exc:
            polisd.UnixDoor.open(state_dir)
        assert mode_exc.value.fault == "identity"
        os.chmod(state_dir, 0o700)

        # 3. Symlinked directory -> NotTakenError(fault="identity").
        link_path = state_dir + "-link"
        os.symlink(state_dir, link_path)
        try:
            with pytest.raises(polisd.NotTakenError) as link_exc:
                polisd.UnixDoor.open(link_path)
            assert link_exc.value.fault == "identity"
        finally:
            os.unlink(link_path)

        # 4. Complete delimited request sent, peer drops without reply -> UnansweredError!
        _srv, received, thread = _start_mock_daemon(state_dir, [None])
        door2 = polisd.UnixDoor.open(state_dir)
        with pytest.raises(polisd.UnansweredError) as unans_exc:
            door2.exchange(b'{"probe":true}', timeout_secs=2.0)
        assert isinstance(unans_exc.value, polisd.DeliveryError)
        assert unans_exc.value.unanswered is True
        assert unans_exc.value.not_taken is False
        assert unans_exc.value.fault == "protocol"
        assert unans_exc.value.protocol_code == "encoding"
        thread.join(timeout=5.0)
        assert len(received) == 1

        # 5. Stalled reply after complete request -> UnansweredError(fault="timeout").
        os.unlink(os.path.join(state_dir, "serve.sock"))
        _srv2, received2, thread2 = _start_mock_daemon(state_dir, [b"ok\n"], delay_secs=0.4)
        with pytest.raises(polisd.UnansweredError) as to_exc:
            door2.exchange(b'{"probe":true}', timeout_secs=0.05)
        assert to_exc.value.fault == "timeout"
        assert to_exc.value.unanswered is True
        thread2.join(timeout=5.0)
        assert len(received2) == 1

        # 6. Zero deadline before handoff -> NotTakenError(fault="timeout").
        os.unlink(os.path.join(state_dir, "serve.sock"))
        srv3 = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        srv3.bind(os.path.join(state_dir, "serve.sock"))
        srv3.listen(1)
        try:
            with pytest.raises(polisd.NotTakenError) as pre_to:
                door2.exchange(b'{"probe":true}', timeout_secs=0.0)
            assert pre_to.value.fault == "timeout"
            assert pre_to.value.not_taken is True
        finally:
            srv3.close()
