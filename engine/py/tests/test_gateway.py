import json
from pathlib import Path
import urllib.request

import pytest

import lupum


def test_local_gateway_routes_deduplicates_optimizes_and_compacts() -> None:
    gw = lupum.Gateway.local_defaults()
    m0 = gw.metrics()
    assert m0.epoch == 1
    assert m0.committed_offset == 0
    assert m0.policy_version == 1
    assert len(m0.routes) == 2

    # Route 4 verified messages across both local routes in a shared task group.
    for i in range(4):
        hint = "local-fast" if i < 2 else "local-deep"
        out = gw.execute_message(
            session_id=10,
            request_id=i,
            messages=[("user", f"prove step {i}")],
            route_hint=hint,
            task_group="prove-lemma",
        )
        assert out.deduplicated is False
        assert out.episode.all_verifiers_passed is True
        assert out.episode.route_id == hint

    # Replay (session 10, request 0) returns the cached episode idempotently.
    replay = gw.execute_message(
        session_id=10,
        request_id=0,
        messages=[("user", "prove step 0")],
    )
    assert replay.deduplicated is True
    assert replay.episode.log_offset == 0

    episodes = gw.list_episodes(limit=10)
    assert len(episodes) == 4

    # Evaluate optimizer over the retained episodes.
    eval_res = gw.evaluate_optimizer(apply=True)
    assert eval_res.group_count == 1
    assert eval_res.episodes_analyzed == 4
    assert eval_res.verified_episodes_analyzed == 4
    assert eval_res.overall_pass_rate_bps == 10_000

    # Compact durable log below offset 2.
    reclaimed = gw.compact_storage_below(2)
    assert reclaimed == 2


def test_gateway_autopilot_runs_end_to_end() -> None:
    gw = lupum.Gateway.local_defaults()
    report = gw.run_autopilot(
        session_id=42,
        first_request_id=0,
        goal="verify determinant identity",
        max_turns=3,
        max_total_tokens=4000,
        task_group="auto-proof",
    )
    assert report.session_id == 42
    assert report.state == "completed"
    assert report.halt_reason is None
    assert report.turns_executed == 1
    assert report.total_tokens > 0
    assert len(report.episode_ids) == 1
    assert report.final_reply is not None and len(report.final_reply) > 0


def test_gateway_file_wal_config_and_live_http_server(tmp_path: Path) -> None:
    wal_dir = tmp_path / "wal"
    cfg = {
        "policy_version": 1,
        "storage": {"kind": "file_wal", "dir": str(wal_dir)},
        "providers": [{"kind": "local", "name": "local", "prefix": "py-test"}],
        "routes": [
            {
                "route_id": "fast",
                "provider": "local",
                "model": "fast-v1",
                "max_context_tokens": 8192,
                "weight": 10,
            }
        ],
        "verifiers": [{"kind": "non_empty", "min_chars": 1}],
    }
    cfg_json = json.dumps(cfg)

    gw1 = lupum.Gateway.from_config_json(cfg_json)
    with gw1.start_server("127.0.0.1:0") as srv:
        assert srv.is_running is True
        with urllib.request.urlopen(f"{srv.url}/healthz", timeout=5) as resp:
            assert resp.status == 200
            health = json.loads(resp.read().decode("utf-8"))
            assert health["epoch"] == 1
            assert health["committed_offset"] == 0

        body = json.dumps(
            {
                "session_id": 7,
                "request_id": 0,
                "messages": [{"role": "user", "content": "hello over http"}],
            }
        ).encode("utf-8")
        req = urllib.request.Request(
            f"{srv.url}/v1/messages",
            data=body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            assert resp.status == 200
            payload = json.loads(resp.read().decode("utf-8"))
            assert payload["deduplicated"] is False
            assert payload["episode"]["route_id"] == "fast"
    assert srv.is_running is False

    # Reopening the same WAL fences leadership to epoch 2 and preserves committed_offset == 1.
    gw2 = lupum.Gateway.from_config_json(cfg_json)
    m2 = gw2.metrics()
    assert m2.epoch == 2
    assert m2.committed_offset == 1


def test_boundary_validation_rejects_bool_and_invalid_inputs() -> None:
    gw = lupum.Gateway.local_defaults()
    with pytest.raises(TypeError):
        gw.execute_message(True, 0, [("user", "hi")])  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        gw.evaluate_optimizer(apply=1)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lupum.Gateway.from_config_json("{not valid json")
    with pytest.raises(ValueError):
        gw.start_server("not-a-socket-addr")
