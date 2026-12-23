import json

import pytest

import lupum
from lupum import lupi


def test_lupi_gateway_server_with_lupi_client_and_dashboard() -> None:
    gw = lupum.Gateway.local_defaults()
    with gw.start_server("127.0.0.1:0") as srv:
        client = lupi.LuposClient(srv.url, timeout_ms=5000)
        assert client.base_url == srv.url

        # Send a routed message over HTTP through LuposClient.
        sent = client.send_message(
            session_id=1,
            request_id=0,
            prompt="hello from python lupi",
            route_hint="local-fast",
            task_group="py-group",
        )
        assert sent["deduplicated"] is False
        assert sent["episode"]["verified_pass"] is True
        assert sent["episode"]["route_id"] == "local-fast"

        # Run closed-loop autopilot over HTTP.
        auto = client.run_autopilot(
            session_id=2,
            first_request_id=0,
            goal="check invariant",
            max_turns=3,
        )
        assert auto["status"].startswith("completed:")
        assert auto["turns_executed"] == 1

        # Poll metrics, episodes, log, and compact via LuposClient.
        metrics = client.fetch_metrics()
        assert metrics.epoch == 1
        assert metrics.total_episodes_recorded == 2
        assert metrics.pass_rate_pct == 100
        assert metrics.total_spoor_flow_denials == 0

        episodes = client.fetch_episodes(limit=10)
        assert len(episodes) == 2
        assert episodes[0].spoor_confidentiality == "public"
        assert episodes[0].spoor_integrity == "trusted"
        assert episodes[0].spoor_sources == []
        assert episodes[0].spoor_rises == 0

        log = client.fetch_log_range(from_offset=0, limit=10)
        assert log["count"] == 2

        compacted = client.compact_storage(up_to_offset=1)
        assert compacted["reclaimed_records"] == 1

        # Hydrate Dashboard and render deterministic terminal frame.
        dash = lupi.Dashboard(srv.url)
        dash.refresh(client, episode_limit=16)
        sse_line = lupi.summarize_sse_payload(
            "pipeline",
            json.dumps(
                {
                    "kind": "episode_recorded",
                    "episode_id": 1,
                    "log_offset": 0,
                    "route_id": "local-fast",
                    "verified_pass": True,
                    "mean_score_bps": 10000,
                    "total_tokens": 42,
                    "cost_micro_usd": 10,
                }
            ),
        )
        dash.apply_stream_event(sse_line.event, sse_line.summary)
        denied_line = lupi.summarize_sse_payload(
            "spoor_flow_denied",
            json.dumps(
                {
                    "kind": "spoor_flow_denied",
                    "surface": "messages",
                    "session_id": 7,
                    "spoor_trail": {
                        "confidentiality": "restricted",
                        "integrity": "trusted",
                        "sources": [5],
                    },
                    "detail": "blocked egress",
                }
            ),
        )
        assert "SPOOR_DENIED surface=messages sess=7 trail=restricted/trusted src=[5]" in denied_line.summary
        dash.apply_stream_event(denied_line.event, denied_line.summary)
        frame = dash.render(width=100, color=False)
        assert "LUPI // Lupum OS Live Monitor" in frame
        assert "local-fast" in frame
        assert "py-group" in frame
        assert "SPOOR" in frame
        assert "pub/T" in frame
        assert "spoor_denials=0" in frame
        assert "SPOOR_DENIED" in frame

        assert dash.active_tab == "overview"
        assert dash.next_tab() == "routes"
        dash.select_tab("stream")
        assert dash.active_tab == "stream"


def test_lupi_client_and_dashboard_validation() -> None:
    https_client = lupi.LuposClient("https://lupum.io/api")
    assert https_client is not None
    with pytest.raises(ValueError):
        lupi.LuposClient("ftp://127.0.0.1:8080")
    with pytest.raises(ValueError):
        lupi.LuposClient("http://127.0.0.1:8080", timeout_ms=0)
    with pytest.raises(TypeError):
        lupi.LuposClient("http://127.0.0.1:8080", timeout_ms=True)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lupi.Dashboard("http://127.0.0.1:8080").select_tab("bogus")  # type: ignore[arg-type]
