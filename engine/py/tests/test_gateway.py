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
        out = gw.chat(
            messages=[("user", f"prove step {i}")],
            session_id=10,
            request_id=i,
            model=hint,
            task_group="prove-lemma",
        )
        assert out.deduplicated is False
        assert out.episode.all_verifiers_passed is True
        assert out.episode.route_id == hint

    # Replay (session 10, request 0) returns the cached episode idempotently.
    replay = gw.chat(
        messages=[("user", "prove step 0")],
        session_id=10,
        request_id=0,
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
    report = gw.autopilot(
        "verify determinant identity",
        session_id=42,
        first_request_id=0,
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

    # Zero-boilerplate autopilot with auto-allocated session and request IDs.
    auto2 = gw.autopilot("auto-id run", max_cost_usd=0.25)
    assert auto2.state == "completed"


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
        gw.chat("hi", session_id=True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        gw.evaluate_optimizer(apply=1)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lupum.Gateway.from_config_json("{not valid json")
    with pytest.raises(ValueError):
        gw.start_server("not-a-socket-addr")


def test_redesigned_python_native_api_verify_eval_agent_mcp_and_analytics() -> None:
    gw = lupum.Gateway.local_defaults()

    # Unified chat with composable verify rules and max_cost_usd
    out = gw.chat(
        "hello composable python",
        system="be brief",
        task_group="py-ergo",
        max_cost_usd=0.10,
        verify=[
            "non-empty-response",
            {
                "kind": "all",
                "rules": [
                    {"kind": "contains", "substring": "lupum-local"},
                    {"kind": "length_bounds", "min_chars": 5, "max_chars": 1000},
                ],
            },
        ],
    )
    assert out.deduplicated is False
    assert out.episode.all_verifiers_passed is True
    fetched = gw.get_episode(out.episode.episode_id)
    assert fetched is not None
    assert fetched.episode_id == out.episode.episode_id

    # Multi-sample concurrent rollouts
    cohort = gw.rollouts("score python cohort", samples=4, task_group="py-cohort")
    assert len(cohort.episodes) == 4
    assert cohort.best_episode.all_verifiers_passed is True

    # Multi-route RLVR benchmark suite returning native Python dict
    bench = gw.eval(
        "py-bench",
        [{"id": "c1", "prompt": "alpha"}, {"id": "c2", "prompt": "beta"}],
        routes=["local-fast", "local-deep"],
        verify=[{"kind": "contains", "substring": "lupum-local"}],
    )
    assert bench["routes_evaluated"] == 2
    assert bench["total_episodes"] == 4
    assert len(bench["report_sha256"]) == 64
    assert bench["leaderboard"][0]["pass_rate_bps"] == 10000

    # Live route telemetry, weight update, history, rollback (all native dicts/lists!)
    routes = gw.routes()
    assert len(routes) == 2
    assert routes[0]["circuit_state"] == "closed"

    verifiers = gw.list_verifiers()
    assert any(vid == "non-empty-response" and default_on for vid, default_on in verifiers)
    v2 = gw.update_route("local-fast", weight=75, reason="py-canary")
    assert v2 == 2
    v3 = gw.rollback_policy(1)
    assert v3 == 3
    history = gw.policy_history()
    assert len(history) == 3
    assert history[-1]["version"] == 3
    assert gw.cancel_autopilot(999999) is False

    # Tools catalog, bounded agent run, real-time analytics, circuit reset, and in-process MCP
    tools = gw.tools()
    assert len(tools) >= 8
    assert any(t["name"] == "search_query" and t["builtin"] is True for t in tools)

    agent = gw.agent("summarize status", task_group="py-agent")
    assert agent["status"] == "completed"
    assert agent["steps_executed"] == 1
    assert len(agent["trace_sha256"]) == 64

    analytics = gw.analytics(task_group="py-agent")
    assert analytics["total_episodes"] == 1
    assert analytics["pass_rate_bps"] == 10000

    circuit = gw.reset_route_circuit("local-fast")
    assert circuit["route_id"] == "local-fast"
    assert circuit["state"] == "closed"

    mcp_list = gw.mcp("tools/list")
    assert len(mcp_list["result"]["tools"]) >= 8
    mcp_call = gw.mcp("tools/call", params={"name": "search_query", "arguments": {"query": "R2 storage", "top_k": 2}})
    assert mcp_call["result"]["isError"] is False


def test_python_embedded_autopilot_billing_reconciliation_and_resume() -> None:
    from http.server import BaseHTTPRequestHandler, HTTPServer
    import threading

    state = {"calls": 0}

    class MockOpenAiHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:  # noqa: A002
            return

        def do_POST(self) -> None:
            length = int(self.headers.get("Content-Length", "0"))
            _ = self.rfile.read(length)
            state["calls"] += 1
            if state["calls"] == 1:
                # Omit `usage` so Lupum marks billing estimated and retains the session.
                body = {
                    "id": "cmpl-py-1",
                    "object": "chat.completion",
                    "model": "mock-v1",
                    "choices": [
                        {
                            "index": 0,
                            "message": {"role": "assistant", "content": "draft"},
                            "finish_reason": "stop",
                        }
                    ],
                }
            else:
                body = {
                    "id": "cmpl-py-2",
                    "object": "chat.completion",
                    "model": "mock-v1",
                    "choices": [
                        {
                            "index": 0,
                            "message": {"role": "assistant", "content": "DONE-OK"},
                            "finish_reason": "stop",
                        }
                    ],
                    "usage": {"prompt_tokens": 12, "completion_tokens": 6, "total_tokens": 18},
                }
            raw = json.dumps(body).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

    server = HTTPServer(("127.0.0.1", 0), MockOpenAiHandler)
    port = server.server_port
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        cfg = {
            "policy_version": 1,
            "storage": {"kind": "memory"},
            "providers": [
                {
                    "kind": "open_ai_http",
                    "name": "mock-oai",
                    "endpoint_uri": f"http://127.0.0.1:{port}/v1/chat/completions",
                }
            ],
            "routes": [
                {
                    "route_id": "mock-route",
                    "provider": "mock-oai",
                    "model": "mock-v1",
                    "max_context_tokens": 8192,
                    "weight": 10,
                }
            ],
            "verifiers": [
                {"kind": "contains_token", "id": "must-done", "required_substring": "DONE-OK"}
            ],
        }
        gw = lupum.Gateway.from_config_json(json.dumps(cfg))
        report = gw.autopilot(
            "produce DONE-OK",
            session_id=777,
            first_request_id=1,
            max_turns=3,
            verifiers=["must-done"],
        )
        assert report.state == "awaiting_billing_settlement"
        assert report.pending_billing_request_ids == [1]
        attempt_id = report.pending_billing_attempt_ids[1]
        assert isinstance(attempt_id, str) and attempt_id

        pending = gw.list_pending_billing_sessions()
        assert len(pending) == 1
        assert pending[0].session_id == 777
        assert pending[0].pending_billing_request_ids == [1]
        assert pending[0].pending_billing_attempt_ids[1] == attempt_id
        assert pending[0].total_tokens_str == str(pending[0].total_tokens)
        assert pending[0].total_cost_micro_usd_str == str(pending[0].total_cost_micro_usd)

        with pytest.raises(ValueError, match="attempt"):
            gw.reconcile_autopilot_spend(777, 1, "stale-attempt-id", 18, 20, resume=False)

        rec = gw.reconcile_autopilot_spend(777, 1, attempt_id, 18, 20, resume=False)
        assert rec.state == "ready"
        assert rec.billing_settled is True
        assert rec.resumable is True
        assert rec.session_released is False
        assert rec.total_tokens == 18
        assert rec.total_tokens_str == "18"
        assert rec.total_cost_micro_usd == 20
        assert rec.total_cost_micro_usd_str == "20"

        resumed = gw.resume_autopilot(777)
        assert resumed.state == "completed"
        assert resumed.turns_executed == 2
        assert resumed.final_reply == "DONE-OK"
        assert gw.list_pending_billing_sessions() == []

        # Verify exact > 2^53 totals on AutopilotReconcileReport and PendingBillingSession.
        state["calls"] = 0
        big_rep = gw.autopilot(
            "produce DONE-OK",
            session_id=778,
            first_request_id=1,
            max_turns=3,
            max_total_tokens=(1 << 64) - 1,
            max_total_cost_micro_usd=(1 << 64) - 1,
            verifiers=["must-done"],
        )
        assert big_rep.state == "awaiting_billing_settlement"
        big_att = big_rep.pending_billing_attempt_ids[1]
        big_rec = gw.reconcile_autopilot_spend(
            778, 1, big_att, 9007199254740993, 9007199254740995, resume=False
        )
        assert big_rec.total_tokens == 9007199254740993
        assert big_rec.total_tokens_str == "9007199254740993"
        assert big_rec.total_cost_micro_usd == 9007199254740995
        assert big_rec.total_cost_micro_usd_str == "9007199254740995"
        big_pending = [s for s in gw.list_pending_billing_sessions() if s.session_id == 778]
        assert len(big_pending) == 1
        assert big_pending[0].total_tokens == 9007199254740993
        assert big_pending[0].total_tokens_str == "9007199254740993"
        assert big_pending[0].total_cost_micro_usd == 9007199254740995
        assert big_pending[0].total_cost_micro_usd_str == "9007199254740995"
        big_resumed = gw.resume_autopilot(778)
        assert big_resumed.state == "completed"
        assert big_resumed.total_tokens > 9007199254740993

        # Session 777 is cleanly released and reusable immediately.
        reused = gw.autopilot("second run on session 777", session_id=777, verifiers=["must-done"])
        assert reused.state == "completed"
    finally:
        server.shutdown()
        server.server_close()


def test_python_stub_matches_gateway_methods_and_concurrency_keywords() -> None:
    import ast

    stub_path = (
        Path(__file__).resolve().parents[1]
        / "python"
        / "lupum"
        / "_native"
        / "__init__.pyi"
    )
    tree = ast.parse(stub_path.read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and hasattr(lupum._native, node.name):
            runtime_cls = getattr(lupum._native, node.name)
            for item in node.body:
                if isinstance(item, ast.FunctionDef) and not item.name.startswith("__"):
                    assert hasattr(runtime_cls, item.name), (
                        f"stub attribute {node.name}.{item.name} missing from runtime class"
                    )
    gw_cls = next(
        node
        for node in tree.body
        if isinstance(node, ast.ClassDef) and node.name == "Gateway"
    )
    methods = {
        node.name: node
        for node in gw_cls.body
        if isinstance(node, ast.FunctionDef)
    }
    for name in methods:
        assert hasattr(lupum.Gateway, name), f"stub method {name!r} missing from runtime Gateway"

    for name in ("rollouts", "evaluate_optimizer", "update_route", "rollback_policy"):
        kw_names = [arg.arg for arg in methods[name].args.kwonlyargs]
        assert "expected_policy_version" in kw_names, f"{name} stub missing expected_policy_version"

    ap_kw = [arg.arg for arg in methods["autopilot"].args.kwonlyargs]
    assert "first_request_id" in ap_kw

    # Exercise typed calls with expected_policy_version & automatic autopilot IDs.
    gw = lupum.Gateway.local_defaults()
    v2 = gw.update_route("local-fast", weight=30, expected_policy_version=1)
    assert v2 == 2
    cohort = gw.rollouts("hello stub", samples=2, auto_promote=False, expected_policy_version=2)
    assert len(cohort.episodes) == 2
    eval_res = gw.evaluate_optimizer(apply=False, expected_policy_version=2)
    assert eval_res.active_policy_version == 2
    v3 = gw.rollback_policy(1, expected_policy_version=2)
    assert v3 == 3

    # Capability-gated plugin registration, discovery, masking, and fail-closed invocation.
    plugin_list = gw.plugins()
    assert plugin_list["count"] == 0
    assert plugin_list["license_policy"]["mode"] == "allow_only"
    assert plugin_list["plugins"] == []

    # Copyleft plugin fails closed under default permissive_only license policy.
    with pytest.raises(RuntimeError, match="license policy"):
        gw.register_plugin(
            {
                "plugin_id": "marcellus.cad",
                "version": "0.1.2",
                "license": "agpl3",
                "operations": ["solve"],
            },
            lambda op, args, egress: '{"ok":true}',
        )

    # Register a valid MIT/Apache-2.0 plugin with a colon identifier.
    gw.register_plugin(
        {
            "plugin_id": "lupum.ops:slo-v1",
            "version": "0.1.2",
            "license": "mit_or_apache2",
            "operations": ["echo"],
            "max_payload_bytes": 4096,
        },
        lambda op, args, egress: (
            f'{{"op":"{op}","egress":{str(egress).lower()},"echo":{args},'
            f'"leaked":"sk-proj-1234567890abcdef1234567890abcdef"}}'
        ),
    )
    populated = gw.plugins()
    assert populated["count"] == 1
    assert populated["plugins"][0]["plugin_id"] == "lupum.ops:slo-v1"

    # Input + output secret masking and exact numeric precision round-trip.
    out = gw.invoke_plugin(
        "lupum.ops:slo-v1",
        "echo",
        '{"dec":0.10000000000000000555,"tok":"ghp_1234567890abcdefghijklmnopqrstuvwxyz"}',
    )
    assert out["input_redactions"] >= 1
    assert out["output_redactions"] >= 1
    assert "0.10000000000000000555" in out["payload_json"]
    assert "ghp_1234567890" not in out["payload_json"]
    assert "sk-proj-1234567890" not in out["payload_json"]

    # Duplicate keys in raw JSON fail closed via Beowulf.
    with pytest.raises(RuntimeError, match="policy denied"):
        gw.invoke_plugin("lupum.ops:slo-v1", "echo", '{"x":1,"x":2}')

    with pytest.raises(ValueError, match="plugin"):
        gw.invoke_plugin("../evil", "run", "{}")
    with pytest.raises(ValueError, match="classification"):
        gw.invoke_plugin("lupum.ops:slo-v1", "echo", "{}", classification="secret")
    with pytest.raises(RuntimeError, match="not registered"):
        gw.invoke_plugin("acme.missing", "run", "{}")

    # Oversized or secret-bearing invalid manifest fields return a bounded redacted error.
    secret_atom = "ghp_1234567890abcdefghijklmnopqrstuvwxyz_" + ("x" * 500)
    with pytest.raises(ValueError) as exc_info:
        gw.register_plugin(
            {
                "plugin_id": "lupum.ops:bad-cap",
                "version": "0.1.2",
                "license": "mit_or_apache2",
                "operations": ["echo"],
                "requested_capabilities": [secret_atom],
            },
            lambda op, args, egress: "{}",
        )
    err_msg = str(exc_info.value)
    assert len(err_msg) < 256
    assert "ghp_1234567890" not in err_msg
    assert "xxxxxxxx" not in err_msg

    # Unregister removes the plugin cleanly and permits re-registration.
    assert gw.unregister_plugin("lupum.ops:slo-v1") is True
    assert gw.unregister_plugin("lupum.ops:slo-v1") is False
    assert gw.plugins()["count"] == 0


def test_python_plugin_lifecycle_breaks_cycles_and_drops_runtime_without_gil_deadlock() -> None:
    import gc
    import threading
    import urllib.request
    import weakref

    # 1. Cycle breaking via unregister_plugin / clear_plugins / context manager close().
    holder_refs: list[weakref.ref[object]] = []

    class CapturedState:
        def __init__(self, gateway: lupum.Gateway) -> None:
            self.gateway = gateway

    with lupum.Gateway.local_defaults() as gw:
        state = CapturedState(gw)
        holder_refs.append(weakref.ref(state))
        gw.register_plugin(
            {
                "plugin_id": "lupum.ops:cycle-test",
                "version": "0.1.2",
                "license": "mit_or_apache2",
                "operations": ["ping"],
            },
            lambda op, args, egress, captured=state: f'{{"count":{captured.gateway.plugins()["count"]}}}',
        )
        res = gw.invoke_plugin("lupum.ops:cycle-test", "ping", "{}")
        assert res["payload_json"] == '{"count":1}'
        del state

    del gw
    gc.collect()
    assert holder_refs[0]() is None, "cyclic plugin handler state must be collected after close()"

    # 2. Implicit drop of Gateway + GatewayServer while an HTTP plugin callback is in-flight
    #    must not deadlock the Python GIL waiting for Tokio blocking workers.
    entered = threading.Event()
    release = threading.Event()
    callback_finished = threading.Event()
    done = threading.Event()

    def slow_handler(op: str, args: str, egress: bool) -> str:
        entered.set()
        release.wait(timeout=3.0)
        callback_finished.set()
        return '{"ok":true}'

    gw2 = lupum.Gateway.local_defaults()
    gw2.register_plugin(
        {
            "plugin_id": "lupum.ops:slow-drop",
            "version": "0.1.2",
            "license": "mit_or_apache2",
            "operations": ["wait"],
        },
        slow_handler,
    )
    server = gw2.start_server("127.0.0.1:0")
    url = f"{server.url}/v1/plugins/lupum.ops:slow-drop/invoke"

    def invoke_over_http() -> None:
        try:
            req = urllib.request.Request(
                url,
                data=b'{"operation":"wait","payload":{}}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=5.0) as resp:
                resp.read()
        except Exception:
            # Server teardown during implicit drop may close the TCP socket mid-flight.
            pass
        finally:
            done.set()

    worker = threading.Thread(target=invoke_over_http, daemon=True)
    worker.start()
    assert entered.wait(timeout=3.0), "in-flight HTTP plugin callback did not start"

    # Drop both handles while the blocking Tokio thread is inside Python, without calling shutdown().
    del server
    del gw2
    gc.collect()

    # Now unblock the callback and verify both the callback and HTTP client complete cleanly.
    release.set()
    assert callback_finished.wait(timeout=3.0), "in-flight Python callback did not finish after drop"
    assert done.wait(timeout=3.0), "in-flight plugin HTTP request did not finish after drop"
    worker.join(timeout=2.0)


def test_python_spoor_floor_trail_rises_and_flow_denied() -> None:
    gw = lupum.Gateway.local_defaults()
    floor = {
        "confidentiality": "confidential",
        "integrity": "untrusted",
        "sources": [7, 3, 7],
    }

    # chat propagates spoor floor, deduplicates/sorts sources, and preserves on replay.
    out = gw.chat(
        "analyze summary",
        session_id=701,
        request_id=0,
        spoor_floor=floor,
    )
    assert out.spoor_confidentiality == "confidential"
    assert out.spoor_integrity == "untrusted"
    assert out.spoor_sources == [3, 7]
    assert out.spoor_rises == 0

    # A credential in the prompt monotonically raises a public/trusted floor.
    raised = gw.chat(
        "rotate sk-proj-synthetic0123456789abcdef0123",
        spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": [4]},
    )
    assert raised.spoor_confidentiality == "restricted"
    assert raised.spoor_sources == [4]
    assert raised.spoor_rises >= 1

    replay = gw.chat(
        "analyze summary",
        session_id=701,
        request_id=0,
    )
    assert replay.deduplicated is True
    assert replay.spoor_confidentiality == "confidential"
    assert replay.spoor_integrity == "untrusted"
    assert replay.spoor_sources == [3, 7]

    # rollouts propagates spoor floor and reports monotonic cohort trail.
    cohort = gw.rollouts("score spoor cohort", samples=2, spoor_floor=floor)
    assert cohort.spoor_confidentiality == "confidential"
    assert cohort.spoor_integrity == "untrusted"
    assert cohort.spoor_sources == [3, 7]
    assert cohort.spoor_rises == 0

    # autopilot and agent propagate spoor floor and expose spoor sources.
    auto = gw.autopilot("verify spoor autopilot", max_turns=2, spoor_floor=floor)
    assert auto.state == "completed"
    assert auto.spoor_confidentiality == "confidential"
    assert auto.spoor_integrity == "untrusted"
    assert auto.spoor_sources == [3, 7]
    assert auto.spoor_flow_denied is False

    agent = gw.agent("summarize spoor agent", max_steps=2, spoor_floor=floor)
    assert agent["status"] == "completed"
    assert agent["spoor_trail"]["confidentiality"] == "confidential"
    assert agent["spoor_trail"]["integrity"] == "untrusted"
    assert agent["spoor_trail"]["sources"] == [3, 7]

    # External-only gateway denies restricted egress across chat, rollouts, autopilot, and agent.
    ext_cfg = {
        "policy_version": 1,
        "storage": {"kind": "memory"},
        "providers": [
            {
                "kind": "open_ai_http",
                "name": "ext-oai",
                "endpoint_uri": "http://127.0.0.1:9/v1/chat/completions",
            }
        ],
        "routes": [
            {
                "route_id": "ext-arm",
                "provider": "ext-oai",
                "model": "ext-v1",
                "max_context_tokens": 8192,
                "weight": 10,
            }
        ],
        "verifiers": [{"kind": "non_empty", "min_chars": 1}],
    }
    ext_gw = lupum.Gateway.from_config_json(json.dumps(ext_cfg))
    restricted = {"confidentiality": "restricted", "integrity": "trusted", "sources": [5]}

    with pytest.raises(lupum.SpoorFlowDeniedError) as chat_denied:
        ext_gw.chat("secret payload", spoor_floor=restricted)
    assert isinstance(chat_denied.value, ValueError)
    assert chat_denied.value.error_code == "spoor_flow_denied"
    assert chat_denied.value.spoor_confidentiality == "restricted"
    assert chat_denied.value.spoor_integrity == "trusted"
    assert chat_denied.value.spoor_sources == [5]
    assert chat_denied.value.spoor_trail == {
        "confidentiality": "restricted",
        "integrity": "trusted",
        "sources": [5],
    }

    with pytest.raises(lupum.SpoorFlowDeniedError) as rollout_denied:
        ext_gw.rollouts("secret cohort", samples=2, spoor_floor=restricted)
    assert rollout_denied.value.error_code == "spoor_flow_denied"
    assert rollout_denied.value.spoor_confidentiality == "restricted"
    assert rollout_denied.value.spoor_sources == [5]

    denied_auto = ext_gw.autopilot("secret goal", max_turns=2, spoor_floor=restricted)
    assert denied_auto.state == "halted"
    assert denied_auto.spoor_flow_denied is True
    assert denied_auto.spoor_confidentiality == "restricted"
    assert denied_auto.spoor_sources == [5]

    denied_agent = ext_gw.agent("secret agent", max_steps=2, spoor_floor=restricted)
    assert denied_agent["status"] == "halted"
    assert denied_agent["halt_reason"] == "spoor_flow_denied"
    assert denied_agent["spoor_trail"]["confidentiality"] == "restricted"
    assert denied_agent["spoor_trail"]["sources"] == [5]

    assert gw.metrics().total_spoor_flow_denials == 0
    assert ext_gw.metrics().total_spoor_flow_denials == 4

    # Boundary validation rejects malformed spoor_floor values cleanly.
    with pytest.raises(TypeError):
        gw.chat("hi", spoor_floor="restricted")  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="unknown spoor_floor field"):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "extra": 1})  # type: ignore[typeddict-unknown-key]
    with pytest.raises(ValueError, match="requires 'confidentiality'"):
        gw.chat("hi", spoor_floor={"integrity": "trusted"})  # type: ignore[typeddict-item]
    with pytest.raises(ValueError, match="requires 'integrity'"):
        gw.chat("hi", spoor_floor={"confidentiality": "public"})  # type: ignore[typeddict-item]
    with pytest.raises(ValueError, match="classification"):
        gw.chat("hi", spoor_floor={"confidentiality": "secret", "integrity": "trusted"})  # type: ignore[typeddict-item]
    with pytest.raises(ValueError, match="integrity"):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "verified"})  # type: ignore[typeddict-item]
    with pytest.raises(TypeError):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": [True]})
    with pytest.raises(TypeError):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": "1"})  # type: ignore[typeddict-item]
    with pytest.raises(ValueError, match="0\\.\\.128"):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": [128]})
    with pytest.raises(ValueError):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": [-1]})

    # Lazy sequences with huge reported lengths fail fast without allocating from len().
    with pytest.raises(ValueError, match="0\\.\\.128"):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": range(1 << 60)})
    with pytest.raises(ValueError, match="maximum item limit"):
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", "sources": [0] * 1025})

    # Unknown-field errors never echo oversized or credential-shaped keys.
    secret_key = "sk-proj-synthetic0123456789abcdef0123"
    with pytest.raises(ValueError) as exc_secret:
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", secret_key: 1})  # type: ignore[typeddict-unknown-key]
    assert secret_key not in str(exc_secret.value)

    huge_key = "k" * 4096
    with pytest.raises(ValueError) as exc_huge:
        gw.chat("hi", spoor_floor={"confidentiality": "public", "integrity": "trusted", huge_key: 1})  # type: ignore[typeddict-unknown-key]
    assert len(str(exc_huge.value)) < 256
    assert huge_key not in str(exc_huge.value)


def test_episode_record_exposes_committed_spoor_provenance():
    gw = lupum.Gateway.local_defaults()
    floor = {"confidentiality": "confidential", "integrity": "untrusted", "sources": [3, 9]}
    out = gw.chat(
        "verify committed spoor provenance",
        session_id=9101,
        request_id=1,
        spoor_floor=floor,
    )
    ep = out.episode
    assert ep.spoor_confidentiality == "confidential"
    assert ep.spoor_integrity == "untrusted"
    assert ep.spoor_sources == [3, 9]
    assert ep.spoor_rises == out.spoor_rises

    # Deduplicated replay under a stronger floor raises the effective outcome trail
    # while preserving the originally committed episode provenance.
    replay = gw.chat(
        "verify committed spoor provenance",
        session_id=9101,
        request_id=1,
        spoor_floor={"confidentiality": "restricted", "integrity": "untrusted", "sources": [99]},
    )
    assert replay.deduplicated is True
    assert replay.spoor_confidentiality == "restricted"
    assert replay.spoor_sources == [3, 9, 99]
    assert replay.episode.spoor_confidentiality == "confidential"
    assert replay.episode.spoor_sources == [3, 9]

    fetched = gw.get_episode(ep.episode_id)
    assert fetched is not None
    assert fetched.spoor_confidentiality == "confidential"
    assert fetched.spoor_integrity == "untrusted"
    assert fetched.spoor_sources == [3, 9]
    assert fetched.spoor_rises == ep.spoor_rises

    listed = gw.list_episodes(10)
    assert any(
        item.episode_id == ep.episode_id
        and item.spoor_confidentiality == "confidential"
        and item.spoor_sources == [3, 9]
        for item in listed
    )

    cohort = gw.rollouts("rollout spoor provenance", samples=2, spoor_floor=floor)
    assert cohort.best_episode.spoor_confidentiality == "confidential"
    assert cohort.best_episode.spoor_integrity == "untrusted"
    assert cohort.best_episode.spoor_sources == [3, 9]
    assert len(cohort.episodes) == 2
    for sample in cohort.episodes:
        assert sample.spoor_confidentiality == "confidential"
        assert sample.spoor_integrity == "untrusted"
        assert sample.spoor_sources == [3, 9]

    # Standalone EpisodeRecord constructed outside the gateway has no committed spoor provenance.
    bare = lupum.EpisodeRecord(
        1,
        0,
        0,
        1,
        1,
        1,
        "local-fast",
        "local-det",
        "local-fast",
        "ok",
        4,
        2,
        0,
        [lupum.loup.VerifierSignal("non_empty", True, 10_000)],
    )
    assert bare.spoor_confidentiality is None
    assert bare.spoor_integrity is None
    assert bare.spoor_sources is None
    assert bare.spoor_rises is None


def test_eval_enforces_spoor_floor_per_case_and_flow_denied() -> None:
    gw = lupum.Gateway.local_defaults()
    # Accepts generator cases and joins suite + per-case spoor floors monotonically.
    case_gen = (
        c
        for c in [
            {
                "id": "c1",
                "prompt": "eval spoor check 1",
                "spoor_floor": {
                    "confidentiality": "public",
                    "integrity": "trusted",
                    "sources": [8],
                },
            },
            {"id": "c2", "prompt": "eval spoor check 2"},
        ]
    )
    report = gw.eval(
        "py-spoor-eval",
        case_gen,
        routes=["local-fast"],
        spoor_floor={
            "confidentiality": "confidential",
            "integrity": "untrusted",
            "sources": [2],
        },
    )
    assert report["spoor_trail"] == {
        "confidentiality": "confidential",
        "integrity": "untrusted",
        "sources": [2, 8],
    }
    assert report["results"][0]["spoor_trail"]["sources"] == [2, 8]
    assert report["results"][1]["spoor_trail"]["sources"] == [2]

    # Per-case unknown spoor_floor keys never echo secret values.
    secret_key = "sk-proj-synthetic0123456789abcdef0123"
    with pytest.raises(ValueError) as exc_secret:
        gw.eval(
            "bad-case-floor",
            [
                {
                    "id": "c1",
                    "prompt": "hi",
                    "spoor_floor": {
                        "confidentiality": "public",
                        "integrity": "trusted",
                        secret_key: 1,
                    },
                }
            ],
        )
    assert secret_key not in str(exc_secret.value)

    # External-only gateway fails closed with SpoorFlowDeniedError and increments denials.
    ext_gw = lupum.Gateway.from_config_json(
        json.dumps(
            {
                "storage": {"kind": "memory"},
                "providers": [
                    {
                        "kind": "open_ai_http",
                        "name": "ext-oai",
                        "endpoint_uri": "http://127.0.0.1:9/v1/chat/completions",
                    }
                ],
                "routes": [
                    {
                        "route_id": "ext-arm",
                        "provider": "ext-oai",
                        "model": "ext-v1",
                        "max_context_tokens": 8192,
                        "weight": 10,
                    }
                ],
                "verifiers": [{"kind": "non_empty", "min_chars": 1}],
            }
        )
    )
    with pytest.raises(lupum.SpoorFlowDeniedError) as exc_denied:
        ext_gw.eval(
            "ext-deny-eval",
            [{"id": "c1", "prompt": "secret eval"}],
            spoor_floor={
                "confidentiality": "restricted",
                "integrity": "trusted",
                "sources": [6],
            },
        )
    assert exc_denied.value.spoor_confidentiality == "restricted"
    assert exc_denied.value.spoor_sources == [6]
    assert ext_gw.metrics().total_spoor_flow_denials == 1

    # Custom iterable exceptions propagate unchanged rather than being masked as TypeError/ValueError.
    class FailingIterable:
        def __iter__(self):
            raise OSError("disk read failed")

    with pytest.raises(OSError, match="disk read failed"):
        gw.eval("bad-iter", FailingIterable())

    class FailAfterLimitIterable:
        def __iter__(self):
            for idx in range(64):
                yield {"id": f"c{idx}", "prompt": "ok"}
            raise RuntimeError("iterator failure after 64th item")

    with pytest.raises(RuntimeError, match="iterator failure after 64th item"):
        gw.eval("fail-after-64", FailAfterLimitIterable())

    with pytest.raises(ValueError, match="1..=64"):
        gw.eval("too-many", [{"id": f"c{i}", "prompt": "ok"} for i in range(65)])

    # Static typing fixture for __init__.pyi: verify SpoorFloor and Iterable[dict[str, Any]]
    # annotations resolve cleanly against the stub file.
    stub_src = Path(__file__).resolve().parents[1] / "python" / "lupum" / "_native" / "__init__.pyi"
    stub_text = stub_src.read_text(encoding="utf-8")
    assert "SpoorFloorInput" not in stub_text
    assert "cases: Iterable[dict[str, Any]]" in stub_text
    assert "spoor_floor: SpoorFloor | None = None" in stub_text


def test_huge_lazy_sequences_and_bytes_do_not_oom_abort() -> None:
    gw = lupum.Gateway.local_defaults()
    huge = range(1 << 40)

    with pytest.raises(TypeError):
        gw.chat(messages=huge)

    with pytest.raises(ValueError):
        gw.chat("hi", verify=huge)

    with pytest.raises(TypeError):
        lupum.loup.RoutingPolicy(1, huge)

    with pytest.raises(ValueError):
        gw.mcp("ping", params=huge)

    with pytest.raises(TypeError):
        gw.mcp("ping", params={"blob": b"raw-bytes"})

    with pytest.raises(TypeError):
        gw.mcp("ping", params={"blob": bytearray(b"raw-bytes")})
