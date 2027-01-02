//! `lupi` live terminal monitor and control CLI/TUI for `lupum`.

use std::io::Write;
use std::process::ExitCode;
use std::time::Duration;

use lupi::{DashboardEvent, DashboardState, LupumClient, render_dashboard};
use tokio::sync::mpsc;

const USAGE: &str = "\
lupi: live terminal monitor and control TUI for lupum

USAGE:
  lupi [--url https://lupum.io/api] [--token TOKEN] [--tab overview|routes|episodes|stream] [--once] [--no-color]
  lupi [--url URL] [--token TOKEN] --send PROMPT [--route ROUTE] [--group GROUP]
  lupi [--url URL] [--token TOKEN] --rollouts PROMPT [--samples N] [--group GROUP] [--apply]
  lupi [--url URL] [--token TOKEN] --autopilot GOAL [--max-turns N]
  lupi [--url URL] [--token TOKEN] --cancel-autopilot SESSION_ID
  lupi [--url URL] [--token TOKEN] --optimize [--apply]
  lupi [--url URL] [--token TOKEN] --policy
  lupi [--url URL] [--token TOKEN] --policy-history
  lupi [--url URL] [--token TOKEN] --routes
  lupi [--url URL] [--token TOKEN] --verifiers
  lupi [--url URL] [--token TOKEN] --tools
  lupi [--url URL] [--token TOKEN] --analytics [--group GROUP]
  lupi [--url URL] [--token TOKEN] --agent GOAL [--route ROUTE] [--group GROUP]
  lupi [--url URL] [--token TOKEN] --mcp-tools
  lupi [--url URL] [--token TOKEN] --mcp-call TOOL ARGS_JSON
  lupi [--url URL] [--token TOKEN] --reset-circuit ROUTE_ID
  lupi [--url URL] [--token TOKEN] --rollback TARGET_VERSION
  lupi [--url URL] [--token TOKEN] --log [--from OFFSET] [--limit N]
  lupi [--url URL] [--token TOKEN] --compact UP_TO_OFFSET
  lupi --version

ENVIRONMENT:
  LUPUM_URL        Gateway URL when --url is absent, before the older LUPOS_URL
                   (default: http://127.0.0.1:8080)
  LUPUM_API_TOKEN  Bearer token when --token is absent
";

#[derive(Default)]
struct CliOptions {
    help: bool,
    version: bool,
    url: Option<String>,
    token: Option<String>,
    tab: Option<String>,
    once: bool,
    no_color: bool,
    send: Option<String>,
    rollouts: Option<String>,
    samples: Option<u32>,
    route: Option<String>,
    group: Option<String>,
    autopilot: Option<String>,
    max_turns: Option<u32>,
    cancel_autopilot: Option<u64>,
    optimize: bool,
    apply: bool,
    policy: bool,
    policy_history: bool,
    routes: bool,
    verifiers: bool,
    tools: bool,
    analytics: bool,
    agent: Option<String>,
    mcp_tools: bool,
    mcp_call: Option<(String, String)>,
    reset_circuit: Option<String>,
    rollback: Option<u64>,
    log: bool,
    from: Option<u64>,
    limit: Option<usize>,
    compact: Option<u64>,
}

fn parse_cli(args: &[String]) -> Result<CliOptions, String> {
    let mut opts = CliOptions::default();
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx)
                .cloned()
                .ok_or_else(|| format!("flag {name} requires a value"))
        };
        match flag {
            "-h" | "--help" => opts.help = true,
            "-V" | "--version" => opts.version = true,
            "--url" => opts.url = Some(next_val(&mut i, "--url")?),
            "--token" => opts.token = Some(next_val(&mut i, "--token")?),
            "--tab" => opts.tab = Some(next_val(&mut i, "--tab")?),
            "--once" => opts.once = true,
            "--no-color" => opts.no_color = true,
            "--send" => opts.send = Some(next_val(&mut i, "--send")?),
            "--rollouts" => opts.rollouts = Some(next_val(&mut i, "--rollouts")?),
            "--samples" => {
                let raw = next_val(&mut i, "--samples")?;
                opts.samples = Some(
                    raw.parse::<u32>()
                        .map_err(|e| format!("invalid --samples {raw:?}: {e}"))?,
                );
            }
            "--route" => opts.route = Some(next_val(&mut i, "--route")?),
            "--group" => opts.group = Some(next_val(&mut i, "--group")?),
            "--autopilot" => opts.autopilot = Some(next_val(&mut i, "--autopilot")?),
            "--max-turns" => {
                let raw = next_val(&mut i, "--max-turns")?;
                opts.max_turns = Some(
                    raw.parse::<u32>()
                        .map_err(|e| format!("invalid --max-turns {raw:?}: {e}"))?,
                );
            }
            "--optimize" => opts.optimize = true,
            "--apply" => opts.apply = true,
            "--policy" => opts.policy = true,
            "--policy-history" => opts.policy_history = true,
            "--routes" => opts.routes = true,
            "--verifiers" => opts.verifiers = true,
            "--tools" => opts.tools = true,
            "--analytics" => opts.analytics = true,
            "--agent" => opts.agent = Some(next_val(&mut i, "--agent")?),
            "--mcp-tools" => opts.mcp_tools = true,
            "--mcp-call" => {
                let tool = next_val(&mut i, "--mcp-call")?;
                let raw_args = next_val(&mut i, "--mcp-call")?;
                opts.mcp_call = Some((tool, raw_args));
            }
            "--reset-circuit" => {
                opts.reset_circuit = Some(next_val(&mut i, "--reset-circuit")?);
            }
            "--rollback" => {
                let raw = next_val(&mut i, "--rollback")?;
                opts.rollback = Some(
                    raw.parse::<u64>()
                        .map_err(|e| format!("invalid --rollback {raw:?}: {e}"))?,
                );
            }
            "--cancel-autopilot" => {
                let raw = next_val(&mut i, "--cancel-autopilot")?;
                opts.cancel_autopilot = Some(
                    raw.parse::<u64>()
                        .map_err(|e| format!("invalid --cancel-autopilot {raw:?}: {e}"))?,
                );
            }
            "--log" => opts.log = true,
            "--from" => {
                let raw = next_val(&mut i, "--from")?;
                opts.from = Some(
                    raw.parse::<u64>()
                        .map_err(|e| format!("invalid --from {raw:?}: {e}"))?,
                );
            }
            "--limit" => {
                let raw = next_val(&mut i, "--limit")?;
                opts.limit = Some(
                    raw.parse::<usize>()
                        .map_err(|e| format!("invalid --limit {raw:?}: {e}"))?,
                );
            }
            "--compact" => {
                let raw = next_val(&mut i, "--compact")?;
                opts.compact = Some(
                    raw.parse::<u64>()
                        .map_err(|e| format!("invalid --compact {raw:?}: {e}"))?,
                );
            }
            other => return Err(format!("unknown argument {other:?}\n\n{USAGE}")),
        }
        i += 1;
    }
    Ok(opts)
}

#[tokio::main]
async fn main() -> ExitCode {
    match run().await {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("lupi: {err}");
            ExitCode::FAILURE
        }
    }
}

async fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let opts = parse_cli(&args)?;
    if opts.help {
        print!("{USAGE}");
        return Ok(());
    }
    if opts.version {
        println!("lupi {} (https://lupum.io/)", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }

    let url = opts
        .url
        .or_else(|| std::env::var("LUPUM_URL").ok())
        .or_else(|| std::env::var("LUPOS_URL").ok())
        .unwrap_or_else(|| "http://127.0.0.1:8080".to_owned());
    let color = !opts.no_color;
    let mut client = LupumClient::new(&url, Duration::from_secs(10))?;
    if let Some(tok) = opts
        .token
        .or_else(|| std::env::var("LUPUM_API_TOKEN").ok())
        .filter(|s| !s.trim().is_empty())
    {
        client = client.with_bearer_token(tok)?;
    }

    if let Some(session_id) = opts.cancel_autopilot {
        let resp = client.cancel_autopilot(session_id).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.policy {
        let resp = client.fetch_policy().await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.policy_history {
        let resp = client.fetch_policy_history().await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.routes {
        let resp = client.fetch_routes().await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.verifiers {
        let resp = client.list_verifiers().await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.tools {
        let resp = client.list_tools().await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.analytics {
        let resp = client.fetch_analytics(opts.group.as_deref(), None).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if opts.mcp_tools {
        let resp = client.call_mcp("tools/list", None, 1).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if let Some((tool, raw_args)) = opts.mcp_call {
        let parsed: serde_json::Value = serde_json::from_str(&raw_args)
            .map_err(|e| format!("invalid JSON arguments for --mcp-call {tool:?}: {e}"))?;
        let params = serde_json::json!({ "name": tool, "arguments": parsed });
        let resp = client.call_mcp("tools/call", Some(&params), 1).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if let Some(route_id) = opts.reset_circuit {
        let resp = client.reset_route_circuit(&route_id).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if let Some(goal) = opts.agent {
        let mut body = serde_json::Map::new();
        body.insert("goal".to_owned(), serde_json::Value::String(goal));
        if let Some(route) = opts.route {
            body.insert("route_hint".to_owned(), serde_json::Value::String(route));
        }
        if let Some(group) = opts.group {
            body.insert("task_group".to_owned(), serde_json::Value::String(group));
        }
        let resp = client.run_agent(&serde_json::Value::Object(body)).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if let Some(prompt) = opts.rollouts {
        let mut body = serde_json::Map::new();
        body.insert("prompt".to_owned(), serde_json::Value::String(prompt));
        body.insert(
            "samples".to_owned(),
            serde_json::Value::from(opts.samples.unwrap_or(4)),
        );
        if let Some(group) = opts.group {
            body.insert("task_group".to_owned(), serde_json::Value::String(group));
        }
        if opts.apply {
            body.insert("auto_promote".to_owned(), serde_json::Value::Bool(true));
        }
        let resp = client
            .run_rollouts(&serde_json::Value::Object(body))
            .await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }
    if let Some(target_version) = opts.rollback {
        let resp = client.rollback_policy(target_version).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    if let Some(prompt) = opts.send {
        let req_id = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0);
        let resp = client
            .send_message(
                1,
                req_id,
                &prompt,
                opts.route.as_deref(),
                opts.group.as_deref(),
            )
            .await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    if let Some(goal) = opts.autopilot {
        let max_turns = opts.max_turns.unwrap_or(6);
        let req_id = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0);
        let resp = client.run_autopilot(2, req_id, &goal, max_turns).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    if opts.optimize {
        let resp = client.evaluate_optimizer(opts.apply).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    if opts.log {
        let from = opts.from.unwrap_or(0);
        let limit = opts.limit.unwrap_or(32);
        let resp = client.fetch_log_range(from, limit).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    if let Some(up_to) = opts.compact {
        let resp = client.compact_storage(up_to).await?;
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(());
    }

    let mut state = DashboardState::new(client.base_url(), 32, 32);
    if let Some(tab_raw) = opts.tab {
        let tab = match tab_raw.to_ascii_lowercase().as_str() {
            "overview" => lupi::DashboardTab::Overview,
            "routes" => lupi::DashboardTab::Routes,
            "episodes" => lupi::DashboardTab::Episodes,
            "stream" => lupi::DashboardTab::Stream,
            other => return Err(format!("unknown --tab {other:?}").into()),
        };
        state.apply(DashboardEvent::SelectTab(tab));
    }
    refresh_snapshot(&client, &mut state).await;

    if opts.once {
        print!("{}", render_dashboard(&state, 100, color));
        return Ok(());
    }

    let (tx, mut rx) = mpsc::channel(64);
    let sse_client = client.clone();
    let sse_task = tokio::spawn(async move {
        let _ = sse_client.stream_events(tx).await;
    });

    run_tui_loop(
        &mut state,
        &mut rx,
        SSE_REFRESH_DEBOUNCE,
        POLL_INTERVAL,
        async {
            let _ = tokio::signal::ctrl_c().await;
        },
        |s| redraw(s, color),
        &mut ClientRefresher(&client),
    )
    .await;

    sse_task.abort();
    Ok(())
}

const SSE_REFRESH_DEBOUNCE: Duration = Duration::from_millis(250);
const POLL_INTERVAL: Duration = Duration::from_secs(1);
const MAX_SSE_DRAIN_PER_TICK: usize = 64;

struct RefreshCoalescer(Duration, Option<tokio::time::Instant>);

impl RefreshCoalescer {
    fn mark(&mut self, now: tokio::time::Instant) {
        self.1.get_or_insert(now + self.0);
    }
}

trait SnapshotRefresher {
    async fn refresh(&mut self, state: &mut DashboardState);
}

struct ClientRefresher<'c>(&'c LupumClient);

impl SnapshotRefresher for ClientRefresher<'_> {
    async fn refresh(&mut self, state: &mut DashboardState) {
        refresh_snapshot(self.0, state).await;
    }
}

async fn run_tui_loop<S: std::future::Future<Output = ()>, R: FnMut(&DashboardState)>(
    state: &mut DashboardState,
    rx: &mut mpsc::Receiver<lupi::StreamLine>,
    debounce: Duration,
    poll_interval: Duration,
    shutdown: S,
    mut on_redraw: R,
    refresher: &mut impl SnapshotRefresher,
) {
    tokio::pin!(shutdown);
    let mut coalescer = RefreshCoalescer(debounce, None);
    let mut poll =
        tokio::time::interval_at(tokio::time::Instant::now() + poll_interval, poll_interval);
    poll.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
    let mut sse_open = true;

    loop {
        on_redraw(state);
        let (has_debounce, deadline) = coalescer
            .1
            .map_or((false, tokio::time::Instant::now()), |d| (true, d));
        tokio::select! {
            _ = &mut shutdown => break,
            maybe_line = rx.recv(), if sse_open => {
                let mut closed = maybe_line.is_none();
                if let Some(first) = maybe_line {
                    state.apply(DashboardEvent::StreamEvent(first));
                    for _ in 1..MAX_SSE_DRAIN_PER_TICK {
                        match rx.try_recv() {
                            Ok(line) => state.apply(DashboardEvent::StreamEvent(line)),
                            Err(mpsc::error::TryRecvError::Empty) => break,
                            Err(mpsc::error::TryRecvError::Disconnected) => { closed = true; break; }
                        }
                    }
                    coalescer.mark(tokio::time::Instant::now());
                }
                if closed {
                    sse_open = false;
                    if coalescer.1.take().is_some() {
                        refresher.refresh(state).await;
                    }
                    state.apply(DashboardEvent::StatusNotice(
                        "SSE stream closed; continuing HTTP polling".to_owned(),
                    ));
                }
            }
            _ = tokio::time::sleep_until(deadline), if has_debounce => {
                coalescer.1 = None;
                refresher.refresh(state).await;
            }
            _ = poll.tick() => {
                coalescer.1 = None;
                refresher.refresh(state).await;
            }
        }
    }
}

async fn refresh_snapshot(client: &LupumClient, state: &mut DashboardState) {
    match client.fetch_metrics().await {
        Ok(m) => state.apply(DashboardEvent::MetricsUpdated(m)),
        Err(err) => state.apply(DashboardEvent::StatusNotice(format!("offline: {err}"))),
    }
    if let Ok(eps) = client.fetch_episodes(24).await {
        state.apply(DashboardEvent::EpisodesUpdated(eps.episodes));
    }
}

fn redraw(state: &DashboardState, color: bool) {
    let mut stdout = std::io::stdout().lock();
    let _ = write!(
        stdout,
        "\x1b[2J\x1b[H{}",
        render_dashboard(state, 100, color)
    );
    let _ = stdout.flush();
}

#[cfg(test)]
mod tests {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    use super::*;
    use lupi::StreamLine;
    use tokio::sync::Notify;

    struct CountingRefresher(Arc<AtomicUsize>, Arc<Notify>);

    impl SnapshotRefresher for CountingRefresher {
        async fn refresh(&mut self, _state: &mut DashboardState) {
            self.0.fetch_add(1, Ordering::SeqCst);
            self.1.notify_one();
        }
    }

    #[tokio::test]
    async fn tui_loop_coalesces_sse_burst_and_flushes_on_stream_close() {
        let sl = |s: String| StreamLine {
            event: "pipeline".into(),
            summary: s,
        };
        let t0 = tokio::time::Instant::now();
        let mut c = RefreshCoalescer(Duration::from_millis(250), None);
        c.mark(t0 + Duration::from_millis(20));
        let d1 = c.1.unwrap();
        c.mark(t0 + Duration::from_millis(100));
        assert_eq!(c.1, Some(d1));

        let mut state = DashboardState::new("http://127.0.0.1:8080", 32, 32);
        let (tx, mut rx) = mpsc::channel(64);
        let (stop_tx, stop_rx) = tokio::sync::oneshot::channel::<()>();
        let (count, refreshed, closed) = (
            Arc::new(AtomicUsize::new(0)),
            Arc::new(Notify::new()),
            Arc::new(Notify::new()),
        );
        let mut refresher = CountingRefresher(Arc::clone(&count), Arc::clone(&refreshed));
        let (cp, rp, dp) = (
            Arc::clone(&count),
            Arc::clone(&refreshed),
            Arc::clone(&closed),
        );
        let producer = tokio::spawn(async move {
            for i in 0..30usize {
                tx.send(sl(format!("b-{i}"))).await.unwrap();
            }
            tokio::time::timeout(Duration::from_secs(3), rp.notified())
                .await
                .unwrap();
            assert_eq!(cp.load(Ordering::SeqCst), 1);
            tx.send(sl("final".into())).await.unwrap();
            drop(tx);
            tokio::time::timeout(Duration::from_secs(3), dp.notified())
                .await
                .unwrap();
            let _ = stop_tx.send(());
        });

        let stop = async move {
            let _ = stop_rx.await;
        };
        run_tui_loop(
            &mut state,
            &mut rx,
            Duration::from_millis(120),
            Duration::from_secs(60),
            stop,
            |s| {
                if s.status_line.contains("SSE stream closed") {
                    closed.notify_one();
                }
            },
            &mut refresher,
        )
        .await;
        producer.await.unwrap();
        assert_eq!(
            (state.stream_tail.len(), count.load(Ordering::SeqCst)),
            (31, 2)
        );
        assert!(state.status_line.contains("SSE stream closed"));
    }
}
