//! `lupi` live terminal monitor and control CLI/TUI for `lupum`.

use std::io::Write;
use std::time::Duration;

use lupi::{DashboardEvent, DashboardState, LuposClient, render_dashboard};
use tokio::sync::mpsc;

const USAGE: &str = "\
lupi: live terminal monitor and control TUI for lupum

USAGE:
  lupi [--url http://127.0.0.1:8080] [--tab overview|routes|episodes|stream] [--once] [--no-color]
  lupi [--url URL] --send PROMPT [--route ROUTE] [--group GROUP]
  lupi [--url URL] --autopilot GOAL [--max-turns N]
  lupi [--url URL] --optimize [--apply]
  lupi [--url URL] --log [--from OFFSET] [--limit N]
  lupi [--url URL] --compact UP_TO_OFFSET
";

#[derive(Default)]
struct CliOptions {
    help: bool,
    url: Option<String>,
    tab: Option<String>,
    once: bool,
    no_color: bool,
    send: Option<String>,
    route: Option<String>,
    group: Option<String>,
    autopilot: Option<String>,
    max_turns: Option<u32>,
    optimize: bool,
    apply: bool,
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
            "--url" => opts.url = Some(next_val(&mut i, "--url")?),
            "--tab" => opts.tab = Some(next_val(&mut i, "--tab")?),
            "--once" => opts.once = true,
            "--no-color" => opts.no_color = true,
            "--send" => opts.send = Some(next_val(&mut i, "--send")?),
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
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let opts = parse_cli(&args)?;
    if opts.help {
        print!("{USAGE}");
        return Ok(());
    }

    let url = opts
        .url
        .or_else(|| std::env::var("LUPUM_URL").ok())
        .or_else(|| std::env::var("LUPOS_URL").ok())
        .unwrap_or_else(|| "http://127.0.0.1:8080".to_owned());
    let color = !opts.no_color;
    let client = LuposClient::new(&url, Duration::from_secs(10))?;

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

    let mut state = DashboardState::new(&url, 32, 32);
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

    let mut poll = tokio::time::interval(Duration::from_secs(1));
    let mut sse_open = true;
    loop {
        redraw(&state, color);
        tokio::select! {
            _ = tokio::signal::ctrl_c() => {
                break;
            }
            maybe_line = rx.recv(), if sse_open => {
                match maybe_line {
                    Some(line) => {
                        state.apply(DashboardEvent::StreamEvent(line));
                        refresh_snapshot(&client, &mut state).await;
                    }
                    None => {
                        sse_open = false;
                        state.apply(DashboardEvent::StatusNotice(
                            "SSE stream closed; continuing HTTP polling".to_owned(),
                        ));
                    }
                }
            }
            _ = poll.tick() => {
                refresh_snapshot(&client, &mut state).await;
            }
        }
    }

    sse_task.abort();
    Ok(())
}

async fn refresh_snapshot(client: &LuposClient, state: &mut DashboardState) {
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
