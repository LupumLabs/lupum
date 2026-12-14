//! Deterministic UTF-8/ANSI terminal renderer for `lupi`.
//!
//! Pure function `render_dashboard(&DashboardState, cols, color) -> String` with zero
//! terminal side effects so every rendered frame is directly snapshot-testable.

use std::fmt::Write;

use crate::state::{DashboardState, DashboardTab, RouteView};

const ANSI_RESET: &str = "\x1b[0m";
const ANSI_BOLD: &str = "\x1b[1m";
const ANSI_GREEN: &str = "\x1b[32m";
const ANSI_RED: &str = "\x1b[31m";
const ANSI_CYAN: &str = "\x1b[36m";
const ANSI_DIM: &str = "\x1b[2m";

/// Renders a full dashboard frame for `state` constrained to `cols` columns.
pub fn render_dashboard(state: &DashboardState, cols: usize, color: bool) -> String {
    let width = cols.clamp(60, 160);
    let rule = "=".repeat(width);
    let subrule = "-".repeat(width);
    let mut out = String::with_capacity(2048);

    let (b, c, d, r) = if color {
        (ANSI_BOLD, ANSI_CYAN, ANSI_DIM, ANSI_RESET)
    } else {
        ("", "", "", "")
    };

    let _ = writeln!(out, "{c}{rule}{r}");
    let _ = writeln!(
        out,
        "{b} LUPI // Lupum OS Live Monitor {r}  [{tab}]  gateway: {url}",
        tab = state.active_tab.label(),
        url = truncate(&state.gateway_url, 64)
    );
    let _ = writeln!(out, "{c}{rule}{r}");

    match &state.metrics {
        Some(m) => {
            let _ = writeln!(
                out,
                " Partition: epoch={}  committed_offset={}  ws_ver={}  tick={}  policy=v{}",
                m.epoch, m.committed_offset, m.workspace_version, m.current_tick, m.policy_version
            );
            let _ = writeln!(
                out,
                " RLVR:      episodes={} (retained={})  verified_passes={} ({}%)  streams={} (live={} cold={})",
                m.total_episodes_recorded,
                m.retained_episodes,
                m.total_verified_passes,
                m.pass_rate_pct(),
                m.subscribers,
                m.live_push_subscribers,
                m.cold_replay_subscribers
            );
        }
        None => {
            let _ = writeln!(out, " Partition: awaiting first metrics snapshot...");
        }
    }

    if matches!(
        state.active_tab,
        DashboardTab::Overview | DashboardTab::Routes
    ) {
        let _ = writeln!(out, "{d}{subrule}{r}");
        let _ = writeln!(out, "{b} ROUTES & LUPO WEIGHTS{r}");
        if let Some(m) = &state.metrics {
            if m.routes.is_empty() {
                let _ = writeln!(out, " (no routes configured)");
            } else {
                let total_weight: u64 = m
                    .routes
                    .iter()
                    .filter(|rt| rt.enabled)
                    .map(|rt| u64::from(rt.weight))
                    .sum();
                for rt in &m.routes {
                    render_route_row(&mut out, rt, total_weight, color);
                }
            }
        } else {
            let _ = writeln!(out, " (loading...)");
        }
    }

    if matches!(
        state.active_tab,
        DashboardTab::Overview | DashboardTab::Episodes
    ) {
        let _ = writeln!(out, "{d}{subrule}{r}");
        let _ = writeln!(out, "{b} RECENT RLVR EPISODES{r}");
        if state.episodes.is_empty() {
            let _ = writeln!(out, " (no episodes recorded yet)");
        } else {
            let _ = writeln!(
                out,
                " {:>5} {:>5} {:<16} {:<6} {:>7} {:>8} {:>9}  GROUP",
                "EP#", "OFF", "ROUTE", "VERD", "BPS", "TOKENS", "COST(u$)"
            );
            let limit = if state.active_tab == DashboardTab::Overview {
                8
            } else {
                24
            };
            let skip = state.episodes.len().saturating_sub(limit);
            for ep in state.episodes.iter().skip(skip) {
                let (badge_col, badge) = if ep.verified_pass {
                    (if color { ANSI_GREEN } else { "" }, "PASS")
                } else {
                    (if color { ANSI_RED } else { "" }, "FAIL")
                };
                let tokens = ep.prompt_tokens.saturating_add(ep.completion_tokens);
                let group = ep.task_group.as_deref().unwrap_or("-");
                let _ = writeln!(
                    out,
                    " {:>5} {:>5} {:<16} {badge_col}{:<6}{r} {:>7} {:>8} {:>9}  {}",
                    ep.episode_id,
                    ep.log_offset,
                    truncate(&ep.route_id, 16),
                    badge,
                    ep.mean_score_bps,
                    tokens,
                    ep.cost_micro_usd,
                    truncate(group, 20),
                );
            }
        }
    }

    if matches!(
        state.active_tab,
        DashboardTab::Overview | DashboardTab::Stream
    ) {
        let _ = writeln!(out, "{d}{subrule}{r}");
        let _ = writeln!(out, "{b} LIVE SSE STREAM{r}");
        if state.stream_tail.is_empty() {
            let _ = writeln!(out, " (listening on /v1/stream...)");
        } else {
            let limit = if state.active_tab == DashboardTab::Overview {
                6
            } else {
                20
            };
            let skip = state.stream_tail.len().saturating_sub(limit);
            for line in state.stream_tail.iter().skip(skip) {
                let _ = writeln!(
                    out,
                    " [{}] {}",
                    truncate(&line.event, 16),
                    truncate(&line.summary, width.saturating_sub(14))
                );
            }
        }
    }

    let _ = writeln!(out, "{d}{subrule}{r}");
    let _ = writeln!(
        out,
        " status: {}  (Ctrl-C to quit)",
        truncate(&state.status_line, width.saturating_sub(26))
    );
    out
}

fn render_route_row(out: &mut String, rt: &RouteView, total_weight: u64, color: bool) {
    let pct = if rt.enabled && total_weight > 0 {
        (u64::from(rt.weight) * 100) / total_weight
    } else {
        0
    };
    let filled = (((pct as usize) * 20) / 100).min(20);
    let bar = format!(
        "{}{}",
        "#".repeat(filled),
        ".".repeat(20usize.saturating_sub(filled))
    );
    let (status_col, status_lbl, reset) = if rt.enabled {
        (
            if color { ANSI_GREEN } else { "" },
            "ON ",
            if color { ANSI_RESET } else { "" },
        )
    } else {
        (
            if color { ANSI_RED } else { "" },
            "OFF",
            if color { ANSI_RESET } else { "" },
        )
    };
    let _ = writeln!(
        out,
        " {status_col}[{status_lbl}]{reset} {:<18} {:<20} w={:>3} ({:>3}%) [{}]",
        truncate(&rt.route_id, 18),
        truncate(&rt.model, 20),
        rt.weight,
        pct,
        bar
    );
}

fn truncate(s: &str, max_chars: usize) -> String {
    let clean: String = s
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if clean.chars().count() <= max_chars {
        clean
    } else if max_chars <= 3 {
        clean.chars().take(max_chars).collect()
    } else {
        let mut out: String = clean.chars().take(max_chars - 3).collect();
        out.push_str("...");
        out
    }
}
