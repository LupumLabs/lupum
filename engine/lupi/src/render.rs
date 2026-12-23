//! Deterministic UTF-8/ANSI terminal renderer for `lupi`.
//!
//! Pure function `render_dashboard(&DashboardState, cols, color) -> String` with zero
//! terminal side effects so every rendered frame is directly snapshot-testable.

use std::fmt::Write;

use crate::client::{SpoorConfidentiality, SpoorIntegrity};
use crate::state::{DashboardState, DashboardTab, RouteView};

const ANSI_RESET: &str = "\x1b[0m";
const ANSI_BOLD: &str = "\x1b[1m";
const ANSI_GREEN: &str = "\x1b[32m";
const ANSI_YELLOW: &str = "\x1b[33m";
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
            let (denial_col, denial_reset) = if color && m.total_spoor_flow_denials > 0 {
                (ANSI_RED, ANSI_RESET)
            } else {
                ("", "")
            };
            let _ = writeln!(
                out,
                " RLVR:      episodes={} (retained={})  verified_passes={} ({}%)  {denial_col}spoor_denials={}{denial_reset}  streams={} (live={} cold={})",
                m.total_episodes_recorded,
                m.retained_episodes,
                m.total_verified_passes,
                m.pass_rate_pct(),
                m.total_spoor_flow_denials,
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
                " {:>5} {:>5} {:<14} {:<5} {:<11} {:>7} {:>7} {:>8}  GROUP",
                "EP#", "OFF", "ROUTE", "VERD", "SPOOR", "BPS", "TOKENS", "COST(u$)"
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
                let (spoor_col, spoor_badge) = match &ep.spoor_trail {
                    Some(trail) => {
                        let col = if !color {
                            ""
                        } else if trail.confidentiality == SpoorConfidentiality::Restricted {
                            ANSI_RED
                        } else if trail.confidentiality == SpoorConfidentiality::Confidential
                            || trail.integrity == SpoorIntegrity::Untrusted
                        {
                            ANSI_YELLOW
                        } else {
                            ""
                        };
                        (col, trail.compact_badge(ep.spoor_rises))
                    }
                    None => ("", "-".to_owned()),
                };
                let spoor_reset = if spoor_col.is_empty() { "" } else { r };
                let tokens = ep.prompt_tokens.saturating_add(ep.completion_tokens);
                let group = ep.task_group.as_deref().unwrap_or("-");
                let _ = writeln!(
                    out,
                    " {:>5} {:>5} {:<14} {badge_col}{:<5}{r} {spoor_col}{:<11}{spoor_reset} {:>7} {:>7} {:>8}  {}",
                    ep.episode_id,
                    ep.log_offset,
                    truncate(&ep.route_id, 14),
                    badge,
                    truncate(&spoor_badge, 11),
                    ep.mean_score_bps,
                    tokens,
                    ep.cost_micro_usd,
                    truncate(group, 18),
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
                let is_spoor_denial =
                    line.event == "spoor_flow_denied" || line.summary.starts_with("SPOOR_DENIED");
                let (line_col, line_reset) = if color && is_spoor_denial {
                    (ANSI_RED, ANSI_RESET)
                } else {
                    ("", "")
                };
                let ev = truncate(&line.event, 17);
                let prefix_len = ev.chars().count().saturating_add(4);
                let _ = writeln!(
                    out,
                    " {line_col}[{ev}] {}{line_reset}",
                    truncate(&line.summary, width.saturating_sub(prefix_len))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::client::SpoorTrail;
    use crate::state::{DashboardEvent, EpisodeRow, MetricsView, StreamLine};

    #[test]
    fn render_dashboard_surfaces_spoor_badges_denials_and_ansi_highlights() {
        let mut state = DashboardState::new("http://127.0.0.1:8080", 8, 8);
        state.apply(DashboardEvent::MetricsUpdated(MetricsView {
            epoch: 1,
            committed_offset: 2,
            workspace_version: 1,
            policy_version: 1,
            current_tick: 5,
            total_episodes_recorded: 1,
            retained_episodes: 1,
            total_verified_passes: 1,
            total_spoor_flow_denials: 2,
            subscribers: 1,
            live_push_subscribers: 1,
            cold_replay_subscribers: 0,
            routes: vec![],
        }));
        state.apply(DashboardEvent::EpisodesUpdated(vec![EpisodeRow {
            episode_id: 1,
            log_offset: 0,
            session_id: 11,
            route_id: "local-fast".to_owned(),
            model: "local".to_owned(),
            verified_pass: true,
            mean_score_bps: 10_000,
            prompt_tokens: 10,
            completion_tokens: 12,
            cost_micro_usd: 5,
            task_group: Some("sec".to_owned()),
            spoor_trail: Some(SpoorTrail {
                confidentiality: SpoorConfidentiality::Restricted,
                integrity: SpoorIntegrity::Untrusted,
                sources: vec![4],
            }),
            spoor_rises: Some(2),
        }]));
        state.apply(DashboardEvent::StreamEvent(StreamLine {
            event: "pipeline".to_owned(),
            summary: "SPOOR_DENIED surface=messages sess=11 trail=restricted/trusted".to_owned(),
        }));

        let plain = render_dashboard(&state, 100, false);
        assert!(plain.contains("spoor_denials=2"));
        assert!(plain.contains("SPOOR"));
        assert!(plain.contains("rst/U+2 s1"));
        assert!(plain.contains("SPOOR_DENIED surface=messages"));
        assert!(!plain.contains("\x1b["));

        let colored = render_dashboard(&state, 100, true);
        assert!(colored.contains("\x1b[31mspoor_denials=2\x1b[0m"));
        assert!(colored.contains("\x1b[31mrst/U+2 s1 "));
        assert!(colored.contains("\x1b[31m[pipeline] SPOOR_DENIED"));
    }
}
