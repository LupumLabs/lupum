//! Pure deterministic TUI dashboard state model for `lupi`.
//!
//! All state transitions are deterministic and terminal-independent so key bindings,
//! live SSE updates, bounded ring retention, and tab focus are directly unit-testable.

use std::collections::VecDeque;

use serde::Deserialize;

/// Active view panel inside the `lupi` terminal dashboard.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DashboardTab {
    /// Unified overview: partition health, route weights, recent episodes, and live SSE tail.
    #[default]
    Overview,
    /// Detailed route table and `lupo` weight distribution.
    Routes,
    /// Scrollable RLVR episode trajectory table.
    Episodes,
    /// Full live SSE telemetry stream tail.
    Stream,
}

impl DashboardTab {
    /// Cycles clockwise to the next dashboard view.
    pub const fn next(self) -> Self {
        match self {
            Self::Overview => Self::Routes,
            Self::Routes => Self::Episodes,
            Self::Episodes => Self::Stream,
            Self::Stream => Self::Overview,
        }
    }

    /// Short uppercase tab label.
    pub const fn label(self) -> &'static str {
        match self {
            Self::Overview => "OVERVIEW",
            Self::Routes => "ROUTES",
            Self::Episodes => "EPISODES",
            Self::Stream => "STREAM",
        }
    }
}

/// Route arm snapshot decoded from `GET /v1/metrics`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct RouteView {
    /// Route identifier.
    pub route_id: String,
    /// Provider name.
    pub provider: String,
    /// Model identifier.
    pub model: String,
    /// Active routing weight.
    pub weight: u32,
    /// Circuit-breaker enabled state.
    pub enabled: bool,
}

/// Gateway telemetry snapshot decoded from `GET /v1/metrics`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
pub struct MetricsView {
    /// Durable leader fencing epoch.
    pub epoch: u64,
    /// Committed partition tail offset.
    pub committed_offset: u64,
    /// Whole-workspace CAS version.
    pub workspace_version: u64,
    /// Active routing policy version.
    pub policy_version: u64,
    /// Monotonic lease clock tick.
    pub current_tick: u64,
    /// Total episodes observed since startup.
    pub total_episodes_recorded: u64,
    /// Retained episodes in memory.
    pub retained_episodes: usize,
    /// Episodes passing all verifiers.
    pub total_verified_passes: u64,
    /// Active registered stream subscribers.
    pub subscribers: usize,
    /// Subscribers in `LivePush` mode.
    pub live_push_subscribers: usize,
    /// Subscribers in `ColdReplay` mode.
    pub cold_replay_subscribers: usize,
    /// Configured model routes.
    #[serde(default)]
    pub routes: Vec<RouteView>,
}

impl MetricsView {
    /// Aggregate verified pass rate in integer percentage (`0..=100`).
    pub const fn pass_rate_pct(&self) -> u64 {
        match self
            .total_verified_passes
            .saturating_mul(100)
            .checked_div(self.total_episodes_recorded)
        {
            Some(pct) => pct,
            None => 0,
        }
    }
}

/// Single RLVR episode row decoded from `GET /v1/episodes`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct EpisodeRow {
    /// Episode identifier.
    pub episode_id: u64,
    /// Durable log offset.
    pub log_offset: u64,
    /// Session identifier.
    pub session_id: u64,
    /// Selected route identifier.
    pub route_id: String,
    /// Model name.
    pub model: String,
    /// Whether every verifier passed.
    pub verified_pass: bool,
    /// Mean verifier reward in basis points.
    pub mean_score_bps: i32,
    /// Prompt tokens billed.
    pub prompt_tokens: u64,
    /// Completion tokens billed.
    pub completion_tokens: u64,
    /// Micro-USD cost estimate.
    pub cost_micro_usd: u64,
    /// Optional task group key.
    #[serde(default)]
    pub task_group: Option<String>,
}

/// Decoded `GET /v1/episodes` envelope.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
pub struct EpisodesEnvelope {
    /// Number of returned episodes.
    pub count: usize,
    /// Ordered episodes (oldest to newest).
    #[serde(default)]
    pub episodes: Vec<EpisodeRow>,
}

/// Compact live SSE event line displayed in the stream tail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamLine {
    /// SSE event name (`pipeline`, `lagged`, `status`).
    pub event: String,
    /// Formatted summary string.
    pub summary: String,
}

/// Pure event feeding [`DashboardState::apply`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DashboardEvent {
    /// Refreshed metrics snapshot from `GET /v1/metrics`.
    MetricsUpdated(MetricsView),
    /// Refreshed episode list from `GET /v1/episodes`.
    EpisodesUpdated(Vec<EpisodeRow>),
    /// Live SSE line received from `GET /v1/stream`.
    StreamEvent(StreamLine),
    /// Transient transport or server notice shown in the status footer.
    StatusNotice(String),
    /// User switched to the next tab.
    NextTab,
    /// User selected a specific tab directly.
    SelectTab(DashboardTab),
}

/// Bounded, deterministic state backing the `lupi` terminal UI.
#[derive(Clone, Debug)]
pub struct DashboardState {
    /// Gateway base URL currently monitored.
    pub gateway_url: String,
    /// Active panel tab.
    pub active_tab: DashboardTab,
    /// Latest metrics snapshot (`None` until first successful poll).
    pub metrics: Option<MetricsView>,
    /// Recent RLVR episodes (capped to `max_rows`).
    pub episodes: VecDeque<EpisodeRow>,
    /// Recent live SSE events (capped to `max_stream_lines`).
    pub stream_tail: VecDeque<StreamLine>,
    /// Latest connection or action status banner.
    pub status_line: String,
    max_rows: usize,
    max_stream_lines: usize,
}

impl DashboardState {
    /// Creates an empty dashboard targeting `gateway_url` with bounded history retention.
    pub fn new(gateway_url: impl Into<String>, max_rows: usize, max_stream_lines: usize) -> Self {
        Self {
            gateway_url: gateway_url.into(),
            active_tab: DashboardTab::Overview,
            metrics: None,
            episodes: VecDeque::new(),
            stream_tail: VecDeque::new(),
            status_line: "connecting...".to_owned(),
            max_rows: max_rows.max(1),
            max_stream_lines: max_stream_lines.max(1),
        }
    }

    /// Applies one event deterministically, maintaining bounded memory caps.
    pub fn apply(&mut self, event: DashboardEvent) {
        match event {
            DashboardEvent::MetricsUpdated(view) => {
                self.status_line = format!(
                    "connected | epoch {} | offset {} | policy v{}",
                    view.epoch, view.committed_offset, view.policy_version
                );
                self.metrics = Some(view);
            }
            DashboardEvent::EpisodesUpdated(rows) => {
                self.episodes.clear();
                let skip = rows.len().saturating_sub(self.max_rows);
                for row in rows.into_iter().skip(skip) {
                    self.episodes.push_back(row);
                }
            }
            DashboardEvent::StreamEvent(line) => {
                if self.stream_tail.len() >= self.max_stream_lines {
                    self.stream_tail.pop_front();
                }
                self.stream_tail.push_back(line);
            }
            DashboardEvent::StatusNotice(msg) => {
                self.status_line = msg;
            }
            DashboardEvent::NextTab => {
                self.active_tab = self.active_tab.next();
            }
            DashboardEvent::SelectTab(tab) => {
                self.active_tab = tab;
            }
        }
    }
}

/// Formats a raw `lupum` JSON SSE payload into a concise human-readable line.
pub fn summarize_sse_payload(event_name: &str, data: &str) -> StreamLine {
    let summary = if let Ok(v) = serde_json::from_str::<serde_json::Value>(data) {
        match v.get("kind").and_then(|k| k.as_str()) {
            Some("episode_recorded") => format!(
                "ep#{} off={} route={} {} bps={} tok={} cost={}u$",
                v["episode_id"].as_u64().unwrap_or(0),
                v["log_offset"].as_u64().unwrap_or(0),
                v["route_id"].as_str().unwrap_or("?"),
                if v["verified_pass"].as_bool().unwrap_or(false) {
                    "PASS"
                } else {
                    "FAIL"
                },
                v["mean_score_bps"].as_i64().unwrap_or(0),
                v["total_tokens"].as_u64().unwrap_or(0),
                v["cost_micro_usd"].as_u64().unwrap_or(0),
            ),
            Some("policy_promoted") => format!(
                "policy v{} -> v{} (pass_rate={} bps)",
                v["from_version"].as_u64().unwrap_or(0),
                v["to_version"].as_u64().unwrap_or(0),
                v["overall_pass_rate_bps"].as_u64().unwrap_or(0),
            ),
            Some("autopilot_finished") => format!(
                "autopilot session={} turns={} status={}",
                v["session_id"].as_u64().unwrap_or(0),
                v["turns_executed"].as_u64().unwrap_or(0),
                v["status"].as_str().unwrap_or("?"),
            ),
            Some(other) => format!("{other}: {data}"),
            None => data.to_owned(),
        }
    } else {
        data.to_owned()
    };
    StreamLine {
        event: event_name.to_owned(),
        summary,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dashboard_state_enforces_bounded_rings_and_tab_cycling() {
        let mut state = DashboardState::new("http://127.0.0.1:8080", 2, 2);
        assert_eq!(state.active_tab, DashboardTab::Overview);
        state.apply(DashboardEvent::NextTab);
        assert_eq!(state.active_tab, DashboardTab::Routes);
        state.apply(DashboardEvent::NextTab);
        assert_eq!(state.active_tab, DashboardTab::Episodes);
        state.apply(DashboardEvent::NextTab);
        assert_eq!(state.active_tab, DashboardTab::Stream);
        state.apply(DashboardEvent::NextTab);
        assert_eq!(state.active_tab, DashboardTab::Overview);

        for i in 0..5u64 {
            state.apply(DashboardEvent::StreamEvent(StreamLine {
                event: "pipeline".to_owned(),
                summary: format!("evt-{i}"),
            }));
        }
        assert_eq!(state.stream_tail.len(), 2);
        assert_eq!(state.stream_tail[0].summary, "evt-3");
        assert_eq!(state.stream_tail[1].summary, "evt-4");
    }
}
