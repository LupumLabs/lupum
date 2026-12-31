//! Pure deterministic TUI dashboard state model for `lupi`.
//!
//! All state transitions are deterministic and terminal-independent so key bindings,
//! live SSE updates, bounded ring retention, and tab focus are directly unit-testable.

use std::collections::VecDeque;

use serde::Deserialize;

use crate::client::SpoorTrail;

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
    /// Total `wolves::spoor` information-flow denials observed since startup.
    #[serde(default)]
    pub total_spoor_flow_denials: u64,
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
    /// Optional `wolves::spoor` information-flow trail recorded for this episode.
    #[serde(default)]
    pub spoor_trail: Option<SpoorTrail>,
    /// Number of upward `wolves::spoor` trail rises observed during the episode.
    #[serde(default)]
    pub spoor_rises: Option<u32>,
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
                self.status_line = if view.total_spoor_flow_denials > 0 {
                    format!(
                        "connected | epoch {} | offset {} | policy v{} | spoor_denials {}",
                        view.epoch,
                        view.committed_offset,
                        view.policy_version,
                        view.total_spoor_flow_denials
                    )
                } else {
                    format!(
                        "connected | epoch {} | offset {} | policy v{}",
                        view.epoch, view.committed_offset, view.policy_version
                    )
                };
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
            Some("episode_recorded") => {
                let mut line = format!(
                    "ep#{} off={} route={} {} bps={} tok={} cost={}u$",
                    v["episode_id"].as_u64().unwrap_or(0),
                    v["log_offset"].as_u64().unwrap_or(0),
                    sanitize_sse_field(v["route_id"].as_str().unwrap_or("?"), 32),
                    if v["verified_pass"].as_bool().unwrap_or(false) {
                        "PASS"
                    } else {
                        "FAIL"
                    },
                    v["mean_score_bps"].as_i64().unwrap_or(0),
                    v["total_tokens"].as_u64().unwrap_or(0),
                    v["cost_micro_usd"].as_u64().unwrap_or(0),
                );
                if let Some(trail) = v.get("spoor_trail").and_then(SpoorTrail::from_json) {
                    let rises = v
                        .get("spoor_rises")
                        .and_then(|r| r.as_u64())
                        .and_then(|r| u32::try_from(r).ok());
                    line.push_str(" spoor=");
                    line.push_str(&trail.compact_badge(rises));
                }
                line
            }
            Some("spoor_flow_denied") => {
                let surface = sanitize_sse_field(v["surface"].as_str().unwrap_or("?"), 24);
                let sess_part = v
                    .get("session_id")
                    .and_then(|s| s.as_u64())
                    .map(|s| format!(" sess={s}"))
                    .unwrap_or_default();
                let trail_part = v
                    .get("spoor_trail")
                    .and_then(SpoorTrail::from_json)
                    .map_or_else(|| "?".to_owned(), |t| t.stream_badge());
                let detail = sanitize_sse_field(v["detail"].as_str().unwrap_or(""), 120);
                if detail.is_empty() {
                    format!("SPOOR_DENIED surface={surface}{sess_part} trail={trail_part}")
                } else {
                    format!("SPOOR_DENIED surface={surface}{sess_part} trail={trail_part} {detail}")
                }
            }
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
                sanitize_sse_field(v["status"].as_str().unwrap_or("?"), 32),
            ),
            Some(other) => format!(
                "{}: {}",
                sanitize_sse_field(other, 32),
                sanitize_sse_field(data, 160),
            ),
            None => sanitize_sse_field(data, 160),
        }
    } else {
        sanitize_sse_field(data, 160)
    };
    StreamLine {
        event: sanitize_sse_field(event_name, 32),
        summary,
    }
}

fn sanitize_sse_field(raw: &str, max_chars: usize) -> String {
    let clean: String = raw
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

    #[test]
    fn spoor_trail_deserialization_enforces_bounds_and_rejects_unknown_fields() {
        let ok: SpoorTrail = serde_json::from_str(
            r#"{"confidentiality":"restricted","integrity":"untrusted","sources":[9,2,9]}"#,
        )
        .unwrap();
        assert_eq!(ok.sources, vec![2, 9]);
        assert_eq!(ok.compact_badge(Some(2)), "rst/U+2 s2");
        assert_eq!(ok.stream_badge(), "restricted/untrusted src=[2,9]");

        // Both serde deserialization and SpoorTrail::from_json reject identical malformed shapes,
        // including positional arrays, missing fields, unknown fields, and out-of-range sources.
        let malformed = [
            r#"["public","trusted",[]]"#,
            r#"{"confidentiality":"public","integrity":"trusted"}"#,
            r#"{"confidentiality":"public","integrity":"trusted","sources":[128]}"#,
            r#"{"confidentiality":"public","integrity":"trusted","sources":[-1]}"#,
            r#"{"confidentiality":"public","integrity":"trusted","sources":[],"extra":1}"#,
            r#"{"confidentiality":"secret","integrity":"trusted","sources":[]}"#,
            r#"{"confidentiality":"public","integrity":"verified","sources":[]}"#,
        ];
        for raw in malformed {
            assert!(
                serde_json::from_str::<SpoorTrail>(raw).is_err(),
                "serde accepted malformed trail: {raw}"
            );
            let val: serde_json::Value = serde_json::from_str(raw).unwrap();
            assert!(
                SpoorTrail::from_json(&val).is_none(),
                "from_json accepted malformed trail: {raw}"
            );
        }

        let too_many = format!(
            r#"{{"confidentiality":"public","integrity":"trusted","sources":[{}]}}"#,
            vec!["0"; 129].join(",")
        );
        assert!(serde_json::from_str::<SpoorTrail>(&too_many).is_err());

        // Malformed keys and enum values must never be echoed into serde errors.
        let secret = "sk-proj-synthetic0123456789abcdef0123";
        let err_key = serde_json::from_str::<SpoorTrail>(&format!(
            r#"{{"confidentiality":"public","integrity":"trusted","sources":[],"{secret}":1}}"#
        ))
        .unwrap_err()
        .to_string();
        assert!(!err_key.contains(secret));
        assert!(err_key.len() < 160);

        let huge_val = "x".repeat(4096);
        let err_conf = serde_json::from_str::<SpoorTrail>(&format!(
            r#"{{"confidentiality":"{huge_val}","integrity":"trusted","sources":[]}}"#
        ))
        .unwrap_err()
        .to_string();
        assert!(!err_conf.contains(&huge_val[..32]));
        assert!(err_conf.len() < 160);
    }

    #[test]
    fn summarize_sse_payload_formats_spoor_episode_and_sanitizes_flow_denial() {
        let ep_line = summarize_sse_payload(
            "pipeline",
            r#"{"kind":"episode_recorded","episode_id":7,"log_offset":6,"route_id":"local-fast","verified_pass":true,"mean_score_bps":10000,"total_tokens":42,"cost_micro_usd":12,"spoor_trail":{"confidentiality":"confidential","integrity":"trusted","sources":[3]},"spoor_rises":1}"#,
        );
        assert!(ep_line.summary.contains("ep#7"));
        assert!(ep_line.summary.contains("spoor=cnf/T+1 s1"));

        let denied = summarize_sse_payload(
            "spoor_flow_denied",
            r#"{"kind":"spoor_flow_denied","surface":"messages","session_id":42,"spoor_trail":{"confidentiality":"restricted","integrity":"trusted","sources":[5]},"detail":"blocked\n\u001b[31msecret"}"#,
        );
        assert_eq!(denied.event, "spoor_flow_denied");
        assert!(denied.summary.starts_with(
            "SPOOR_DENIED surface=messages sess=42 trail=restricted/trusted src=[5] "
        ));
        assert!(!denied.summary.chars().any(char::is_control));

        let mut dash = DashboardState::new("http://127.0.0.1:8080", 8, 8);
        let metrics = MetricsView {
            epoch: 2,
            committed_offset: 9,
            policy_version: 3,
            total_spoor_flow_denials: 4,
            ..MetricsView::default()
        };
        dash.apply(DashboardEvent::MetricsUpdated(metrics));
        assert!(dash.status_line.contains("spoor_denials 4"));

        // Unknown event kinds and non-JSON fallback payloads are scrubbed and capped.
        let huge = format!(
            r#"{{"kind":"custom\u001b[31m","payload":"{}"}}"#,
            "x".repeat(400)
        );
        let unknown = summarize_sse_payload("custom\x1b[2J", &huge);
        assert!(!unknown.event.chars().any(char::is_control));
        assert!(!unknown.summary.chars().any(char::is_control));
        assert!(unknown.summary.chars().count() <= 32 + 2 + 160);

        let raw = summarize_sse_payload("raw", &format!("bad\x1b[31m\n{}", "y".repeat(400)));
        assert!(!raw.summary.chars().any(char::is_control));
        assert!(raw.summary.chars().count() <= 160);
    }
}
