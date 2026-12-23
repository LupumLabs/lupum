//! Adaptive per-route circuit breaker, rolling latency percentiles, and live cost/RLVR analytics.

use std::collections::{BTreeMap, VecDeque};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

/// Default consecutive transient failures required before tripping a route's circuit breaker.
pub const DEFAULT_CIRCUIT_FAILURE_THRESHOLD: u32 = 3;

/// Default cooldown window (in milliseconds) before a tripped route enters `half_open` probing.
pub const DEFAULT_CIRCUIT_COOLDOWN_MS: u64 = 30_000;

/// Maximum latency samples retained per route for rolling `p50`/`p95`/`mean` calculations.
pub const DEFAULT_LATENCY_WINDOW: usize = 128;

/// Adaptive circuit breaker state for a single route target.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CircuitState {
    /// Route is healthy and eligible for normal traffic.
    Closed,
    /// Route tripped after consecutive transient failures and is skipped during automatic routing.
    Open,
    /// Cooldown elapsed; route is eligible for a single probe request to confirm recovery.
    HalfOpen,
}

/// Live circuit breaker and rolling latency status for one route (`GET /v1/routes`, circuit reset).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct RouteCircuitStatus {
    /// Route identifier.
    pub route_id: String,
    /// Current circuit breaker state (`closed`, `open`, or `half_open`).
    pub state: CircuitState,
    /// Consecutive transient provider failures observed since last success or reset.
    pub consecutive_failures: u32,
    /// Total successful completions observed on this route since startup.
    pub total_successes: u64,
    /// Total transient failures observed on this route since startup.
    pub total_failures: u64,
    /// Rolling median (p50) provider latency in microseconds (`0` when no samples).
    pub p50_latency_us: u64,
    /// Rolling 95th percentile (p95) provider latency in microseconds (`0` when no samples).
    pub p95_latency_us: u64,
    /// Rolling arithmetic mean provider latency in microseconds (`0` when no samples).
    pub mean_latency_us: u64,
    /// Remaining open-circuit cooldown in milliseconds (`0` when closed or half-open).
    pub cooldown_remaining_ms: u64,
}

/// Configuration knobs for the adaptive per-route circuit breaker.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct CircuitBreakerConfig {
    /// Consecutive transient failures required to open a route's circuit (`>= 1`, default `3`).
    pub failure_threshold: u32,
    /// Open-circuit cooldown duration in milliseconds (`>= 100`, default `30_000`).
    pub cooldown_ms: u64,
    /// Rolling latency ring buffer capacity per route (`>= 8`, default `128`).
    pub latency_window: usize,
}

impl Default for CircuitBreakerConfig {
    fn default() -> Self {
        Self {
            failure_threshold: DEFAULT_CIRCUIT_FAILURE_THRESHOLD,
            cooldown_ms: DEFAULT_CIRCUIT_COOLDOWN_MS,
            latency_window: DEFAULT_LATENCY_WINDOW,
        }
    }
}

#[derive(Clone, Debug, Default)]
struct RouteCircuitEntry {
    consecutive_failures: u32,
    total_successes: u64,
    total_failures: u64,
    open_until: Option<Instant>,
    latencies_us: VecDeque<u64>,
}

/// Thread-safe (under outer `RwLock`) tracker for per-route circuit breakers and rolling latency.
#[derive(Clone, Debug)]
pub(crate) struct RouteCircuitTracker {
    config: CircuitBreakerConfig,
    entries: BTreeMap<String, RouteCircuitEntry>,
}

impl Default for RouteCircuitTracker {
    fn default() -> Self {
        Self::new(CircuitBreakerConfig::default())
    }
}

impl RouteCircuitTracker {
    pub(crate) fn new(config: CircuitBreakerConfig) -> Self {
        Self {
            config: CircuitBreakerConfig {
                failure_threshold: config.failure_threshold.max(1),
                cooldown_ms: config.cooldown_ms.max(100),
                latency_window: config.latency_window.max(8),
            },
            entries: BTreeMap::new(),
        }
    }

    pub(crate) fn is_open(&self, route_id: &str, now: Instant) -> bool {
        self.entries
            .get(route_id)
            .and_then(|e| e.open_until)
            .is_some_and(|until| until > now)
    }

    pub(crate) fn record_success(&mut self, route_id: &str, latency_us: u64) {
        let entry = self.entries.entry(route_id.to_owned()).or_default();
        entry.consecutive_failures = 0;
        entry.open_until = None;
        entry.total_successes = entry.total_successes.saturating_add(1);
        if entry.latencies_us.len() >= self.config.latency_window {
            entry.latencies_us.pop_front();
        }
        entry.latencies_us.push_back(latency_us);
    }

    pub(crate) fn record_transient_failure(&mut self, route_id: &str, now: Instant) {
        let entry = self.entries.entry(route_id.to_owned()).or_default();
        entry.consecutive_failures = entry.consecutive_failures.saturating_add(1);
        entry.total_failures = entry.total_failures.saturating_add(1);
        if entry.consecutive_failures >= self.config.failure_threshold {
            entry.open_until = Some(now + Duration::from_millis(self.config.cooldown_ms));
        }
    }

    pub(crate) fn reset(&mut self, route_id: &str, now: Instant) -> RouteCircuitStatus {
        let entry = self.entries.entry(route_id.to_owned()).or_default();
        entry.consecutive_failures = 0;
        entry.open_until = None;
        self.status_of(route_id, now)
    }

    pub(crate) fn status_of(&self, route_id: &str, now: Instant) -> RouteCircuitStatus {
        let Some(entry) = self.entries.get(route_id) else {
            return RouteCircuitStatus {
                route_id: route_id.to_owned(),
                state: CircuitState::Closed,
                consecutive_failures: 0,
                total_successes: 0,
                total_failures: 0,
                p50_latency_us: 0,
                p95_latency_us: 0,
                mean_latency_us: 0,
                cooldown_remaining_ms: 0,
            };
        };
        let (state, cooldown_remaining_ms) = match entry.open_until {
            Some(until) if until > now => (
                CircuitState::Open,
                until
                    .duration_since(now)
                    .as_millis()
                    .min(u128::from(u64::MAX)) as u64,
            ),
            Some(_) => (CircuitState::HalfOpen, 0),
            None => (CircuitState::Closed, 0),
        };
        let (p50_latency_us, p95_latency_us, mean_latency_us) =
            summarize_latencies(&entry.latencies_us);
        RouteCircuitStatus {
            route_id: route_id.to_owned(),
            state,
            consecutive_failures: entry.consecutive_failures,
            total_successes: entry.total_successes,
            total_failures: entry.total_failures,
            p50_latency_us,
            p95_latency_us,
            mean_latency_us,
            cooldown_remaining_ms,
        }
    }
}

/// Computes `(p50, p95, mean)` in microseconds over a slice/deque of latency samples.
pub(crate) fn summarize_latencies<'a>(
    samples: impl IntoIterator<Item = &'a u64>,
) -> (u64, u64, u64) {
    let mut sorted: Vec<u64> = samples.into_iter().copied().collect();
    if sorted.is_empty() {
        return (0, 0, 0);
    }
    sorted.sort_unstable();
    let sum: u128 = sorted.iter().map(|&v| u128::from(v)).sum();
    let mean = (sum / sorted.len() as u128) as u64;
    let p50 = nearest_rank_percentile(&sorted, 50);
    let p95 = nearest_rank_percentile(&sorted, 95);
    (p50, p95, mean)
}

fn nearest_rank_percentile(sorted: &[u64], percentile: usize) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let idx = (sorted.len().saturating_mul(percentile))
        .div_ceil(100)
        .saturating_sub(1)
        .min(sorted.len() - 1);
    sorted[idx]
}

/// Aggregated cost, token, RLVR quality, and latency row for one dimension key.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AnalyticsBreakdownRow {
    /// Dimension key (route ID, provider name, or task group name).
    pub key: String,
    /// Number of retained episodes matching this key.
    pub episodes: u64,
    /// Number of episodes passing all RLVR verifiers.
    pub verified_passes: u64,
    /// Verified pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Mean verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total prompt tokens billed.
    pub prompt_tokens: u64,
    /// Total completion tokens billed.
    pub completion_tokens: u64,
    /// Total cached prompt tokens billed.
    pub cached_prompt_tokens: u64,
    /// Total cost in micro-USD.
    pub total_cost_micro_usd: u64,
    /// Mean cost per episode in micro-USD.
    pub mean_cost_micro_usd: u64,
    /// Median (p50) episode execution latency in microseconds.
    pub p50_latency_us: u64,
    /// 95th percentile (p95) episode execution latency in microseconds.
    pub p95_latency_us: u64,
    /// Mean episode execution latency in microseconds.
    pub mean_latency_us: u64,
}

/// Summary of adaptive circuit breaker health across all active routes.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct CircuitHealthSummary {
    /// Total routes in the active routing policy.
    pub total_routes: usize,
    /// Number of routes with a `closed` circuit.
    pub closed_routes: usize,
    /// Number of routes with an `open` (tripped) circuit.
    pub open_routes: usize,
    /// Number of routes currently in `half_open` recovery probing.
    pub half_open_routes: usize,
    /// Per-route circuit breaker and rolling latency telemetry.
    pub routes: Vec<RouteCircuitStatus>,
}

/// Real-time cost, token, RLVR pass-rate, latency, and circuit-health analytics (`GET /v1/analytics`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AnalyticsSnapshot {
    /// Active routing policy version.
    pub policy_version: u64,
    /// Optional `task_group` filter applied to this snapshot.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub task_group_filter: Option<String>,
    /// Optional `session_id` filter applied to this snapshot.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub session_id_filter: Option<u64>,
    /// Number of retained episodes aggregated into this snapshot.
    pub total_episodes: u64,
    /// Episodes passing all verifiers.
    pub verified_passes: u64,
    /// Overall verified pass rate in basis points (`0..=10000`).
    pub pass_rate_bps: u32,
    /// Overall mean verifier score in basis points.
    pub mean_score_bps: i32,
    /// Cumulative prompt tokens across matched episodes.
    pub prompt_tokens: u64,
    /// Cumulative completion tokens across matched episodes.
    pub completion_tokens: u64,
    /// Cumulative cached prompt tokens across matched episodes.
    pub cached_prompt_tokens: u64,
    /// Cumulative total tokens (`prompt + completion`).
    pub total_tokens: u64,
    /// Cumulative cost in micro-USD.
    pub total_cost_micro_usd: u64,
    /// Formatted cumulative USD cost string (6 decimal places, e.g. `"0.001250"`).
    pub total_cost_usd: String,
    /// Median (p50) episode execution latency in microseconds.
    pub p50_latency_us: u64,
    /// 95th percentile (p95) episode execution latency in microseconds.
    pub p95_latency_us: u64,
    /// Mean episode execution latency in microseconds.
    pub mean_latency_us: u64,
    /// Breakdown aggregated by `route_id`.
    pub by_route: Vec<AnalyticsBreakdownRow>,
    /// Breakdown aggregated by `provider`.
    pub by_provider: Vec<AnalyticsBreakdownRow>,
    /// Breakdown aggregated by `task_group` (`"<ungrouped>"` when absent).
    pub by_task_group: Vec<AnalyticsBreakdownRow>,
    /// Adaptive per-route circuit breaker health summary.
    pub circuit_health: CircuitHealthSummary,
}
