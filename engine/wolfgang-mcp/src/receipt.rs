//! Receipts: one redacted record per firewall decision.
//!
//! A receipt names what was decided and why (violation kinds, rule ids, quarantine kinds,
//! labels, the trail's rise) and never what was said: no arguments, results, or messages.
//! Methods come from the firewall's closed routing table (anything else is `"other"`), and
//! tool names appear only after passing the tool-name grammar.

use serde::Serialize;
use serde_json::{Value, json};
use wolves::{Rise, Spoor};

use crate::policy::SourceRegistry;

/// Which way the message was travelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Direction {
    /// From the MCP client (host) toward the wrapped server.
    ClientToServer,
    /// From the wrapped server toward the client.
    ServerToClient,
}

/// What became of the message.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    /// Passed on after inspection (possibly rewritten).
    Forwarded,
    /// Answered by the firewall itself.
    Answered,
    /// Refused under policy; the sender received a refusal.
    Refused,
    /// Content withheld because inspection blocked it.
    Withheld,
    /// Result held in the den; the client received a reference.
    Sealed,
    /// Discarded without an answer (unknown ids, unsupported notifications, malformed lines).
    Dropped,
}

/// One decision.
#[derive(Clone, Debug, PartialEq)]
pub struct Receipt {
    /// Direction of the message decided on.
    pub direction: Direction,
    /// MCP method from the routing table (`"other"` for any other), or `None` when the
    /// message could not be attributed.
    pub method: Option<&'static str>,
    /// Tool involved, if any.
    pub tool: Option<String>,
    /// Outcome.
    pub verdict: Verdict,
    /// Stable identifiers of why (violation kinds, rule ids, quarantine kinds), sorted.
    pub reasons: Vec<&'static str>,
    /// Label the decision was made over (the call label, or the content label).
    pub label: Option<Spoor>,
    /// Change to the session trail caused by this decision.
    pub rise: Option<Rise>,
    /// Operator vouches applied (for example `echoes_arguments=false`).
    pub vouches: Vec<&'static str>,
}

impl Receipt {
    pub(crate) fn new(direction: Direction, method: Option<&str>, verdict: Verdict) -> Self {
        Self {
            direction,
            method: method.map(known_method),
            tool: None,
            verdict,
            reasons: Vec::new(),
            label: None,
            rise: None,
            vouches: Vec::new(),
        }
    }

    /// Renders the receipt as JSON with sources named through `registry`.
    pub fn to_json(&self, registry: &SourceRegistry) -> Value {
        let label = |spoor: Spoor| label_json(spoor, registry);
        json!({
            "direction": self.direction,
            "method": self.method,
            "tool": self.tool,
            "verdict": self.verdict,
            "reasons": self.reasons,
            "label": self.label.map(label),
            "rise": self.rise.filter(|rise| rise.changed()).map(|rise| json!({
                "before": label(rise.before()),
                "after": label(rise.after()),
            })),
            "vouches": self.vouches,
        })
    }
}

/// A label as JSON with source names.
pub fn label_json(spoor: Spoor, registry: &SourceRegistry) -> Value {
    json!({
        "confidentiality": spoor.confidentiality(),
        "integrity": spoor.integrity(),
        "sources": registry.names(spoor.sources()).map(|n| n.as_str()).collect::<Vec<_>>(),
    })
}

/// Methods the firewall routes; anything a peer invents is recorded as `"other"`.
const KNOWN_METHODS: [&str; 32] = [
    "initialize",
    "server/discover",
    "ping",
    "tools/list",
    "tools/call",
    "tasks/get",
    "tasks/result",
    "tasks/cancel",
    "tasks/list",
    "resources/list",
    "resources/templates/list",
    "resources/read",
    "resources/subscribe",
    "resources/unsubscribe",
    "prompts/list",
    "prompts/get",
    "completion/complete",
    "logging/setLevel",
    "sampling/createMessage",
    "elicitation/create",
    "roots/list",
    "subscriptions/listen",
    "notifications/initialized",
    "notifications/cancelled",
    "notifications/progress",
    "notifications/message",
    "notifications/roots/list_changed",
    "notifications/tools/list_changed",
    "notifications/resources/list_changed",
    "notifications/resources/updated",
    "notifications/prompts/list_changed",
    "notifications/tasks/status",
];

fn known_method(method: &str) -> &'static str {
    KNOWN_METHODS
        .iter()
        .find(|known| **known == method)
        .copied()
        .unwrap_or("other")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peer_invented_methods_never_reach_the_log() {
        let r = Receipt::new(
            Direction::ServerToClient,
            Some("AKIAIOSFODNN7EXAMPLE-Q3-layoffs"),
            Verdict::Dropped,
        );
        assert_eq!(r.method, Some("other"));
        let r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/call"),
            Verdict::Refused,
        );
        assert_eq!(r.method, Some("tools/call"));
        for method in [
            "tasks/get",
            "tasks/result",
            "tasks/cancel",
            "tasks/list",
            "notifications/tasks/status",
        ] {
            let r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Forwarded);
            assert_eq!(r.method, Some(method));
        }
    }
}
