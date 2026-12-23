//! Provenance-tracked MCP task handles, metadata sanitization, and bounded session task table.
//!
//! Invariants:
//! - A client-facing task handle is `task:<16 lowercase hex nonce>:<decimal serial>`. Nonces are
//!   per process and serials are never reused, so handles minted by another wrapper, an earlier
//!   process, or server-authored text resolve to nothing rather than to a live server task.
//! - Every live server task id is validated (`1..=MAX_SERVER_TASK_ID_BYTES`, no ASCII control
//!   bytes) and maps bijectively to one firewall handle; duplicate server task ids fail closed.
//! - Sealed-tool tasks expose only coarse status (`"working"` vs `"completed"`, or `"cancelled"`
//!   only on explicit client `tasks/cancel`) and never echo server-authored `statusMessage`,
//!   timestamps, or error distinctions to the client.

use std::collections::{BTreeMap, VecDeque};

use core::fmt;

use serde_json::{Map, Value, json};

/// Default upper bound on tracked tasks per session.
pub const DEFAULT_MAX_TASKS: usize = 64;
/// Upper bound on validated `limits.max_tasks`.
pub const MAX_ALLOWED_TASKS: usize = 1024;
/// Longest server-assigned `taskId` accepted by the firewall.
pub const MAX_SERVER_TASK_ID_BYTES: usize = 128;
/// Maximum task TTL in milliseconds accepted on client `params.task.ttl` or relayed status (24h).
pub const MAX_TASK_TTL_MS: u64 = 86_400_000;
/// Maximum task poll interval in milliseconds relayed on Reveal task status (5m).
pub const MAX_TASK_POLL_INTERVAL_MS: u64 = 300_000;
/// Maximum byte length of a relayed RFC-3339-like timestamp string (`createdAt`, `lastUpdatedAt`).
pub const MAX_TASK_TIMESTAMP_BYTES: usize = 64;

const PREFIX: &str = "task:";

/// Firewall-minted opaque handle representing one attributed server task.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TaskHandle {
    nonce: u64,
    serial: u64,
}

impl TaskHandle {
    /// Parses `task:<16 lowercase hex>:<decimal>`; any non-canonical spelling returns `None`.
    pub fn parse(text: &str) -> Option<Self> {
        let rest = text.strip_prefix(PREFIX)?;
        let (nonce, serial) = rest.split_once(':')?;
        let canonical_nonce = nonce.len() == 16
            && nonce
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
        let canonical_serial = !serial.is_empty()
            && serial.bytes().all(|b| b.is_ascii_digit())
            && (serial == "0" || !serial.starts_with('0'));
        if !(canonical_nonce && canonical_serial) {
            return None;
        }
        Some(Self {
            nonce: u64::from_str_radix(nonce, 16).ok()?,
            serial: serial.parse().ok()?,
        })
    }

    /// The per-process nonce carried by this handle.
    pub const fn nonce(self) -> u64 {
        self.nonce
    }

    /// The per-session monotonic serial carried by this handle.
    pub const fn serial(self) -> u64 {
        self.serial
    }
}

impl fmt::Display for TaskHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{PREFIX}{:016x}:{}", self.nonce, self.serial)
    }
}

/// Closed MCP task lifecycle states.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskStatus {
    /// Task is actively executing.
    Working,
    /// Task is waiting for follow-up input.
    InputRequired,
    /// Task completed successfully and its result is ready.
    Completed,
    /// Task terminated with an error.
    Failed,
    /// Task was cancelled before completion.
    Cancelled,
}

impl TaskStatus {
    /// Parses a wire `status` string against the closed MCP enum.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "working" => Some(Self::Working),
            "input_required" => Some(Self::InputRequired),
            "completed" => Some(Self::Completed),
            "failed" => Some(Self::Failed),
            "cancelled" => Some(Self::Cancelled),
            _ => None,
        }
    }

    /// Canonical wire string for Reveal tasks.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Working => "working",
            Self::InputRequired => "input_required",
            Self::Completed => "completed",
            Self::Failed => "failed",
            Self::Cancelled => "cancelled",
        }
    }

    /// Coarse wire string for Sealed tasks: collapses all non-terminal states to `"working"` and
    /// all terminal states to `"completed"` so polling never leaks error, cancellation, or
    /// input-required distinctions before unsealing.
    pub const fn sealed_view(self) -> &'static str {
        match self {
            Self::Working | Self::InputRequired => "working",
            Self::Completed | Self::Failed | Self::Cancelled => "completed",
        }
    }

    /// Returns `true` when this task has reached a terminal state.
    pub const fn is_terminal(self) -> bool {
        matches!(self, Self::Completed | Self::Failed | Self::Cancelled)
    }
}

/// Validates and sanitizes a client `params.task` object for `tools/call`.
///
/// Only the MCP-defined optional `ttl` key (either `null` or a canonical integer in
/// `1..=MAX_TASK_TTL_MS`) is admitted; unknown keys or malformed values fail closed.
pub fn sanitize_task_param(value: &Value) -> Result<Value, &'static str> {
    let Some(map) = value.as_object() else {
        return Err("invalid_task");
    };
    let mut clean = Map::new();
    for (key, val) in map {
        if key != "ttl" {
            return Err("invalid_task");
        }
        match val {
            Value::Null => {
                clean.insert("ttl".into(), Value::Null);
            }
            Value::Number(num) => {
                let Some(ttl) = num.as_u64() else {
                    return Err("invalid_task");
                };
                if ttl == 0 || ttl > MAX_TASK_TTL_MS {
                    return Err("invalid_task");
                }
                clean.insert("ttl".into(), json!(ttl));
            }
            _ => return Err("invalid_task"),
        }
    }
    Ok(Value::Object(clean))
}

/// Validates a server-supplied `taskId`: non-empty, `<= MAX_SERVER_TASK_ID_BYTES`, and free of
/// ASCII control characters.
pub fn validate_server_task_id(raw: &str) -> Option<&str> {
    if raw.is_empty()
        || raw.len() > MAX_SERVER_TASK_ID_BYTES
        || raw.bytes().any(|b| b < 0x20 || b == 0x7f)
    {
        return None;
    }
    Some(raw)
}

/// Maximum number of task entries returned in one `tasks/list` page.
pub const MAX_TASKS_LIST_PAGE: usize = 64;

/// Firewall-controlled RFC 3339 UTC timestamp used for sealed task objects and as a fallback
/// when a Reveal task omits required MCP timestamp fields.
pub const DEFAULT_TASK_TIMESTAMP: &str = "1970-01-01T00:00:00Z";

/// Validates a bounded ASCII timestamp string (`createdAt` / `lastUpdatedAt`), rejecting control
/// bytes and oversized values.
fn sanitize_timestamp_str(val: &Value) -> Option<&str> {
    let s = val.as_str()?;
    if s.is_empty()
        || s.len() > MAX_TASK_TIMESTAMP_BYTES
        || !s.bytes().all(|b| b.is_ascii_graphic())
    {
        return None;
    }
    Some(s)
}

/// Compact fixed-size client-facing metadata retained for a Reveal task so `tasks/list` and
/// status rebuilds always emit complete MCP 2025-11-25 `Task` objects without retaining
/// unbounded server `statusMessage` strings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RevealTaskMeta {
    /// Creation timestamp (`createdAt`).
    pub created_at: Box<str>,
    /// Last update timestamp (`lastUpdatedAt`).
    pub last_updated_at: Box<str>,
    /// Retention TTL in milliseconds (`ttl`), or `None` for JSON `null`.
    pub ttl_ms: Option<u64>,
    /// Optional poll hint in milliseconds (`pollInterval`).
    pub poll_interval_ms: Option<u64>,
}

impl RevealTaskMeta {
    /// Extracts sanitized fixed-size Reveal metadata from an already-inspected server task
    /// object, applying deterministic fallbacks so required MCP 2025-11-25 fields are always
    /// present.
    pub fn from_inspected(
        inspected: &Map<String, Value>,
        fallback_created: Option<&str>,
        fallback_ttl: Option<u64>,
    ) -> Self {
        let created_at = inspected
            .get("createdAt")
            .and_then(sanitize_timestamp_str)
            .or(fallback_created)
            .unwrap_or(DEFAULT_TASK_TIMESTAMP)
            .to_owned()
            .into_boxed_str();
        let last_updated_at = inspected
            .get("lastUpdatedAt")
            .and_then(sanitize_timestamp_str)
            .map(str::to_owned)
            .unwrap_or_else(|| created_at.to_string())
            .into_boxed_str();
        let ttl_ms = match inspected.get("ttl") {
            Some(Value::Null) => None,
            Some(Value::Number(n)) => n
                .as_u64()
                .map(|ms| ms.min(MAX_TASK_TTL_MS))
                .or(fallback_ttl),
            _ => fallback_ttl,
        };
        let poll_interval_ms = inspected
            .get("pollInterval")
            .and_then(Value::as_u64)
            .map(|poll| poll.clamp(100, MAX_TASK_POLL_INTERVAL_MS));
        Self {
            created_at,
            last_updated_at,
            ttl_ms,
            poll_interval_ms,
        }
    }

    /// Renders a complete MCP 2025-11-25 `Task` object for `handle` and `status`, optionally
    /// including a live inspected `statusMessage` from the current response frame.
    pub fn to_task_object_with_message(
        &self,
        handle: TaskHandle,
        status: TaskStatus,
        status_message: Option<&str>,
    ) -> Value {
        let mut out = Map::new();
        out.insert("taskId".into(), Value::String(handle.to_string()));
        out.insert("status".into(), Value::String(status.as_str().to_owned()));
        out.insert(
            "createdAt".into(),
            Value::String(self.created_at.to_string()),
        );
        out.insert(
            "lastUpdatedAt".into(),
            Value::String(self.last_updated_at.to_string()),
        );
        out.insert(
            "ttl".into(),
            match self.ttl_ms {
                Some(ms) => json!(ms),
                None => Value::Null,
            },
        );
        if let Some(msg) = status_message {
            out.insert("statusMessage".into(), Value::String(msg.to_owned()));
        }
        if let Some(poll) = self.poll_interval_ms {
            out.insert("pollInterval".into(), json!(poll));
        }
        Value::Object(out)
    }

    /// Renders a complete MCP 2025-11-25 `Task` object without optional `statusMessage`
    /// (used for bounded `tasks/list` pages).
    pub fn to_task_object(&self, handle: TaskHandle, status: TaskStatus) -> Value {
        self.to_task_object_with_message(handle, status, None)
    }
}

/// Builds the complete, firewall-controlled client-facing MCP 2025-11-25 `Task` object for a
/// Sealed task (no server-authored message, timestamps, or poll hints).
pub fn sealed_task_object(handle: TaskHandle, status: &'static str, ttl_ms: Option<u64>) -> Value {
    json!({
        "taskId": handle.to_string(),
        "status": status,
        "createdAt": DEFAULT_TASK_TIMESTAMP,
        "lastUpdatedAt": DEFAULT_TASK_TIMESTAMP,
        "ttl": ttl_ms.map(|ms| json!(ms)).unwrap_or(Value::Null),
    })
}

/// Error returned when inserting a new server task into [`TaskTable`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskInsertError {
    /// Server reused a `taskId` that is already tracked by another live entry.
    DuplicateServerId,
    /// Table reached `max_tasks` with no evictable retired entries.
    CapacityReached,
}

/// Bounded table mapping firewall [`TaskHandle`]s to optional server task ids and metadata.
///
/// Invariants:
/// - `entries.len() == order.len()` holds after every method.
/// - `by_server_id` is an exact bijection with every entry whose server id is `Some(_)`.
#[derive(Debug)]
pub struct TaskTable<T> {
    nonce: u64,
    next_serial: u64,
    entries: BTreeMap<TaskHandle, (Option<Box<str>>, T)>,
    by_server_id: BTreeMap<Box<str>, TaskHandle>,
    order: VecDeque<TaskHandle>,
}

impl<T> TaskTable<T> {
    /// Creates an empty task table bound to `nonce`.
    pub fn new(nonce: u64) -> Self {
        Self {
            nonce,
            next_serial: 0,
            entries: BTreeMap::new(),
            by_server_id: BTreeMap::new(),
            order: VecDeque::new(),
        }
    }

    /// Number of tracked tasks currently held.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no tasks are tracked.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Looks up `(server_task_id, &T)` by client-facing `handle`.
    pub fn get(&self, handle: TaskHandle) -> Option<(Option<&str>, &T)> {
        self.entries
            .get(&handle)
            .map(|(sid, val)| (sid.as_deref(), val))
    }

    /// Looks up `(server_task_id, &mut T)` by client-facing `handle`.
    pub fn get_mut(&mut self, handle: TaskHandle) -> Option<(Option<&str>, &mut T)> {
        self.entries
            .get_mut(&handle)
            .map(|entry| (entry.0.as_deref(), &mut entry.1))
    }

    /// Resolves a server-assigned `taskId` to its firewall [`TaskHandle`].
    pub fn handle_for_server_id(&self, server_task_id: &str) -> Option<TaskHandle> {
        self.by_server_id.get(server_task_id).copied()
    }

    /// Iterates `(handle, server_task_id, &T)` in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = (TaskHandle, Option<&str>, &T)> {
        self.order.iter().filter_map(|&handle| {
            self.entries
                .get(&handle)
                .map(|(sid, val)| (handle, sid.as_deref(), val))
        })
    }

    /// Removes the entry for `handle` and returns `(server_task_id, T)`.
    pub fn remove(&mut self, handle: TaskHandle) -> Option<(Option<Box<str>>, T)> {
        let (sid, val) = self.entries.remove(&handle)?;
        if let Some(ref sid_str) = sid {
            self.by_server_id.remove(sid_str.as_ref());
        }
        if let Some(pos) = self.order.iter().position(|&h| h == handle) {
            self.order.remove(pos);
        }
        debug_assert_eq!(self.entries.len(), self.order.len());
        debug_assert_eq!(
            self.by_server_id.len(),
            self.entries.values().filter(|(s, _)| s.is_some()).count()
        );
        Some((sid, val))
    }

    /// Evicts oldest entries satisfying `evictable(handle, value)` until at most `target_len`
    /// entries remain (or none are evictable).
    pub fn evict_oldest_matching(
        &mut self,
        target_len: usize,
        mut evictable: impl FnMut(TaskHandle, &T) -> bool,
    ) {
        while self.entries.len() > target_len {
            let victim = self.order.iter().copied().find(|&h| {
                self.entries
                    .get(&h)
                    .is_some_and(|(_, val)| evictable(h, val))
            });
            let Some(victim) = victim else {
                break;
            };
            let _ = self.remove(victim);
        }
    }

    /// Returns `true` when `in_flight_task_calls` plus non-evictable live entries stays strictly
    /// below `max_tasks`.
    pub fn can_reserve(
        &self,
        in_flight_task_calls: usize,
        max_tasks: usize,
        mut evictable: impl FnMut(TaskHandle, &T) -> bool,
    ) -> bool {
        let non_evictable = self
            .entries
            .iter()
            .filter(|&(&h, (_, val))| !evictable(h, val))
            .count();
        non_evictable.saturating_add(in_flight_task_calls) < max_tasks
    }

    /// Inserts a new server-backed task, evicting at most one oldest evictable entry if needed,
    /// and mints its fresh firewall [`TaskHandle`].
    pub fn insert(
        &mut self,
        server_task_id: &str,
        value: T,
        max_tasks: usize,
        evictable: impl FnMut(TaskHandle, &T) -> bool,
    ) -> Result<TaskHandle, TaskInsertError> {
        if self.by_server_id.contains_key(server_task_id) {
            return Err(TaskInsertError::DuplicateServerId);
        }
        if self.entries.len() >= max_tasks {
            self.evict_oldest_matching(max_tasks.saturating_sub(1), evictable);
        }
        if self.entries.len() >= max_tasks {
            return Err(TaskInsertError::CapacityReached);
        }
        let handle = TaskHandle {
            nonce: self.nonce,
            serial: self.next_serial,
        };
        self.next_serial = self.next_serial.saturating_add(1);
        let key: Box<str> = server_task_id.to_owned().into_boxed_str();
        self.by_server_id.insert(key.clone(), handle);
        self.entries.insert(handle, (Some(key), value));
        self.order.push_back(handle);
        debug_assert_eq!(self.entries.len(), self.order.len());
        debug_assert_eq!(
            self.by_server_id.len(),
            self.entries.values().filter(|(s, _)| s.is_some()).count()
        );
        Ok(handle)
    }

    /// Inserts a locally settled task (no server-side `taskId`), evicting an evictable entry if
    /// needed, and mints its fresh firewall [`TaskHandle`].
    pub fn insert_local(
        &mut self,
        value: T,
        max_tasks: usize,
        evictable: impl FnMut(TaskHandle, &T) -> bool,
    ) -> Result<TaskHandle, TaskInsertError> {
        if self.entries.len() >= max_tasks {
            self.evict_oldest_matching(max_tasks.saturating_sub(1), evictable);
        }
        if self.entries.len() >= max_tasks {
            return Err(TaskInsertError::CapacityReached);
        }
        let handle = TaskHandle {
            nonce: self.nonce,
            serial: self.next_serial,
        };
        self.next_serial = self.next_serial.saturating_add(1);
        self.entries.insert(handle, (None, value));
        self.order.push_back(handle);
        debug_assert_eq!(self.entries.len(), self.order.len());
        debug_assert_eq!(
            self.by_server_id.len(),
            self.entries.values().filter(|(s, _)| s.is_some()).count()
        );
        Ok(handle)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    proptest! {
        #[test]
        fn task_handle_display_and_parse_round_trip(nonce in any::<u64>(), serial in any::<u64>()) {
            let handle = TaskHandle { nonce, serial };
            let rendered = handle.to_string();
            prop_assert_eq!(TaskHandle::parse(&rendered), Some(handle));
        }

        #[test]
        fn task_handle_rejects_arbitrary_non_canonical_strings(text in ".*") {
            if let Some(parsed) = TaskHandle::parse(&text) {
                prop_assert_eq!(parsed.to_string(), text);
            }
        }

        #[test]
        fn server_task_id_validator_enforces_length_and_control_bytes(raw in ".*") {
            let valid = validate_server_task_id(&raw).is_some();
            let expected = !raw.is_empty()
                && raw.len() <= MAX_SERVER_TASK_ID_BYTES
                && !raw.bytes().any(|b| b < 0x20 || b == 0x7f);
            prop_assert_eq!(valid, expected);
        }
    }

    #[test]
    fn task_handle_rejects_leading_zeros_uppercase_and_wrong_prefix() {
        assert_eq!(
            TaskHandle::parse("task:0000000000000001:0"),
            Some(TaskHandle {
                nonce: 1,
                serial: 0
            })
        );
        assert_eq!(TaskHandle::parse("task:0000000000000001:01"), None);
        assert_eq!(TaskHandle::parse("task:000000000000000A:1"), None);
        assert_eq!(TaskHandle::parse("spoor:0000000000000001:0"), None);
        assert_eq!(TaskHandle::parse("task:000000000000001:0"), None);
    }

    #[test]
    fn sanitize_task_param_accepts_only_valid_ttl_and_rejects_unknown_keys() {
        assert_eq!(sanitize_task_param(&json!({})), Ok(json!({})));
        assert_eq!(
            sanitize_task_param(&json!({"ttl": null})),
            Ok(json!({"ttl": null}))
        );
        assert_eq!(
            sanitize_task_param(&json!({"ttl": 5000})),
            Ok(json!({"ttl": 5000}))
        );
        assert!(sanitize_task_param(&json!({"ttl": 0})).is_err());
        assert!(sanitize_task_param(&json!({"ttl": MAX_TASK_TTL_MS + 1})).is_err());
        assert!(sanitize_task_param(&json!({"ttl": -5})).is_err());
        assert!(sanitize_task_param(&json!({"ttl": "5000"})).is_err());
        assert!(sanitize_task_param(&json!({"ttl": 5000, "extra": 1})).is_err());
        assert!(sanitize_task_param(&json!(true)).is_err());
    }

    #[test]
    fn task_table_rejects_duplicates_and_evicts_oldest_delivered_only() {
        let mut table: TaskTable<bool> = TaskTable::new(0xdead_beef);
        let h0 = table.insert("srv-0", true, 2, |_, &d| d).unwrap();
        let h1 = table.insert("srv-1", false, 2, |_, &d| d).unwrap();
        assert_eq!(
            table.insert("srv-0", false, 2, |_, &d| d),
            Err(TaskInsertError::DuplicateServerId)
        );
        // h0 is evictable (delivered=true), so inserting srv-2 evicts h0 and retains h1.
        let h2 = table.insert("srv-2", false, 2, |_, &d| d).unwrap();
        assert!(table.get(h0).is_none());
        assert_eq!(table.handle_for_server_id("srv-0"), None);
        assert!(table.get(h1).is_some());
        assert!(table.get(h2).is_some());
        // Now neither h1 nor h2 is evictable -> capacity reached.
        assert_eq!(
            table.insert("srv-3", false, 2, |_, &d| d),
            Err(TaskInsertError::CapacityReached)
        );
        assert_eq!(table.len(), 2);
    }

    #[test]
    fn sealed_status_view_never_distinguishes_terminal_outcomes() {
        assert_eq!(TaskStatus::Working.sealed_view(), "working");
        assert_eq!(TaskStatus::InputRequired.sealed_view(), "working");
        assert_eq!(TaskStatus::Completed.sealed_view(), "completed");
        assert_eq!(TaskStatus::Failed.sealed_view(), "completed");
        assert_eq!(TaskStatus::Cancelled.sealed_view(), "completed");
    }

    #[test]
    fn task_objects_always_include_required_mcp_2025_11_25_fields() {
        let handle = TaskHandle {
            nonce: 0x1234,
            serial: 7,
        };
        let sealed = sealed_task_object(handle, "working", Some(5_000));
        assert_eq!(
            sealed,
            json!({
                "taskId": handle.to_string(),
                "status": "working",
                "createdAt": DEFAULT_TASK_TIMESTAMP,
                "lastUpdatedAt": DEFAULT_TASK_TIMESTAMP,
                "ttl": 5_000,
            })
        );
        let sealed_null = sealed_task_object(handle, "completed", None);
        assert_eq!(sealed_null["ttl"], Value::Null);

        let meta = RevealTaskMeta::from_inspected(&Map::new(), None, None);
        let rendered = meta.to_task_object(handle, TaskStatus::Working);
        assert_eq!(rendered["createdAt"], DEFAULT_TASK_TIMESTAMP);
        assert_eq!(rendered["lastUpdatedAt"], DEFAULT_TASK_TIMESTAMP);
        assert_eq!(rendered["ttl"], Value::Null);
    }

    #[test]
    fn task_table_supports_local_entries_alongside_server_backed_entries() {
        let mut table: TaskTable<bool> = TaskTable::new(0xcafe);
        let h_local = table.insert_local(false, 2, |_, &e| e).unwrap();
        let h_srv = table.insert("srv-a", true, 2, |_, &e| e).unwrap();
        assert_eq!(table.get(h_local), Some((None, &false)));
        assert_eq!(table.get(h_srv), Some((Some("srv-a"), &true)));
        assert_eq!(table.len(), 2);
        let h_local2 = table.insert_local(false, 2, |_, &e| e).unwrap();
        assert!(table.get(h_srv).is_none());
        assert_eq!(table.handle_for_server_id("srv-a"), None);
        assert!(table.get(h_local).is_some());
        assert!(table.get(h_local2).is_some());
    }
}
