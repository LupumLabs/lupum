//! Deterministic closed-loop autopilot kernel (`loopem`).
//!
//! `loopem` drives multi-turn agentic loops (`Route -> Model -> Verify -> Retry/Complete/Halt`)
//! with explicit safety and liveness envelopes:
//! - monotonic-tick lease fencing (`LeaseToken::is_valid_at`);
//! - bounded turn count, token ceiling, micro-USD cost ceiling, and `hce::WorkBudget`;
//! - consecutive-failure circuit breaker;
//! - deterministic oscillation detection via 64-bit FNV-1a episode fingerprinting;
//! - zero I/O or wall clocks, making every autopilot trajectory replayable from its log.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

mod governed;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};

pub use governed::{
    GovernedAutoCommand, GovernedAutoError, GovernedAutoKernel, GovernedAutoState,
    GovernedHaltReason,
};
use hce::{BudgetExceeded, WorkBudget, WorkMeter, WorkUsage};
pub use loup::campaign::{
    ArtifactClass, CampaignLimits, CampaignPhase, CampaignRefusal, CampaignState, EscalationKind,
    GovernanceRole, OwnerDecision,
};
use loup::extract::{LeaseVerifyRefusal, step_lease_verify};
use loup::{
    ChatRequest, EpisodeId, EpisodeRecord, Epoch, LeaseToken, ModelMessage, Offset, PartitionId,
    PolicyVersion, RequestId, Role, RouteTarget, RoutingPolicy, SessionId, Tick, TurnId,
    ValidatedName,
};

/// Maximum UTF-8 bytes of a failed assistant reply retained in autopilot retry history.
pub const MAX_STORED_REPLY_BYTES: usize = 16 * 1024;
/// Maximum aggregate UTF-8 bytes of verifier feedback appended per failed retry turn.
pub const MAX_FEEDBACK_BYTES: usize = 2_048;

/// Hard resource and safety ceilings governing one [`AutopilotKernel`] run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AutopilotConfig {
    /// Maximum model turns permitted before halting (`>= 1`).
    pub max_turns: u32,
    /// Maximum cumulative prompt + completion tokens allowed across all turns.
    pub max_total_tokens: u64,
    /// Maximum cumulative micro-USD cost allowed across all turns.
    pub max_total_cost_micro_usd: u64,
    /// Maximum consecutive failed verifier turns before tripping the circuit breaker (`>= 1`).
    pub max_consecutive_failures: u32,
    /// Per-turn output token ceiling passed to model requests.
    pub max_output_tokens_per_turn: u32,
    /// Pre-commit logical work budget tracked by `hce::WorkMeter`.
    pub work_budget: WorkBudget,
}

impl Default for AutopilotConfig {
    fn default() -> Self {
        Self {
            max_turns: 8,
            max_total_tokens: 64_000,
            max_total_cost_micro_usd: 500_000,
            max_consecutive_failures: 3,
            max_output_tokens_per_turn: 1_024,
            work_budget: WorkBudget::new(100_000, 64, 64),
        }
    }
}

/// Concrete reason an autopilot run halted without achieving verification pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HaltReason {
    /// Reached `max_turns` without passing verifiers.
    MaxTurnsReached,
    /// Cumulative tokens exceeded `max_total_tokens`.
    TokenBudgetExhausted,
    /// Cumulative cost exceeded `max_total_cost_micro_usd`.
    CostBudgetExhausted,
    /// Pre-commit `hce::WorkMeter` refused the next turn.
    WorkBudgetExceeded(BudgetExceeded),
    /// Consecutive verifier failures tripped the circuit breaker.
    ConsecutiveFailuresTripped,
    /// Repeated identical `(route, reply, verifier_score)` fingerprint detected.
    OscillationDetected {
        /// Deterministic 64-bit fingerprint that recurred.
        fingerprint: u64,
    },
    /// Monotonic-tick lease expired (`now_tick >= expires_at`).
    LeaseExpired {
        /// Tick at which the bound lease expired.
        expires_at: Tick,
        /// Monotonic tick observed when checking authority.
        now_tick: Tick,
    },
    /// Bound lease was fenced by a different durable leader epoch.
    EpochFenced {
        /// Epoch bound to the autopilot lease.
        lease_epoch: Epoch,
        /// Current durable leader epoch.
        current_epoch: Epoch,
    },
    /// Bound lease was released or superseded by a newer grant within the same epoch.
    LeaseRevoked,
    /// Outer routing or provider execution failed before producing an episode (spend confirmed).
    DispatchFailed,
    /// Operator or caller explicitly cancelled the session and all in-flight spend was confirmed.
    Cancelled,
    /// A billable upstream attempt ended with indeterminate spend (timed out, aborted, or
    /// reported an estimate without a verified conservative turn reservation), so accounted totals
    /// exclude `(partition, session, request_id)` until external reconciliation.
    IndeterminateSpend {
        /// Partition owning the unresolved billable attempt.
        partition: PartitionId,
        /// Session owning the unresolved billable attempt.
        session: SessionId,
        /// Idempotency request identifier of the unresolved billable attempt.
        request_id: RequestId,
        /// `true` when cancellation had already been requested before the indeterminate failure.
        cancelled: bool,
    },
}

/// Certainty level of token and cost accounting attached to a turn settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpendBasis {
    /// Provider-measured final usage and billed cost.
    Measured,
    /// Pre-dispatch estimate or conservative reservation pending billing reconciliation.
    Estimated,
}

/// Accounting certainty for an autopilot run's cumulative token and cost totals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpendStatus {
    /// Every settled attempt had provider-measured usage and cost; totals are exact.
    Measured {
        /// Exact cumulative measured tokens.
        tokens: u128,
        /// Exact cumulative measured micro-USD cost.
        cost_micro_usd: u128,
    },
    /// Every settled attempt has accounted totals, but at least one charge was an estimate or
    /// conservative reservation pending external reconciliation via [`AutopilotKernel::reconcile_spend`].
    Estimated {
        /// Cumulative accounted tokens (includes at least one estimate or reservation).
        tokens: u128,
        /// Cumulative accounted micro-USD cost (includes at least one estimate or reservation).
        cost_micro_usd: u128,
        /// Number of settled attempts still carrying estimated/reserved spend.
        estimated_attempts: usize,
    },
    /// At least one billable attempt ended with indeterminate spend; accounted totals exclude
    /// `(partition, session, unresolved_request_id)` until settled via [`AutopilotKernel::reconcile_spend`].
    Unresolved {
        /// Accounted cumulative tokens excluding the unresolved attempt.
        accounted_tokens: u128,
        /// Accounted cumulative micro-USD cost excluding the unresolved attempt.
        accounted_cost_micro_usd: u128,
        /// Partition owning the unresolved billable attempt.
        partition: PartitionId,
        /// Session owning the unresolved billable attempt.
        session: SessionId,
        /// Idempotency request identifier of the unresolved billable attempt.
        unresolved_request_id: RequestId,
    },
    /// Cumulative token or cost accounting exceeded `u128::MAX`.
    Overflowed,
}

static NEXT_ALLOCATOR_ID: AtomicU64 = AtomicU64::new(1);

/// Affine, non-overlapping per-session request-ID reservation minted by [`SessionRequestAllocator`].
///
/// Consuming this token in [`AutopilotKernel::try_new`] guarantees exclusive, serialized per-session
/// request-ID issuance within one partition so neither overlapping runs nor concurrent writers
/// can advance `loup`'s monotonic deduplication eviction floor past an undispatched turn, and
/// binds `allocator_id`, `partition`, and `run_start_offset` so cross-allocator unlocks, episodes
/// from another partition, or durable dedup replays from prior runs are refused.
#[derive(Debug, PartialEq, Eq)]
pub struct RequestIdReservation {
    allocator_id: u64,
    reservation_id: u64,
    partition: PartitionId,
    session: SessionId,
    first_request_id: RequestId,
    count: u32,
    run_start_offset: Offset,
}

impl RequestIdReservation {
    /// Partition owning this reserved request-ID range and tail offset.
    pub const fn partition(&self) -> PartitionId {
        self.partition
    }

    /// Session owning this reserved request-ID range.
    pub const fn session(&self) -> SessionId {
        self.session
    }

    /// First reserved per-session request identifier.
    pub const fn first_request_id(&self) -> RequestId {
        self.first_request_id
    }

    /// Number of consecutive request IDs reserved (`>= 1`).
    pub const fn count(&self) -> u32 {
        self.count
    }

    /// Partition committed tail offset at run start; any episode committed below this offset
    /// originated from an earlier run and is rejected during settlement.
    pub const fn run_start_offset(&self) -> Offset {
        self.run_start_offset
    }
}

/// Deterministic per-partition, per-session monotonic request-ID range allocator serializing
/// autopilot runs and external writers within each session's deduplication domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ActiveSessionLock {
    Provisional(u64),
    Committed {
        id: u64,
        prior: Option<Option<u64>>,
        synced_floor: Option<Option<u64>>,
    },
}

fn max_next_available(a: Option<Option<u64>>, b: Option<Option<u64>>) -> Option<Option<u64>> {
    match (a, b) {
        (None, other) | (other, None) => other,
        (Some(None), _) | (_, Some(None)) => Some(None),
        (Some(Some(x)), Some(Some(y))) => Some(Some(x.max(y))),
    }
}

const MAX_EXACT_UNSETTLED_IDS_PER_SESSION: usize = 64;

/// Bounded per-session record of unresolved post-dispatch request coordinates.
///
/// Tracks exact unresolved `RequestId` values up to `MAX_EXACT_UNSETTLED_IDS_PER_SESSION`; if a
/// single session accumulates more unresolved IDs without retirement, compacts into a monotonic
/// `blocked_through` ceiling so memory stays strictly bounded per session without ever allowing an
/// unresolved coordinate to be redispatched.
/// Classification of an explicit `(session, request_id)` lookup in [`SessionRequestAllocator`]'s
/// unsettled-request tracker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnresolvedRequestStatus {
    /// Exact `(session, request_id)` is retained as an unresolved post-dispatch attempt.
    Exact,
    /// Coordinate falls at or below a compacted per-session unresolved ceiling; exact dispatch
    /// history is unavailable (the coordinate may never have been dispatched), so redispatch must
    /// be refused without claiming this exact coordinate incurred unresolved spend.
    Compacted {
        /// Highest request identifier compacted into the per-session non-redispatch ceiling.
        compacted_through: RequestId,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct UnsettledSessionRecord {
    exact_ids: BTreeSet<u64>,
    blocked_through: Option<u64>,
}

impl UnsettledSessionRecord {
    fn record_unresolved_id(&mut self, request_id: u64) {
        if let Some(bound) = self.blocked_through {
            self.blocked_through = Some(bound.max(request_id));
            return;
        }
        if self.exact_ids.contains(&request_id) {
            return;
        }
        if self.exact_ids.len() < MAX_EXACT_UNSETTLED_IDS_PER_SESSION {
            self.exact_ids.insert(request_id);
        } else {
            let max_id = self
                .exact_ids
                .iter()
                .next_back()
                .copied()
                .unwrap_or(0)
                .max(request_id);
            self.exact_ids.clear();
            self.blocked_through = Some(max_id);
        }
    }

    fn status(&self, request_id: u64) -> Option<UnresolvedRequestStatus> {
        if self.exact_ids.contains(&request_id) {
            return Some(UnresolvedRequestStatus::Exact);
        }
        if let Some(bound) = self.blocked_through
            && request_id <= bound
        {
            return Some(UnresolvedRequestStatus::Compacted {
                compacted_through: RequestId(bound),
            });
        }
        None
    }

    fn clear_resolved_id(&mut self, request_id: u64) {
        self.exact_ids.remove(&request_id);
    }

    fn has_unresolved_ids(&self) -> bool {
        !self.exact_ids.is_empty() || self.blocked_through.is_some()
    }
}

/// Authoritative per-partition request-ID allocator and active-session lock table enforcing
/// monotonic fresh-ID reservation across concurrent autopilot runs and external writers.
///
/// Enforces at most ONE active reservation per `(partition, session)` at a time, binds each
/// reservation to this allocator's unique incarnation ID, separates provisional lease-install locks
/// from committed kernel reservations, and refuses external writes until the active run is
/// terminal and billing-settled and released via [`Self::release_kernel`] or
/// [`Self::release_unused`].
#[derive(Debug, PartialEq, Eq)]
pub struct SessionRequestAllocator {
    allocator_id: u64,
    partition: PartitionId,
    next_reservation_id: u64,
    next_available: BTreeMap<SessionId, Option<u64>>,
    outstanding_single: BTreeMap<SessionId, BTreeSet<u64>>,
    active_sessions: BTreeMap<SessionId, ActiveSessionLock>,
    unsettled_sessions: BTreeMap<SessionId, UnsettledSessionRecord>,
    retired_unsettled_floor: Option<SessionId>,
}

impl SessionRequestAllocator {
    /// Creates an empty per-session allocator bound to `partition` with a unique allocator
    /// incarnation identity, starting every session at `RequestId(0)`.
    pub fn new(partition: PartitionId) -> Self {
        Self {
            allocator_id: NEXT_ALLOCATOR_ID.fetch_add(1, Ordering::Relaxed),
            partition,
            next_reservation_id: 1,
            next_available: BTreeMap::new(),
            outstanding_single: BTreeMap::new(),
            active_sessions: BTreeMap::new(),
            unsettled_sessions: BTreeMap::new(),
            retired_unsettled_floor: None,
        }
    }

    /// Partition bound to this allocator.
    pub const fn partition(&self) -> PartitionId {
        self.partition
    }

    /// Returns `true` iff `session` currently holds an unreleased active reservation in this partition.
    pub fn has_active_reservation(&self, session: SessionId) -> bool {
        self.active_sessions.contains_key(&session)
    }

    /// Returns the total number of session entries currently retained in the allocator
    /// (committed high-water marks plus active uncommitted single allocations).
    pub fn tracked_session_count(&self) -> usize {
        let mut count = self.next_available.len();
        for session in self.outstanding_single.keys() {
            if !self.next_available.contains_key(session) {
                count += 1;
            }
        }
        count
    }

    /// Returns `true` iff `session` currently holds a committed high-water entry in this allocator.
    pub fn is_session_tracked(&self, session: SessionId) -> bool {
        self.next_available.contains_key(&session)
    }

    /// Returns `true` iff `session` is already represented in the bounded unsettled/active
    /// capacity set (`unsettled_sessions`, `outstanding_single`, or `active_sessions`).
    ///
    /// Deliberately excludes `next_available` (durable high-water tracking) so previously
    /// committed sessions cannot bypass `max_dedup_sessions` when dispatching new turns that may
    /// become unsettled.
    pub fn is_session_counted(&self, session: SessionId) -> bool {
        self.unsettled_sessions.contains_key(&session)
            || self.outstanding_single.contains_key(&session)
            || self.active_sessions.contains_key(&session)
    }

    /// Returns whether `(session, request_id)` matches an exact unresolved post-dispatch attempt
    /// or falls at or below a compacted per-session unresolved ceiling.
    pub fn unresolved_request_status(
        &self,
        session: SessionId,
        request_id: RequestId,
    ) -> Option<UnresolvedRequestStatus> {
        self.unsettled_sessions
            .get(&session)
            .and_then(|rec| rec.status(request_id.0))
    }

    /// Returns `true` iff `(session, request_id)` is blocked as an exact or compacted unresolved
    /// post-dispatch coordinate on `session` (so explicit retries with no durable episode must
    /// fail closed instead of redispatching).
    pub fn is_request_unresolved(&self, session: SessionId, request_id: RequestId) -> bool {
        self.unresolved_request_status(session, request_id)
            .is_some()
    }

    /// Returns the number of sessions currently retaining unresolved post-dispatch coordinates
    /// or non-durable high-water entries (without a covering durable commit or retirement).
    pub fn unsettled_session_count(&self) -> usize {
        self.unsettled_sessions.len()
    }

    /// Returns the count of sessions currently occupying the bounded unsettled/in-flight capacity
    /// set: retained `unsettled_sessions`, any session holding an in-flight provisional/explicit
    /// single allocation (`outstanding_single`), and any fresh non-durable autopilot reservation
    /// (`active_sessions` without prior or synced durable commits).
    pub fn unsettled_and_fresh_outstanding_count(&self) -> usize {
        let mut count = self.unsettled_sessions.len();
        for session in self.outstanding_single.keys() {
            if !self.unsettled_sessions.contains_key(session) {
                count += 1;
            }
        }
        for (session, lock) in &self.active_sessions {
            if self.unsettled_sessions.contains_key(session)
                || self.outstanding_single.contains_key(session)
            {
                continue;
            }
            let is_fresh_non_durable = match lock {
                ActiveSessionLock::Provisional(_) => !self.next_available.contains_key(session),
                ActiveSessionLock::Committed {
                    prior,
                    synced_floor,
                    ..
                } => prior.is_none() && synced_floor.is_none(),
            };
            if is_fresh_non_durable {
                count += 1;
            }
        }
        count
    }

    /// Returns the monotonic session floor retired via [`Self::retire_unsettled_sessions_through`].
    pub const fn retired_unsettled_floor(&self) -> Option<SessionId> {
        self.retired_unsettled_floor
    }

    fn ensure_not_retired(&self, session: SessionId) -> Result<(), AutopilotError> {
        if let Some(max_retired_session) = self.retired_unsettled_floor
            && session.0 <= max_retired_session.0
        {
            return Err(AutopilotError::SessionRetired {
                session,
                max_retired_session,
            });
        }
        Ok(())
    }

    /// Retires all unsettled high-water entries at or below `floor` (that do not currently hold an
    /// active autopilot reservation or in-flight single allocation), advancing the monotonic
    /// `retired_unsettled_floor` so retired session IDs can never be reused.
    pub fn retire_unsettled_sessions_through(&mut self, floor: SessionId) -> usize {
        self.retired_unsettled_floor = Some(match self.retired_unsettled_floor {
            Some(prev) if prev.0 >= floor.0 => prev,
            _ => floor,
        });
        let retired_keys: Vec<SessionId> = self
            .next_available
            .range(..=floor)
            .filter_map(|(&session, _)| {
                (!self.active_sessions.contains_key(&session)
                    && !self.outstanding_single.contains_key(&session))
                .then_some(session)
            })
            .collect();
        let mut retired_unsettled = 0usize;
        for session in retired_keys {
            self.next_available.remove(&session);
            if self.unsettled_sessions.remove(&session).is_some() {
                retired_unsettled += 1;
            }
        }
        let orphan_unsettled: Vec<SessionId> = self
            .unsettled_sessions
            .range(..=floor)
            .filter_map(|(&session, _)| {
                (!self.active_sessions.contains_key(&session)
                    && !self.outstanding_single.contains_key(&session))
                .then_some(session)
            })
            .collect();
        for session in orphan_unsettled {
            if self.unsettled_sessions.remove(&session).is_some() {
                retired_unsettled += 1;
            }
        }
        retired_unsettled
    }

    /// Prunes committed high-water marks for sessions at or below `retired_session_floor`
    /// that have neither an active autopilot reservation nor an in-flight single allocation.
    ///
    /// Safe because `loup` durably rejects all writes for sessions `<= retired_session_floor`.
    pub fn prune_retired_sessions(&mut self, retired_session_floor: SessionId) {
        let retired_keys: Vec<SessionId> = self
            .next_available
            .range(..=retired_session_floor)
            .filter_map(|(&session, _)| {
                (!self.active_sessions.contains_key(&session)
                    && !self.outstanding_single.contains_key(&session))
                .then_some(session)
            })
            .collect();
        for session in retired_keys {
            self.next_available.remove(&session);
            self.unsettled_sessions.remove(&session);
        }
    }

    /// Returns the next strictly fresh request ID available for `session`, or
    /// [`AutopilotError::RequestIdExhausted`] once `u64::MAX` has been consumed, or
    /// [`AutopilotError::SessionRetired`] if `session` is at or below `retired_unsettled_floor`.
    pub fn next_available(&self, session: SessionId) -> Result<RequestId, AutopilotError> {
        self.ensure_not_retired(session)?;
        let base = match self.next_available.get(&session).copied() {
            Some(None) => return Err(AutopilotError::RequestIdExhausted { session }),
            Some(Some(next)) => next,
            None => 0,
        };
        let from_outstanding = match self
            .outstanding_single
            .get(&session)
            .and_then(|set| set.iter().next_back().copied())
        {
            Some(max_out) => max_out
                .checked_add(1)
                .ok_or(AutopilotError::RequestIdExhausted { session })?,
            None => 0,
        };
        Ok(RequestId(base.max(from_outstanding)))
    }

    /// Atomically allocates and commits one strictly fresh monotonic [`RequestId`] for
    /// `session` at or above `min_floor` (when provided), returning
    /// [`AutopilotError::RequestIdExhausted`] once `u64::MAX` has been consumed.
    ///
    /// Advances `next_available` in O(1) space per session without retaining per-ID sets, so
    /// callers that receive a raw [`RequestId`] and later abandon it never accumulate unbounded
    /// per-session entries or block [`Self::prune_retired_sessions`].
    ///
    /// Refuses allocation while `session` holds an active autopilot reservation so external
    /// writers cannot interleave with an active autopilot run.
    pub fn allocate_single(
        &mut self,
        session: SessionId,
        min_floor: Option<RequestId>,
    ) -> Result<RequestId, AutopilotError> {
        let was_tracked = self.next_available.contains_key(&session);
        let chosen = self.compute_next_single(session, min_floor)?;
        self.next_available.insert(session, chosen.checked_add(1));
        if !was_tracked {
            // Track fresh non-durable raw allocation entries in bounded admission accounting until
            // a covering durable commit (`sync_durable_high_water`) or explicit retirement occurs.
            self.unsettled_sessions.entry(session).or_default();
        }
        Ok(RequestId(chosen))
    }

    /// Atomically allocates and provisionally tracks one strictly fresh monotonic [`RequestId`]
    /// for `session` at or above `min_floor` (when provided) in `outstanding_single`, without
    /// mutating `next_available` until [`Self::mark_used`] is called.
    ///
    /// Intended exclusively for RAII lease holders that guarantee either [`Self::mark_used`]
    /// before any durable append attempt or [`Self::release_unused_single`] on early drop.
    pub fn allocate_provisional_single(
        &mut self,
        session: SessionId,
        min_floor: Option<RequestId>,
    ) -> Result<RequestId, AutopilotError> {
        let chosen = self.compute_next_single(session, min_floor)?;
        self.outstanding_single
            .entry(session)
            .or_default()
            .insert(chosen);
        Ok(RequestId(chosen))
    }

    /// Provisionally reserves admission capacity for an explicit single-request execution on
    /// `(session, request_id)` in `outstanding_single` without mutating `next_available`, so
    /// concurrent fresh explicit requests share atomic capacity accounting with
    /// [`Self::allocate_provisional_single`].
    pub fn reserve_explicit_single(
        &mut self,
        session: SessionId,
        request_id: RequestId,
    ) -> Result<(), AutopilotError> {
        self.ensure_not_retired(session)?;
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        self.outstanding_single
            .entry(session)
            .or_default()
            .insert(request_id.0);
        Ok(())
    }

    fn compute_next_single(
        &self,
        session: SessionId,
        min_floor: Option<RequestId>,
    ) -> Result<u64, AutopilotError> {
        self.ensure_not_retired(session)?;
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        let next_from_committed = match self.next_available.get(&session).copied() {
            Some(None) => return Err(AutopilotError::RequestIdExhausted { session }),
            Some(Some(cur)) => cur,
            None => 1,
        };
        let next_from_outstanding = match self
            .outstanding_single
            .get(&session)
            .and_then(|set| set.iter().next_back().copied())
        {
            Some(max_out) => max_out
                .checked_add(1)
                .ok_or(AutopilotError::RequestIdExhausted { session })?,
            None => 1,
        };
        Ok(next_from_committed
            .max(next_from_outstanding)
            .max(min_floor.map_or(1, |r| r.0)))
    }

    /// Returns `true` iff `(session, request_id)` is currently held by a provisional single-request
    /// allocation (`allocate_provisional_single`) that has not yet been committed or released.
    pub fn is_provisional_single(&self, session: SessionId, request_id: RequestId) -> bool {
        self.outstanding_single
            .get(&session)
            .is_some_and(|set| set.contains(&request_id.0))
    }

    fn prune_if_retired_and_idle(&mut self, session: SessionId) {
        if self
            .retired_unsettled_floor
            .is_some_and(|floor| session.0 <= floor.0)
            && !self.active_sessions.contains_key(&session)
            && !self.outstanding_single.contains_key(&session)
        {
            self.next_available.remove(&session);
            self.unsettled_sessions.remove(&session);
        }
    }

    /// Releases an uncommitted provisional allocation produced by
    /// [`Self::allocate_provisional_single`] when the request fails before reaching durable append.
    ///
    /// Never decrements committed high-water marks in `next_available`, so committed or
    /// append-attempted request IDs can never be reused. If `session` is already at or below
    /// `retired_unsettled_floor` and no active reservation remains once the last provisional
    /// allocation is released, its retained allocator state is pruned immediately so retirement
    /// cannot strand admission capacity.
    pub fn release_unused_single(&mut self, session: SessionId, request_id: RequestId) {
        if let Some(set) = self.outstanding_single.get_mut(&session) {
            set.remove(&request_id.0);
            if set.is_empty() {
                self.outstanding_single.remove(&session);
                self.prune_if_retired_and_idle(session);
            }
        }
    }

    /// Monotonically advances the minimum fresh request ID for `session` to at least `min_next`.
    ///
    /// Gateways recovering durable dedup state call this (or [`Self::mark_used`]) so new runs
    /// never collide with request IDs committed before a restart. Refuses to advance while an
    /// active reservation owns `session`'s deduplication sequence.
    pub fn seed_floor(
        &mut self,
        session: SessionId,
        min_next: RequestId,
    ) -> Result<(), AutopilotError> {
        self.ensure_not_retired(session)?;
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        match self.next_available.get(&session).copied() {
            Some(None) => {}
            Some(Some(cur)) if cur >= min_next.0 => {}
            _ => {
                self.next_available.insert(session, Some(min_next.0));
            }
        }
        Ok(())
    }

    fn advance_high_water_locked(&mut self, session: SessionId, request_id: RequestId) {
        self.release_unused_single(session, request_id);
        let next = request_id.0.checked_add(1);
        if let Some(ActiveSessionLock::Committed { synced_floor, .. }) =
            self.active_sessions.get_mut(&session)
        {
            *synced_floor = max_next_available(*synced_floor, Some(next));
        }
        match (self.next_available.get(&session).copied(), next) {
            (Some(None), _) => {}
            (_, None) => {
                self.next_available.insert(session, None);
            }
            (Some(Some(cur)), Some(n)) if cur >= n => {}
            (_, Some(n)) => {
                self.next_available.insert(session, Some(n));
            }
        }
    }

    /// Advances the session's monotonic high-water mark from authoritative durable storage state
    /// discovered during partition recovery or WAL rehydration, even when `session` currently
    /// holds an active autopilot reservation or pending billing kernel.
    ///
    /// Also releases any matching uncommitted single-request allocation for `(session, request_id)`
    /// so automatic allocation after reservation release can never re-issue an ID at or below the
    /// durable dedup floor.
    pub fn sync_durable_high_water(&mut self, session: SessionId, request_id: RequestId) {
        if self
            .retired_unsettled_floor
            .is_some_and(|floor| session.0 <= floor.0)
        {
            self.release_unused_single(session, request_id);
            let next = request_id.0.checked_add(1);
            if let Some(ActiveSessionLock::Committed { synced_floor, .. }) =
                self.active_sessions.get_mut(&session)
            {
                *synced_floor = max_next_available(*synced_floor, Some(next));
            }
            self.unsettled_sessions.remove(&session);
            return;
        }
        self.advance_high_water_locked(session, request_id);
        if let Some(rec) = self.unsettled_sessions.get_mut(&session) {
            rec.clear_resolved_id(request_id.0);
            if !rec.has_unresolved_ids() {
                self.unsettled_sessions.remove(&session);
            }
        }
    }

    /// Marks `request_id` as consumed by an unresolved post-dispatch failure (indeterminate spend
    /// or cancellation without a durable commit), advancing the high-water mark so automatic
    /// allocation cannot reuse it AND recording `(session, request_id)` in bounded per-session
    /// unsettled tracking so explicit retries with no durable episode fail closed until reconciled
    /// or retired.
    pub fn mark_unsettled_used(
        &mut self,
        session: SessionId,
        request_id: RequestId,
    ) -> Result<(), AutopilotError> {
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        if self
            .retired_unsettled_floor
            .is_some_and(|floor| session.0 <= floor.0)
        {
            self.release_unused_single(session, request_id);
            self.next_available.remove(&session);
            self.unsettled_sessions.remove(&session);
            return Ok(());
        }
        self.advance_high_water_locked(session, request_id);
        self.unsettled_sessions
            .entry(session)
            .or_default()
            .record_unresolved_id(request_id.0);
        Ok(())
    }

    /// Marks `request_id` as already used by an external writer in `session`, advancing the next
    /// available ID past it.
    ///
    /// Rejects ALL external writes while `session` holds an active reservation so no external
    /// writer can claim a future reserved ID or advance `loup`'s dedup floor past an active run.
    pub fn mark_used(
        &mut self,
        session: SessionId,
        request_id: RequestId,
    ) -> Result<(), AutopilotError> {
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        self.sync_durable_high_water(session, request_id);
        Ok(())
    }

    /// Reserves the next strictly fresh exclusive range of `count` request IDs for `session`,
    /// bound to `run_start_offset`.
    ///
    /// Fails with [`AutopilotError::SessionReservationActive`] if another run still holds an
    /// active reservation for `session` in this partition.
    pub fn reserve_fresh(
        &mut self,
        session: SessionId,
        count: u32,
        run_start_offset: Offset,
    ) -> Result<RequestIdReservation, AutopilotError> {
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        let first = self.next_available(session)?;
        self.reserve_at(session, first, count, run_start_offset)
    }

    /// Reserves `[first_request_id, first_request_id + count)` exclusively for `session` iff
    /// `session` has no active reservation and `first_request_id` is strictly at or above the
    /// session's monotonic high-water mark.
    pub fn reserve_at(
        &mut self,
        session: SessionId,
        first_request_id: RequestId,
        count: u32,
        run_start_offset: Offset,
    ) -> Result<RequestIdReservation, AutopilotError> {
        if count == 0 {
            return Err(AutopilotError::InvalidConfig);
        }
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        let min_avail = self.next_available(session)?.0;
        if first_request_id.0 < min_avail {
            return Err(AutopilotError::RequestIdOverlap {
                session,
                requested: first_request_id,
                min_available: RequestId(min_avail),
            });
        }
        let Some(last) = first_request_id.0.checked_add(u64::from(count - 1)) else {
            return Err(AutopilotError::InvalidConfig);
        };
        let prior = self.next_available.get(&session).copied();
        let reservation_id = self.next_reservation_id;
        self.next_reservation_id = self.next_reservation_id.wrapping_add(1).max(1);
        self.next_available.insert(session, last.checked_add(1));
        self.active_sessions.insert(
            session,
            ActiveSessionLock::Committed {
                id: reservation_id,
                prior,
                synced_floor: None,
            },
        );
        Ok(RequestIdReservation {
            allocator_id: self.allocator_id,
            reservation_id,
            partition: self.partition,
            session,
            first_request_id,
            count,
            run_start_offset,
        })
    }

    /// Atomically reserves `[first_request_id, first_request_id + config.max_turns)` and constructs
    /// an [`AutopilotKernel`], automatically releasing the reservation if constructor validation fails.
    #[allow(clippy::too_many_arguments)]
    pub fn start_kernel(
        &mut self,
        config: AutopilotConfig,
        session: SessionId,
        first_request_id: RequestId,
        run_start_offset: Offset,
        lease: LeaseToken,
        goal: impl Into<String>,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<AutopilotKernel, AutopilotError> {
        let reservation = self.reserve_at(
            session,
            first_request_id,
            config.max_turns,
            run_start_offset,
        )?;
        match AutopilotKernel::try_new(config, reservation, lease, goal, route_hint, task_group) {
            Ok(kernel) => Ok(kernel),
            Err((err, unused)) => {
                let _ = self.release_unused(unused);
                Err(err)
            }
        }
    }

    /// Releases the exclusive session reservation held by a terminal, billing-settled
    /// [`AutopilotKernel`] (`kernel.is_terminal() && kernel.is_billing_settled()`), unlocking
    /// `kernel.session()` for subsequent serialized runs.
    ///
    /// Refuses while `kernel` is non-terminal, still carries pending estimated or indeterminate
    /// billing, or belongs to a different allocator incarnation/partition/reservation.
    pub fn release_kernel(&mut self, kernel: &AutopilotKernel) -> Result<(), AutopilotError> {
        self.release_settled(kernel, kernel.had_dispatch_or_append())
    }

    /// Releases a terminal, billing-settled kernel. Its request ids return to the session unless
    /// `keep_request_ids`.
    fn release_settled(
        &mut self,
        kernel: &AutopilotKernel,
        keep_request_ids: bool,
    ) -> Result<(), AutopilotError> {
        if kernel.allocator_id != self.allocator_id
            || kernel.partition != self.partition
            || !kernel.is_terminal()
            || !kernel.is_billing_settled()
        {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: kernel.session,
            });
        }
        match self.active_sessions.get(&kernel.session).copied() {
            Some(ActiveSessionLock::Committed {
                id: active_id,
                prior,
                synced_floor,
            }) if active_id == kernel.reservation_id => {
                self.active_sessions.remove(&kernel.session);
                // Reclaim reservations proven to have had zero provider dispatches and zero
                // durable appends while preserving any pre-existing or recovered durable floor.
                if !keep_request_ids {
                    if self
                        .retired_unsettled_floor
                        .is_some_and(|floor| kernel.session.0 <= floor.0)
                    {
                        self.next_available.remove(&kernel.session);
                        self.unsettled_sessions.remove(&kernel.session);
                    } else {
                        match max_next_available(prior, synced_floor) {
                            Some(restored) => {
                                self.next_available.insert(kernel.session, restored);
                            }
                            None => {
                                self.next_available.remove(&kernel.session);
                            }
                        }
                    }
                } else if self
                    .retired_unsettled_floor
                    .is_some_and(|floor| kernel.session.0 <= floor.0)
                {
                    self.next_available.remove(&kernel.session);
                    self.unsettled_sessions.remove(&kernel.session);
                } else if synced_floor.is_none() && prior.is_none() {
                    // Track non-durable autopilot coordinates that executed a billable dispatch
                    // without producing any durable log append so repeated post-dispatch pre-append
                    // failures stay bounded by the shared unsettled-session admission limit.
                    self.unsettled_sessions.entry(kernel.session).or_default();
                }
                Ok(())
            }
            _ => Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: kernel.session,
            }),
        }
    }

    /// Releases an unconsumed [`RequestIdReservation`] minted by THIS allocator instance.
    pub fn release_unused(
        &mut self,
        reservation: RequestIdReservation,
    ) -> Result<(), AutopilotError> {
        if reservation.allocator_id != self.allocator_id || reservation.partition != self.partition
        {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: reservation.session,
            });
        }
        match self.active_sessions.get(&reservation.session).copied() {
            Some(ActiveSessionLock::Committed { id: active_id, .. })
                if active_id == reservation.reservation_id =>
            {
                self.active_sessions.remove(&reservation.session);
                self.prune_if_retired_and_idle(reservation.session);
                Ok(())
            }
            _ => Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: reservation.session,
            }),
        }
    }

    /// Provisionally locks `session` for an upcoming fresh autopilot range WITHOUT advancing
    /// `next_available` until [`Self::commit_provisional_reservation`] runs after durable lease
    /// installation succeeds.
    pub fn reserve_provisional_fresh(
        &mut self,
        session: SessionId,
        count: u32,
        run_start_offset: Offset,
    ) -> Result<ProvisionalAutopilotReservation, AutopilotError> {
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        let first = self.next_available(session)?;
        self.reserve_provisional_at(session, first, count, run_start_offset)
    }

    /// Provisionally locks `session` for `[first_request_id, first_request_id + count)` WITHOUT
    /// advancing `next_available` until [`Self::commit_provisional_reservation`] runs after
    /// durable lease installation succeeds.
    ///
    /// If admission fails or is cancelled during lease installation, calling
    /// [`Self::cancel_provisional_reservation`] unlocks `session` without creating permanent
    /// allocator entries or exhausting `u64::MAX`.
    pub fn reserve_provisional_at(
        &mut self,
        session: SessionId,
        first_request_id: RequestId,
        count: u32,
        run_start_offset: Offset,
    ) -> Result<ProvisionalAutopilotReservation, AutopilotError> {
        if count == 0 {
            return Err(AutopilotError::InvalidConfig);
        }
        if self.active_sessions.contains_key(&session) {
            return Err(AutopilotError::SessionReservationActive {
                partition: self.partition,
                session,
            });
        }
        let min_avail = self.next_available(session)?.0;
        if first_request_id.0 < min_avail {
            return Err(AutopilotError::RequestIdOverlap {
                session,
                requested: first_request_id,
                min_available: RequestId(min_avail),
            });
        }
        if first_request_id
            .0
            .checked_add(u64::from(count - 1))
            .is_none()
        {
            return Err(AutopilotError::InvalidConfig);
        }
        let reservation_id = self.next_reservation_id;
        self.next_reservation_id = self.next_reservation_id.wrapping_add(1).max(1);
        self.active_sessions
            .insert(session, ActiveSessionLock::Provisional(reservation_id));
        Ok(ProvisionalAutopilotReservation {
            allocator_id: self.allocator_id,
            reservation_id,
            partition: self.partition,
            session,
            first_request_id,
            count,
            run_start_offset,
        })
    }

    /// Returns `true` when `provisional` was minted by this exact allocator for this partition
    /// and still matches the active provisional lock on its session.
    pub fn owns_provisional_reservation(
        &self,
        provisional: &ProvisionalAutopilotReservation,
    ) -> bool {
        provisional.allocator_id == self.allocator_id
            && provisional.partition == self.partition
            && self.active_sessions.get(&provisional.session).copied()
                == Some(ActiveSessionLock::Provisional(provisional.reservation_id))
    }

    /// Promotes a [`ProvisionalAutopilotReservation`] into a committed [`RequestIdReservation`]
    /// after durable lease installation succeeds, re-validating monotonicity against any newer
    /// authoritative recovery floor before advancing `next_available` and minting a distinct
    /// committed lock phase.
    ///
    /// On allocator or partition ownership mismatch, returns `Err((err, Some(provisional)))` so
    /// the caller retains the linear token and can still release or commit it on its true owner.
    pub fn commit_provisional_reservation(
        &mut self,
        provisional: ProvisionalAutopilotReservation,
    ) -> Result<RequestIdReservation, (AutopilotError, Option<ProvisionalAutopilotReservation>)>
    {
        if !self.owns_provisional_reservation(&provisional) {
            let err = AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: provisional.session,
            };
            let foreign = provisional.allocator_id != self.allocator_id
                || provisional.partition != self.partition;
            return Err((err, foreign.then_some(provisional)));
        }
        let min_avail = match self.next_available(provisional.session) {
            Ok(avail) => avail.0,
            Err(err) => {
                self.active_sessions.remove(&provisional.session);
                self.prune_if_retired_and_idle(provisional.session);
                return Err((err, None));
            }
        };
        if provisional.first_request_id.0 < min_avail {
            self.active_sessions.remove(&provisional.session);
            self.prune_if_retired_and_idle(provisional.session);
            return Err((
                AutopilotError::RequestIdOverlap {
                    session: provisional.session,
                    requested: provisional.first_request_id,
                    min_available: RequestId(min_avail),
                },
                None,
            ));
        }
        let Some(last) = provisional
            .first_request_id
            .0
            .checked_add(u64::from(provisional.count - 1))
        else {
            self.active_sessions.remove(&provisional.session);
            self.prune_if_retired_and_idle(provisional.session);
            return Err((AutopilotError::InvalidConfig, None));
        };
        let prior = self.next_available.get(&provisional.session).copied();
        let committed_id = self.next_reservation_id;
        self.next_reservation_id = self.next_reservation_id.wrapping_add(1).max(1);
        self.next_available
            .insert(provisional.session, last.checked_add(1));
        self.active_sessions.insert(
            provisional.session,
            ActiveSessionLock::Committed {
                id: committed_id,
                prior,
                synced_floor: None,
            },
        );
        Ok(RequestIdReservation {
            allocator_id: provisional.allocator_id,
            reservation_id: committed_id,
            partition: provisional.partition,
            session: provisional.session,
            first_request_id: provisional.first_request_id,
            count: provisional.count,
            run_start_offset: provisional.run_start_offset,
        })
    }

    /// Cancels a [`ProvisionalAutopilotReservation`] when durable lease installation fails or is
    /// aborted, releasing `active_sessions` without modifying `next_available`.
    ///
    /// On allocator, partition, or lock-phase mismatch, returns `Err((err, provisional))` without
    /// destroying the caller's token so its true owner can still cancel it.
    pub fn cancel_provisional_reservation(
        &mut self,
        provisional: ProvisionalAutopilotReservation,
    ) -> Result<(), (AutopilotError, ProvisionalAutopilotReservation)> {
        if self.owns_provisional_reservation(&provisional) {
            self.active_sessions.remove(&provisional.session);
            self.prune_if_retired_and_idle(provisional.session);
            Ok(())
        } else {
            let err = AutopilotError::SessionReservationActive {
                partition: self.partition,
                session: provisional.session,
            };
            Err((err, provisional))
        }
    }
}

/// Linear uncommitted exclusive session lock held while durable lease installation is in flight.
///
/// Intentionally does not implement `Clone`: ownership moves either into
/// [`SessionRequestAllocator::commit_provisional_reservation`] (transitioning to a distinct
/// committed lock ID) or into [`SessionRequestAllocator::cancel_provisional_reservation`].
#[derive(Debug, Eq, PartialEq)]
pub struct ProvisionalAutopilotReservation {
    allocator_id: u64,
    reservation_id: u64,
    partition: PartitionId,
    session: SessionId,
    first_request_id: RequestId,
    count: u32,
    run_start_offset: Offset,
}

/// Explicit state machine phase of an [`AutopilotKernel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutopilotState {
    /// Ready to emit the next turn request.
    Ready,
    /// Dispatched turn `turn` in `partition` with idempotency key `request_id` and awaiting its
    /// [`EpisodeRecord`].
    AwaitingTurn {
        /// Partition bound to this autopilot turn.
        partition: PartitionId,
        /// Active turn counter.
        turn: TurnId,
        /// Exact idempotency request identifier bound to this turn.
        request_id: RequestId,
    },
    /// Cancellation requested while turn `(partition, turn, request_id)` was still in flight;
    /// retains the slot until the gateway settles the episode or failure spend before finalizing
    /// `Halted(Cancelled)`.
    Cancelling {
        /// Partition bound to the cancelling turn.
        partition: PartitionId,
        /// Active turn counter awaiting final settlement.
        turn: TurnId,
        /// Exact idempotency request identifier bound to the cancelling turn.
        request_id: RequestId,
    },
    /// Execution paused while at least one settled attempt still carries [`SpendBasis::Estimated`]
    /// spend whose measured reconciliation can change remaining budgets or breach ceilings.
    ///
    /// - When `candidate_episode` is `Some(id)`, a passing episode was observed and finalizes to
    ///   [`Self::Completed`] or [`Self::Halted`] once [`AutopilotKernel::reconcile_spend`] settles
    ///   every pending attempt.
    /// - When `candidate_episode` is `None`, the next retry turn is deferred until every pending
    ///   attempt reconciles to measured spend, then transitions to [`Self::Ready`] or [`Self::Halted`].
    /// - When `cancelled` is `true`, operator cancellation was recorded and finalizes to
    ///   [`Self::Halted`]`(`[`HaltReason::Cancelled`]`)` once all pending attempts reconcile.
    AwaitingBillingSettlement {
        /// Passing candidate episode pending measured spend confirmation, or `None` for a deferred retry.
        candidate_episode: Option<EpisodeId>,
        /// Number of settled attempts still awaiting measured billing reconciliation.
        pending_attempts: usize,
        /// Whether operator cancellation was requested while billing settlement was pending.
        cancelled: bool,
    },
    /// Completed cleanly after all verifiers passed and all spend was confirmed within ceilings.
    Completed {
        /// Passing terminal episode identifier.
        final_episode: EpisodeId,
    },
    /// Halted safely under a typed [`HaltReason`].
    Halted(HaltReason),
}

/// Outcome classification for a failed turn dispatch that produced no [`EpisodeRecord`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchFailure {
    /// Confirmed zero-spend failure before any billable upstream call (for example routing refusal).
    NoSpend {
        /// Whether a bounded retry is permitted within turn and consecutive-failure ceilings.
        retryable: bool,
    },
    /// Confirmed zero-spend refusal because no candidate route had positive output headroom under
    /// its verified prompt token bound and `remaining_token_budget`.
    TokenBudgetExhausted,
    /// Upstream attempt failed with known measured or conservatively estimated/reserved usage.
    AccountedSpend {
        /// Tokens consumed or reserved by the failed attempt.
        tokens: u64,
        /// Micro-USD cost consumed or reserved by the failed attempt.
        cost_micro_usd: u64,
        /// Whether `(tokens, cost_micro_usd)` are provider-measured or a conservative estimate/reservation.
        basis: SpendBasis,
        /// Whether a bounded retry is permitted if remaining budgets allow.
        retryable: bool,
    },
    /// Upstream timed out or aborted with unknown billable spend; always halts immediately so
    /// repeated unmeasured timeouts cannot exceed cumulative ceilings.
    IndeterminateSpend,
}

/// Typed refusal reasons returned by [`AutopilotKernel::select_turn_route`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TurnRouteError {
    /// Request contained zero messages.
    EmptyMessages,
    /// Request asked for `max_output_tokens == 0`.
    ZeroOutputTokens,
    /// Matching enabled routes existed, but none had a verified prompt token upper bound.
    MissingTokenBound,
    /// Bounded routes fit their own context limits, but every bounded route exhausted
    /// `remaining_token_budget` (leaving zero positive output tokens).
    TokenBudgetExhausted,
    /// No enabled route satisfied hint, context, weight, and cost constraints.
    NoEligibleRoute,
}

impl fmt::Display for TurnRouteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyMessages => f.write_str("chat request must contain at least one message"),
            Self::ZeroOutputTokens => f.write_str("max_output_tokens must be >= 1"),
            Self::MissingTokenBound => f.write_str(
                "no matching enabled route provided a verified prompt token upper bound",
            ),
            Self::TokenBudgetExhausted => f.write_str(
                "remaining cumulative token budget leaves no positive output tokens for any bounded route",
            ),
            Self::NoEligibleRoute => f.write_str(
                "no enabled model route satisfies request hint, context, and cost bounds",
            ),
        }
    }
}

impl core::error::Error for TurnRouteError {}

/// Verified conservative token and cost reservation minted by [`AutopilotKernel::select_turn_route`]
/// or [`AutopilotKernel::reserve_turn_route`].
///
/// Binds the exact partition, session, request ID, policy version, route ID, and dispatched
/// request fingerprint so reservations cannot be swapped across partitions, routes, or policies,
/// and ensures [`SpendBasis::Estimated`] settlement holds the full verified worst-case token and
/// cost ceiling against cumulative budgets until provider-measured reconciliation arrives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnSpendReservation {
    partition: PartitionId,
    session: SessionId,
    request_id: RequestId,
    policy_version: PolicyVersion,
    route_id: ValidatedName,
    verified_prompt_bound: u64,
    max_output_tokens: u32,
    request_fingerprint: u64,
    stamped_request_fingerprint: u64,
    max_tokens: u64,
    max_cost_micro_usd: u64,
}

impl TurnSpendReservation {
    /// Partition bound to this verified turn reservation.
    pub const fn partition(&self) -> PartitionId {
        self.partition
    }

    /// Session bound to this verified turn reservation.
    pub const fn session(&self) -> SessionId {
        self.session
    }

    /// Idempotency request identifier bound to this verified turn reservation.
    pub const fn request_id(&self) -> RequestId {
        self.request_id
    }

    /// Policy version evaluated when minting this reservation.
    pub const fn policy_version(&self) -> PolicyVersion {
        self.policy_version
    }

    /// Selected route identifier bound to this reservation.
    pub fn route_id(&self) -> &ValidatedName {
        &self.route_id
    }

    /// Verified conservative upper bound on prompt + completion tokens (`verified_prompt_bound + max_output_tokens`).
    pub const fn max_tokens(&self) -> u64 {
        self.max_tokens
    }

    /// Verified conservative upper bound on micro-USD cost for this turn.
    pub const fn max_cost_micro_usd(&self) -> u64 {
        self.max_cost_micro_usd
    }

    /// Returns `true` iff `request` matches the exact stamped request (including verified prompt
    /// token upper bound and feasible output cap) minted with this reservation.
    pub fn matches_stamped_request(&self, request: &ChatRequest) -> bool {
        request.session == self.session
            && request.request_id == self.request_id
            && request.prompt_tokens_upper_bound == Some(self.verified_prompt_bound)
            && request.max_output_tokens == self.max_output_tokens
            && request_fingerprint(request) == self.stamped_request_fingerprint
    }
}

/// Single-attempt route and verified token/cost reservation chosen for one autopilot turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnRouteSelection {
    /// Policy version evaluated during route selection.
    pub policy_version: PolicyVersion,
    /// Single selected upstream route target (one billable attempt only).
    pub target: RouteTarget,
    /// Verified prompt token upper bound returned for `target`.
    pub verified_prompt_bound: u64,
    /// Exact route-specific feasible output-token cap satisfying `remaining_token_budget`,
    /// `target.max_context_tokens`, and `request.max_output_tokens`.
    pub max_output_tokens: u32,
    /// Worst-case micro-USD cost for `(verified_prompt_bound, max_output_tokens)`.
    pub estimated_cost_micro_usd: u64,
    /// Ordered route IDs of all enabled candidates that passed eligibility filtering for this turn.
    pub eligible_routes: Vec<ValidatedName>,
    /// Concrete request stamped with `(verified_prompt_bound, max_output_tokens)` ready for
    /// single-attempt provider dispatch.
    pub request: ChatRequest,
    reservation: TurnSpendReservation,
}

impl TurnRouteSelection {
    /// Verified conservative token and cost reservation to bind via
    /// [`AutopilotKernel::bind_turn_reservation`] before settling estimated spend.
    pub fn spend_reservation(&self) -> TurnSpendReservation {
        self.reservation.clone()
    }
}

/// Pure command emitted by [`AutopilotKernel`] for the outer gateway to execute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AutopilotCommand {
    /// Dispatch at most ONE billable upstream model attempt through `lupum`'s pipeline under `lease`.
    ///
    /// `request.prompt_tokens_upper_bound` is intentionally `None` so callers select a single
    /// candidate via [`AutopilotKernel::select_turn_route`], which evaluates each route's verified
    /// prompt bound together with its route-specific feasible output cap and worst-case cost
    /// against `remaining_token_budget`. Callers must execute at most ONE billable provider
    /// attempt and settle any failure through [`AutopilotKernel::observe_dispatch_failure`]
    /// before authorizing another attempt.
    DispatchTurn {
        /// Partition bound to this autopilot turn.
        partition: PartitionId,
        /// Turn identifier.
        turn: TurnId,
        /// Exact verified lease token that the gateway must present and recheck before executing.
        lease: LeaseToken,
        /// Remaining cumulative token allowance (`max_total_tokens - total_tokens`) for this turn.
        remaining_token_budget: u64,
        /// Request envelope to route via [`AutopilotKernel::select_turn_route`] and execute once.
        request: ChatRequest,
    },
    /// Cancellation has been recorded while `(partition, session, request_id)` is still in flight;
    /// the gateway must abort or await the in-flight attempt and settle its outcome via
    /// [`AutopilotKernel::observe_episode`] or [`AutopilotKernel::observe_dispatch_failure`] to
    /// receive the final terminal [`Self::Halt`].
    CancelPending {
        /// Partition owning the active in-flight attempt.
        partition: PartitionId,
        /// Session owning the active in-flight attempt.
        session: SessionId,
        /// Active in-flight request identifier that must settle before teardown.
        request_id: RequestId,
    },
    /// Turn execution paused in [`AutopilotState::AwaitingBillingSettlement`] until all pending
    /// [`SpendBasis::Estimated`] attempts reconcile via [`AutopilotKernel::reconcile_spend`].
    BillingSettlementPending {
        /// Passing candidate episode awaiting billing confirmation, or `None` when a retry is deferred.
        candidate_episode: Option<EpisodeId>,
        /// Total turns executed.
        turns_executed: u32,
        /// Number of settled attempts still awaiting measured billing reconciliation.
        pending_attempts: usize,
    },
    /// Operator cancellation was recorded while in [`AutopilotState::AwaitingBillingSettlement`];
    /// callers must reconcile all `pending_attempts` via [`AutopilotKernel::reconcile_spend`] to
    /// finalize [`AutopilotState::Halted`]`(`[`HaltReason::Cancelled`]`)`.
    BillingCancelPending {
        /// Partition owning the pending billing attempts.
        partition: PartitionId,
        /// Session owning the pending billing attempts.
        session: SessionId,
        /// Number of settled attempts still awaiting measured billing reconciliation.
        pending_attempts: usize,
    },
    /// Autopilot finished with a verified passing episode and confirmed within-budget spend.
    Finish {
        /// Passing terminal episode identifier.
        episode_id: EpisodeId,
        /// Total turns executed.
        turns_executed: u32,
    },
    /// Autopilot halted safely without issuing further side effects.
    Halt {
        /// Concrete halt reason.
        reason: HaltReason,
        /// Total turns executed prior to halting.
        turns_executed: u32,
    },
}

/// Typed errors returned when callers violate the [`AutopilotKernel`] protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutopilotError {
    /// Configuration violated required non-zero bounds or request-ID range limits.
    InvalidConfig,
    /// Initial goal prompt was empty.
    EmptyGoal,
    /// Bound lease belongs to a different session than this autopilot kernel.
    LeaseHolderMismatch {
        /// Session owned by this autopilot kernel.
        expected: SessionId,
        /// Session carried by the presented lease token.
        actual: SessionId,
    },
    /// Attempted to replace a lease with an older `(epoch, generation)` token or conflicting metadata.
    LeaseDowngrade,
    /// Monotonic tick sample regressed behind a previously observed tick.
    TickRegression {
        /// Earlier tick sample presented by the caller.
        observed: Tick,
        /// Greatest monotonic tick already observed by this autopilot kernel.
        high_water: Tick,
    },
    /// Caller attempted to start a turn while not in [`AutopilotState::Ready`].
    NotReady(AutopilotState),
    /// Caller delivered an episode when no turn was awaiting completion.
    NotAwaitingTurn(AutopilotState),
    /// Delivered episode did not match the active `(partition, session, request_id)` turn.
    EpisodeMismatch {
        /// Expected partition identifier.
        expected_partition: PartitionId,
        /// Observed partition identifier on the episode or failure.
        observed_partition: PartitionId,
        /// Expected session identifier.
        expected_session: SessionId,
        /// Observed session identifier on the episode.
        observed_session: SessionId,
        /// Expected request identifier for the in-flight turn.
        expected_request_id: RequestId,
        /// Observed request identifier on the episode.
        observed_request_id: RequestId,
    },
    /// Turn spend reservation did not match the active partition/request, was already bound, or
    /// exceeded remaining cumulative budgets.
    InvalidTurnReservation,
    /// Settled episode's `(policy_version, route_id)` did not match the active bound turn reservation.
    EpisodeRouteMismatch,
    /// Route selection for the active turn failed under [`TurnRouteError`].
    TurnRoute(TurnRouteError),
    /// Requested starting request ID overlapped an already-reserved or committed ID in `session`.
    RequestIdOverlap {
        /// Session whose request-ID space overlapped.
        session: SessionId,
        /// Starting request ID requested by the caller.
        requested: RequestId,
        /// Minimum unused request ID available for `session`.
        min_available: RequestId,
    },
    /// Another active autopilot reservation already owns `(partition, session)`'s monotonic
    /// deduplication sequence, or release was attempted before termination.
    SessionReservationActive {
        /// Partition owning the active session reservation.
        partition: PartitionId,
        /// Session whose reservation is still active.
        session: SessionId,
    },
    /// Session exhausted the `u64` request-ID space.
    RequestIdExhausted {
        /// Exhausted session identifier.
        session: SessionId,
    },
    /// Session identifier is at or below the allocator's monotonic retired floor and cannot be reused.
    SessionRetired {
        /// Rejected session identifier.
        session: SessionId,
        /// Monotonic retired session floor.
        max_retired_session: SessionId,
    },
    /// Reservation capacity did not match `config.max_turns`.
    ReservationSizeMismatch {
        /// Reserved request-ID count.
        reserved: u32,
        /// Configured `max_turns`.
        required: u32,
    },
    /// Delivered episode committed before this run/turn's freshness offset (stale dedup replay).
    StaleEpisodeReplay {
        /// Durable log offset of the replayed episode.
        episode_offset: Offset,
        /// Minimum log offset permitted for this turn.
        min_expected_offset: Offset,
    },
    /// Caller attempted to reconcile spend when no matching estimated or unresolved attempt existed.
    NoReconcilableSpend {
        /// Partition identifier supplied to reconciliation.
        partition: PartitionId,
        /// Session identifier supplied to reconciliation.
        session: SessionId,
        /// Request identifier supplied to reconciliation.
        request_id: RequestId,
    },
    /// Attempted to mutate or cancel an autopilot that has already reached a terminal state.
    AlreadyTerminal(AutopilotState),
}

impl fmt::Display for AutopilotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig => f.write_str(
                "autopilot config requires non-zero turns, token budget, failure threshold, and valid request range",
            ),
            Self::EmptyGoal => f.write_str("autopilot goal must not be empty"),
            Self::LeaseHolderMismatch { expected, actual } => write!(
                f,
                "lease holder mismatch: kernel owns {expected}, lease belongs to {actual}"
            ),
            Self::LeaseDowngrade => {
                f.write_str("cannot downgrade autopilot lease to an older epoch or generation")
            }
            Self::TickRegression {
                observed,
                high_water,
            } => write!(
                f,
                "monotonic tick regressed: observed {observed} < high_water {high_water}"
            ),
            Self::NotReady(state) => write!(f, "autopilot is not ready (state: {state:?})"),
            Self::NotAwaitingTurn(state) => {
                write!(f, "autopilot is not awaiting a turn (state: {state:?})")
            }
            Self::EpisodeMismatch {
                expected_partition,
                observed_partition,
                expected_session,
                observed_session,
                expected_request_id,
                observed_request_id,
            } => write!(
                f,
                "episode mismatch: expected ({expected_partition}, {expected_session}, {expected_request_id}), got ({observed_partition}, {observed_session}, {observed_request_id})"
            ),
            Self::InvalidTurnReservation => f.write_str(
                "turn spend reservation does not match active partition/request, was already bound, or exceeds remaining budget",
            ),
            Self::EpisodeRouteMismatch => f.write_str(
                "settled episode policy_version or route_id does not match the bound turn reservation",
            ),
            Self::TurnRoute(err) => err.fmt(f),
            Self::RequestIdOverlap {
                session,
                requested,
                min_available,
            } => write!(
                f,
                "request id {requested} overlaps reserved/used range for {session}; next fresh id is {min_available}"
            ),
            Self::SessionReservationActive { partition, session } => write!(
                f,
                "active request-id reservation already owns ({partition}, {session}) until released on termination"
            ),
            Self::RequestIdExhausted { session } => {
                write!(f, "request id space exhausted for {session}")
            }
            Self::SessionRetired {
                session,
                max_retired_session,
            } => write!(
                f,
                "session {session} is at or below retired allocator floor {max_retired_session} and cannot be reused"
            ),
            Self::ReservationSizeMismatch { reserved, required } => write!(
                f,
                "request reservation count {reserved} does not match config.max_turns {required}"
            ),
            Self::StaleEpisodeReplay {
                episode_offset,
                min_expected_offset,
            } => write!(
                f,
                "stale episode replay at offset {episode_offset}; expected offset >= {min_expected_offset}"
            ),
            Self::NoReconcilableSpend {
                partition,
                session,
                request_id,
            } => {
                write!(
                    f,
                    "no estimated or unresolved billable attempt matches ({partition}, {session}, {request_id})"
                )
            }
            Self::AlreadyTerminal(state) => {
                write!(f, "autopilot already terminated in state {state:?}")
            }
        }
    }
}

impl core::error::Error for AutopilotError {}

/// Deterministic closed-loop autopilot controller.
///
/// Intentionally non-`Clone` so a lease-bound autopilot session and work meter cannot be duplicated.
#[derive(Debug)]
pub struct AutopilotKernel {
    config: AutopilotConfig,
    allocator_id: u64,
    reservation_id: u64,
    partition: PartitionId,
    session: SessionId,
    next_request_id: RequestId,
    min_episode_offset: Offset,
    lease: LeaseToken,
    high_water_tick: Tick,
    route_hint: Option<ValidatedName>,
    task_group: Option<ValidatedName>,
    history: Vec<ModelMessage>,
    state: AutopilotState,
    turns_executed: u32,
    consecutive_failures: u32,
    measured_tokens: u128,
    measured_cost_micro_usd: u128,
    measured_overflowed: bool,
    total_tokens: u128,
    total_cost_micro_usd: u128,
    spend_overflowed: bool,
    active_turn_request: Option<(u64, ChatRequest)>,
    active_turn_request_fingerprint: Option<u64>,
    active_turn_reservation: Option<TurnSpendReservation>,
    estimated_attempts: BTreeMap<RequestId, (u128, u128)>,
    unresolved_spend_request: Option<RequestId>,
    meter: WorkMeter,
    seen_failure_fingerprints: BTreeSet<u64>,
    episode_ids: Vec<EpisodeId>,
    any_dispatch_or_append: bool,
}

/// Maximum representable provider-measured token count for a single attempt
/// (`u128::from(u64::MAX) + u128::from(u64::MAX)`, the sum of two `u64` usage counters).
pub const MAX_ATTEMPT_MEASURED_TOKENS: u128 = (u64::MAX as u128) * 2;

impl AutopilotKernel {
    /// Initializes a new autopilot loop bound to `reservation` and `lease`, returning the unused
    /// `reservation` alongside the [`AutopilotError`] if setup validation fails so callers can
    /// release it via [`SessionRequestAllocator::release_unused`] without wedging the session.
    pub fn try_new(
        config: AutopilotConfig,
        reservation: RequestIdReservation,
        lease: LeaseToken,
        goal: impl Into<String>,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<Self, (AutopilotError, RequestIdReservation)> {
        let allocator_id = reservation.allocator_id;
        let reservation_id = reservation.reservation_id;
        let partition = reservation.partition;
        let session = reservation.session;
        let first_request_id = reservation.first_request_id;
        if config.max_turns == 0
            || config.max_total_tokens == 0
            || config.max_consecutive_failures == 0
            || config.max_output_tokens_per_turn == 0
            || first_request_id
                .0
                .checked_add(u64::from(config.max_turns - 1))
                .is_none()
        {
            return Err((AutopilotError::InvalidConfig, reservation));
        }
        if reservation.count != config.max_turns {
            return Err((
                AutopilotError::ReservationSizeMismatch {
                    reserved: reservation.count,
                    required: config.max_turns,
                },
                reservation,
            ));
        }
        if lease.holder != session {
            return Err((
                AutopilotError::LeaseHolderMismatch {
                    expected: session,
                    actual: lease.holder,
                },
                reservation,
            ));
        }
        let goal_text = goal.into();
        if goal_text.trim().is_empty() {
            return Err((AutopilotError::EmptyGoal, reservation));
        }
        let history = alloc::vec![
            ModelMessage::new(
                Role::System,
                "You are running inside a verified lupum/loopem autopilot session. Produce concise, verifiable outputs.",
            ),
            ModelMessage::new(Role::User, goal_text),
        ];
        Ok(Self {
            config,
            allocator_id,
            reservation_id,
            partition,
            session,
            next_request_id: first_request_id,
            min_episode_offset: reservation.run_start_offset,
            lease,
            high_water_tick: Tick(0),
            route_hint,
            task_group,
            history,
            state: AutopilotState::Ready,
            turns_executed: 0,
            consecutive_failures: 0,
            measured_tokens: 0,
            measured_cost_micro_usd: 0,
            measured_overflowed: false,
            total_tokens: 0,
            total_cost_micro_usd: 0,
            spend_overflowed: false,
            active_turn_request: None,
            active_turn_request_fingerprint: None,
            active_turn_reservation: None,
            estimated_attempts: BTreeMap::new(),
            unresolved_spend_request: None,
            meter: WorkMeter::new(config.work_budget),
            seen_failure_fingerprints: BTreeSet::new(),
            episode_ids: Vec::new(),
            any_dispatch_or_append: false,
        })
    }

    /// Returns `true` iff at least one turn reached provider dispatch or durable episode append.
    #[must_use]
    pub const fn had_dispatch_or_append(&self) -> bool {
        self.any_dispatch_or_append
    }

    /// Convenience constructor forwarding to [`Self::try_new`]; prefer [`Self::try_new`] or
    /// [`SessionRequestAllocator::start_kernel`] when retaining a shared allocator across errors.
    pub fn new(
        config: AutopilotConfig,
        reservation: RequestIdReservation,
        lease: LeaseToken,
        goal: impl Into<String>,
        route_hint: Option<ValidatedName>,
        task_group: Option<ValidatedName>,
    ) -> Result<Self, AutopilotError> {
        Self::try_new(config, reservation, lease, goal, route_hint, task_group)
            .map_err(|(err, _)| err)
    }

    /// Partition bound to this autopilot run.
    pub const fn partition(&self) -> PartitionId {
        self.partition
    }

    /// Session bound to this autopilot run.
    pub const fn session(&self) -> SessionId {
        self.session
    }

    /// Returns `true` iff this autopilot run has reached a terminal state (`Completed` or `Halted`)
    /// with no in-flight turns remaining. Inspect [`Self::is_billing_settled`] to confirm all
    /// estimated and indeterminate billing has also reconciled before teardown.
    pub const fn is_terminal(&self) -> bool {
        matches!(
            self.state,
            AutopilotState::Completed { .. } | AutopilotState::Halted(_)
        )
    }

    /// Returns `true` iff no estimated or indeterminate billable attempts remain unreconciled.
    pub fn is_billing_settled(&self) -> bool {
        self.estimated_attempts.is_empty() && self.unresolved_spend_request.is_none()
    }

    /// Current autopilot state.
    pub const fn state(&self) -> AutopilotState {
        self.state
    }

    /// Total completed turns.
    pub const fn turns_executed(&self) -> u32 {
        self.turns_executed
    }

    /// Confirmed provider-measured cumulative token usage (`u128`), strictly excluding
    /// unsettled worst-case turn reservations or estimated attempts.
    pub const fn measured_tokens_exact(&self) -> u128 {
        self.measured_tokens
    }

    /// Confirmed provider-measured cumulative micro-USD cost (`u128`), strictly excluding
    /// unsettled worst-case turn reservations or estimated attempts.
    pub const fn measured_cost_micro_usd_exact(&self) -> u128 {
        self.measured_cost_micro_usd
    }

    /// Confirmed provider-measured cumulative token usage (saturated to `u64::MAX`),
    /// strictly excluding unsettled estimates or worst-case reservations.
    pub const fn measured_tokens(&self) -> u64 {
        if self.measured_tokens > u64::MAX as u128 {
            u64::MAX
        } else {
            self.measured_tokens as u64
        }
    }

    /// Confirmed provider-measured cumulative micro-USD cost (saturated to `u64::MAX`),
    /// strictly excluding unsettled estimates or worst-case reservations.
    pub const fn measured_cost_micro_usd(&self) -> u64 {
        if self.measured_cost_micro_usd > u64::MAX as u128 {
            u64::MAX
        } else {
            self.measured_cost_micro_usd as u64
        }
    }

    /// Exact accounted cumulative token usage (`u128`), including unsettled worst-case
    /// reservations/estimates while `!is_billing_settled()`. Equals [`Self::measured_tokens_exact`]
    /// once all billing is settled.
    pub const fn total_tokens_exact(&self) -> u128 {
        self.total_tokens
    }

    /// Exact accounted cumulative micro-USD cost (`u128`), including unsettled worst-case
    /// reservations/estimates while `!is_billing_settled()`. Equals
    /// [`Self::measured_cost_micro_usd_exact`] once all billing is settled.
    pub const fn total_cost_micro_usd_exact(&self) -> u128 {
        self.total_cost_micro_usd
    }

    /// Accounted cumulative token usage (saturated to `u64::MAX`), including unsettled
    /// worst-case reservations/estimates while `!is_billing_settled()`.
    ///
    /// Inspect [`Self::measured_tokens_exact`] for confirmed provider-measured spend only and
    /// [`Self::spend_status`] for full provenance.
    pub const fn total_tokens(&self) -> u64 {
        if self.total_tokens > u64::MAX as u128 {
            u64::MAX
        } else {
            self.total_tokens as u64
        }
    }

    /// Accounted cumulative micro-USD cost (saturated to `u64::MAX`), including unsettled
    /// worst-case reservations/estimates while `!is_billing_settled()`.
    ///
    /// Inspect [`Self::measured_cost_micro_usd_exact`] for confirmed provider-measured spend only
    /// and [`Self::spend_status`] for full provenance.
    pub const fn total_cost_micro_usd(&self) -> u64 {
        if self.total_cost_micro_usd > u64::MAX as u128 {
            u64::MAX
        } else {
            self.total_cost_micro_usd as u64
        }
    }

    /// Structured spend-accounting summary distinguishing exact provider-measured totals from
    /// estimated/reserved charges, unresolved indeterminate-spend attempts, and overflow.
    pub fn spend_status(&self) -> SpendStatus {
        if self.spend_overflowed {
            return SpendStatus::Overflowed;
        }
        if let Some(unresolved_request_id) = self.unresolved_spend_request {
            return SpendStatus::Unresolved {
                accounted_tokens: self.total_tokens,
                accounted_cost_micro_usd: self.total_cost_micro_usd,
                partition: self.partition,
                session: self.session,
                unresolved_request_id,
            };
        }
        if !self.estimated_attempts.is_empty() {
            return SpendStatus::Estimated {
                tokens: self.total_tokens,
                cost_micro_usd: self.total_cost_micro_usd,
                estimated_attempts: self.estimated_attempts.len(),
            };
        }
        SpendStatus::Measured {
            tokens: self.total_tokens,
            cost_micro_usd: self.total_cost_micro_usd,
        }
    }

    /// Partition, session, and request identifier of an unresolved indeterminate-spend attempt, if any.
    pub const fn unresolved_spend_attempt(&self) -> Option<(PartitionId, SessionId, RequestId)> {
        match self.unresolved_spend_request {
            Some(req_id) => Some((self.partition, self.session, req_id)),
            None => None,
        }
    }

    /// Returns `true` iff a billable attempt halted with indeterminate spend awaiting reconciliation.
    pub const fn has_unresolved_spend(&self) -> bool {
        self.unresolved_spend_request.is_some()
    }

    fn recompute_totals(&mut self) {
        if self.measured_overflowed {
            self.spend_overflowed = true;
            self.total_tokens = u128::MAX;
            self.total_cost_micro_usd = u128::MAX;
            return;
        }
        let mut tokens = self.measured_tokens;
        let mut cost = self.measured_cost_micro_usd;
        let mut overflow = false;
        for &(est_t, est_c) in self.estimated_attempts.values() {
            match tokens.checked_add(est_t) {
                Some(t) => tokens = t,
                None => {
                    tokens = u128::MAX;
                    overflow = true;
                }
            }
            match cost.checked_add(est_c) {
                Some(c) => cost = c,
                None => {
                    cost = u128::MAX;
                    overflow = true;
                }
            }
        }
        self.total_tokens = tokens;
        self.total_cost_micro_usd = cost;
        self.spend_overflowed = overflow;
    }

    fn record_measured_spend(&mut self, tokens: u128, cost_micro_usd: u128) {
        match self.measured_tokens.checked_add(tokens) {
            Some(t) => self.measured_tokens = t,
            None => {
                self.measured_tokens = u128::MAX;
                self.measured_overflowed = true;
            }
        }
        match self.measured_cost_micro_usd.checked_add(cost_micro_usd) {
            Some(c) => self.measured_cost_micro_usd = c,
            None => {
                self.measured_cost_micro_usd = u128::MAX;
                self.measured_overflowed = true;
            }
        }
        self.recompute_totals();
    }

    /// Reconciles late-arriving provider-measured usage (`measured_tokens: u128`, matching widened
    /// `prompt_tokens + completion_tokens`) for either an unresolved [`HaltReason::IndeterminateSpend`]
    /// attempt or a previously estimated/reserved attempt, validating `partition`, `session`, and
    /// `request_id`.
    ///
    /// Keeps [`AutopilotState::AwaitingBillingSettlement`] pending until EVERY estimated attempt is
    /// reconciled so intermediate estimates cannot produce order-dependent decisions, then decides
    /// `Completed`, `Ready`, or `Halted` from the exact final measured totals (or `Cancelled` when
    /// operator cancellation was recorded during billing settlement).
    pub fn reconcile_spend(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
    ) -> Result<AutopilotState, AutopilotError> {
        if partition != self.partition || session != self.session {
            return Err(AutopilotError::NoReconcilableSpend {
                partition,
                session,
                request_id,
            });
        }
        // Validate single-attempt bounds and cumulative addition BEFORE mutating or consuming
        // the pending attempt so an out-of-range reconciliation payload cannot fabricate
        // overflowed totals or prematurely settle and release the session.
        if measured_tokens > MAX_ATTEMPT_MEASURED_TOKENS
            || self.measured_tokens.checked_add(measured_tokens).is_none()
            || self
                .measured_cost_micro_usd
                .checked_add(u128::from(measured_cost_micro_usd))
                .is_none()
        {
            return Err(AutopilotError::InvalidConfig);
        }
        if self.unresolved_spend_request == Some(request_id)
            && let AutopilotState::Halted(HaltReason::IndeterminateSpend {
                partition: expected_partition,
                session: expected_session,
                request_id: expected_req,
                cancelled,
            }) = self.state
            && expected_partition == partition
            && expected_session == session
            && expected_req == request_id
        {
            self.record_measured_spend(measured_tokens, u128::from(measured_cost_micro_usd));
            self.unresolved_spend_request = None;
            let settled = if cancelled {
                HaltReason::Cancelled
            } else if !self.estimated_attempts.is_empty() {
                // Remaining estimates are still pending; defer ceiling-breach adjudication until
                // all estimates reconcile to final measured totals.
                HaltReason::DispatchFailed
            } else if self.spend_overflowed
                || self.total_tokens > u128::from(self.config.max_total_tokens)
            {
                HaltReason::TokenBudgetExhausted
            } else if self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd) {
                HaltReason::CostBudgetExhausted
            } else {
                HaltReason::DispatchFailed
            };
            self.state = AutopilotState::Halted(settled);
            return Ok(self.state);
        }
        if self.estimated_attempts.remove(&request_id).is_some() {
            self.record_measured_spend(measured_tokens, u128::from(measured_cost_micro_usd));
            if !self.estimated_attempts.is_empty() {
                if let AutopilotState::AwaitingBillingSettlement {
                    candidate_episode,
                    cancelled,
                    ..
                } = self.state
                {
                    self.state = AutopilotState::AwaitingBillingSettlement {
                        candidate_episode,
                        pending_attempts: self.estimated_attempts.len(),
                        cancelled,
                    };
                }
                return Ok(self.state);
            }
            // All estimated attempts are now reconciled; decide strictly from final measured totals.
            let token_breached = self.spend_overflowed
                || self.total_tokens > u128::from(self.config.max_total_tokens);
            let cost_breached = self.spend_overflowed
                || self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd);
            match self.state {
                AutopilotState::AwaitingBillingSettlement {
                    candidate_episode,
                    cancelled,
                    ..
                } => {
                    if cancelled {
                        self.state = AutopilotState::Halted(HaltReason::Cancelled);
                    } else if token_breached {
                        self.state = AutopilotState::Halted(HaltReason::TokenBudgetExhausted);
                    } else if cost_breached {
                        self.state = AutopilotState::Halted(HaltReason::CostBudgetExhausted);
                    } else if let Some(final_episode) = candidate_episode {
                        self.state = AutopilotState::Completed { final_episode };
                    } else if self.total_tokens >= u128::from(self.config.max_total_tokens) {
                        self.state = AutopilotState::Halted(HaltReason::TokenBudgetExhausted);
                    } else {
                        self.state = AutopilotState::Ready;
                    }
                }
                AutopilotState::Ready | AutopilotState::Completed { .. } => {
                    if token_breached {
                        self.state = AutopilotState::Halted(HaltReason::TokenBudgetExhausted);
                    } else if cost_breached {
                        self.state = AutopilotState::Halted(HaltReason::CostBudgetExhausted);
                    }
                }
                AutopilotState::Halted(reason)
                    if !matches!(
                        reason,
                        HaltReason::IndeterminateSpend { .. }
                            | HaltReason::Cancelled
                            | HaltReason::TokenBudgetExhausted
                            | HaltReason::CostBudgetExhausted
                    ) =>
                {
                    if token_breached {
                        self.state = AutopilotState::Halted(HaltReason::TokenBudgetExhausted);
                    } else if cost_breached {
                        self.state = AutopilotState::Halted(HaltReason::CostBudgetExhausted);
                    }
                }
                AutopilotState::AwaitingTurn { .. }
                | AutopilotState::Cancelling { .. }
                | AutopilotState::Halted(_) => {}
            }
            return Ok(self.state);
        }
        Err(AutopilotError::NoReconcilableSpend {
            partition,
            session,
            request_id,
        })
    }

    /// Escalates a pending estimated attempt to [`HaltReason::IndeterminateSpend`] when final
    /// measured billing cannot be confirmed (for example after billing-reconciliation timeout).
    ///
    /// Preserves cancellation intent (`cancelled: true`) when cancellation was already recorded.
    pub fn mark_billing_indeterminate(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
    ) -> Result<AutopilotCommand, AutopilotError> {
        if partition != self.partition
            || session != self.session
            || self.estimated_attempts.remove(&request_id).is_none()
        {
            return Err(AutopilotError::NoReconcilableSpend {
                partition,
                session,
                request_id,
            });
        }
        self.recompute_totals();
        let cancelled = matches!(
            self.state,
            AutopilotState::AwaitingBillingSettlement {
                cancelled: true,
                ..
            } | AutopilotState::Cancelling { .. }
                | AutopilotState::Halted(HaltReason::Cancelled)
        );
        self.unresolved_spend_request = Some(request_id);
        let reason = HaltReason::IndeterminateSpend {
            partition: self.partition,
            session: self.session,
            request_id,
            cancelled,
        };
        self.state = AutopilotState::Halted(reason);
        Ok(AutopilotCommand::Halt {
            reason,
            turns_executed: self.turns_executed,
        })
    }

    /// Cumulative logical work billed by `hce::WorkMeter`.
    pub const fn work_usage(&self) -> WorkUsage {
        self.meter.used()
    }

    /// Ordered list of episode IDs emitted by this autopilot run.
    pub fn episode_ids(&self) -> &[EpisodeId] {
        &self.episode_ids
    }

    /// Remaining turn allowance (`config.max_turns - turns_executed`) for sizing a
    /// replacement lease when resuming a reconciled `Ready` kernel.
    pub const fn remaining_turns(&self) -> u32 {
        self.config.max_turns.saturating_sub(self.turns_executed)
    }

    /// Returns all request IDs currently carrying unsettled (estimated or indeterminate) billing.
    pub fn pending_billing_request_ids(&self) -> Vec<RequestId> {
        let mut ids: Vec<RequestId> = self.estimated_attempts.keys().copied().collect();
        if let Some(req_id) = self.unresolved_spend_request
            && !ids.contains(&req_id)
        {
            ids.push(req_id);
        }
        ids
    }

    /// Drops retained conversation history when this kernel can no longer dispatch
    /// additional turns and is retained solely for billing reconciliation.
    ///
    /// Strictly restricts shrinking to explicitly terminal or non-resumable billing-settlement
    /// states so active states (`Ready`, `AwaitingTurn`, `Cancelling`) and resumable settlement
    /// states always preserve conversation history and `active_turn_request`.
    pub fn shrink_for_billing_retention(&mut self) {
        let can_shrink = matches!(
            self.state,
            AutopilotState::Completed { .. }
                | AutopilotState::Halted(_)
                | AutopilotState::AwaitingBillingSettlement {
                    candidate_episode: Some(_),
                    ..
                }
                | AutopilotState::AwaitingBillingSettlement {
                    cancelled: true,
                    ..
                }
        );
        if can_shrink {
            self.history.clear();
            self.history.shrink_to_fit();
            self.active_turn_request = None;
        }
    }

    /// Renews the bound lease token (for example after a control-lane lease renewal).
    ///
    /// Rejects leases belonging to a different session or carrying an older `(epoch, generation)`.
    pub fn update_lease(&mut self, token: LeaseToken) -> Result<(), AutopilotError> {
        if matches!(
            self.state,
            AutopilotState::Cancelling { .. }
                | AutopilotState::AwaitingBillingSettlement { .. }
                | AutopilotState::Completed { .. }
                | AutopilotState::Halted(_)
        ) {
            return Err(AutopilotError::AlreadyTerminal(self.state));
        }
        if token.holder != self.session {
            return Err(AutopilotError::LeaseHolderMismatch {
                expected: self.session,
                actual: token.holder,
            });
        }
        let current_ord = (self.lease.epoch.0, self.lease.generation.0);
        let next_ord = (token.epoch.0, token.generation.0);
        if next_ord < current_ord || (next_ord == current_ord && token != self.lease) {
            return Err(AutopilotError::LeaseDowngrade);
        }
        self.lease = token;
        Ok(())
    }

    /// Explicitly cancels an active autopilot loop without overwriting an existing terminal state.
    ///
    /// When idle (`Ready`), finalizes `Halted(HaltReason::Cancelled)` immediately and returns
    /// [`AutopilotCommand::Halt`]. When a turn is in flight (`AwaitingTurn`), transitions to
    /// [`AutopilotState::Cancelling`] and returns [`AutopilotCommand::CancelPending`] carrying
    /// `request_id`; the single terminal [`AutopilotCommand::Halt`] is emitted once the gateway
    /// settles the in-flight attempt via [`Self::observe_episode`] or [`Self::observe_dispatch_failure`].
    pub fn cancel(&mut self) -> Result<AutopilotCommand, AutopilotError> {
        match self.state {
            AutopilotState::Ready => {
                self.state = AutopilotState::Halted(HaltReason::Cancelled);
                Ok(AutopilotCommand::Halt {
                    reason: HaltReason::Cancelled,
                    turns_executed: self.turns_executed,
                })
            }
            AutopilotState::AwaitingTurn {
                partition,
                turn,
                request_id,
            } => {
                self.state = AutopilotState::Cancelling {
                    partition,
                    turn,
                    request_id,
                };
                Ok(AutopilotCommand::CancelPending {
                    partition,
                    session: self.session,
                    request_id,
                })
            }
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode,
                pending_attempts,
                cancelled: false,
            } => {
                self.state = AutopilotState::AwaitingBillingSettlement {
                    candidate_episode,
                    pending_attempts,
                    cancelled: true,
                };
                Ok(AutopilotCommand::BillingCancelPending {
                    partition: self.partition,
                    session: self.session,
                    pending_attempts,
                })
            }
            AutopilotState::Halted(HaltReason::IndeterminateSpend {
                partition,
                session,
                request_id,
                cancelled: false,
            }) => {
                self.state = AutopilotState::Halted(HaltReason::IndeterminateSpend {
                    partition,
                    session,
                    request_id,
                    cancelled: true,
                });
                Ok(AutopilotCommand::BillingCancelPending {
                    partition: self.partition,
                    session: self.session,
                    pending_attempts: 1,
                })
            }
            AutopilotState::Cancelling { .. }
            | AutopilotState::AwaitingBillingSettlement {
                cancelled: true, ..
            }
            | AutopilotState::Completed { .. }
            | AutopilotState::Halted(_) => Err(AutopilotError::AlreadyTerminal(self.state)),
        }
    }

    /// Deterministically selects ONE eligible candidate route for a partition-scoped turn using
    /// each candidate's verified prompt bound AND route-specific feasible output-token cap
    /// (`<= remaining_token_budget`, `<= target.max_context_tokens`, and
    /// `<= request.max_output_tokens`) together for context eligibility and worst-case cost
    /// estimation.
    ///
    /// Matches `request.route_hint` against both `target.route_id` and `target.model` (matching
    /// `loup::RoutingPolicy`) and distinguishes [`TurnRouteError::MissingTokenBound`],
    /// [`TurnRouteError::TokenBudgetExhausted`], and [`TurnRouteError::NoEligibleRoute`].
    pub fn select_turn_route<F>(
        partition: PartitionId,
        policy: &RoutingPolicy,
        remaining_token_budget: u64,
        request: &ChatRequest,
        prompt_bound_for: F,
    ) -> Result<TurnRouteSelection, TurnRouteError>
    where
        F: Fn(&RouteTarget, &[ModelMessage]) -> Option<u64>,
    {
        if request.messages.is_empty() {
            return Err(TurnRouteError::EmptyMessages);
        }
        if request.max_output_tokens == 0 {
            return Err(TurnRouteError::ZeroOutputTokens);
        }
        let mut eligible: Vec<(RouteTarget, u64, u32, u64)> = Vec::new();
        let mut total_weight: u128 = 0;
        let mut any_hint_match = false;
        let mut any_bound_present = false;
        let mut any_blocked_by_token_budget = false;
        let mut any_blocked_by_context_or_cost = false;
        for target in &policy.targets {
            if !target.enabled || target.weight == 0 {
                continue;
            }
            if let Some(hint) = &request.route_hint
                && &target.route_id != hint
                && &target.model != hint
            {
                continue;
            }
            any_hint_match = true;
            let Some(prompt_bound) = request
                .prompt_tokens_upper_bound
                .or_else(|| prompt_bound_for(target, &request.messages))
            else {
                continue;
            };
            any_bound_present = true;
            let context_limit = u64::from(target.max_context_tokens);
            let effective_ceiling = remaining_token_budget.min(context_limit);
            let Some(token_feasible_output) = Self::feasible_output_tokens(
                effective_ceiling,
                prompt_bound,
                request.max_output_tokens,
            ) else {
                if prompt_bound < context_limit && prompt_bound >= remaining_token_budget {
                    any_blocked_by_token_budget = true;
                } else {
                    any_blocked_by_context_or_cost = true;
                }
                continue;
            };
            // Reduce the candidate's output cap to the largest positive value whose checked,
            // rounded cost fits within `request.max_cost_micro_usd` (and does not overflow u64).
            let Some((feasible_output, est_cost)) = feasible_output_for_cost(
                target,
                prompt_bound,
                token_feasible_output,
                request.max_cost_micro_usd,
            ) else {
                any_blocked_by_context_or_cost = true;
                continue;
            };
            total_weight += u128::from(target.weight);
            eligible.push((target.clone(), prompt_bound, feasible_output, est_cost));
        }
        if eligible.is_empty() || total_weight == 0 {
            if any_hint_match && !any_bound_present {
                return Err(TurnRouteError::MissingTokenBound);
            }
            if any_blocked_by_token_budget && !any_blocked_by_context_or_cost {
                return Err(TurnRouteError::TokenBudgetExhausted);
            }
            return Err(TurnRouteError::NoEligibleRoute);
        }
        let eligible_routes: Vec<ValidatedName> = eligible
            .iter()
            .map(|(t, _, _, _)| t.route_id.clone())
            .collect();
        let slot = u128::from(request.routing_seed) % total_weight;
        let mut acc: u128 = 0;
        let mut chosen_idx = 0usize;
        for (idx, (target, _, _, _)) in eligible.iter().enumerate() {
            acc += u128::from(target.weight);
            if slot < acc {
                chosen_idx = idx;
                break;
            }
        }
        let (target, verified_prompt_bound, max_output_tokens, estimated_cost_micro_usd) =
            eligible.swap_remove(chosen_idx);
        let max_tokens = verified_prompt_bound
            .checked_add(u64::from(max_output_tokens))
            .ok_or(TurnRouteError::TokenBudgetExhausted)?;
        let mut stamped = request.clone();
        stamped.prompt_tokens_upper_bound = Some(verified_prompt_bound);
        stamped.max_output_tokens = max_output_tokens;
        let reservation = TurnSpendReservation {
            partition,
            session: request.session,
            request_id: request.request_id,
            policy_version: policy.version,
            route_id: target.route_id.clone(),
            verified_prompt_bound,
            max_output_tokens,
            request_fingerprint: request_fingerprint(request),
            stamped_request_fingerprint: request_fingerprint(&stamped),
            max_tokens,
            max_cost_micro_usd: estimated_cost_micro_usd,
        };
        Ok(TurnRouteSelection {
            policy_version: policy.version,
            target,
            verified_prompt_bound,
            max_output_tokens,
            estimated_cost_micro_usd,
            eligible_routes,
            request: stamped,
            reservation,
        })
    }

    /// Atomically selects a single candidate route for the active partition-scoped turn and binds
    /// its verified [`TurnSpendReservation`] directly onto this kernel.
    pub fn reserve_turn_route<F>(
        &mut self,
        policy: &RoutingPolicy,
        prompt_bound_for: F,
    ) -> Result<TurnRouteSelection, AutopilotError>
    where
        F: Fn(&RouteTarget, &[ModelMessage]) -> Option<u64>,
    {
        if !matches!(self.state, AutopilotState::AwaitingTurn { .. }) {
            return Err(AutopilotError::NotAwaitingTurn(self.state));
        }
        if self.active_turn_reservation.is_some() {
            return Err(AutopilotError::InvalidTurnReservation);
        }
        let Some((remaining_tokens, ref active_req)) = self.active_turn_request else {
            return Err(AutopilotError::InvalidTurnReservation);
        };
        let selection = Self::select_turn_route(
            self.partition,
            policy,
            remaining_tokens,
            active_req,
            prompt_bound_for,
        )
        .map_err(AutopilotError::TurnRoute)?;
        self.bind_turn_reservation(selection.spend_reservation())?;
        Ok(selection)
    }

    /// Binds a verified [`TurnSpendReservation`] minted by [`Self::select_turn_route`] to the
    /// active in-flight turn so any [`SpendBasis::Estimated`] settlement holds the full verified
    /// worst-case token and cost reservation against cumulative budgets until measured
    /// reconciliation arrives, and settlement validates `(policy_version, route_id)`.
    pub fn bind_turn_reservation(
        &mut self,
        reservation: TurnSpendReservation,
    ) -> Result<(), AutopilotError> {
        let AutopilotState::AwaitingTurn {
            partition,
            request_id,
            ..
        } = self.state
        else {
            return Err(AutopilotError::NotAwaitingTurn(self.state));
        };
        if self.active_turn_reservation.is_some()
            || self.spend_overflowed
            || reservation.partition != partition
            || reservation.partition != self.partition
            || reservation.session != self.session
            || reservation.request_id != request_id
            || Some(reservation.request_fingerprint) != self.active_turn_request_fingerprint
        {
            return Err(AutopilotError::InvalidTurnReservation);
        }
        let remaining_tokens =
            u128::from(self.config.max_total_tokens).saturating_sub(self.total_tokens);
        let remaining_cost = u128::from(self.config.max_total_cost_micro_usd)
            .saturating_sub(self.total_cost_micro_usd);
        if u128::from(reservation.max_tokens) > remaining_tokens
            || u128::from(reservation.max_cost_micro_usd) > remaining_cost
        {
            return Err(AutopilotError::InvalidTurnReservation);
        }
        self.active_turn_reservation = Some(reservation);
        Ok(())
    }

    /// Computes the positive feasible output-token cap (`<= configured_max_output`) for a candidate
    /// route whose verified tokenizer prompt bound is `verified_prompt_bound` under
    /// `remaining_token_budget`. Returns `None` when no positive output headroom remains.
    pub const fn feasible_output_tokens(
        remaining_token_budget: u64,
        verified_prompt_bound: u64,
        configured_max_output: u32,
    ) -> Option<u32> {
        if configured_max_output == 0 {
            return None;
        }
        let Some(avail) = remaining_token_budget.checked_sub(verified_prompt_bound) else {
            return None;
        };
        if avail == 0 {
            return None;
        }
        let capped = if avail > u32::MAX as u64 {
            u32::MAX
        } else {
            avail as u32
        };
        Some(if capped < configured_max_output {
            capped
        } else {
            configured_max_output
        })
    }

    /// Returns `true` iff `verified_prompt_bound + max_output_tokens <= remaining_token_budget`
    /// without integer overflow.
    pub const fn route_fits_token_budget(
        remaining_token_budget: u64,
        verified_prompt_bound: u64,
        max_output_tokens: u32,
    ) -> bool {
        match verified_prompt_bound.checked_add(max_output_tokens as u64) {
            Some(total) => total <= remaining_token_budget,
            None => false,
        }
    }

    /// Checks durable active-lease authority (`loup::extract::step_lease_verify`) and pre-commit
    /// turn/token/cost/work budgets, then emits the next [`AutopilotCommand`].
    pub fn next_command(
        &mut self,
        current_epoch: Epoch,
        active_lease: Option<LeaseToken>,
        now_tick: Tick,
    ) -> Result<AutopilotCommand, AutopilotError> {
        if self.state != AutopilotState::Ready {
            return Err(AutopilotError::NotReady(self.state));
        }
        let (next_hw, verify_res) = step_lease_verify(
            active_lease,
            self.high_water_tick,
            current_epoch,
            self.session,
            self.lease,
            now_tick,
        );
        match verify_res {
            Ok(()) => {
                self.high_water_tick = next_hw;
            }
            Err(LeaseVerifyRefusal::TickRegression {
                observed,
                high_water,
            }) => {
                return Err(AutopilotError::TickRegression {
                    observed,
                    high_water,
                });
            }
            Err(LeaseVerifyRefusal::InvalidLease) => {
                self.high_water_tick = next_hw;
                let reason = if self.lease.epoch != current_epoch {
                    HaltReason::EpochFenced {
                        lease_epoch: self.lease.epoch,
                        current_epoch,
                    }
                } else if now_tick.0 >= self.lease.expires_at.0 {
                    HaltReason::LeaseExpired {
                        expires_at: self.lease.expires_at,
                        now_tick,
                    }
                } else {
                    HaltReason::LeaseRevoked
                };
                self.state = AutopilotState::Halted(reason);
                return Ok(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                });
            }
        }
        if self.turns_executed >= self.config.max_turns {
            let reason = HaltReason::MaxTurnsReached;
            self.state = AutopilotState::Halted(reason);
            return Ok(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            });
        }
        if self.spend_overflowed || self.total_tokens >= u128::from(self.config.max_total_tokens) {
            let reason = HaltReason::TokenBudgetExhausted;
            self.state = AutopilotState::Halted(reason);
            return Ok(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            });
        }
        if self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd) {
            let reason = HaltReason::CostBudgetExhausted;
            self.state = AutopilotState::Halted(reason);
            return Ok(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            });
        }
        let remaining_tokens = u128::from(self.config.max_total_tokens)
            .saturating_sub(self.total_tokens)
            .min(u128::from(u64::MAX)) as u64;
        // Do not reject on a fixed byte-level prompt estimate before route-specific tokenizer
        // bounds are consulted; cap max_output_tokens to remaining_tokens and let the router
        // compute each candidate's feasible output allowance via `feasible_output_tokens`.
        let capped_output_tokens = self
            .config
            .max_output_tokens_per_turn
            .min(remaining_tokens.min(u64::from(u32::MAX)) as u32);

        let history_words: u64 = self.history.iter().fold(0u64, |acc, m| {
            acc.saturating_add((m.content.len() as u64).saturating_add(7) / 8)
        });
        if let Err(exceeded) = self.meter.charge(WorkUsage {
            read_words: history_words.max(1),
            rounds: 1,
            actions: 1,
        }) {
            let reason = HaltReason::WorkBudgetExceeded(exceeded);
            self.state = AutopilotState::Halted(reason);
            return Ok(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            });
        }

        let turn = TurnId(u64::from(self.turns_executed));
        let request_id = self.next_request_id;
        self.next_request_id = RequestId(self.next_request_id.0.saturating_add(1));
        self.state = AutopilotState::AwaitingTurn {
            partition: self.partition,
            turn,
            request_id,
        };

        // Exact-ceiling spend leaves remaining_cost == 0 so zero-cost eligible routes can still run.
        let remaining_cost = u128::from(self.config.max_total_cost_micro_usd)
            .saturating_sub(self.total_cost_micro_usd)
            .min(u128::from(u64::MAX)) as u64;
        let request = ChatRequest {
            session: self.session,
            request_id,
            route_hint: self.route_hint.clone(),
            messages: self.history.clone(),
            max_output_tokens: capped_output_tokens,
            max_cost_micro_usd: Some(remaining_cost),
            routing_seed: mix_routing_seed(self.partition, self.session, request_id),
            task_group: self.task_group.clone(),
            prompt_tokens_upper_bound: None,
        };
        self.active_turn_request_fingerprint = Some(request_fingerprint(&request));
        self.active_turn_request = Some((remaining_tokens, request.clone()));
        self.active_turn_reservation = None;
        Ok(AutopilotCommand::DispatchTurn {
            partition: self.partition,
            turn,
            lease: self.lease,
            remaining_token_budget: remaining_tokens,
            request,
        })
    }

    /// Records a routing or provider failure for the in-flight turn when no [`EpisodeRecord`]
    /// was produced, returning either a typed [`AutopilotCommand::Halt`] or `Ok(None)` when a
    /// bounded retry may proceed on the next [`Self::next_command`].
    ///
    /// Also accepts settlement while in [`AutopilotState::Cancelling`], recording any spend
    /// before finalizing `Halted(HaltReason::Cancelled)`.
    ///
    /// When `failure` carries [`SpendBasis::Estimated`], keeps the full verified conservative
    /// [`TurnSpendReservation`] bound via [`Self::bind_turn_reservation`] charged against
    /// cumulative budgets until measured reconciliation arrives, or halts with
    /// [`HaltReason::IndeterminateSpend`] when no verified reservation was bound.
    pub fn observe_dispatch_failure(
        &mut self,
        partition: PartitionId,
        session: SessionId,
        request_id: RequestId,
        failure: DispatchFailure,
    ) -> Result<Option<AutopilotCommand>, AutopilotError> {
        let (expected_partition, expected_request_id, cancelling) = match self.state {
            AutopilotState::AwaitingTurn {
                partition,
                request_id,
                ..
            } => (partition, request_id, false),
            AutopilotState::Cancelling {
                partition,
                request_id,
                ..
            } => (partition, request_id, true),
            other => return Err(AutopilotError::NotAwaitingTurn(other)),
        };
        if partition != expected_partition
            || session != self.session
            || request_id != expected_request_id
        {
            return Err(AutopilotError::EpisodeMismatch {
                expected_partition,
                observed_partition: partition,
                expected_session: self.session,
                observed_session: session,
                expected_request_id,
                observed_request_id: request_id,
            });
        }
        self.active_turn_request = None;
        self.active_turn_request_fingerprint = None;
        let active_reservation = self.active_turn_reservation.take();
        self.turns_executed = self.turns_executed.saturating_add(1);
        self.consecutive_failures = self.consecutive_failures.saturating_add(1);
        let retryable = match failure {
            DispatchFailure::NoSpend { retryable } => retryable,
            DispatchFailure::TokenBudgetExhausted => {
                let reason = if cancelling {
                    HaltReason::Cancelled
                } else {
                    HaltReason::TokenBudgetExhausted
                };
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
            DispatchFailure::AccountedSpend {
                tokens,
                cost_micro_usd,
                basis,
                retryable,
            } => {
                self.any_dispatch_or_append = true;
                match basis {
                    SpendBasis::Measured => {
                        self.record_measured_spend(u128::from(tokens), u128::from(cost_micro_usd));
                    }
                    SpendBasis::Estimated => {
                        let Some(res) = active_reservation else {
                            self.unresolved_spend_request = Some(expected_request_id);
                            let reason = HaltReason::IndeterminateSpend {
                                partition: self.partition,
                                session: self.session,
                                request_id: expected_request_id,
                                cancelled: cancelling,
                            };
                            self.state = AutopilotState::Halted(reason);
                            return Ok(Some(AutopilotCommand::Halt {
                                reason,
                                turns_executed: self.turns_executed,
                            }));
                        };
                        // Keep the full verified worst-case reservation charged until measured
                        // reconciliation arrives so low estimates cannot unlock overspend.
                        let est_t = u128::from(tokens).max(u128::from(res.max_tokens));
                        let est_c =
                            u128::from(cost_micro_usd).max(u128::from(res.max_cost_micro_usd));
                        self.estimated_attempts
                            .insert(expected_request_id, (est_t, est_c));
                        self.recompute_totals();
                    }
                }
                if cancelling {
                    if !self.estimated_attempts.is_empty() {
                        let pending_attempts = self.estimated_attempts.len();
                        self.state = AutopilotState::AwaitingBillingSettlement {
                            candidate_episode: None,
                            pending_attempts,
                            cancelled: true,
                        };
                        return Ok(Some(AutopilotCommand::BillingCancelPending {
                            partition: self.partition,
                            session: self.session,
                            pending_attempts,
                        }));
                    }
                    self.state = AutopilotState::Halted(HaltReason::Cancelled);
                    return Ok(Some(AutopilotCommand::Halt {
                        reason: HaltReason::Cancelled,
                        turns_executed: self.turns_executed,
                    }));
                }
                if basis == SpendBasis::Measured {
                    if self.spend_overflowed
                        || self.total_tokens >= u128::from(self.config.max_total_tokens)
                    {
                        let reason = HaltReason::TokenBudgetExhausted;
                        self.state = AutopilotState::Halted(reason);
                        return Ok(Some(AutopilotCommand::Halt {
                            reason,
                            turns_executed: self.turns_executed,
                        }));
                    }
                    if self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd)
                    {
                        let reason = HaltReason::CostBudgetExhausted;
                        self.state = AutopilotState::Halted(reason);
                        return Ok(Some(AutopilotCommand::Halt {
                            reason,
                            turns_executed: self.turns_executed,
                        }));
                    }
                }
                retryable
            }
            DispatchFailure::IndeterminateSpend => {
                self.any_dispatch_or_append = true;
                self.unresolved_spend_request = Some(expected_request_id);
                let reason = HaltReason::IndeterminateSpend {
                    partition: self.partition,
                    session: self.session,
                    request_id: expected_request_id,
                    cancelled: cancelling,
                };
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
        };
        if cancelling {
            self.state = AutopilotState::Halted(HaltReason::Cancelled);
            return Ok(Some(AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: self.turns_executed,
            }));
        }
        let halt_reason = if !retryable {
            Some(HaltReason::DispatchFailed)
        } else if self.consecutive_failures >= self.config.max_consecutive_failures {
            Some(HaltReason::ConsecutiveFailuresTripped)
        } else if self.turns_executed >= self.config.max_turns {
            Some(HaltReason::MaxTurnsReached)
        } else {
            None
        };
        if let Some(reason) = halt_reason {
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }
        if !self.estimated_attempts.is_empty() {
            let pending_attempts = self.estimated_attempts.len();
            self.state = AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts,
                cancelled: false,
            };
            return Ok(Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: None,
                turns_executed: self.turns_executed,
                pending_attempts,
            }));
        }
        self.state = AutopilotState::Ready;
        Ok(None)
    }

    /// Processes a completed [`EpisodeRecord`] with its explicit [`SpendBasis`] (`Measured` vs
    /// `Estimated`) and decides whether to finish, halt, or retry.
    ///
    /// Records fixed-size completion and checked `u128` billing metadata first (including when
    /// settling a turn in [`AutopilotState::Cancelling`]), enforces strict token and cost ceilings
    /// before accepting a passing verifier, bills conservative inspection work covering reply,
    /// route ID, verifier IDs, and bounded feedback previews on `WorkMeter` before scanning
    /// verdicts, hashing, or copying reply text, and retains bounded history/feedback only when
    /// another retry turn will actually execute.
    pub fn observe_episode(
        &mut self,
        episode: &EpisodeRecord,
        spend_basis: SpendBasis,
    ) -> Result<Option<AutopilotCommand>, AutopilotError> {
        let (expected_partition, expected_request_id, cancelling) = match self.state {
            AutopilotState::AwaitingTurn {
                partition,
                request_id,
                ..
            } => (partition, request_id, false),
            AutopilotState::Cancelling {
                partition,
                request_id,
                ..
            } => (partition, request_id, true),
            other => return Err(AutopilotError::NotAwaitingTurn(other)),
        };
        if episode.partition != expected_partition
            || episode.session != self.session
            || episode.request_id != expected_request_id
        {
            return Err(AutopilotError::EpisodeMismatch {
                expected_partition,
                observed_partition: episode.partition,
                expected_session: self.session,
                observed_session: episode.session,
                expected_request_id,
                observed_request_id: episode.request_id,
            });
        }
        if episode.log_offset.get() < self.min_episode_offset.get() {
            return Err(AutopilotError::StaleEpisodeReplay {
                episode_offset: episode.log_offset,
                min_expected_offset: self.min_episode_offset,
            });
        }
        if let Some(ref res) = self.active_turn_reservation
            && (episode.policy_version != res.policy_version || episode.route_id != res.route_id)
        {
            return Err(AutopilotError::EpisodeRouteMismatch);
        }
        self.active_turn_request = None;
        self.active_turn_request_fingerprint = None;
        let active_reservation = self.active_turn_reservation.take();
        self.min_episode_offset = episode
            .log_offset
            .checked_next()
            .unwrap_or(Offset(u64::MAX));
        // Record fixed-size turn and checked u128 cumulative billing metadata before any inspection gate
        // so oversized replies and cancelling settlements still report accurate completed turns and spend.
        self.turns_executed = self.turns_executed.saturating_add(1);
        self.any_dispatch_or_append = true;
        self.episode_ids.push(episode.episode_id);
        let raw_tokens = u128::from(episode.response.usage.prompt_tokens)
            + u128::from(episode.response.usage.completion_tokens);
        let raw_cost = u128::from(episode.cost_micro_usd);
        match spend_basis {
            SpendBasis::Measured => self.record_measured_spend(raw_tokens, raw_cost),
            SpendBasis::Estimated => {
                let Some(res) = active_reservation else {
                    self.unresolved_spend_request = Some(expected_request_id);
                    let reason = HaltReason::IndeterminateSpend {
                        partition: self.partition,
                        session: self.session,
                        request_id: expected_request_id,
                        cancelled: cancelling,
                    };
                    self.state = AutopilotState::Halted(reason);
                    return Ok(Some(AutopilotCommand::Halt {
                        reason,
                        turns_executed: self.turns_executed,
                    }));
                };
                // Keep the full verified worst-case reservation charged until measured
                // reconciliation arrives so low estimates cannot unlock overspend.
                let ep_tokens = raw_tokens.max(u128::from(res.max_tokens));
                let ep_cost = raw_cost.max(u128::from(res.max_cost_micro_usd));
                self.estimated_attempts
                    .insert(expected_request_id, (ep_tokens, ep_cost));
                self.recompute_totals();
            }
        }

        if cancelling {
            if !self.estimated_attempts.is_empty() {
                let pending_attempts = self.estimated_attempts.len();
                self.state = AutopilotState::AwaitingBillingSettlement {
                    candidate_episode: None,
                    pending_attempts,
                    cancelled: true,
                };
                return Ok(Some(AutopilotCommand::BillingCancelPending {
                    partition: self.partition,
                    session: self.session,
                    pending_attempts,
                }));
            }
            self.state = AutopilotState::Halted(HaltReason::Cancelled);
            return Ok(Some(AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: self.turns_executed,
            }));
        }

        // Enforce strict resource ceilings (including overflow) BEFORE accepting any verdict
        // when totals are fully measured. When any estimated attempt is still pending, keep the
        // conservative estimate charged, block further dispatch via AwaitingBillingSettlement, and
        // decide Completed/Ready/Halted once final measured totals arrive via `reconcile_spend`.
        if self.estimated_attempts.is_empty() {
            if self.spend_overflowed || self.total_tokens > u128::from(self.config.max_total_tokens)
            {
                let reason = HaltReason::TokenBudgetExhausted;
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
            if self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd) {
                let reason = HaltReason::CostBudgetExhausted;
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
        }

        // Bill conservative episode inspection work (route ID, retained reply prefix, every
        // verifier ID, and bounded feedback preview bytes) BEFORE scanning verdicts or allocating.
        let retained_reply = truncate_utf8(&episode.response.content, MAX_STORED_REPLY_BYTES);
        let reply_words = (retained_reply.len() as u64).saturating_add(7) / 8;
        let route_words = (episode.route_id.as_str().len() as u64).saturating_add(7) / 8;
        let min_verifier_words = u64::try_from(episode.verifiers.len()).unwrap_or(u64::MAX);
        let min_inspect = reply_words
            .saturating_add(route_words)
            .saturating_add(min_verifier_words)
            .max(1);
        if min_inspect > self.meter.remaining().read_words
            && let Err(exceeded) = self.meter.charge(WorkUsage {
                read_words: min_inspect,
                rounds: 0,
                actions: 0,
            })
        {
            let reason = HaltReason::WorkBudgetExceeded(exceeded);
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }
        // Charge conservative per-verifier word bounds (identifier bytes + up to 256-byte preview
        // per verifier) before scanning verdicts, building bounded feedback, or fingerprinting.
        let mut verifier_words = 0u64;
        for sig in &episode.verifiers {
            let id_words = (sig.verifier_id.as_str().len() as u64).saturating_add(7) / 8 + 1;
            let detail_preview_bytes = sig.detail.len().min(256);
            let detail_words = (detail_preview_bytes as u64).saturating_add(7) / 8;
            verifier_words = verifier_words
                .saturating_add(id_words)
                .saturating_add(detail_words);
        }
        let inspect_words = reply_words
            .saturating_add(route_words)
            .saturating_add(verifier_words)
            .max(1);
        if let Err(exceeded) = self.meter.charge(WorkUsage {
            read_words: inspect_words,
            rounds: 0,
            actions: 0,
        }) {
            let reason = HaltReason::WorkBudgetExceeded(exceeded);
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }

        if episode.all_verifiers_passed() {
            self.consecutive_failures = 0;
            if self.estimated_attempts.is_empty() {
                self.state = AutopilotState::Completed {
                    final_episode: episode.episode_id,
                };
                return Ok(Some(AutopilotCommand::Finish {
                    episode_id: episode.episode_id,
                    turns_executed: self.turns_executed,
                }));
            }
            let pending_attempts = self.estimated_attempts.len();
            self.state = AutopilotState::AwaitingBillingSettlement {
                candidate_episode: Some(episode.episode_id),
                pending_attempts,
                cancelled: false,
            };
            return Ok(Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: Some(episode.episode_id),
                turns_executed: self.turns_executed,
                pending_attempts,
            }));
        }

        self.consecutive_failures = self.consecutive_failures.saturating_add(1);
        // Build the exact bounded retry feedback ONCE and feed both the exact retained reply
        // prefix and feedback into oscillation fingerprinting so changes in discarded suffixes
        // never spuriously trigger another billable retry.
        let feedback = build_bounded_feedback(&episode.verifiers, MAX_FEEDBACK_BYTES);
        let fp = episode_fingerprint_with_retained(episode, retained_reply, &feedback);
        if !self.seen_failure_fingerprints.insert(fp) {
            let reason = HaltReason::OscillationDetected { fingerprint: fp };
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }
        if self.estimated_attempts.is_empty() {
            if self.total_tokens >= u128::from(self.config.max_total_tokens) {
                let reason = HaltReason::TokenBudgetExhausted;
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
            // Only halt on strictly exceeded cost ceilings; exact-ceiling spend allows subsequent
            // turns to route to zero-cost eligible routes under `max_cost_micro_usd: Some(0)`.
            if self.total_cost_micro_usd > u128::from(self.config.max_total_cost_micro_usd) {
                let reason = HaltReason::CostBudgetExhausted;
                self.state = AutopilotState::Halted(reason);
                return Ok(Some(AutopilotCommand::Halt {
                    reason,
                    turns_executed: self.turns_executed,
                }));
            }
        }
        if self.consecutive_failures >= self.config.max_consecutive_failures {
            let reason = HaltReason::ConsecutiveFailuresTripped;
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }
        if self.turns_executed >= self.config.max_turns {
            let reason = HaltReason::MaxTurnsReached;
            self.state = AutopilotState::Halted(reason);
            return Ok(Some(AutopilotCommand::Halt {
                reason,
                turns_executed: self.turns_executed,
            }));
        }

        // Only retain bounded assistant reply and already-built feedback when retrying.
        self.history
            .push(ModelMessage::new(Role::Assistant, retained_reply));
        self.history.push(ModelMessage::new(Role::User, feedback));
        if !self.estimated_attempts.is_empty() {
            let pending_attempts = self.estimated_attempts.len();
            self.state = AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts,
                cancelled: false,
            };
            return Ok(Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: None,
                turns_executed: self.turns_executed,
                pending_attempts,
            }));
        }
        self.state = AutopilotState::Ready;
        Ok(None)
    }
}

/// Finds the largest positive output-token cap in `1..=max_feasible_output` whose checked
/// cost `target.estimate_cost_micro_usd(prompt_bound, cap)` fits within `max_cost_micro_usd`.
///
/// Exploits monotonicity of `RouteTarget::estimate_cost_micro_usd` in `max_output_tokens`.
fn feasible_output_for_cost(
    target: &RouteTarget,
    prompt_bound: u64,
    max_feasible_output: u32,
    max_cost_micro_usd: Option<u64>,
) -> Option<(u32, u64)> {
    let fits = |out_tokens: u32| -> Option<u64> {
        let cost = target.estimate_cost_micro_usd(prompt_bound, u64::from(out_tokens))?;
        match max_cost_micro_usd {
            Some(cap) if cost > cap => None,
            _ => Some(cost),
        }
    };
    if let Some(cost) = fits(max_feasible_output) {
        return Some((max_feasible_output, cost));
    }
    let mut best_cost = fits(1)?;
    let mut lo: u32 = 1;
    let mut hi: u32 = max_feasible_output;
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if let Some(cost) = fits(mid) {
            lo = mid;
            best_cost = cost;
        } else {
            hi = mid - 1;
        }
    }
    Some((lo, best_cost))
}

/// Deterministically mixes `(partition, session, request_id)` into a well-distributed
/// 64-bit routing seed for weighted route selection across fresh sessions.
pub fn mix_routing_seed(partition: PartitionId, session: SessionId, request_id: RequestId) -> u64 {
    let mut z = u64::from(partition.get()).wrapping_mul(0xd6e8_feb8_6659_fd93)
        ^ session.get().wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ request_id.get().wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ 0x94d0_49bb_1331_11eb;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn request_fingerprint(request: &ChatRequest) -> u64 {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;
    let mut h = OFFSET_BASIS;
    let mut feed_bytes = |bytes: &[u8]| {
        for b in (bytes.len() as u64).to_le_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(PRIME);
        }
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(PRIME);
        }
    };
    feed_bytes(&request.session.get().to_le_bytes());
    feed_bytes(&request.request_id.get().to_le_bytes());
    feed_bytes(&request.max_output_tokens.to_le_bytes());
    feed_bytes(&request.routing_seed.to_le_bytes());
    match request.max_cost_micro_usd {
        Some(c) => {
            feed_bytes(&[1]);
            feed_bytes(&c.to_le_bytes());
        }
        None => feed_bytes(&[0]),
    }
    match request.prompt_tokens_upper_bound {
        Some(bound) => {
            feed_bytes(&[1]);
            feed_bytes(&bound.to_le_bytes());
        }
        None => feed_bytes(&[0]),
    }
    match &request.route_hint {
        Some(hint) => {
            feed_bytes(&[1]);
            feed_bytes(hint.as_str().as_bytes());
        }
        None => feed_bytes(&[0]),
    }
    match &request.task_group {
        Some(group) => {
            feed_bytes(&[1]);
            feed_bytes(group.as_str().as_bytes());
        }
        None => feed_bytes(&[0]),
    }
    feed_bytes(&(request.messages.len() as u64).to_le_bytes());
    for msg in &request.messages {
        let role_tag: u8 = match msg.role {
            Role::System => 0,
            Role::User => 1,
            Role::Assistant => 2,
            Role::Tool => 3,
        };
        feed_bytes(&[role_tag]);
        feed_bytes(msg.content.as_bytes());
    }
    h
}

fn truncate_utf8(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

fn build_bounded_feedback(verifiers: &[loup::VerifierSignal], max_bytes: usize) -> String {
    let header = "Verifier feedback from previous attempt:";
    let mut feedback = String::with_capacity(header.len().min(max_bytes));
    feedback.push_str(truncate_utf8(header, max_bytes));

    // Write failing verifier IDs and verdicts FIRST, reserving the bare `\n- <id>: FAIL` line
    // for every remaining failure before spending budget on detail previews or passing checks so
    // passing verifiers or verbose earlier previews can never starve a failing verifier.
    let failing: Vec<&loup::VerifierSignal> = verifiers.iter().filter(|s| !s.passed).collect();
    let passing: Vec<&loup::VerifierSignal> = verifiers.iter().filter(|s| s.passed).collect();

    let bare_fail_len = |s: &loup::VerifierSignal| -> usize {
        "\n- ".len() + s.verifier_id.as_str().len() + ": FAIL".len()
    };
    let mut failing_bare_remaining: usize = failing.iter().map(|s| bare_fail_len(s)).sum();
    for signal in failing {
        if feedback.len() >= max_bytes {
            break;
        }
        failing_bare_remaining = failing_bare_remaining.saturating_sub(bare_fail_len(signal));
        let mut entry = String::new();
        entry.push_str("\n- ");
        entry.push_str(signal.verifier_id.as_str());
        entry.push_str(": FAIL");
        let spare_for_detail = max_bytes
            .saturating_sub(feedback.len())
            .saturating_sub(entry.len())
            .saturating_sub(failing_bare_remaining);
        if spare_for_detail > 3 {
            let detail_cap = spare_for_detail.saturating_sub(3).min(256);
            let detail_preview = truncate_utf8(&signal.detail, detail_cap);
            entry.push_str(" (");
            entry.push_str(detail_preview);
            entry.push(')');
        }
        let remaining = max_bytes.saturating_sub(feedback.len());
        feedback.push_str(truncate_utf8(&entry, remaining));
    }

    for signal in passing {
        if feedback.len() >= max_bytes {
            break;
        }
        let mut entry = String::new();
        entry.push_str("\n- ");
        entry.push_str(signal.verifier_id.as_str());
        entry.push_str(": PASS");
        let spare_for_detail = max_bytes
            .saturating_sub(feedback.len())
            .saturating_sub(entry.len());
        if spare_for_detail > 3 {
            let detail_cap = spare_for_detail.saturating_sub(3).min(256);
            let detail_preview = truncate_utf8(&signal.detail, detail_cap);
            entry.push_str(" (");
            entry.push_str(detail_preview);
            entry.push(')');
        }
        let remaining = max_bytes.saturating_sub(feedback.len());
        feedback.push_str(truncate_utf8(&entry, remaining));
    }
    feedback
}

/// Deterministic 64-bit FNV-1a fingerprint over `(route_id, retained_reply_prefix,
/// bounded_retry_feedback)` used to detect identical failure oscillation cycles.
///
/// Hashes strictly the exact UTF-8-truncated reply (`MAX_STORED_REPLY_BYTES`) and bounded
/// verifier feedback (`MAX_FEEDBACK_BYTES`, which encodes retained verifier IDs, verdicts, and
/// clipped previews) that enter retry history, so changes confined to clipped reply suffixes or
/// fully clipped verifier entries never trigger spurious billable retries.
pub fn episode_fingerprint(episode: &EpisodeRecord) -> u64 {
    let retained_reply = truncate_utf8(&episode.response.content, MAX_STORED_REPLY_BYTES);
    let feedback = build_bounded_feedback(&episode.verifiers, MAX_FEEDBACK_BYTES);
    episode_fingerprint_with_retained(episode, retained_reply, &feedback)
}

fn episode_fingerprint_with_retained(
    episode: &EpisodeRecord,
    retained_reply: &str,
    feedback: &str,
) -> u64 {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;
    let mut h = OFFSET_BASIS;
    let mut feed = |bytes: &[u8]| {
        for b in (bytes.len() as u64).to_le_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(PRIME);
        }
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(PRIME);
        }
    };
    feed(episode.route_id.as_str().as_bytes());
    feed(retained_reply.as_bytes());
    feed(feedback.as_bytes());
    h
}

#[cfg(test)]
mod tests {
    use super::*;
    use loup::{ChatResponse, LeaseGeneration, Offset, PolicyVersion, TokenUsage, VerifierSignal};

    fn reserve_for(
        session: SessionId,
        first_request_id: RequestId,
        max_turns: u32,
    ) -> RequestIdReservation {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));
        alloc
            .reserve_at(session, first_request_id, max_turns, Offset(0))
            .unwrap()
    }

    fn fake_episode(id: u64, content: &str, passed: bool, score_bps: i32) -> EpisodeRecord {
        EpisodeRecord {
            episode_id: EpisodeId(id),
            partition: PartitionId(0),
            log_offset: Offset(id),
            session: SessionId(7),
            request_id: RequestId(id),
            task_group: None,
            policy_version: PolicyVersion(1),
            route_id: ValidatedName::new("mock-fast").unwrap(),
            response: ChatResponse {
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("mock-fast").unwrap(),
                content: String::from(content),
                usage: TokenUsage {
                    prompt_tokens: 16,
                    completion_tokens: 16,
                    cached_tokens: 0,
                },
                latency_us: 200,
            },
            cost_micro_usd: 100,
            verifiers: alloc::vec![VerifierSignal::new(
                ValidatedName::new("check").unwrap(),
                passed,
                score_bps,
                1,
                if passed { "ok" } else { "failed" },
            )],
            stages: Vec::new(),
        }
    }

    #[test]
    fn oscillation_detector_halts_on_repeated_identical_failure() {
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(7),
            expires_at: Tick(100),
        };
        let mut kernel = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 10,
                max_consecutive_failures: 10,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 10),
            lease,
            "fix the theorem",
            None,
            None,
        )
        .unwrap();

        let _ = kernel.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        assert!(
            kernel
                .observe_episode(
                    &fake_episode(0, "same wrong answer", false, -5000),
                    SpendBasis::Measured,
                )
                .unwrap()
                .is_none()
        );
        let _ = kernel.next_command(Epoch(1), Some(lease), Tick(2)).unwrap();
        let stop = kernel
            .observe_episode(
                &fake_episode(1, "same wrong answer", false, -5000),
                SpendBasis::Measured,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            stop,
            AutopilotCommand::Halt {
                reason: HaltReason::OscillationDetected { .. },
                turns_executed: 2
            }
        ));
    }

    #[test]
    fn expired_lease_halts_before_dispatching_turn() {
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(7),
            expires_at: Tick(10),
        };
        let mut kernel = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(
                SessionId(7),
                RequestId(0),
                AutopilotConfig::default().max_turns,
            ),
            lease,
            "refactor parser",
            None,
            None,
        )
        .unwrap();
        let cmd = kernel
            .next_command(Epoch(1), Some(lease), Tick(10))
            .unwrap();
        assert!(matches!(
            cmd,
            AutopilotCommand::Halt {
                reason: HaltReason::LeaseExpired {
                    expires_at: Tick(10),
                    now_tick: Tick(10),
                },
                turns_executed: 0
            }
        ));
    }

    #[test]
    fn autopilot_enforces_lease_owner_epoch_fencing_episode_binding_and_terminal_immutability() {
        let foreign_lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(99),
            expires_at: Tick(100),
        };
        let default_turns = AutopilotConfig::default().max_turns;
        assert_eq!(
            AutopilotKernel::new(
                AutopilotConfig::default(),
                reserve_for(SessionId(7), RequestId(0), default_turns),
                foreign_lease,
                "goal",
                None,
                None,
            )
            .unwrap_err(),
            AutopilotError::LeaseHolderMismatch {
                expected: SessionId(7),
                actual: SessionId(99),
            }
        );

        let lease_gen2 = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(2),
            holder: SessionId(7),
            expires_at: Tick(100),
        };
        let mut kernel = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(10), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();

        // Downgrading generation or switching lease holder is rejected.
        assert_eq!(
            kernel
                .update_lease(LeaseToken {
                    generation: LeaseGeneration(1),
                    ..lease_gen2
                })
                .unwrap_err(),
            AutopilotError::LeaseDowngrade
        );
        assert_eq!(
            kernel.update_lease(foreign_lease).unwrap_err(),
            AutopilotError::LeaseHolderMismatch {
                expected: SessionId(7),
                actual: SessionId(99),
            }
        );

        // Wrong request_id or wrong session episode is rejected without corrupting state.
        let dispatch = kernel
            .next_command(Epoch(1), Some(lease_gen2), Tick(1))
            .unwrap();
        let AutopilotCommand::DispatchTurn {
            lease: dispatched_lease,
            request: dispatched_req,
            ..
        } = dispatch
        else {
            panic!("expected DispatchTurn");
        };
        assert_eq!(dispatched_lease, lease_gen2);
        assert_eq!(dispatched_req.prompt_tokens_upper_bound, None);
        let wrong_req = fake_episode(99, "ok", true, 10_000);
        assert_eq!(
            kernel
                .observe_episode(&wrong_req, SpendBasis::Measured)
                .unwrap_err(),
            AutopilotError::EpisodeMismatch {
                expected_partition: PartitionId(0),
                observed_partition: PartitionId(0),
                expected_session: SessionId(7),
                observed_session: SessionId(7),
                expected_request_id: RequestId(10),
                observed_request_id: RequestId(99),
            }
        );

        // Foreign partition episode with matching (session, request_id) and high offset is
        // rejected BEFORE mutating spend, offsets, or completion state.
        let mut foreign_part = fake_episode(10, "foreign pass", true, 10_000);
        foreign_part.partition = PartitionId(1);
        foreign_part.log_offset = Offset(500);
        assert_eq!(
            kernel
                .observe_episode(&foreign_part, SpendBasis::Measured)
                .unwrap_err(),
            AutopilotError::EpisodeMismatch {
                expected_partition: PartitionId(0),
                observed_partition: PartitionId(1),
                expected_session: SessionId(7),
                observed_session: SessionId(7),
                expected_request_id: RequestId(10),
                observed_request_id: RequestId(10),
            }
        );
        assert_eq!(kernel.turns_executed(), 0);
        assert_eq!(kernel.total_tokens(), 0);
        assert!(matches!(
            kernel.state(),
            AutopilotState::AwaitingTurn { .. }
        ));

        // Matching episode completes the run, and terminal cancel is rejected.
        let good = fake_episode(10, "verified", true, 10_000);
        assert!(matches!(
            kernel.observe_episode(&good, SpendBasis::Measured).unwrap(),
            Some(AutopilotCommand::Finish {
                episode_id: EpisodeId(10),
                turns_executed: 1
            })
        ));
        assert!(matches!(
            kernel.cancel().unwrap_err(),
            AutopilotError::AlreadyTerminal(AutopilotState::Completed { .. })
        ));

        // Epoch fencing produces EpochFenced rather than LeaseExpired.
        let mut fenced = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        assert!(matches!(
            fenced
                .next_command(Epoch(2), Some(lease_gen2), Tick(1))
                .unwrap(),
            AutopilotCommand::Halt {
                reason: HaltReason::EpochFenced {
                    lease_epoch: Epoch(1),
                    current_epoch: Epoch(2),
                },
                turns_executed: 0,
            }
        ));

        // Same-epoch lease release (None) or replacement (newer generation) halts with LeaseRevoked.
        let mut released = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        assert!(matches!(
            released.next_command(Epoch(1), None, Tick(1)).unwrap(),
            AutopilotCommand::Halt {
                reason: HaltReason::LeaseRevoked,
                turns_executed: 0,
            }
        ));
        let newer_grant = LeaseToken {
            generation: LeaseGeneration(3),
            ..lease_gen2
        };
        let mut replaced = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        assert!(matches!(
            replaced
                .next_command(Epoch(1), Some(newer_grant), Tick(1))
                .unwrap(),
            AutopilotCommand::Halt {
                reason: HaltReason::LeaseRevoked,
                turns_executed: 0,
            }
        ));

        // Same (epoch, generation) with tampered expires_at is rejected as a lease downgrade,
        // and regressing tick samples are rejected with TickRegression.
        let mut ticked = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        assert_eq!(
            ticked
                .update_lease(LeaseToken {
                    expires_at: Tick(999),
                    ..lease_gen2
                })
                .unwrap_err(),
            AutopilotError::LeaseDowngrade
        );
        let _ = ticked
            .next_command(Epoch(1), Some(lease_gen2), Tick(10))
            .unwrap();
        let _ = ticked
            .observe_episode(
                &fake_episode(0, "try-1", false, -1000),
                SpendBasis::Measured,
            )
            .unwrap();
        assert_eq!(
            ticked
                .next_command(Epoch(1), Some(lease_gen2), Tick(9))
                .unwrap_err(),
            AutopilotError::TickRegression {
                observed: Tick(9),
                high_water: Tick(10),
            }
        );

        // Spending strictly above the cost ceiling halts immediately, whereas spending EXACTLY
        // the positive cost ceiling permits a subsequent turn to route to a zero-cost route.
        let mut over_cost = AutopilotKernel::new(
            AutopilotConfig {
                max_total_cost_micro_usd: 99,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = over_cost
            .next_command(Epoch(1), Some(lease_gen2), Tick(1))
            .unwrap();
        let cost_halt = over_cost
            .observe_episode(
                &fake_episode(0, "try-1", false, -1000),
                SpendBasis::Measured,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            cost_halt,
            AutopilotCommand::Halt {
                reason: HaltReason::CostBudgetExhausted,
                turns_executed: 1,
            }
        ));

        let mut exact_cost = AutopilotKernel::new(
            AutopilotConfig {
                max_total_cost_micro_usd: 100,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease_gen2,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = exact_cost
            .next_command(Epoch(1), Some(lease_gen2), Tick(1))
            .unwrap();
        assert!(
            exact_cost
                .observe_episode(
                    &fake_episode(0, "paid-fail", false, -1000),
                    SpendBasis::Measured
                )
                .unwrap()
                .is_none()
        );
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: rem_tok,
            request: free_req,
            ..
        } = exact_cost
            .next_command(Epoch(1), Some(lease_gen2), Tick(2))
            .unwrap()
        else {
            panic!("expected DispatchTurn after exact-ceiling spend");
        };
        assert_eq!(free_req.max_cost_micro_usd, Some(0));
        let mixed_cost_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("paid-only").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("paid-only").unwrap(),
                    max_context_tokens: 4096,
                    cost_in_micro_usd_per_1k: 1_000,
                    cost_out_micro_usd_per_1k: 1_000,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("free-local").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("free-local").unwrap(),
                    max_context_tokens: 4096,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let free_sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &mixed_cost_policy,
            rem_tok,
            &free_req,
            |_, _| Some(32),
        )
        .unwrap();
        assert_eq!(free_sel.target.route_id.as_str(), "free-local");
        assert_eq!(free_sel.estimated_cost_micro_usd, 0);
        let mut free_pass = fake_episode(1, "free-ok", true, 10_000);
        free_pass.cost_micro_usd = 0;
        assert!(matches!(
            exact_cost
                .observe_episode(&free_pass, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Finish {
                episode_id: EpisodeId(1),
                turns_executed: 2,
            })
        ));
    }

    #[test]
    fn autopilot_enforces_token_reserve_ceiling_on_passing_turn_and_dispatch_failures() {
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(7),
            expires_at: Tick(100),
        };
        let default_turns = AutopilotConfig::default().max_turns;
        // Passing turn at exact cost/token ceiling succeeds, whereas over-limit passing turn halts.
        let mut exact_k = AutopilotKernel::new(
            AutopilotConfig {
                max_total_tokens: 300,
                max_total_cost_micro_usd: 100,
                max_output_tokens_per_turn: 500,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget,
            request,
            ..
        } = exact_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        assert_eq!(remaining_token_budget, 300);
        // Output tokens are capped to remaining_token_budget and refined per route via feasible_output_tokens.
        assert_eq!(request.max_output_tokens, 300);
        assert_eq!(
            AutopilotKernel::feasible_output_tokens(200, 150, 500),
            Some(50)
        );
        assert_eq!(AutopilotKernel::feasible_output_tokens(200, 200, 500), None);
        assert!(AutopilotKernel::route_fits_token_budget(
            remaining_token_budget,
            100,
            200
        ));
        assert!(!AutopilotKernel::route_fits_token_budget(
            remaining_token_budget,
            290,
            20
        ));
        // A 600-byte prompt with a 200-token ceiling is NOT rejected before route-specific bounds.
        let mut wide_prompt_k = AutopilotKernel::new(
            AutopilotConfig {
                max_total_tokens: 200,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "a".repeat(600),
            None,
            None,
        )
        .unwrap();
        assert!(matches!(
            wide_prompt_k
                .next_command(Epoch(1), Some(lease), Tick(1))
                .unwrap(),
            AutopilotCommand::DispatchTurn {
                remaining_token_budget: 200,
                ..
            }
        ));
        // Cancelling an in-flight turn returns CancelPending (not terminal Halt) until late spend settles.
        assert_eq!(
            wide_prompt_k.cancel().unwrap(),
            AutopilotCommand::CancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                request_id: RequestId(0),
            }
        );
        assert!(matches!(
            wide_prompt_k.state(),
            AutopilotState::Cancelling { .. }
        ));
        let late_ep = fake_episode(0, "late reply", true, 10_000);
        assert!(matches!(
            wide_prompt_k
                .observe_episode(&late_ep, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::Cancelled,
                turns_executed: 1,
            })
        ));
        assert_eq!(wide_prompt_k.turns_executed(), 1);
        assert_eq!(wide_prompt_k.total_tokens(), 32);
        assert_eq!(wide_prompt_k.total_cost_micro_usd(), 100);
        assert_eq!(
            wide_prompt_k.state(),
            AutopilotState::Halted(HaltReason::Cancelled)
        );

        // Route selection evaluates each candidate's verified prompt bound and feasible output cap
        // together (e.g. remaining=300, candidate A context=300 prompt=100 -> cap 200;
        // candidate B context=250 prompt=100 -> cap 150).
        let cap_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                RouteTarget {
                    route_id: ValidatedName::new("tight-300").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("tight-300").unwrap(),
                    max_context_tokens: 300,
                    cost_in_micro_usd_per_1k: 1_000,
                    cost_out_micro_usd_per_1k: 1_000,
                    weight: 10,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("tight-250").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("tight-250").unwrap(),
                    max_context_tokens: 250,
                    cost_in_micro_usd_per_1k: 1_000,
                    cost_out_micro_usd_per_1k: 1_000,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        let mut req_a = request.clone();
        req_a.route_hint = Some(ValidatedName::new("tight-300").unwrap());
        req_a.max_cost_micro_usd = Some(300);
        let sel_a =
            AutopilotKernel::select_turn_route(PartitionId(0), &cap_policy, 300, &req_a, |_, _| {
                Some(100)
            })
            .unwrap();
        assert_eq!(sel_a.max_output_tokens, 200);
        assert_eq!(sel_a.request.max_output_tokens, 200);
        assert_eq!(sel_a.request.prompt_tokens_upper_bound, Some(100));
        let mut req_b = request.clone();
        req_b.route_hint = Some(ValidatedName::new("tight-250").unwrap());
        req_b.max_cost_micro_usd = Some(250);
        let sel_b =
            AutopilotKernel::select_turn_route(PartitionId(0), &cap_policy, 300, &req_b, |_, _| {
                Some(100)
            })
            .unwrap();
        assert_eq!(sel_b.max_output_tokens, 150);
        assert_eq!(sel_b.request.max_output_tokens, 150);

        // Route hint matching `target.model` when `route_id` differs succeeds, and missing bounds /
        // exhausted remaining token headroom return distinct typed TurnRouteError outcomes.
        let model_alias_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("route-alias").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("distinct-model").unwrap(),
                max_context_tokens: 4096,
                cost_in_micro_usd_per_1k: 0,
                cost_out_micro_usd_per_1k: 0,
                weight: 10,
                enabled: true,
            }],
        };
        let mut model_hint_req = request.clone();
        model_hint_req.route_hint = Some(ValidatedName::new("distinct-model").unwrap());
        let sel_model = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &model_alias_policy,
            300,
            &model_hint_req,
            |_, _| Some(100),
        )
        .unwrap();
        assert_eq!(sel_model.target.route_id.as_str(), "route-alias");
        assert_eq!(
            AutopilotKernel::select_turn_route(
                PartitionId(0),
                &model_alias_policy,
                300,
                &model_hint_req,
                |_, _| { None }
            )
            .unwrap_err(),
            TurnRouteError::MissingTokenBound
        );
        assert_eq!(
            AutopilotKernel::select_turn_route(
                PartitionId(0),
                &model_alias_policy,
                100,
                &model_hint_req,
                |_, _| { Some(100) }
            )
            .unwrap_err(),
            TurnRouteError::TokenBudgetExhausted
        );

        // Changed retained verifier diagnostics permit retry; changes ONLY in clipped diagnostic
        // suffixes (> 256 bytes / > MAX_FEEDBACK_BYTES) still halt with OscillationDetected.
        let mut diag_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 6,
                max_consecutive_failures: 6,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 6),
            lease,
            "fix proof",
            None,
            None,
        )
        .unwrap();
        let _ = diag_k.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        let mut ep1 = fake_episode(0, "same reply", false, -5_000);
        ep1.verifiers[0].detail = String::from("missing lemma A");
        assert!(
            diag_k
                .observe_episode(&ep1, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = diag_k.next_command(Epoch(1), Some(lease), Tick(2)).unwrap();
        let mut ep2 = fake_episode(1, "same reply", false, -5_000);
        ep2.verifiers[0].detail = alloc::format!("{}-suffix-1", "p".repeat(300));
        assert!(
            diag_k
                .observe_episode(&ep2, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = diag_k.next_command(Epoch(1), Some(lease), Tick(3)).unwrap();
        let mut ep3 = fake_episode(2, "same reply", false, -5_000);
        ep3.verifiers[0].detail = alloc::format!("{}-suffix-2", "p".repeat(300));
        assert!(matches!(
            diag_k.observe_episode(&ep3, SpendBasis::Measured).unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::OscillationDetected { .. },
                turns_executed: 3,
            })
        ));

        // Conservative per-verifier preview charging prevents undercharging a 2048-byte first
        // diagnostic followed by 256 one-byte diagnostics.
        let mut skew_k = AutopilotKernel::new(
            AutopilotConfig {
                work_budget: WorkBudget::new(800, 4, 4),
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = skew_k.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        let mut skew_verifs = Vec::with_capacity(257);
        skew_verifs.push(VerifierSignal::new(
            ValidatedName::new("v0").unwrap(),
            false,
            -1_000,
            1,
            "a".repeat(2_048),
        ));
        for idx in 1..=256usize {
            skew_verifs.push(VerifierSignal::new(
                ValidatedName::new(alloc::format!("v{idx}")).unwrap(),
                false,
                -1_000,
                1,
                "x",
            ));
        }
        let mut skew_ep = fake_episode(0, "", false, -1_000);
        skew_ep.verifiers = skew_verifs;
        let used_before = skew_k.work_usage().read_words;
        assert!(matches!(
            skew_k
                .observe_episode(&skew_ep, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::WorkBudgetExceeded(_),
                turns_executed: 1,
            })
        ));
        // 257 verifiers require >= 257*2 (id+tag) + 32 (first preview) + 256 (1-byte previews) = 802 > remaining.
        assert_eq!(skew_k.work_usage().read_words, used_before);

        // Mixed routing seed reaches every weighted arm (including middle arm for [8, 23, 31]).
        let policy = loup::RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![
                loup::RouteTarget {
                    route_id: ValidatedName::new("w8").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("w8").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 8,
                    enabled: true,
                },
                loup::RouteTarget {
                    route_id: ValidatedName::new("w23").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("w23").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 23,
                    enabled: true,
                },
                loup::RouteTarget {
                    route_id: ValidatedName::new("w31").unwrap(),
                    provider: ValidatedName::new("mock").unwrap(),
                    model: ValidatedName::new("w31").unwrap(),
                    max_context_tokens: 8192,
                    cost_in_micro_usd_per_1k: 0,
                    cost_out_micro_usd_per_1k: 0,
                    weight: 31,
                    enabled: true,
                },
            ],
        };
        let mut hit_routes = BTreeSet::new();
        for s in 0..64u64 {
            let l = LeaseToken {
                holder: SessionId(s),
                ..lease
            };
            let mut k = AutopilotKernel::new(
                AutopilotConfig::default(),
                reserve_for(SessionId(s), RequestId(0), default_turns),
                l,
                "goal",
                None,
                None,
            )
            .unwrap();
            let AutopilotCommand::DispatchTurn { mut request, .. } =
                k.next_command(Epoch(1), Some(l), Tick(1)).unwrap()
            else {
                panic!("expected DispatchTurn");
            };
            request.prompt_tokens_upper_bound = Some(32);
            let picked = policy.select(&request).unwrap();
            hit_routes.insert(String::from(picked.primary.route_id.as_str()));
        }
        assert_eq!(hit_routes.len(), 3);

        // Long verifier identifier + diagnostic detail are charged conservatively against WorkMeter.
        let mut verifier_meter_k = AutopilotKernel::new(
            AutopilotConfig {
                work_budget: WorkBudget::new(20, 4, 4),
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = verifier_meter_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let mut heavy_verif = fake_episode(0, "", false, -5_000);
        heavy_verif.verifiers = alloc::vec![VerifierSignal::new(
            ValidatedName::new("v".repeat(64)).unwrap(),
            false,
            -5_000,
            1,
            "d".repeat(256),
        )];
        assert!(matches!(
            verifier_meter_k
                .observe_episode(&heavy_verif, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::WorkBudgetExceeded(_),
                turns_executed: 1,
            })
        ));
        let mut exact_ep = fake_episode(0, "ok", true, 10_000);
        exact_ep.response.usage.prompt_tokens = 200;
        exact_ep.response.usage.completion_tokens = 100;
        exact_ep.cost_micro_usd = 100;
        assert!(matches!(
            exact_k
                .observe_episode(&exact_ep, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Finish {
                episode_id: EpisodeId(0),
                turns_executed: 1,
            })
        ));

        // Checked u64::MAX + 1 token total halts rather than saturating to Finish, while keeping
        // exact u128 measured totals in SpendStatus::Measured.
        let mut max_k = AutopilotKernel::new(
            AutopilotConfig {
                max_total_tokens: u64::MAX,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = max_k.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        let mut overflow_ep = fake_episode(0, "ok", true, 10_000);
        overflow_ep.response.usage.prompt_tokens = u64::MAX;
        overflow_ep.response.usage.completion_tokens = 1;
        assert!(matches!(
            max_k
                .observe_episode(&overflow_ep, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::TokenBudgetExhausted,
                turns_executed: 1,
            })
        ));
        assert_eq!(
            max_k.spend_status(),
            SpendStatus::Measured {
                tokens: u128::from(u64::MAX) + 1,
                cost_micro_usd: 100,
            }
        );

        // WorkMeter refusal on oversized reply still records turn count, episode ID, tokens, and cost.
        let mut tight_meter = AutopilotKernel::new(
            AutopilotConfig {
                work_budget: WorkBudget::new(20, 4, 4),
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: tight_rem,
            request: tight_req,
            ..
        } = tight_meter
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        let tight_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("mock-fast").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("mock-fast").unwrap(),
                max_context_tokens: 4096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 1_000,
                weight: 10,
                enabled: true,
            }],
        };
        let tight_sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &tight_policy,
            tight_rem,
            &tight_req,
            |_, _| Some(16),
        )
        .unwrap();
        let tight_res = tight_sel.spend_reservation();
        tight_meter
            .bind_turn_reservation(tight_res.clone())
            .unwrap();
        let huge_reply = fake_episode(0, &"x".repeat(400), true, 10_000);
        assert!(matches!(
            tight_meter
                .observe_episode(&huge_reply, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::WorkBudgetExceeded(_),
                turns_executed: 1,
            })
        ));
        assert_eq!(tight_meter.turns_executed(), 1);
        assert_eq!(tight_meter.episode_ids(), &[EpisodeId(0)]);
        assert_eq!(tight_meter.total_tokens(), tight_res.max_tokens());
        assert_eq!(
            tight_meter.total_cost_micro_usd(),
            tight_res.max_cost_micro_usd()
        );
        assert_eq!(
            tight_meter.spend_status(),
            SpendStatus::Estimated {
                tokens: u128::from(tight_res.max_tokens()),
                cost_micro_usd: u128::from(tight_res.max_cost_micro_usd()),
                estimated_attempts: 1,
            }
        );
        // Reconciling the estimated episode with final provider-measured usage upgrades to Measured.
        assert_eq!(
            tight_meter
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 30, 95)
                .unwrap(),
            tight_meter.state()
        );
        assert_eq!(
            tight_meter.spend_status(),
            SpendStatus::Measured {
                tokens: 30,
                cost_micro_usd: 95,
            }
        );

        let mut over_k = AutopilotKernel::new(
            AutopilotConfig {
                max_total_tokens: 300,
                max_total_cost_micro_usd: 100,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = over_k.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        let mut over_ep = fake_episode(0, "ok", true, 10_000);
        over_ep.response.usage.prompt_tokens = 201;
        over_ep.response.usage.completion_tokens = 100;
        assert!(matches!(
            over_k
                .observe_episode(&over_ep, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::TokenBudgetExhausted,
                turns_executed: 1,
            })
        ));

        // Dispatch failure distinguishes confirmed no-spend retries, reserved estimated/measured
        // spend, indeterminate timeouts, and rejects foreign-partition/session settlement/reconciliation.
        let mut fail_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_consecutive_failures: 3,
                max_total_tokens: 500,
                max_output_tokens_per_turn: 100,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(5), 4),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = fail_k.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        // Foreign session or partition completion is rejected without mutating state or totals.
        assert_eq!(
            fail_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(99),
                    RequestId(5),
                    DispatchFailure::AccountedSpend {
                        tokens: 50,
                        cost_micro_usd: 10,
                        basis: SpendBasis::Measured,
                        retryable: false,
                    },
                )
                .unwrap_err(),
            AutopilotError::EpisodeMismatch {
                expected_partition: PartitionId(0),
                observed_partition: PartitionId(0),
                expected_session: SessionId(7),
                observed_session: SessionId(99),
                expected_request_id: RequestId(5),
                observed_request_id: RequestId(5),
            }
        );
        assert_eq!(
            fail_k
                .observe_dispatch_failure(
                    PartitionId(9),
                    SessionId(7),
                    RequestId(5),
                    DispatchFailure::NoSpend { retryable: false },
                )
                .unwrap_err(),
            AutopilotError::EpisodeMismatch {
                expected_partition: PartitionId(0),
                observed_partition: PartitionId(9),
                expected_session: SessionId(7),
                observed_session: SessionId(7),
                expected_request_id: RequestId(5),
                observed_request_id: RequestId(5),
            }
        );
        assert_eq!(fail_k.total_tokens(), 0);
        assert!(matches!(
            fail_k.state(),
            AutopilotState::AwaitingTurn { .. }
        ));

        assert!(
            fail_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(7),
                    RequestId(5),
                    DispatchFailure::NoSpend { retryable: true }
                )
                .unwrap()
                .is_none()
        );
        assert_eq!(fail_k.state(), AutopilotState::Ready);
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: fail_rem,
            request: fail_req,
            ..
        } = fail_k.next_command(Epoch(1), Some(lease), Tick(2)).unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        let fail_sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &tight_policy,
            fail_rem,
            &fail_req,
            |_, _| Some(20),
        )
        .unwrap();
        // Verified reservation is 20 prompt + 100 output = 120 tokens, 120 micro-USD.
        let fail_res = fail_sel.spend_reservation();
        assert_eq!(fail_res.max_tokens(), 120);
        assert_eq!(fail_res.max_cost_micro_usd(), 120);
        fail_k.bind_turn_reservation(fail_res).unwrap();
        // Settling at a lower estimate (100 tokens, 25 micro-USD) keeps the full verified
        // reservation (120 tokens, 120 micro-USD) charged AND defers the next retry turn in
        // AwaitingBillingSettlement until measured reconciliation arrives!
        assert_eq!(
            fail_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(7),
                    RequestId(6),
                    DispatchFailure::AccountedSpend {
                        tokens: 100,
                        cost_micro_usd: 25,
                        basis: SpendBasis::Estimated,
                        retryable: true,
                    },
                )
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: None,
                turns_executed: 2,
                pending_attempts: 1,
            })
        );
        assert_eq!(fail_k.total_tokens(), 120);
        assert_eq!(fail_k.total_cost_micro_usd(), 120);
        assert_eq!(
            fail_k.spend_status(),
            SpendStatus::Estimated {
                tokens: 120,
                cost_micro_usd: 120,
                estimated_attempts: 1,
            }
        );
        // Next turn cannot be authorized while RequestId(6) is still estimated.
        assert!(matches!(
            fail_k
                .next_command(Epoch(1), Some(lease), Tick(3))
                .unwrap_err(),
            AutopilotError::NotReady(AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts: 1,
                cancelled: false,
            })
        ));
        // Reconciling RequestId(6) to final measured spend (90 tokens, 20 micro-USD) unlocks Ready.
        assert_eq!(
            fail_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(6), 90, 20)
                .unwrap(),
            AutopilotState::Ready
        );
        assert_eq!(
            fail_k.spend_status(),
            SpendStatus::Measured {
                tokens: 90,
                cost_micro_usd: 20,
            }
        );
        let _ = fail_k.next_command(Epoch(1), Some(lease), Tick(3)).unwrap();
        let halted = fail_k
            .observe_dispatch_failure(
                PartitionId(0),
                SessionId(7),
                RequestId(7),
                DispatchFailure::IndeterminateSpend,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            halted,
            AutopilotCommand::Halt {
                reason: HaltReason::IndeterminateSpend {
                    partition: PartitionId(0),
                    session: SessionId(7),
                    request_id: RequestId(7),
                    cancelled: false,
                },
                turns_executed: 3,
            }
        ));
        assert!(fail_k.has_unresolved_spend());
        assert_eq!(
            fail_k.unresolved_spend_attempt(),
            Some((PartitionId(0), SessionId(7), RequestId(7)))
        );
        assert_eq!(
            fail_k.spend_status(),
            SpendStatus::Unresolved {
                accounted_tokens: 90,
                accounted_cost_micro_usd: 20,
                partition: PartitionId(0),
                session: SessionId(7),
                unresolved_request_id: RequestId(7),
            }
        );
        // Foreign session or partition reconciliation is rejected without mutating state or totals.
        assert_eq!(
            fail_k
                .reconcile_spend(PartitionId(0), SessionId(99), RequestId(7), 40, 12)
                .unwrap_err(),
            AutopilotError::NoReconcilableSpend {
                partition: PartitionId(0),
                session: SessionId(99),
                request_id: RequestId(7),
            }
        );
        assert_eq!(
            fail_k
                .reconcile_spend(PartitionId(2), SessionId(7), RequestId(7), 40, 12)
                .unwrap_err(),
            AutopilotError::NoReconcilableSpend {
                partition: PartitionId(2),
                session: SessionId(7),
                request_id: RequestId(7),
            }
        );
        assert!(fail_k.has_unresolved_spend());
        assert_eq!(
            fail_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(7), 40, 12)
                .unwrap(),
            AutopilotState::Halted(HaltReason::DispatchFailed)
        );
        assert!(!fail_k.has_unresolved_spend());
        assert_eq!(
            fail_k.spend_status(),
            SpendStatus::Measured {
                tokens: 130,
                cost_micro_usd: 32,
            }
        );

        // Conservative reservation + deferred retry regression: with a 100-token ceiling,
        // settling turn 0 at an estimate of 20 tokens when its verified reservation was 100 tokens
        // holds all 100 tokens charged and defers retry in AwaitingBillingSettlement until measured
        // spend arrives; reconciling to 100 halts with TokenBudgetExhausted.
        let mut full_res_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_total_tokens: 100,
                max_output_tokens_per_turn: 60,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 4),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: rem100,
            request: req100,
            ..
        } = full_res_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        let sel100 = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &tight_policy,
            rem100,
            &req100,
            |_, _| Some(40),
        )
        .unwrap();
        assert_eq!(sel100.spend_reservation().max_tokens(), 100);
        full_res_k
            .bind_turn_reservation(sel100.spend_reservation())
            .unwrap();
        assert_eq!(
            full_res_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(7),
                    RequestId(0),
                    DispatchFailure::AccountedSpend {
                        tokens: 20,
                        cost_micro_usd: 20,
                        basis: SpendBasis::Estimated,
                        retryable: true,
                    },
                )
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: None,
                turns_executed: 1,
                pending_attempts: 1,
            })
        );
        assert_eq!(full_res_k.total_tokens(), 100);
        assert!(matches!(
            full_res_k
                .next_command(Epoch(1), Some(lease), Tick(2))
                .unwrap_err(),
            AutopilotError::NotReady(AutopilotState::AwaitingBillingSettlement { .. })
        ));
        assert_eq!(
            full_res_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 100, 100)
                .unwrap(),
            AutopilotState::Halted(HaltReason::TokenBudgetExhausted)
        );

        // Deferred retry budget accuracy regression: cap 100 micro-USD, turn 0 estimated at 30
        // (verified reservation 30) defers turn 1 until reconciled; when reconciled upward to 80,
        // turn 1 receives max_cost_micro_usd = Some(20) (NEVER 70!).
        let mut partial_res_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_total_tokens: 100,
                max_total_cost_micro_usd: 100,
                max_output_tokens_per_turn: 20,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 4),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: rem_p0,
            request: req_p0,
            ..
        } = partial_res_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        let sel_p0 = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &tight_policy,
            rem_p0,
            &req_p0,
            |_, _| Some(10),
        )
        .unwrap();
        assert_eq!(sel_p0.spend_reservation().max_tokens(), 30);
        assert_eq!(sel_p0.spend_reservation().max_cost_micro_usd(), 30);
        partial_res_k
            .bind_turn_reservation(sel_p0.spend_reservation())
            .unwrap();
        let mut low_est_ep = fake_episode(0, "try-1", false, -1_000);
        low_est_ep.response.usage.prompt_tokens = 10;
        low_est_ep.response.usage.completion_tokens = 10;
        low_est_ep.cost_micro_usd = 20;
        assert_eq!(
            partial_res_k
                .observe_episode(&low_est_ep, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: None,
                turns_executed: 1,
                pending_attempts: 1,
            })
        );
        assert_eq!(partial_res_k.total_tokens(), 30);
        assert_eq!(partial_res_k.total_cost_micro_usd(), 30);
        // Turn 1 cannot be authorized while turn 0 is still unmeasured.
        assert!(matches!(
            partial_res_k
                .next_command(Epoch(1), Some(lease), Tick(2))
                .unwrap_err(),
            AutopilotError::NotReady(AutopilotState::AwaitingBillingSettlement { .. })
        ));
        // Reconciling turn 0 upward to 60 tokens and 80 micro-USD leaves exact 40 tokens / 20 micro-USD.
        assert_eq!(
            partial_res_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 60, 80)
                .unwrap(),
            AutopilotState::Ready
        );
        let AutopilotCommand::DispatchTurn {
            remaining_token_budget: rem_p1,
            request: req_p1,
            ..
        } = partial_res_k
            .next_command(Epoch(1), Some(lease), Tick(2))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        assert_eq!(rem_p1, 40);
        assert_eq!(req_p1.max_cost_micro_usd, Some(20));

        // Without a bound conservative reservation, Estimated settlement refuses both retry and
        // unverified Finish, halting fail-closed with IndeterminateSpend.
        let mut unres_fail_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_total_tokens: 100,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 4),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = unres_fail_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        assert!(matches!(
            unres_fail_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(7),
                    RequestId(0),
                    DispatchFailure::AccountedSpend {
                        tokens: 20,
                        cost_micro_usd: 5,
                        basis: SpendBasis::Estimated,
                        retryable: true,
                    },
                )
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::IndeterminateSpend {
                    partition: PartitionId(0),
                    session: SessionId(7),
                    request_id: RequestId(0),
                    cancelled: false,
                },
                turns_executed: 1,
            })
        ));
        let mut unres_ep_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_total_tokens: 100,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 4),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = unres_ep_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        assert!(matches!(
            unres_ep_k
                .observe_episode(&fake_episode(0, "ok", true, 10_000), SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::IndeterminateSpend {
                    partition: PartitionId(0),
                    session: SessionId(7),
                    request_id: RequestId(0),
                    cancelled: false,
                },
                turns_executed: 1,
            })
        ));

        // Cancelling an in-flight turn that settles as IndeterminateSpend still exposes unresolved
        // spend (`cancelled: true`) rather than masquerading as a fully settled Cancelled halt.
        let mut cancel_indet = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(7), RequestId(0), default_turns),
            lease,
            "goal",
            None,
            None,
        )
        .unwrap();
        let _ = cancel_indet
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        assert_eq!(
            cancel_indet.cancel().unwrap(),
            AutopilotCommand::CancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                request_id: RequestId(0),
            }
        );
        let indet_cancel_halt = cancel_indet
            .observe_dispatch_failure(
                PartitionId(0),
                SessionId(7),
                RequestId(0),
                DispatchFailure::IndeterminateSpend,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            indet_cancel_halt,
            AutopilotCommand::Halt {
                reason: HaltReason::IndeterminateSpend {
                    partition: PartitionId(0),
                    session: SessionId(7),
                    request_id: RequestId(0),
                    cancelled: true,
                },
                turns_executed: 1,
            }
        ));
        assert_eq!(
            cancel_indet
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 50, 10)
                .unwrap(),
            AutopilotState::Halted(HaltReason::Cancelled)
        );
        assert_eq!(
            cancel_indet.state(),
            AutopilotState::Halted(HaltReason::Cancelled)
        );

        // Cost-constrained route selection reduces output cap to the largest positive value
        // fitting the remaining micro-USD budget (100 prompt + 50 output = 150 micro-USD <= 150).
        let cost_policy = loup::RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![loup::RouteTarget {
                route_id: ValidatedName::new("metered").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("metered").unwrap(),
                max_context_tokens: 1_000,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 1_000,
                weight: 10,
                enabled: true,
            }],
        };
        let cost_req = ChatRequest {
            session: SessionId(7),
            request_id: RequestId(99),
            route_hint: None,
            messages: alloc::vec![ModelMessage::new(Role::User, "solve")],
            max_output_tokens: 200,
            max_cost_micro_usd: Some(150),
            routing_seed: 0,
            task_group: None,
            prompt_tokens_upper_bound: None,
        };
        let sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &cost_policy,
            1_000,
            &cost_req,
            |_, _| Some(100),
        )
        .unwrap();
        assert_eq!(sel.max_output_tokens, 50);
        assert_eq!(sel.estimated_cost_micro_usd, 150);
        assert_eq!(sel.request.max_output_tokens, 50);
        assert_eq!(
            sel.eligible_routes,
            alloc::vec![ValidatedName::new("metered").unwrap()]
        );

        // When even 1 output token exceeds the remaining micro-USD budget, NoEligibleRoute is returned.
        let impossible_req = ChatRequest {
            max_cost_micro_usd: Some(100),
            ..cost_req
        };
        assert_eq!(
            AutopilotKernel::select_turn_route(
                PartitionId(0),
                &cost_policy,
                1_000,
                &impossible_req,
                |_, _| Some(100)
            )
            .unwrap_err(),
            TurnRouteError::NoEligibleRoute
        );

        // Cross-partition reservation swap and route/policy mismatch regression:
        // Two partitions emitting turns with identical (session, request_id, goal, config)
        // cannot swap reservations, and settlement rejects any episode whose (policy_version,
        // route_id) differs from the bound selection.
        let swap_cfg = AutopilotConfig {
            max_turns: 2,
            max_total_tokens: 200,
            max_total_cost_micro_usd: 1_000,
            max_output_tokens_per_turn: 40,
            ..AutopilotConfig::default()
        };
        let mut alloc_p0 = SessionRequestAllocator::new(PartitionId(0));
        let mut alloc_p1 = SessionRequestAllocator::new(PartitionId(1));
        let mut part0_k = AutopilotKernel::new(
            swap_cfg,
            alloc_p0
                .reserve_at(SessionId(7), RequestId(0), 2, Offset(0))
                .unwrap(),
            lease,
            "same goal",
            None,
            None,
        )
        .unwrap();
        let mut part1_k = AutopilotKernel::new(
            swap_cfg,
            alloc_p1
                .reserve_at(SessionId(7), RequestId(0), 2, Offset(0))
                .unwrap(),
            lease,
            "same goal",
            None,
            None,
        )
        .unwrap();
        let _ = part0_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = part1_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let cheap_p1_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("mock-fast").unwrap(),
                provider: ValidatedName::new("mock").unwrap(),
                model: ValidatedName::new("mock-fast").unwrap(),
                max_context_tokens: 4096,
                cost_in_micro_usd_per_1k: 0,
                cost_out_micro_usd_per_1k: 0,
                weight: 10,
                enabled: true,
            }],
        };
        let sel_p1 = part1_k
            .reserve_turn_route(&cheap_p1_policy, |_, _| Some(10))
            .unwrap();
        assert_eq!(sel_p1.spend_reservation().partition(), PartitionId(1));
        assert!(
            sel_p1
                .spend_reservation()
                .matches_stamped_request(&sel_p1.request)
        );
        assert_eq!(
            part0_k
                .bind_turn_reservation(sel_p1.spend_reservation())
                .unwrap_err(),
            AutopilotError::InvalidTurnReservation
        );
        // Prompt bound tampering regression: changing or removing `prompt_tokens_upper_bound`
        // fails both `matches_stamped_request` and `bind_turn_reservation`.
        let mut tampered_stamped_replace = sel_p1.request.clone();
        tampered_stamped_replace.prompt_tokens_upper_bound = Some(1);
        assert!(
            !sel_p1
                .spend_reservation()
                .matches_stamped_request(&tampered_stamped_replace)
        );
        let mut tampered_stamped_none = sel_p1.request.clone();
        tampered_stamped_none.prompt_tokens_upper_bound = None;
        assert!(
            !sel_p1
                .spend_reservation()
                .matches_stamped_request(&tampered_stamped_none)
        );
        let mut forged_dispatch_req = part0_k.active_turn_request.as_ref().unwrap().1.clone();
        forged_dispatch_req.prompt_tokens_upper_bound = Some(1);
        let forged_sel = AutopilotKernel::select_turn_route(
            PartitionId(0),
            &tight_policy,
            200,
            &forged_dispatch_req,
            |_, _| Some(99),
        )
        .unwrap();
        assert_eq!(
            part0_k
                .bind_turn_reservation(forged_sel.spend_reservation())
                .unwrap_err(),
            AutopilotError::InvalidTurnReservation
        );

        // Reserve on part0 with `tight_policy` (route "mock-fast", policy v1) and verify
        // settling an episode with another route_id or policy_version is rejected cleanly.
        let sel_p0_bound = part0_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        assert_eq!(sel_p0_bound.spend_reservation().partition(), PartitionId(0));
        let mut wrong_route_ep = fake_episode(0, "ok", true, 10_000);
        wrong_route_ep.route_id = ValidatedName::new("expensive-other").unwrap();
        assert_eq!(
            part0_k
                .observe_episode(&wrong_route_ep, SpendBasis::Estimated)
                .unwrap_err(),
            AutopilotError::EpisodeRouteMismatch
        );
        let mut wrong_ver_ep = fake_episode(0, "ok", true, 10_000);
        wrong_ver_ep.policy_version = PolicyVersion(9);
        assert_eq!(
            part0_k
                .observe_episode(&wrong_ver_ep, SpendBasis::Estimated)
                .unwrap_err(),
            AutopilotError::EpisodeRouteMismatch
        );
        assert_eq!(part0_k.turns_executed(), 0);
        assert_eq!(part0_k.total_tokens(), 0);

        // Provisional completion + reconciliation ceiling breach regression:
        // With a 100 micro-USD cap, a passing episode reserved at 60 emits
        // CompletionPendingBilling (NOT Finish) and stays in AwaitingBillingSettlement;
        // late measured reconciliation of 120 transitions to Halted(CostBudgetExhausted),
        // whereas 80 finalizes Completed.
        let billing_cfg = AutopilotConfig {
            max_turns: 2,
            max_total_tokens: 100,
            max_total_cost_micro_usd: 100,
            max_output_tokens_per_turn: 40,
            ..AutopilotConfig::default()
        };
        let mut breach_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "bill me",
            None,
            None,
        )
        .unwrap();
        let _ = breach_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let b_sel = breach_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        assert_eq!(b_sel.spend_reservation().max_tokens(), 60);
        assert_eq!(b_sel.spend_reservation().max_cost_micro_usd(), 60);
        let mut pass_est_ep = fake_episode(0, "verified", true, 10_000);
        pass_est_ep.cost_micro_usd = 50;
        assert_eq!(
            breach_k
                .observe_episode(&pass_est_ep, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: Some(EpisodeId(0)),
                turns_executed: 1,
                pending_attempts: 1,
            })
        );
        assert_eq!(
            breach_k.state(),
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode: Some(EpisodeId(0)),
                pending_attempts: 1,
                cancelled: false,
            }
        );
        assert_eq!(
            breach_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 50, 120)
                .unwrap(),
            AutopilotState::Halted(HaltReason::CostBudgetExhausted)
        );
        assert_eq!(
            breach_k.spend_status(),
            SpendStatus::Measured {
                tokens: 50,
                cost_micro_usd: 120,
            }
        );

        // Within-ceiling reconciliation promotes AwaitingBillingSettlement -> Completed;
        // operator cancel during AwaitingBillingSettlement finalizes as Halted(Cancelled);
        // token ceiling breach promotes -> Halted(TokenBudgetExhausted).
        let mut settle_ok_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "bill me ok",
            None,
            None,
        )
        .unwrap();
        let _ = settle_ok_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = settle_ok_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        assert!(matches!(
            settle_ok_k
                .observe_episode(&pass_est_ep, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: Some(EpisodeId(0)),
                ..
            })
        ));
        assert_eq!(
            settle_ok_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 55, 80)
                .unwrap(),
            AutopilotState::Completed {
                final_episode: EpisodeId(0),
            }
        );
        assert_eq!(
            settle_ok_k.spend_status(),
            SpendStatus::Measured {
                tokens: 55,
                cost_micro_usd: 80,
            }
        );

        // Cancelling a passing candidate while in AwaitingBillingSettlement records cancellation
        // and lets final reconciliation finalize Halted(Cancelled) instead of Completed.
        let mut cancel_bill_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "cancel during billing",
            None,
            None,
        )
        .unwrap();
        let _ = cancel_bill_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = cancel_bill_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        let _ = cancel_bill_k
            .observe_episode(&pass_est_ep, SpendBasis::Estimated)
            .unwrap();
        assert_eq!(
            cancel_bill_k.cancel().unwrap(),
            AutopilotCommand::BillingCancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                pending_attempts: 1,
            }
        );
        assert_eq!(
            cancel_bill_k.state(),
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode: Some(EpisodeId(0)),
                pending_attempts: 1,
                cancelled: true,
            }
        );
        assert!(matches!(
            cancel_bill_k.cancel().unwrap_err(),
            AutopilotError::AlreadyTerminal(AutopilotState::AwaitingBillingSettlement {
                cancelled: true,
                ..
            })
        ));
        assert_eq!(
            cancel_bill_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 55, 80)
                .unwrap(),
            AutopilotState::Halted(HaltReason::Cancelled)
        );
        assert_eq!(
            cancel_bill_k.spend_status(),
            SpendStatus::Measured {
                tokens: 55,
                cost_micro_usd: 80,
            }
        );

        // Order-independent reconciliation regression: under a 100 micro-USD cap, two pending
        // estimates of 60 and 30 reconciled to 80 and 10 MUST both complete at 90 regardless of
        // whether 80 arrives first (intermediate 80 + 30 = 110) or 10 arrives first.
        for settle_order in [
            [(RequestId(0), 80u64), (RequestId(1), 10u64)],
            [(RequestId(1), 10u64), (RequestId(0), 80u64)],
        ] {
            let mut order_k = AutopilotKernel::new(
                billing_cfg,
                reserve_for(SessionId(7), RequestId(0), 2),
                lease,
                "order independent",
                None,
                None,
            )
            .unwrap();
            order_k.estimated_attempts.insert(RequestId(0), (30, 60));
            order_k.estimated_attempts.insert(RequestId(1), (30, 30));
            order_k.recompute_totals();
            order_k.state = AutopilotState::AwaitingBillingSettlement {
                candidate_episode: Some(EpisodeId(1)),
                pending_attempts: 2,
                cancelled: false,
            };
            let first = order_k
                .reconcile_spend(
                    PartitionId(0),
                    SessionId(7),
                    settle_order[0].0,
                    30,
                    settle_order[0].1,
                )
                .unwrap();
            assert_eq!(
                first,
                AutopilotState::AwaitingBillingSettlement {
                    candidate_episode: Some(EpisodeId(1)),
                    pending_attempts: 1,
                    cancelled: false,
                }
            );
            let second = order_k
                .reconcile_spend(
                    PartitionId(0),
                    SessionId(7),
                    settle_order[1].0,
                    30,
                    settle_order[1].1,
                )
                .unwrap();
            assert_eq!(
                second,
                AutopilotState::Completed {
                    final_episode: EpisodeId(1),
                }
            );
            assert_eq!(
                order_k.spend_status(),
                SpendStatus::Measured {
                    tokens: 60,
                    cost_micro_usd: 90,
                }
            );
        }

        // Delayed u128 token reconciliation above u64::MAX matches direct observation:
        // configured ceiling u64::MAX rejects u64::MAX + 1 via both paths with exact u128 totals.
        let max_u64_cfg = AutopilotConfig {
            max_turns: 2,
            max_total_tokens: u64::MAX,
            max_total_cost_micro_usd: u64::MAX,
            max_output_tokens_per_turn: 40,
            ..AutopilotConfig::default()
        };
        let mut delayed_u128_k = AutopilotKernel::new(
            max_u64_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "u128 reconciliation",
            None,
            None,
        )
        .unwrap();
        let _ = delayed_u128_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = delayed_u128_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        let _ = delayed_u128_k
            .observe_episode(&pass_est_ep, SpendBasis::Estimated)
            .unwrap();
        let over_u64 = u128::from(u64::MAX) + 1;
        assert_eq!(
            delayed_u128_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), over_u64, 50)
                .unwrap(),
            AutopilotState::Halted(HaltReason::TokenBudgetExhausted)
        );
        assert_eq!(
            delayed_u128_k.spend_status(),
            SpendStatus::Measured {
                tokens: over_u64,
                cost_micro_usd: 50,
            }
        );

        let mut tok_breach_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "bill me tok",
            None,
            None,
        )
        .unwrap();
        let _ = tok_breach_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = tok_breach_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        let _ = tok_breach_k
            .observe_episode(&pass_est_ep, SpendBasis::Estimated)
            .unwrap();
        assert_eq!(
            tok_breach_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 101, 80)
                .unwrap(),
            AutopilotState::Halted(HaltReason::TokenBudgetExhausted)
        );

        // Oscillation detection hashes the exact retained 16 KiB reply prefix, so changing only
        // the discarded suffix beyond MAX_STORED_REPLY_BYTES still halts immediately on turn 2.
        let mut suffix_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 5,
                max_consecutive_failures: 5,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 5),
            lease,
            "converge",
            None,
            None,
        )
        .unwrap();
        let prefix = "a".repeat(MAX_STORED_REPLY_BYTES);
        let mut reply_1 = prefix.clone();
        reply_1.push_str("-suffix-one");
        let mut reply_2 = prefix;
        reply_2.push_str("-suffix-two");
        let _ = suffix_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let ep1 = fake_episode(0, &reply_1, false, -5_000);
        assert!(
            suffix_k
                .observe_episode(&ep1, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = suffix_k
            .next_command(Epoch(1), Some(lease), Tick(2))
            .unwrap();
        let ep2 = fake_episode(1, &reply_2, false, -5_000);
        assert_eq!(episode_fingerprint(&ep1), episode_fingerprint(&ep2));
        assert!(matches!(
            suffix_k
                .observe_episode(&ep2, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::OscillationDetected { .. },
                turns_executed: 2,
            })
        ));

        // Changing a passing verifier whose entire entry was clipped past MAX_FEEDBACK_BYTES
        // leaves the retry feedback identical and must still halt immediately with OscillationDetected.
        let mut clipped_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 5,
                max_consecutive_failures: 5,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 5),
            lease,
            "converge clipped verifier",
            None,
            None,
        )
        .unwrap();
        let mut base_verifiers = Vec::new();
        for idx in 0..10usize {
            base_verifiers.push(VerifierSignal::new(
                ValidatedName::new(alloc::format!("v-fill-{idx}")).unwrap(),
                false,
                -5_000,
                1,
                "z".repeat(256),
            ));
        }
        let mut clip_ep1 = fake_episode(0, "same reply", false, -5_000);
        clip_ep1.verifiers = base_verifiers.clone();
        clip_ep1.verifiers.push(VerifierSignal::new(
            ValidatedName::new("clipped-pass-alpha").unwrap(),
            true,
            10_000,
            1,
            "clipped detail A",
        ));
        let mut clip_ep2 = fake_episode(1, "same reply", false, -5_000);
        clip_ep2.verifiers = base_verifiers;
        clip_ep2.verifiers.push(VerifierSignal::new(
            ValidatedName::new("clipped-pass-beta").unwrap(),
            true,
            10_000,
            1,
            "clipped detail B",
        ));
        assert_eq!(
            episode_fingerprint(&clip_ep1),
            episode_fingerprint(&clip_ep2)
        );
        let _ = clipped_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        assert!(
            clipped_k
                .observe_episode(&clip_ep1, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = clipped_k
            .next_command(Epoch(1), Some(lease), Tick(2))
            .unwrap();
        assert!(matches!(
            clipped_k
                .observe_episode(&clip_ep2, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Halt {
                reason: HaltReason::OscillationDetected { .. },
                turns_executed: 2,
            })
        ));

        // Failing verifier AFTER 8 full-preview passing verifiers (which exceed MAX_FEEDBACK_BYTES)
        // must still appear in retry feedback and produce distinct fingerprints when it changes.
        let mut pass_flood = Vec::new();
        for idx in 0..8usize {
            pass_flood.push(VerifierSignal::new(
                ValidatedName::new(alloc::format!("pass-flood-{idx}")).unwrap(),
                true,
                10_000,
                1,
                "p".repeat(256),
            ));
        }
        let mut trailing_fail_ep1 = fake_episode(0, "same reply", false, -2_000);
        trailing_fail_ep1.verifiers = pass_flood.clone();
        trailing_fail_ep1.verifiers.push(VerifierSignal::new(
            ValidatedName::new("late-fail-a").unwrap(),
            false,
            -10_000,
            1,
            "missing QED",
        ));
        let mut trailing_fail_ep2 = fake_episode(1, "same reply", false, -2_000);
        trailing_fail_ep2.verifiers = pass_flood;
        trailing_fail_ep2.verifiers.push(VerifierSignal::new(
            ValidatedName::new("late-fail-b").unwrap(),
            false,
            -10_000,
            1,
            "type mismatch",
        ));
        assert_ne!(
            episode_fingerprint(&trailing_fail_ep1),
            episode_fingerprint(&trailing_fail_ep2)
        );
        let mut fail_prio_k = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 4,
                max_consecutive_failures: 4,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 4),
            lease,
            "fix trailing failure",
            None,
            None,
        )
        .unwrap();
        let _ = fail_prio_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        assert!(
            fail_prio_k
                .observe_episode(&trailing_fail_ep1, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let AutopilotCommand::DispatchTurn {
            request: retry_req, ..
        } = fail_prio_k
            .next_command(Epoch(1), Some(lease), Tick(2))
            .unwrap()
        else {
            panic!("expected retry DispatchTurn");
        };
        let last_feedback = &retry_req.messages.last().unwrap().content;
        assert!(last_feedback.contains("late-fail-a: FAIL"));
        assert!(last_feedback.contains("missing QED"));

        // Cancelled in-flight turn settling with Estimated spend stays in AwaitingBillingSettlement
        // with `cancelled: true` and emits BillingCancelPending (NOT Halt(Cancelled)) until measured
        // reconciliation arrives, or escalates to IndeterminateSpend if billing cannot be confirmed.
        let mut cancel_est_ep_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "cancel in-flight est ep",
            None,
            None,
        )
        .unwrap();
        let _ = cancel_est_ep_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = cancel_est_ep_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        assert_eq!(
            cancel_est_ep_k.cancel().unwrap(),
            AutopilotCommand::CancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                request_id: RequestId(0),
            }
        );
        assert_eq!(
            cancel_est_ep_k
                .observe_episode(&pass_est_ep, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::BillingCancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                pending_attempts: 1,
            })
        );
        assert_eq!(
            cancel_est_ep_k.state(),
            AutopilotState::AwaitingBillingSettlement {
                candidate_episode: None,
                pending_attempts: 1,
                cancelled: true,
            }
        );
        assert_eq!(
            cancel_est_ep_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 50, 70)
                .unwrap(),
            AutopilotState::Halted(HaltReason::Cancelled)
        );
        assert_eq!(
            cancel_est_ep_k.spend_status(),
            SpendStatus::Measured {
                tokens: 50,
                cost_micro_usd: 70,
            }
        );

        let mut cancel_est_fail_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "cancel in-flight est fail",
            None,
            None,
        )
        .unwrap();
        let _ = cancel_est_fail_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = cancel_est_fail_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        let _ = cancel_est_fail_k.cancel().unwrap();
        assert_eq!(
            cancel_est_fail_k
                .observe_dispatch_failure(
                    PartitionId(0),
                    SessionId(7),
                    RequestId(0),
                    DispatchFailure::AccountedSpend {
                        tokens: 30,
                        cost_micro_usd: 30,
                        basis: SpendBasis::Estimated,
                        retryable: true,
                    },
                )
                .unwrap(),
            Some(AutopilotCommand::BillingCancelPending {
                partition: PartitionId(0),
                session: SessionId(7),
                pending_attempts: 1,
            })
        );
        // If billing cannot be confirmed, escalate to IndeterminateSpend preserving cancelled: true.
        assert_eq!(
            cancel_est_fail_k
                .mark_billing_indeterminate(PartitionId(0), SessionId(7), RequestId(0))
                .unwrap(),
            AutopilotCommand::Halt {
                reason: HaltReason::IndeterminateSpend {
                    partition: PartitionId(0),
                    session: SessionId(7),
                    request_id: RequestId(0),
                    cancelled: true,
                },
                turns_executed: 1,
            }
        );

        // Over-budget estimate on a passing episode waits for measured reconciliation instead of
        // permanently halting: cap 100, estimated 110 stays in AwaitingBillingSettlement, and
        // reconciling to measured 80 completes cleanly!
        let mut over_est_k = AutopilotKernel::new(
            billing_cfg,
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "over-budget estimate settles within cap",
            None,
            None,
        )
        .unwrap();
        let _ = over_est_k
            .next_command(Epoch(1), Some(lease), Tick(1))
            .unwrap();
        let _ = over_est_k
            .reserve_turn_route(&tight_policy, |_, _| Some(20))
            .unwrap();
        let mut over_est_pass = fake_episode(0, "verified", true, 10_000);
        over_est_pass.cost_micro_usd = 110;
        assert_eq!(
            over_est_k
                .observe_episode(&over_est_pass, SpendBasis::Estimated)
                .unwrap(),
            Some(AutopilotCommand::BillingSettlementPending {
                candidate_episode: Some(EpisodeId(0)),
                turns_executed: 1,
                pending_attempts: 1,
            })
        );
        assert_eq!(over_est_k.total_cost_micro_usd(), 110);
        assert!(matches!(
            over_est_k
                .next_command(Epoch(1), Some(lease), Tick(2))
                .unwrap_err(),
            AutopilotError::NotReady(AutopilotState::AwaitingBillingSettlement { .. })
        ));
        assert_eq!(
            over_est_k
                .reconcile_spend(PartitionId(0), SessionId(7), RequestId(0), 50, 80)
                .unwrap(),
            AutopilotState::Completed {
                final_episode: EpisodeId(0),
            }
        );
        assert_eq!(
            over_est_k.spend_status(),
            SpendStatus::Measured {
                tokens: 50,
                cost_micro_usd: 80,
            }
        );

        // Single authoritative non-Clone allocator serializes runs and external writers per
        // (partition, session), preserving loup's monotonic dedup floor even under a 1-entry window.
        let mut allocator = SessionRequestAllocator::new(PartitionId(0));
        let res1 = allocator
            .reserve_at(SessionId(7), RequestId(0), 2, Offset(0))
            .unwrap();
        // Overlapping run reservation (same OR disjoint IDs) and external writes are rejected while active.
        assert_eq!(
            allocator
                .reserve_at(SessionId(7), RequestId(2), 2, Offset(0))
                .unwrap_err(),
            AutopilotError::SessionReservationActive {
                partition: PartitionId(0),
                session: SessionId(7),
            }
        );
        assert_eq!(
            allocator.mark_used(SessionId(7), RequestId(2)).unwrap_err(),
            AutopilotError::SessionReservationActive {
                partition: PartitionId(0),
                session: SessionId(7),
            }
        );
        let mut run1 = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 2,
                ..AutopilotConfig::default()
            },
            res1,
            lease,
            "goal one",
            None,
            None,
        )
        .unwrap();
        // Cannot release while non-terminal.
        assert_eq!(
            allocator.release_kernel(&run1).unwrap_err(),
            AutopilotError::SessionReservationActive {
                partition: PartitionId(0),
                session: SessionId(7),
            }
        );
        // Exercise real loup::PartitionCore with a 1-entry dedup window across serialized Run 1
        // ([0, 1]) and Run 2 ([2, 3]): serialized ordering never hits RequestIdBelowDedupFloor.
        let mut pcore = loup::PartitionCore::new_fresh(
            loup::PartitionConfig {
                partition: PartitionId(0),
                dedup_window_capacity: 1,
                max_dedup_sessions: 16,
                max_record_bytes: 1024,
                max_subscribers: 4,
                default_credits: loup::DualLaneCredits::new(4, 4).unwrap(),
                watermarks: loup::HysteresisWatermarks::new(1, 4).unwrap(),
            },
            loup::CoreIncarnation(1),
            Epoch(0),
        )
        .unwrap();
        let fence_cmd = pcore.begin_epoch_fence().unwrap();
        let loup::StorageCommand::FenceEpoch {
            command_id: fcid,
            new_epoch,
        } = fence_cmd
        else {
            panic!("expected FenceEpoch");
        };
        let _ = pcore
            .complete_epoch_fence(
                loup::FenceCompletion::Installed {
                    command_id: fcid,
                    epoch: new_epoch,
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(0),
                    reconciled_workspace_version: loup::WorkspaceVersion(0),
                },
                loup::FenceReconciliation::Records(&[]),
            )
            .unwrap();
        let mut commit_in_loup = |req_id: RequestId| -> Offset {
            let (off, cmd) = pcore
                .stage_append(
                    SessionId(7),
                    req_id,
                    loup::RecordKind::EpisodeRecord,
                    alloc::vec![1, 2, 3],
                    None,
                    None,
                )
                .unwrap()
                .unwrap();
            let loup::StorageCommand::AppendDurable {
                command_id,
                expected_epoch,
                ..
            } = cmd
            else {
                panic!("expected AppendDurable");
            };
            pcore
                .complete_append(loup::StorageCompletion::Appended {
                    command_id,
                    offset: off,
                    epoch: expected_epoch,
                })
                .unwrap()
                .unwrap()
        };
        let _ = run1.next_command(Epoch(1), Some(lease), Tick(1)).unwrap();
        let off0 = commit_in_loup(RequestId(0));
        let mut run1_t0 = fake_episode(0, "try-0", false, -1_000);
        run1_t0.log_offset = off0;
        assert!(
            run1.observe_episode(&run1_t0, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = run1.next_command(Epoch(1), Some(lease), Tick(2)).unwrap();
        let off1 = commit_in_loup(RequestId(1));
        let mut run1_pass = fake_episode(1, "goal one verified", true, 10_000);
        run1_pass.log_offset = off1;
        assert!(matches!(
            run1.observe_episode(&run1_pass, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Finish { .. })
        ));
        // Now Run 1 is terminal; releasing unlocks SessionId(7), still rejecting overlapping ID 0.
        allocator.release_kernel(&run1).unwrap();
        assert_eq!(
            allocator
                .reserve_at(SessionId(7), RequestId(0), 2, Offset(2))
                .unwrap_err(),
            AutopilotError::RequestIdOverlap {
                session: SessionId(7),
                requested: RequestId(0),
                min_available: RequestId(2),
            }
        );
        // Serialized Run 2 reserves [2, 3] and commits cleanly through the same 1-entry dedup window.
        let res_serial_2 = allocator.reserve_fresh(SessionId(7), 2, Offset(2)).unwrap();
        assert_eq!(res_serial_2.first_request_id(), RequestId(2));
        let mut run_serial_2 = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 2,
                ..AutopilotConfig::default()
            },
            res_serial_2,
            lease,
            "goal two serialized",
            None,
            None,
        )
        .unwrap();
        let _ = run_serial_2
            .next_command(Epoch(1), Some(lease), Tick(3))
            .unwrap();
        let off2 = commit_in_loup(RequestId(2));
        let mut r2_t0 = fake_episode(2, "r2-0", false, -1_000);
        r2_t0.log_offset = off2;
        assert!(
            run_serial_2
                .observe_episode(&r2_t0, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let _ = run_serial_2
            .next_command(Epoch(1), Some(lease), Tick(4))
            .unwrap();
        let off3 = commit_in_loup(RequestId(3));
        let mut r2_pass = fake_episode(3, "r2-ok", true, 10_000);
        r2_pass.log_offset = off3;
        assert!(matches!(
            run_serial_2
                .observe_episode(&r2_pass, SpendBasis::Measured)
                .unwrap(),
            Some(AutopilotCommand::Finish { .. })
        ));
        allocator.release_kernel(&run_serial_2).unwrap();

        // Even if a fresh allocator starts Run 2 at RequestId(0) after restart, run_start_offset=2
        // refuses Run 1's deduped episode at Offset(0) so Run 2 cannot falsely complete goal two.
        let mut restarted_alloc = SessionRequestAllocator::new(PartitionId(0));
        // Cross-allocator release_unused cannot unlock another allocator's live session.
        let active_a_res = allocator.reserve_fresh(SessionId(7), 2, Offset(4)).unwrap();
        let active_b_res = restarted_alloc
            .reserve_at(SessionId(7), RequestId(0), 2, Offset(2))
            .unwrap();
        // External mark_used inside the active range (e.g. RequestId(1) in [0, 1]) is rejected.
        assert_eq!(
            restarted_alloc
                .mark_used(SessionId(7), RequestId(1))
                .unwrap_err(),
            AutopilotError::SessionReservationActive {
                partition: PartitionId(0),
                session: SessionId(7),
            }
        );
        // Passing allocator A's reservation to allocator B fails; allocator A still owns it.
        assert!(allocator.release_unused(active_a_res).is_ok());
        // Failed try_new (blank goal) returns the unused reservation so a corrected setup succeeds.
        let (blank_err, returned_res) = AutopilotKernel::try_new(
            AutopilotConfig {
                max_turns: 2,
                ..AutopilotConfig::default()
            },
            active_b_res,
            lease,
            "   ",
            None,
            None,
        )
        .unwrap_err();
        assert_eq!(blank_err, AutopilotError::EmptyGoal);
        restarted_alloc.release_unused(returned_res).unwrap();
        let res2 = restarted_alloc
            .reserve_fresh(SessionId(7), 2, Offset(2))
            .unwrap();
        let mut run2 = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 2,
                ..AutopilotConfig::default()
            },
            res2,
            lease,
            "goal two",
            None,
            None,
        )
        .unwrap();
        // Verify release_kernel refuses unsettled IndeterminateSpend until reconciled.
        let _ = run2.next_command(Epoch(1), Some(lease), Tick(5)).unwrap();
        let _ = run2
            .observe_dispatch_failure(
                PartitionId(0),
                SessionId(7),
                RequestId(2),
                DispatchFailure::IndeterminateSpend,
            )
            .unwrap();
        assert!(run2.is_terminal());
        assert!(!run2.is_billing_settled());
        assert_eq!(
            restarted_alloc.release_kernel(&run2).unwrap_err(),
            AutopilotError::SessionReservationActive {
                partition: PartitionId(0),
                session: SessionId(7),
            }
        );
        let _ = run2
            .reconcile_spend(PartitionId(0), SessionId(7), RequestId(2), 10, 5)
            .unwrap();
        assert!(run2.is_billing_settled());
        restarted_alloc.release_kernel(&run2).unwrap();

        let mut stale_alloc = SessionRequestAllocator::new(PartitionId(0));
        let stale_res = stale_alloc
            .reserve_at(SessionId(7), RequestId(0), 2, Offset(2))
            .unwrap();
        let mut stale_run = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 2,
                ..AutopilotConfig::default()
            },
            stale_res,
            lease,
            "goal stale",
            None,
            None,
        )
        .unwrap();
        let _ = stale_run
            .next_command(Epoch(1), Some(lease), Tick(5))
            .unwrap();
        assert_eq!(
            stale_run
                .observe_episode(&run1_t0, SpendBasis::Measured)
                .unwrap_err(),
            AutopilotError::StaleEpisodeReplay {
                episode_offset: Offset(0),
                min_expected_offset: Offset(2),
            }
        );
        assert!(matches!(
            stale_run.state(),
            AutopilotState::AwaitingTurn { .. }
        ));
    }

    proptest::proptest! {
        #[test]
        fn autopilot_always_terminates_within_turn_and_failure_bounds(
            max_turns in 1u32..10,
            max_fail in 1u32..6,
            outcomes in proptest::collection::vec(proptest::bool::ANY, 1..16),
        ) {
            let lease = LeaseToken {
                epoch: Epoch(1),
                generation: LeaseGeneration(1),
                holder: SessionId(7),
                expires_at: Tick(1_000),
            };
            let cfg = AutopilotConfig {
                max_turns,
                max_consecutive_failures: max_fail,
                ..AutopilotConfig::default()
            };
            let mut kernel = AutopilotKernel::new(
                cfg,
                reserve_for(SessionId(7), RequestId(0), max_turns),
                lease,
                "verify invariants",
                None,
                None,
            )
            .unwrap();
            let mut tick = 1u64;
            let mut idx = 0usize;
            while let AutopilotCommand::DispatchTurn { request, .. } =
                kernel.next_command(Epoch(1), Some(lease), Tick(tick)).unwrap()
            {
                tick += 1;
                let pass = outcomes.get(idx).copied().unwrap_or(false);
                let content = alloc::format!("reply-{idx}");
                let ep = fake_episode(request.request_id.get(), &content, pass, if pass { 10_000 } else { -1_000 });
                idx += 1;
                if kernel.observe_episode(&ep, SpendBasis::Measured).unwrap().is_some() {
                    break;
                }
            }
            proptest::prop_assert!(kernel.turns_executed() <= max_turns);
            let is_terminal = matches!(
                kernel.state(),
                AutopilotState::Completed { .. } | AutopilotState::Halted(_)
            );
            proptest::prop_assert!(is_terminal);
        }
    }

    #[test]
    fn provisional_reservation_separates_lock_phases_and_mints_distinct_committed_id() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(0));
        let prov = alloc
            .reserve_provisional_at(SessionId(42), RequestId(0), 2, Offset(0))
            .unwrap();
        let prov_id = prov.reservation_id;
        assert_eq!(alloc.tracked_session_count(), 0);
        // External writes are rejected while provisional lock is held.
        assert!(alloc.mark_used(SessionId(42), RequestId(0)).is_err());

        // Commit transitions lock phase from Provisional(prov_id) to Committed(committed_id != prov_id).
        let committed = alloc.commit_provisional_reservation(prov).unwrap();
        assert_ne!(committed.reservation_id, prov_id);
        assert_eq!(alloc.tracked_session_count(), 1);
        assert_eq!(
            alloc.active_sessions.get(&SessionId(42)),
            Some(&ActiveSessionLock::Committed {
                id: committed.reservation_id,
                prior: None,
                synced_floor: None,
            })
        );

        // Even a forged provisional token carrying the old provisional ID or the committed ID
        // MUST fail to cancel the committed reservation!
        let stale_prov = ProvisionalAutopilotReservation {
            allocator_id: committed.allocator_id,
            reservation_id: prov_id,
            partition: PartitionId(0),
            session: SessionId(42),
            first_request_id: RequestId(0),
            count: 2,
            run_start_offset: Offset(0),
        };
        assert!(alloc.cancel_provisional_reservation(stale_prov).is_err());
        let same_id_prov = ProvisionalAutopilotReservation {
            allocator_id: committed.allocator_id,
            reservation_id: committed.reservation_id,
            partition: PartitionId(0),
            session: SessionId(42),
            first_request_id: RequestId(0),
            count: 2,
            run_start_offset: Offset(0),
        };
        assert!(alloc.cancel_provisional_reservation(same_id_prov).is_err());
        // Session lock remains intact until released via release_unused/release_kernel.
        assert!(alloc.has_active_reservation(SessionId(42)));
        alloc.release_unused(committed).unwrap();
        assert!(!alloc.has_active_reservation(SessionId(42)));
    }

    #[test]
    fn provisional_reservation_ownership_mismatch_returns_token_for_original_owner() {
        let mut alloc_a = SessionRequestAllocator::new(PartitionId(0));
        let mut alloc_b = SessionRequestAllocator::new(PartitionId(0));
        let prov = alloc_a
            .reserve_provisional_at(SessionId(77), RequestId(1), 2, Offset(0))
            .unwrap();
        assert!(alloc_a.owns_provisional_reservation(&prov));
        assert!(!alloc_b.owns_provisional_reservation(&prov));

        // Passing A's token to B for commit must fail AND return the token intact.
        let (commit_err, returned_for_cancel) = alloc_b
            .commit_provisional_reservation(prov)
            .expect_err("wrong allocator must reject commit");
        assert!(matches!(
            commit_err,
            AutopilotError::SessionReservationActive {
                session: SessionId(77),
                ..
            }
        ));
        let prov = returned_for_cancel.expect("foreign token must be returned on commit mismatch");

        // Passing A's token to B for cancel must also fail AND return the token intact.
        let (cancel_err, prov) = alloc_b
            .cancel_provisional_reservation(prov)
            .expect_err("wrong allocator must reject cancel");
        assert!(matches!(
            cancel_err,
            AutopilotError::SessionReservationActive {
                session: SessionId(77),
                ..
            }
        ));

        // Original owner A still holds the lock and can now cleanly cancel using the returned token.
        assert!(alloc_a.has_active_reservation(SessionId(77)));
        alloc_a
            .cancel_provisional_reservation(prov)
            .expect("original allocator must cleanly cancel returned token");
        assert!(!alloc_a.has_active_reservation(SessionId(77)));
        let fresh = alloc_a
            .reserve_provisional_at(SessionId(77), RequestId(1), 1, Offset(0))
            .expect("session must be unlocked after original owner cancels");
        alloc_a.cancel_provisional_reservation(fresh).unwrap();
    }

    #[test]
    fn cancel_upgrades_unresolved_indeterminate_spend_to_cancelled() {
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(99),
            expires_at: Tick(100),
        };
        let mut kernel = AutopilotKernel::new(
            AutopilotConfig::default(),
            reserve_for(SessionId(99), RequestId(0), 8),
            lease,
            "cancel race test",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn { request, .. } =
            kernel.next_command(Epoch(1), Some(lease), Tick(1)).unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        let _ = kernel
            .observe_dispatch_failure(
                PartitionId(0),
                SessionId(99),
                request.request_id,
                DispatchFailure::IndeterminateSpend,
            )
            .unwrap();
        assert!(matches!(
            kernel.state(),
            AutopilotState::Halted(HaltReason::IndeterminateSpend {
                cancelled: false,
                ..
            })
        ));
        // Late cancellation before reconciliation must upgrade cancelled: false -> true.
        assert!(matches!(
            kernel.cancel().unwrap(),
            AutopilotCommand::BillingCancelPending { .. }
        ));
        assert!(matches!(
            kernel.state(),
            AutopilotState::Halted(HaltReason::IndeterminateSpend {
                cancelled: true,
                ..
            })
        ));
        let settled = kernel
            .reconcile_spend(PartitionId(0), SessionId(99), request.request_id, 10, 5)
            .unwrap();
        assert_eq!(settled, AutopilotState::Halted(HaltReason::Cancelled));
    }

    #[test]
    fn shrink_for_billing_retention_preserves_awaiting_turn_reservation_and_retry_history() {
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(7),
            expires_at: Tick(100),
        };
        let mut kernel = AutopilotKernel::new(
            AutopilotConfig {
                max_turns: 2,
                max_consecutive_failures: 2,
                ..AutopilotConfig::default()
            },
            reserve_for(SessionId(7), RequestId(0), 2),
            lease,
            "preserve original goal across retry",
            None,
            None,
        )
        .unwrap();
        let AutopilotCommand::DispatchTurn { request, .. } =
            kernel.next_command(Epoch(1), Some(lease), Tick(1)).unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        assert!(matches!(
            kernel.state(),
            AutopilotState::AwaitingTurn { .. }
        ));

        // Calling shrink_for_billing_retention during AwaitingTurn MUST be a no-op:
        // `reserve_turn_route` must still succeed and original history must survive into turn 2.
        kernel.shrink_for_billing_retention();
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![RouteTarget {
                route_id: ValidatedName::new("fast").unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new("m1").unwrap(),
                weight: 100,
                max_context_tokens: 8_192,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                enabled: true,
            }],
        };
        let selection = kernel.reserve_turn_route(&policy, |_, _| Some(16)).expect(
            "shrink_for_billing_retention during AwaitingTurn must preserve active_turn_request",
        );
        kernel.shrink_for_billing_retention();

        // Fail turn 1 (retryable verification failure) and verify turn 2 retains original goal!
        let mut ep1 = fake_episode(request.request_id.get(), "first attempt", false, -1_000);
        ep1.route_id = selection.target.route_id.clone();
        ep1.policy_version = policy.version;
        ep1.response.provider = selection.target.provider.clone();
        ep1.response.model = selection.target.model.clone();
        assert!(
            kernel
                .observe_episode(&ep1, SpendBasis::Measured)
                .unwrap()
                .is_none()
        );
        let AutopilotCommand::DispatchTurn {
            request: retry_req, ..
        } = kernel.next_command(Epoch(1), Some(lease), Tick(2)).unwrap()
        else {
            panic!("expected retry DispatchTurn");
        };
        assert!(
            retry_req
                .messages
                .iter()
                .any(|m| m.content.contains("preserve original goal across retry")),
            "retry turn must preserve original conversation history: {:?}",
            retry_req.messages
        );
    }

    #[test]
    fn retired_unsettled_floor_forbids_reuse_across_all_allocator_entry_points() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(1));
        alloc
            .mark_unsettled_used(SessionId(10), RequestId(1))
            .unwrap();
        assert_eq!(alloc.unsettled_session_count(), 1);
        assert_eq!(alloc.retire_unsettled_sessions_through(SessionId(10)), 1);
        assert_eq!(alloc.unsettled_session_count(), 0);
        assert_eq!(alloc.retired_unsettled_floor(), Some(SessionId(10)));

        for retired in [SessionId(9), SessionId(10)] {
            let expected = AutopilotError::SessionRetired {
                session: retired,
                max_retired_session: SessionId(10),
            };
            assert_eq!(alloc.next_available(retired), Err(expected));
            assert_eq!(alloc.allocate_single(retired, None), Err(expected));
            assert_eq!(
                alloc.allocate_provisional_single(retired, None),
                Err(expected)
            );
            assert_eq!(
                alloc.reserve_explicit_single(retired, RequestId(1)),
                Err(expected)
            );
            assert_eq!(alloc.seed_floor(retired, RequestId(5)), Err(expected));
            assert_eq!(alloc.reserve_fresh(retired, 1, Offset(0)), Err(expected));
            assert_eq!(
                alloc.reserve_at(retired, RequestId(1), 1, Offset(0)),
                Err(expected)
            );
            assert_eq!(
                alloc.reserve_provisional_fresh(retired, 1, Offset(0)),
                Err(expected)
            );
            assert_eq!(
                alloc.reserve_provisional_at(retired, RequestId(1), 1, Offset(0)),
                Err(expected)
            );
        }

        // Sessions strictly above the retired floor remain usable.
        assert_eq!(alloc.allocate_single(SessionId(11), None), Ok(RequestId(1)));
    }

    #[test]
    fn release_kernel_tracks_retained_non_durable_autopilot_coordinates_in_unsettled_sessions() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(1));
        let cfg = AutopilotConfig {
            max_turns: 2,
            ..AutopilotConfig::default()
        };
        let lease_a = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(20),
            expires_at: Tick(100),
        };
        let mut kernel_a = alloc
            .start_kernel(
                cfg,
                SessionId(20),
                RequestId(1),
                Offset(0),
                lease_a,
                "measured dispatch followed by pre-append failure",
                None,
                None,
            )
            .unwrap();
        assert_eq!(alloc.unsettled_and_fresh_outstanding_count(), 1);
        let AutopilotCommand::DispatchTurn { request, .. } = kernel_a
            .next_command(Epoch(1), Some(lease_a), Tick(1))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        kernel_a
            .observe_dispatch_failure(
                PartitionId(1),
                SessionId(20),
                request.request_id,
                DispatchFailure::AccountedSpend {
                    tokens: 25,
                    cost_micro_usd: 100,
                    basis: SpendBasis::Measured,
                    retryable: false,
                },
            )
            .unwrap();
        assert!(kernel_a.is_terminal());
        assert!(kernel_a.is_billing_settled());
        assert!(kernel_a.had_dispatch_or_append());
        alloc.release_kernel(&kernel_a).unwrap();

        // Retained non-durable coordinate must be accounted for in unsettled_sessions until either
        // a covering durable commit (`sync_durable_high_water`) or explicit retirement runs.
        assert_eq!(alloc.unsettled_session_count(), 1);
        assert_eq!(alloc.unsettled_and_fresh_outstanding_count(), 1);
        assert_eq!(alloc.next_available(SessionId(20)), Ok(RequestId(3)));

        alloc.sync_durable_high_water(SessionId(20), RequestId(3));
        assert_eq!(alloc.unsettled_session_count(), 0);
        assert_eq!(alloc.unsettled_and_fresh_outstanding_count(), 0);

        // Second fresh session retired explicitly without any durable commit.
        let lease_b = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(2),
            holder: SessionId(21),
            expires_at: Tick(100),
        };
        let mut kernel_b = alloc
            .start_kernel(
                cfg,
                SessionId(21),
                RequestId(1),
                Offset(0),
                lease_b,
                "second non-durable measured failure",
                None,
                None,
            )
            .unwrap();
        let AutopilotCommand::DispatchTurn { request: req_b, .. } = kernel_b
            .next_command(Epoch(1), Some(lease_b), Tick(11))
            .unwrap()
        else {
            panic!("expected DispatchTurn");
        };
        kernel_b
            .observe_dispatch_failure(
                PartitionId(1),
                SessionId(21),
                req_b.request_id,
                DispatchFailure::AccountedSpend {
                    tokens: 10,
                    cost_micro_usd: 50,
                    basis: SpendBasis::Measured,
                    retryable: false,
                },
            )
            .unwrap();
        alloc.release_kernel(&kernel_b).unwrap();
        assert_eq!(alloc.unsettled_session_count(), 1);
        assert_eq!(alloc.retire_unsettled_sessions_through(SessionId(21)), 1);
        assert_eq!(alloc.unsettled_session_count(), 0);
        assert!(matches!(
            alloc.next_available(SessionId(21)),
            Err(AutopilotError::SessionRetired { .. })
        ));
    }

    #[test]
    fn compacted_unresolved_ids_distinguish_exact_from_below_ceiling_gaps() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(1));
        let s = SessionId(77);
        for rid in 2u64..=65 {
            alloc.mark_unsettled_used(s, RequestId(rid)).unwrap();
        }
        assert_eq!(
            alloc.unresolved_request_status(s, RequestId(2)),
            Some(UnresolvedRequestStatus::Exact)
        );
        assert_eq!(alloc.unresolved_request_status(s, RequestId(1)), None);

        // 65th unresolved ID triggers compaction into blocked_through = 66.
        alloc.mark_unsettled_used(s, RequestId(66)).unwrap();
        assert_eq!(
            alloc.unresolved_request_status(s, RequestId(1)),
            Some(UnresolvedRequestStatus::Compacted {
                compacted_through: RequestId(66),
            })
        );
        assert_eq!(
            alloc.unresolved_request_status(s, RequestId(66)),
            Some(UnresolvedRequestStatus::Compacted {
                compacted_through: RequestId(66),
            })
        );
        assert_eq!(alloc.unresolved_request_status(s, RequestId(67)), None);
    }

    #[test]
    fn releasing_last_provisional_lease_prunes_retired_session_and_restores_capacity() {
        let mut alloc = SessionRequestAllocator::new(PartitionId(1));
        let s = SessionId(42);
        // Simulate raw/unsettled ID allocation plus an outstanding provisional single lease on `s`.
        alloc.mark_unsettled_used(s, RequestId(1)).unwrap();
        let prov = alloc.allocate_provisional_single(s, None).unwrap();
        assert_eq!(prov, RequestId(2));
        assert_eq!(alloc.unsettled_session_count(), 1);
        assert_eq!(alloc.tracked_session_count(), 1);

        // Retiring through `s` while `prov` is still outstanding advances the irreversible floor
        // without prematurely dropping `s` until the lease is released.
        assert_eq!(alloc.retire_unsettled_sessions_through(s), 0);
        assert_eq!(alloc.retired_unsettled_floor(), Some(s));

        // Dropping the last unused provisional lease MUST immediately prune `s` from both
        // `next_available` and `unsettled_sessions` so a capacity-1 gateway can admit `s + 1`
        // without repeating retirement.
        alloc.release_unused_single(s, prov);
        assert_eq!(alloc.unsettled_session_count(), 0);
        assert_eq!(alloc.tracked_session_count(), 0);
        assert!(matches!(
            alloc.next_available(s),
            Err(AutopilotError::SessionRetired { .. })
        ));
        let fresh = alloc
            .allocate_provisional_single(SessionId(43), None)
            .unwrap();
        assert_eq!(fresh, RequestId(1));

        // Overlapping provisional autopilot reservation + single lease + retirement: dropping the
        // single lease leaves the autopilot reservation active; when committing that provisional
        // reservation fails with `SessionRetired`, the now-idle retired session MUST be pruned.
        let mut alloc2 = SessionRequestAllocator::new(PartitionId(1));
        let s2 = SessionId(50);
        alloc2.mark_unsettled_used(s2, RequestId(1)).unwrap();
        let prov_single = alloc2.allocate_provisional_single(s2, None).unwrap();
        let prov_auto = alloc2
            .reserve_provisional_at(s2, RequestId(3), 2, Offset(0))
            .unwrap();
        assert_eq!(alloc2.retire_unsettled_sessions_through(s2), 0);
        alloc2.release_unused_single(s2, prov_single);
        assert_eq!(alloc2.unsettled_session_count(), 1);
        let commit_err = alloc2
            .commit_provisional_reservation(prov_auto)
            .unwrap_err();
        assert!(matches!(
            commit_err.0,
            AutopilotError::SessionRetired { session, .. } if session == s2
        ));
        assert_eq!(
            alloc2.unsettled_session_count(),
            0,
            "failed provisional commit on retired session must prune unsettled_sessions"
        );
        assert_eq!(
            alloc2.tracked_session_count(),
            0,
            "failed provisional commit on retired session must prune next_available"
        );
        let admitted = alloc2
            .allocate_provisional_single(SessionId(51), None)
            .unwrap();
        assert_eq!(admitted, RequestId(1));
    }
}
