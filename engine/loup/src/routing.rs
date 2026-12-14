//! Normalized provider-agnostic model messaging and deterministic policy routing.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::ids::{PolicyVersion, RequestId, SessionId, ValidatedName};

/// Speaker role in a normalized model conversation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// System policy or developer instruction.
    System,
    /// End-user or editor prompt.
    User,
    /// Model assistant output.
    Assistant,
    /// Deterministic tool execution result.
    Tool,
}

/// Normalized message exchanged across gateway providers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelMessage {
    /// Speaker role.
    pub role: Role,
    /// UTF-8 message body.
    pub content: String,
}

impl ModelMessage {
    /// Constructs a normalized message.
    pub fn new(role: Role, content: impl Into<String>) -> Self {
        Self {
            role,
            content: content.into(),
        }
    }
}

/// Exact token accounting reported for a single model turn.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TokenUsage {
    /// Input prompt tokens billed.
    pub prompt_tokens: u64,
    /// Output completion tokens billed.
    pub completion_tokens: u64,
    /// Prompt tokens served from provider prefix cache.
    pub cached_tokens: u64,
}

impl TokenUsage {
    /// Checked sum `prompt_tokens + completion_tokens`.
    pub const fn total_tokens(self) -> Option<u64> {
        self.prompt_tokens.checked_add(self.completion_tokens)
    }

    /// Checked componentwise accumulation across turns.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(prompt_tokens) = self.prompt_tokens.checked_add(rhs.prompt_tokens) else {
            return None;
        };
        let Some(completion_tokens) = self.completion_tokens.checked_add(rhs.completion_tokens)
        else {
            return None;
        };
        let Some(cached_tokens) = self.cached_tokens.checked_add(rhs.cached_tokens) else {
            return None;
        };
        Some(Self {
            prompt_tokens,
            completion_tokens,
            cached_tokens,
        })
    }
}

/// Provider-agnostic model completion request entering the gateway pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChatRequest {
    /// Originating session (e.g. a `marcellus` buffer session).
    pub session: SessionId,
    /// Per-session idempotency key.
    pub request_id: RequestId,
    /// Optional explicit route or model tag requested by the caller.
    pub route_hint: Option<ValidatedName>,
    /// Ordered conversation history.
    pub messages: Vec<ModelMessage>,
    /// Maximum output tokens requested.
    pub max_output_tokens: u32,
    /// Optional hard micro-USD cost ceiling for route selection.
    pub max_cost_micro_usd: Option<u64>,
    /// Deterministic tie-break key (caller-supplied hash/counter; zero ambient RNG).
    pub routing_seed: u64,
    /// Optional task/prompt group identifier used by `lupo` for GRPO/RLOO grouping.
    pub task_group: Option<ValidatedName>,
    /// Optional caller-verified upper bound on prompt tokens for hard context and cost checks.
    ///
    /// When `None`, [`RoutingPolicy::select`] refuses routing with [`RoutingError::MissingTokenBound`];
    /// callers using a route-specific tokenizer or byte-level upper bound should either populate this
    /// field or call [`RoutingPolicy::select_with_bounds`].
    pub prompt_tokens_upper_bound: Option<u64>,
}

/// Normalized completion returned by a backend model provider.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChatResponse {
    /// Provider name that served the request.
    pub provider: ValidatedName,
    /// Model identifier that generated the completion.
    pub model: ValidatedName,
    /// Assistant reply content.
    pub content: String,
    /// Token usage billed by the provider.
    pub usage: TokenUsage,
    /// Measured provider latency in microseconds.
    pub latency_us: u64,
}

/// Configured model route candidate within [`RoutingPolicy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteTarget {
    /// Stable route identifier (e.g. `fast-local`, `frontier-reasoner`).
    pub route_id: ValidatedName,
    /// Backend provider adapter name (e.g. `openai`, `anthropic`, `mock`).
    pub provider: ValidatedName,
    /// Backend model identifier.
    pub model: ValidatedName,
    /// Maximum total tokens accepted by this route.
    pub max_context_tokens: u32,
    /// Input cost in micro-USD per 1,000 tokens.
    pub cost_in_micro_usd_per_1k: u64,
    /// Output cost in micro-USD per 1,000 tokens.
    pub cost_out_micro_usd_per_1k: u64,
    /// Positive selection weight adjusted by `lupo` (0 disables weighted selection).
    pub weight: u32,
    /// Explicit circuit-breaker flag; disabled routes are never selected.
    pub enabled: bool,
}

impl RouteTarget {
    /// Conservative upper-bound micro-USD cost estimate for `prompt_tokens` and `max_output_tokens`.
    ///
    /// Computes `(tokens * rate + 999) / 1000` in `u128` intermediates so intermediate multiplication
    /// never overflows when the final micro-USD ceiling fits in `u64`.
    pub const fn estimate_cost_micro_usd(
        &self,
        prompt_tokens: u64,
        max_output_tokens: u64,
    ) -> Option<u64> {
        let in_num = (prompt_tokens as u128) * (self.cost_in_micro_usd_per_1k as u128);
        let out_num = (max_output_tokens as u128) * (self.cost_out_micro_usd_per_1k as u128);
        let Some(in_ceil) = in_num.checked_add(999) else {
            return None;
        };
        let Some(out_ceil) = out_num.checked_add(999) else {
            return None;
        };
        let Some(total) = (in_ceil / 1000).checked_add(out_ceil / 1000) else {
            return None;
        };
        if total > u64::MAX as u128 {
            None
        } else {
            Some(total as u64)
        }
    }
}

/// Deterministic routing choice emitted by [`RoutingPolicy::select`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteDecision {
    /// Version of the routing policy that produced this choice.
    pub policy_version: PolicyVersion,
    /// Selected primary route target.
    pub primary: RouteTarget,
    /// Ordered deterministic fallback targets if the primary fails transiently.
    pub fallbacks: Vec<RouteTarget>,
    /// Conservative estimated micro-USD cost for pre-commit budgeting.
    pub estimated_cost_micro_usd: u64,
}

/// Typed routing failure modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoutingError {
    /// Request contained zero messages.
    EmptyMessages,
    /// Request asked for `max_output_tokens == 0`.
    ZeroOutputTokens,
    /// No enabled route satisfied hint, context, weight, and cost constraints.
    NoEligibleRoute,
    /// No verified prompt token upper bound was supplied for hard context/cost gating.
    MissingTokenBound,
}

impl fmt::Display for RoutingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyMessages => f.write_str("chat request must contain at least one message"),
            Self::ZeroOutputTokens => f.write_str("max_output_tokens must be >= 1"),
            Self::NoEligibleRoute => f.write_str(
                "no enabled model route satisfies request hint, context, and cost bounds",
            ),
            Self::MissingTokenBound => f.write_str(
                "missing verified prompt token upper bound for hard context/cost gating",
            ),
        }
    }
}

impl core::error::Error for RoutingError {}

/// Immutable versioned routing table evaluated deterministically per request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutingPolicy {
    /// Monotonic policy version promoted by operator config or `lupo`.
    pub version: PolicyVersion,
    /// Candidate routes in canonical deterministic order.
    pub targets: Vec<RouteTarget>,
}

impl RoutingPolicy {
    /// Conservative prompt token upper bound for byte-level BPE tokenizers where each UTF-8
    /// byte produces at most 1 token, plus `framing_per_message` tokens per message and
    /// `conversation_overhead` header/footer tokens.
    ///
    /// Returns `None` on `u64` overflow. Callers targeting non-byte-level tokenizers must supply
    /// a route-specific bound via [`ChatRequest::prompt_tokens_upper_bound`] or
    /// [`Self::select_with_bounds`].
    pub fn byte_level_token_upper_bound(
        messages: &[ModelMessage],
        framing_per_message: u64,
        conversation_overhead: u64,
    ) -> Option<u64> {
        let mut total = conversation_overhead;
        for msg in messages {
            let bytes = u64::try_from(msg.content.len()).ok()?;
            total = total.checked_add(bytes)?.checked_add(framing_per_message)?;
        }
        Some(total)
    }

    /// Deterministically selects a primary route and ordered fallback chain for `request`
    /// using [`ChatRequest::prompt_tokens_upper_bound`].
    ///
    /// Validates `request.messages`, `request.max_output_tokens`, and
    /// `request.prompt_tokens_upper_bound` upfront (returning [`RoutingError::MissingTokenBound`]
    /// whenever no verified bound is provided, even if the route table is empty or all targets
    /// are disabled or filtered by `route_hint`).
    pub fn select(&self, request: &ChatRequest) -> Result<RouteDecision, RoutingError> {
        if request.messages.is_empty() {
            return Err(RoutingError::EmptyMessages);
        }
        if request.max_output_tokens == 0 {
            return Err(RoutingError::ZeroOutputTokens);
        }
        if request.prompt_tokens_upper_bound.is_none() {
            return Err(RoutingError::MissingTokenBound);
        }
        self.select_with_bounds(request, |_, _| None)
    }

    /// Deterministically selects a primary route and ordered fallback chain using either
    /// [`ChatRequest::prompt_tokens_upper_bound`] or the route-specific `prompt_bound_for`
    /// callback to obtain a valid prompt token upper bound per candidate route.
    ///
    /// Candidates whose token bound is unavailable, whose total tokens exceed `max_context_tokens`,
    /// whose final cost cannot fit in `u64`, or whose cost exceeds `max_cost_micro_usd` are
    /// excluded individually without aborting other valid routes.
    pub fn select_with_bounds<F>(
        &self,
        request: &ChatRequest,
        prompt_bound_for: F,
    ) -> Result<RouteDecision, RoutingError>
    where
        F: Fn(&RouteTarget, &[ModelMessage]) -> Option<u64>,
    {
        if request.messages.is_empty() {
            return Err(RoutingError::EmptyMessages);
        }
        if request.max_output_tokens == 0 {
            return Err(RoutingError::ZeroOutputTokens);
        }

        let mut eligible: Vec<(&RouteTarget, u64)> = Vec::new();
        let mut saw_missing_bound = false;
        let mut saw_bounded_candidate = false;
        for target in &self.targets {
            if !target.enabled || target.weight == 0 {
                continue;
            }
            if let Some(hint) = &request.route_hint
                && target.route_id != *hint
                && target.model != *hint
            {
                continue;
            }
            let Some(prompt_bound) = request
                .prompt_tokens_upper_bound
                .or_else(|| prompt_bound_for(target, &request.messages))
            else {
                saw_missing_bound = true;
                continue;
            };
            saw_bounded_candidate = true;
            let Some(est_total) = prompt_bound.checked_add(u64::from(request.max_output_tokens))
            else {
                continue;
            };
            if est_total > u64::from(target.max_context_tokens) {
                continue;
            }
            let Some(est_cost) =
                target.estimate_cost_micro_usd(prompt_bound, u64::from(request.max_output_tokens))
            else {
                continue;
            };
            if let Some(ceiling) = request.max_cost_micro_usd
                && est_cost > ceiling
            {
                continue;
            }
            eligible.push((target, est_cost));
        }

        if eligible.is_empty() {
            if saw_missing_bound && !saw_bounded_candidate {
                return Err(RoutingError::MissingTokenBound);
            }
            return Err(RoutingError::NoEligibleRoute);
        }

        let total_weight: u128 = eligible.iter().map(|(t, _)| u128::from(t.weight)).sum();
        let slot = u128::from(request.routing_seed) % total_weight;
        let mut acc = 0u128;
        let mut chosen_idx = 0usize;
        for (idx, (target, _)) in eligible.iter().enumerate() {
            acc += u128::from(target.weight);
            if slot < acc {
                chosen_idx = idx;
                break;
            }
        }

        let (primary_ref, estimated_cost_micro_usd) = eligible[chosen_idx];
        let primary = primary_ref.clone();
        let mut fallbacks = Vec::with_capacity(eligible.len().saturating_sub(1));
        for (idx, (target, _)) in eligible.iter().enumerate() {
            if idx != chosen_idx {
                fallbacks.push((*target).clone());
            }
        }

        Ok(RouteDecision {
            policy_version: self.version,
            primary,
            fallbacks,
            estimated_cost_micro_usd,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target(id: &str, weight: u32, cost_out: u64, enabled: bool) -> RouteTarget {
        RouteTarget {
            route_id: ValidatedName::new(id).unwrap(),
            provider: ValidatedName::new("mock").unwrap(),
            model: ValidatedName::new(id).unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 100,
            cost_out_micro_usd_per_1k: cost_out,
            weight,
            enabled,
        }
    }

    #[test]
    fn routing_filters_disabled_overflowing_and_over_budget_deterministically() {
        let mut overflowing = target("overflowing", 100, u64::MAX, true);
        overflowing.cost_in_micro_usd_per_1k = u64::MAX;
        // Confirm the overflowing candidate genuinely overflows u64 for 2_000 prompt + 2_000 output tokens.
        assert!(overflowing.estimate_cost_micro_usd(2_000, 2_000).is_none());

        let policy = RoutingPolicy {
            version: PolicyVersion(3),
            targets: alloc::vec![
                overflowing,
                target("cheap", 1, 200, true),
                target("expensive", 10, 50_000, true),
                target("disabled", 100, 100, false),
            ],
        };
        let messages = alloc::vec![ModelMessage::new(Role::User, "hello world")];
        let bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16).unwrap();

        // Missing token bound fails closed instead of using a heuristic.
        let unbounded_req = ChatRequest {
            session: SessionId(1),
            request_id: RequestId(1),
            route_hint: None,
            messages: messages.clone(),
            max_output_tokens: 100,
            max_cost_micro_usd: Some(100),
            routing_seed: 42,
            task_group: None,
            prompt_tokens_upper_bound: None,
        };
        assert_eq!(
            policy.select(&unbounded_req),
            Err(RoutingError::MissingTokenBound)
        );
        // MissingTokenBound holds even when the route table is empty, disabled, or hint-filtered.
        let empty_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: Vec::new(),
        };
        assert_eq!(
            empty_policy.select(&unbounded_req),
            Err(RoutingError::MissingTokenBound)
        );
        let disabled_policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: alloc::vec![target("off", 10, 100, false)],
        };
        assert_eq!(
            disabled_policy.select(&unbounded_req),
            Err(RoutingError::MissingTokenBound)
        );

        // Verified bound skips the expensive candidate via budget and picks `cheap`.
        let req = ChatRequest {
            prompt_tokens_upper_bound: Some(bound),
            ..unbounded_req
        };
        let decision = policy.select(&req).unwrap();
        assert_eq!(decision.primary.route_id.as_str(), "cheap");
        assert!(decision.fallbacks.is_empty());
        assert_eq!(decision.policy_version, PolicyVersion(3));

        // With NO max_cost_micro_usd ceiling and 2_000/2_000 tokens, the overflowing candidate is
        // excluded strictly by the checked cost-overflow branch while valid routes still succeed.
        let no_ceiling_req = ChatRequest {
            session: SessionId(1),
            request_id: RequestId(2),
            route_hint: None,
            messages,
            max_output_tokens: 2_000,
            max_cost_micro_usd: None,
            routing_seed: 0,
            task_group: None,
            prompt_tokens_upper_bound: Some(2_000),
        };
        let no_ceiling_decision = policy.select(&no_ceiling_req).unwrap();
        assert_ne!(no_ceiling_decision.primary.route_id.as_str(), "overflowing");
        assert!(
            no_ceiling_decision
                .fallbacks
                .iter()
                .all(|t| t.route_id.as_str() != "overflowing")
        );

        // Intermediate u64 multiplication (prompt * rate) fits in u128 when divided cost fits in u64.
        let high_rate = target("high-rate", 1, u64::MAX / 10, true);
        assert!(high_rate.estimate_cost_micro_usd(0, 500).is_some());
    }
}
