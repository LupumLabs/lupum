from typing import Literal, Sequence

from .loup import (
    EpisodeRecord as EpisodeRecord,
    LeaseToken as LeaseToken,
    RouteTarget as RouteTarget,
    RoutingPolicy as RoutingPolicy,
    VerifierSignal as VerifierSignal,
)

SpendBasisName = Literal["measured", "estimated"]
FailureKind = Literal["no_spend", "token_budget_exhausted", "accounted_spend", "indeterminate_spend"]
CommandKind = Literal[
    "dispatch_turn",
    "cancel_pending",
    "billing_settlement_pending",
    "billing_cancel_pending",
    "finish",
    "halt",
]
StateName = Literal[
    "ready",
    "awaiting_turn",
    "cancelling",
    "awaiting_billing_settlement",
    "completed",
    "halted",
]
SpendStatusKind = Literal["measured", "estimated", "unresolved", "overflowed"]

class AutopilotConfig:
    def __init__(
        self,
        *,
        max_turns: int = 8,
        max_total_tokens: int = 64000,
        max_total_cost_micro_usd: int = 500000,
        max_consecutive_failures: int = 3,
        max_output_tokens_per_turn: int = 1024,
        max_read_words: int = 100000,
        max_rounds: int = 64,
        max_actions: int = 64,
    ) -> None: ...
    @property
    def max_turns(self) -> int: ...
    @property
    def max_total_tokens(self) -> int: ...
    @property
    def max_total_cost_micro_usd(self) -> int: ...
    @property
    def max_consecutive_failures(self) -> int: ...
    @property
    def max_output_tokens_per_turn(self) -> int: ...

class TurnRouteSelection:
    @property
    def policy_version(self) -> int: ...
    @property
    def route_id(self) -> str: ...
    @property
    def provider(self) -> str: ...
    @property
    def model(self) -> str: ...
    @property
    def verified_prompt_bound(self) -> int: ...
    @property
    def max_output_tokens(self) -> int: ...
    @property
    def estimated_cost_micro_usd(self) -> int: ...
    @property
    def eligible_routes(self) -> list[str]: ...
    @property
    def routing_seed(self) -> int: ...

class AutopilotCommand:
    @property
    def kind(self) -> CommandKind: ...
    @property
    def partition(self) -> int | None: ...
    @property
    def turn(self) -> int | None: ...
    @property
    def session_id(self) -> int | None: ...
    @property
    def request_id(self) -> int | None: ...
    @property
    def remaining_token_budget(self) -> int | None: ...
    @property
    def max_output_tokens(self) -> int | None: ...
    @property
    def routing_seed(self) -> int | None: ...
    @property
    def messages(self) -> list[tuple[str, str]] | None: ...
    @property
    def episode_id(self) -> int | None: ...
    @property
    def turns_executed(self) -> int | None: ...
    @property
    def pending_attempts(self) -> int | None: ...
    @property
    def halt_reason(self) -> str | None: ...

class SpendStatus:
    @property
    def kind(self) -> SpendStatusKind: ...
    @property
    def tokens(self) -> int | None: ...
    @property
    def cost_micro_usd(self) -> int | None: ...
    @property
    def estimated_attempts(self) -> int | None: ...
    @property
    def unresolved_request_id(self) -> int | None: ...

class SessionRequestAllocator:
    def __init__(self, partition: int) -> None: ...
    @property
    def partition(self) -> int: ...
    def has_active_reservation(self, session_id: int) -> bool: ...
    def seed_floor(self, session_id: int, min_next: int) -> None: ...
    def mark_used(self, session_id: int, request_id: int) -> None: ...
    def start_kernel(
        self,
        config: AutopilotConfig,
        session_id: int,
        first_request_id: int,
        run_start_offset: int,
        lease: LeaseToken,
        goal: str,
        *,
        route_hint: str | None = None,
        task_group: str | None = None,
    ) -> AutopilotKernel: ...
    def release_kernel(self, kernel: AutopilotKernel) -> None: ...

class AutopilotKernel:
    @property
    def partition(self) -> int: ...
    @property
    def session_id(self) -> int: ...
    @property
    def state(self) -> StateName: ...
    @property
    def is_terminal(self) -> bool: ...
    @property
    def is_billing_settled(self) -> bool: ...
    @property
    def turns_executed(self) -> int: ...
    @property
    def total_tokens(self) -> int: ...
    @property
    def total_cost_micro_usd(self) -> int: ...
    @property
    def episode_ids(self) -> list[int]: ...
    @property
    def spend_status(self) -> SpendStatus: ...
    def update_lease(self, lease: LeaseToken) -> None: ...
    def cancel(self) -> AutopilotCommand: ...
    def next_command(
        self,
        current_epoch: int,
        active_lease: LeaseToken | None,
        now_tick: int,
    ) -> AutopilotCommand: ...
    def reserve_turn_route(
        self,
        policy: RoutingPolicy,
        *,
        prompt_tokens_upper_bound: int | None = None,
        framing_per_message: int = 16,
        conversation_overhead: int = 16,
    ) -> TurnRouteSelection: ...
    def observe_episode(
        self,
        episode: EpisodeRecord,
        spend_basis: SpendBasisName = "measured",
    ) -> AutopilotCommand | None: ...
    def observe_dispatch_failure(
        self,
        partition: int,
        session_id: int,
        request_id: int,
        kind: FailureKind,
        *,
        tokens: int = 0,
        cost_micro_usd: int = 0,
        spend_basis: SpendBasisName = "measured",
        retryable: bool = True,
    ) -> AutopilotCommand | None: ...
    def reconcile_spend(
        self,
        partition: int,
        session_id: int,
        request_id: int,
        measured_tokens: int,
        measured_cost_micro_usd: int,
    ) -> StateName: ...
    def mark_billing_indeterminate(
        self,
        partition: int,
        session_id: int,
        request_id: int,
    ) -> AutopilotCommand: ...
