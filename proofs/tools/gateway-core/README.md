# `gateway-core`: Core Lean 4.31.0 Specification & Counterexample Lab

Standalone core Lean 4.31.0 formalization (zero Mathlib, zero external imports,
zero `sorryAx`) testing hypotheses `H1` through `H7` for a
storage-agnostic, `#![no_std]` deterministic partitioned event-log gateway core
intended for Charon/Aeneas extraction behind an asynchronous network/storage shell.

## Build

```sh
cd proofs/tools/gateway-core && lake build
```

## Proved Theorems & Falsified Counterexamples

1. **Storage refinement contract (`G1`, `G2`, testing `H1`)**:
   - `g1_volatile_epoch_split_brain`: falsifies volatile-only epoch fencing (proves durable monotonic epoch persistence `(S3')` is strictly necessary).
   - `g2_eventual_cold_read_breaks_resumption`: falsifies `(S1)-(S4)` without read-after-durable-write visibility (proves fifth axiom `(S5)` is strictly necessary).
   - `g1_g2_strong_storage_refines_prefix_stability`: proves `(S1)-(S5)` preserves durable prefix stability and contiguous offset reads across crash-and-truncate.
2. **Dual-lane credit flow control & re-attachment hysteresis (`G3`, `G4`, testing `H2`)**:
   - `g3_shared_credit_deadlock`: proves shared data/control credits deadlock when data window hits zero.
   - `g3_dual_lane_control_always_admissible`: proves a reserved control lane keeps `Cancel`/`LeaseRelease` always admissible regardless of data credit depletion.
   - `g4_zero_hysteresis_oscillates`: proves zero-hysteresis `LivePush <-> ColdReplay` re-attachment oscillates indefinitely.
   - `g4_hysteresis_bounds_detachment_gap`: proves re-attachment hysteresis `delta > 0` requires at least `delta` producer evictions before re-detaching.
3. **Bounded idempotency & gap-free resumption (`G5`, testing `H3`)**:
   - `g5_naive_lru_eviction_double_appends`: proves naive bounded LRU cache-miss handling silently double-appends retried batches.
   - `g5_fenced_window_no_silent_duplicate`: proves requiring explicit `OutOfDedupWindow` refusal for `seq > 0` misses eliminates silent duplicate appends.
   - `g5_resumption_complete_classification`: proves every reconnect yields exact next batch, explicit `OffsetOutOfRange`, or explicit `EpochDivergence`.
4. **Edit concurrency & monotonic lease fencing (`G6`, `G7`, testing `H4`, `H5`)**:
   - `g6_range_disjoint_breaks_cross_file_invariant`: proves range-disjoint locks admit cross-file write skew (`file1_def != file2_use`).
   - `g6_workspace_cas_preserves_cross_file_invariant`: proves optimistic workspace-revision CAS preserves cross-file invariants inductively.
   - `g7_ttl_without_fence_split_brain`: proves wall-clock TTL leases without sink fencing admit stale split-brain overwrites.
   - `g7_monotonic_fence_blocks_stale_agent`: proves sink-enforced monotonic fencing rejects all stale-epoch writes under arbitrary non-decreasing tick schedules.
5. **Zero-copy segment read-pin reclamation (`G8`, testing `H6`)**:
   - `g8_unbounded_pin_wedges_reclamation`: proves read pins without deadlines allow one stalled socket to wedge arbitrarily many retired segments.
   - `g8_bounded_pin_safe_and_reclaimable`: proves pin reference counting prevents use-after-eviction while deadline revocation bounds reclamation latency.
6. **Command-completion token core state machine (`G9`, testing `H7`)**:
   - `g9_eager_ack_breaks_durability_on_cancel`: proves acknowledging before `PersistCompleted` breaks durability on async cancellation.
   - `g9_offset_reuse_after_abort_collides`: proves reusing an aborted offset without epoch fencing risks silent payload collision.
   - `g9_step_preserves_inv`: proves the full deterministic `step` machine preserves `CoreInv` (ack-implies-durable, bounded tables, unique pending IDs, non-decreasing epoch/hwm).
   - `g9_stale_or_duplicate_completion_noop`: proves stale-epoch and duplicate `PersistCompleted` events leave state and emitted commands unchanged.
7. **Multi-step trace & coupled core-storage refinement (`G10`)**:
   - `g10_runTrace_preserves_inv`: proves multi-step trace preservation for `CoreInv`, monotonic epoch/hwm, and ack-implies-durable across arbitrary event sequences.
   - `g10_coupled_ack_implies_durable_after_crash`: proves every core-acknowledged offset survives `crashDurableEpoch` and reads back with exact `baseOffset`.
   - `g10_coupled_step_preserves_refinement`: proves every coupled submit/fsync/cancel-fence/crash-reconnect transition preserves `CoupledInv`.
8. **Monotonic-tick fenced agent lease coordinator (`G11`, testing `H5`)**:
   - `g11_lease_tick_and_acquire_safety`: proves `LeaseInv` holds under arbitrary monotonic tick schedules and newly acquired leases fence out all stale-epoch mutations at the sink.
   - `g11_lease_bounded_expiry_liveness`: proves any expired lease clears deterministically once `nowTick >= expiresAtTick`, unblocking successor acquisition.
