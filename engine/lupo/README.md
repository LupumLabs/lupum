# lupo

`#![no_std]` + `alloc` deterministic RLVR optimizer kernel for `lupum`.

- Order-independent GRPO and RLOO group-relative advantage estimation via
  `hce::ExactSum64` (bit-identical under any rollout shard permutation, with
  certified 1-ULP outward bounds).
- Integer Lagrangian route-arm scoring (zero floating-point policy updates).
- Checked-integer rollout checkpoint cut placement (`plan_rollout_cuts`,
  `find_multiaxis_rollout_cuts`) via `hce::cost_circuit`.
- Safety-gated routing policy promotion enforcing sample-size floors, minimum
  verified pass-rate floors, bounded per-step weight deltas, and monotonic
  policy versioning.
