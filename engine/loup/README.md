# loup

`#![no_std]` storage-agnostic deterministic gateway kernel for `lupum` with zero
external runtime dependencies.

Implements the deterministic storage-agnostic invariants designed for
Charon/Aeneas extraction into Lean:
- two-phase durable monotonic epoch fencing (`(S3')`), tail reconciliation, and
  read-after-durable-write visibility (`(S5)`);
- Fluvio-inspired dual-lane credit flow control (control traffic cannot be starved by data);
- strict hysteresis bands (`low_lag < high_lag`) for `LivePush <-> ColdReplay`;
- bounded per-session and cross-session idempotency deduplication with monotonic
  eviction floors safe through `u64::MAX`;
- session-bound monotonic-tick lease fencing (replacing clock-skew-vulnerable TTLs)
  and append-bound workspace CAS;
- two-phase compaction reservations with exact-replay durable checkpoints and owned snapshot reads;
- deterministic policy routing over verified token bounds and structured RLVR episode records;
- zero-`alloc` Charon/Aeneas extraction entrypoints under `loup::extract`
  (builds cleanly with `--no-default-features`).
