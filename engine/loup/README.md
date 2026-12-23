# loup

`loup` is the storage-agnostic routing, lease-fencing, partitioned-log, and campaign-governance kernel for LUPUM (`#![no_std]`, zero runtime dependencies, `#![forbid(unsafe_code)]`). It provides deterministic gateway state machines and RLVR episode records designed for formal verification (Charon/Aeneas extraction into Lean 4) and embedded reuse across Rust services and SDKs.

## What It Provides

- **Epoch fencing and tail reconciliation:** Two-phase monotonic epoch fencing and read-after-durable-write visibility over arbitrary storage backends.
- **Dual-lane credit flow control:** Separates control and data traffic so heavy data volume cannot starve control-plane operations, with explicit hysteresis (`low_lag < high_lag`) between live push and cold replay.
- **Bounded idempotency deduplication:** Per-session and cross-session deduplication with monotonic eviction floors safe through `u64::MAX`.
- **Logical-tick leases and workspace CAS:** Replaces wall-clock TTLs with monotonic logical ticks (`LeaseToken`) and append-bound compare-and-swap guards.
- **Compaction reservations and deterministic routing:** Two-phase compaction reservations, owned snapshot reads, policy routing over verified token bounds, and structured `EpisodeRecord` / `VerifierSignal` types.
- **Campaign governance (`loup::campaign`, feature `campaign`):** Authorizes each write from a long-running producer within explicit ceilings on turn size, review debt, and stalled work. Recording a turn that hits a debt or stall ceiling latches the campaign until an owner intervenes; a refused write request never latches anything. Callers are responsible for authenticating roles, grading each turn, and persisting the latest state. Resuming a paused campaign does not clear stall counters: once stalled turns are exhausted, the campaign stays blocked until the owner resets the counters or raises the ceiling.
- **Zero-`alloc` extraction entrypoints (`loup::extract`):** Pure primitive transition functions that compile cleanly with `--no-default-features` for Lean 4 proof pipelines.

## Install

```toml
[dependencies]
loup = "0.1.3"
```

With campaign governance:

```toml
[dependencies]
loup = { version = "0.1.3", features = ["campaign"] }
```

For zero-`alloc` `#![no_std]` targets:

```toml
[dependencies]
loup = { version = "0.1.3", default-features = false }
```

## Quick Example (`campaign` feature)

```rust
use loup::campaign::{
    CampaignLimits, CampaignPhase, CampaignRefusal, CampaignState, step_authorize_write,
};

let limits = CampaignLimits::strict_research(0);
let mut state = CampaignState::new(0);

// Repository writes are refused while the campaign is still in Triage.
assert_eq!(
    step_authorize_write(limits, state, 1, 50),
    Err(CampaignRefusal::WritesLocked {
        phase: CampaignPhase::Triage,
    })
);

// Once paper red-team passes and the owner unlocks Formalize, bounded writes proceed.
state.phase = CampaignPhase::Formalize;
state.red_team_passed = true;
assert_eq!(step_authorize_write(limits, state, 1, 50), Ok(()));
```

## Documentation & Ecosystem

- API reference: [docs.rs/loup](https://docs.rs/loup)
- Gateway, CLI, monitor, and Python (`lupum.loup`) / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
