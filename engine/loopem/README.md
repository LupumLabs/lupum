# loopem

`loopem` is LUPUM's deterministic closed-loop autopilot state machine (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It drives `Route -> Model -> Verify -> Retry / Complete / Halt` loops with monotonic lease fencing, exact 128-bit spend accounting, circuit breaking, oscillation detection, and campaign governance.

## What It Provides

- **Monotonic-tick lease fencing (`LeaseToken::is_valid_at`, `AutopilotKernel::next_command`, `step_lease_verify`):** Checks epoch and logical-tick expiration and rejects revoked leases before every turn so stale workers cannot advance a session.
- **Hard execution and spend ceilings (`AutopilotConfig`):** Caps turn count, cumulative tokens, micro-USD cost, and `hce::WorkBudget`, holding unsettled sessions in `AwaitingBillingSettlement` until provider-measured spend is reconciled.
- **Circuit breaking and oscillation detection:** Halts repeating failure loops deterministically using 64-bit FNV-1a episode fingerprinting.
- **Campaign-governed runs (`GovernedAutoKernel`):** Uses `loup::campaign` to authorize every turn as a write before dispatch, withholding subsequent turns, completion, and session release until the turn outcome is recorded. Exceeding stall, review-debt, or turn-size ceilings halts the run. Because role arguments are trusted inputs, the embedding host must authenticate reviewers and owners.
- **Per-session idempotency allocation (`SessionRequestAllocator`):** Issues collision-free, monotonically ordered request identifiers across turns.

## Install

```toml
[dependencies]
loopem = "0.1.3"
```

## Documentation & Ecosystem

- API reference: [docs.rs/loopem](https://docs.rs/loopem)
- Gateway, CLI, monitor, and Python (`lupum.loopem`) / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
