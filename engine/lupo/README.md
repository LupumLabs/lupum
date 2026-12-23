# lupo

`lupo` is LUPUM's deterministic RLVR advantage estimator and safety-gated routing policy optimizer (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It turns verified multi-route rollout episodes into order-independent group advantages, checked checkpoint cuts, and audited monotonic policy updates.

## What It Provides

- **Order-independent GRPO and RLOO advantages:** Accumulates exact integer basis points and `hce::ExactSum64` squared deviations so advantage estimates are bit-identical regardless of rollout shard ordering, with certified 1-ULP outward bounds.
- **Integer Lagrangian route-arm scoring:** Computes routing weight updates with checked integer arithmetic, avoiding floating-point drift in policy state.
- **Checked rollout cut planning (`plan_rollout_cuts`, `find_multiaxis_rollout_cuts`):** Places single- and multi-axis checkpoint cuts via `hce::cost_circuit`.
- **Safety-gated policy promotion (`PolicyOptimizer`, `PromotionGate`):** Enforces minimum sample counts, observed and projected pass-rate floors, utility non-regression, bounded per-step weight deltas, and monotonic policy versioning.

## Install

```toml
[dependencies]
lupo = "0.1.3"
```

## Quick Example

The required `hce` and `loup` types are re-exported from `lupo`:

```rust
use lupo::{
    RolloutReward, compute_group_advantages,
    loup::{EpisodeId, ValidatedName},
};

let rewards = [
    RolloutReward { episode_id: EpisodeId(1), score_bps: 10_000 },
    RolloutReward { episode_id: EpisodeId(2), score_bps: 0 },
];
let group = || ValidatedName::new("task-1").unwrap();
let report = compute_group_advantages(group(), &rewards).unwrap();
assert_eq!(report.mean_reward, 0.5);
assert_eq!(report.advantages[0].centered_advantage, 0.5);
assert_eq!(report.advantages[0].rloo_advantage, 1.0);

// Input ordering does not affect the result.
let swapped = [rewards[1], rewards[0]];
assert_eq!(compute_group_advantages(group(), &swapped).unwrap(), report);
```

When optimizing a policy with two or more enabled positive-weight routes, use `PolicyOptimizer::propose_update_with_cohorts`. The simpler `propose_update` method does not record which routes were eligible for each request, so it always withholds promotion on multi-route policies.

## Documentation & Ecosystem

- API reference: [docs.rs/lupo](https://docs.rs/lupo)
- Gateway, CLI, monitor, and Python (`lupum.lupo`) / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
