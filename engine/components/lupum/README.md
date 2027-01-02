# lupum

Write one deterministic Rust environment and reuse it across headless RLVR
training, replayable counterfactual branches, and on-demand scientific
viewports. Built as the `#![no_std]` environment SDK for
[LUPUM](https://lupum.io), `lupum` separates proposing a transition from
committing it: every step prepares a typed proposal against borrowed state, and
only an accepted, checked proposal mutates that state.

There is no async runtime, thread pool, renderer, or ambient clock to start.
`lupum` 0.1.5 requires Rust 1.98 or later, uses `#![no_std]` with `alloc`,
forbids `unsafe` code, and is dual-licensed under `MIT OR Apache-2.0` so any
Rust workspace can adopt deterministic stepping, viewport extraction, and RLVR
settlement without duplicating host plumbing.

## Install and Feature Boundaries

Default features are empty so you compile only the layers your runtime uses:

```toml
[dependencies]
lupum = { version = "0.1.5", features = ["rlvr"] }
```

| Features | Role |
| :--- | :--- |
| Default (empty) | Typed transitions (`Environment`, `EnvApp`, `EnvAppBuilder`), `EnvWorld` resources, `EnvPlugin`, work accounting, and `CapabilitySet` grants |
| `rlvr` | Stateful verification (`VerifierSession`), canonical transcripts, forked episodes (`ForkGroup`, `EpisodeBatch`), and exact group advantages (`ExactSum64`) |
| `viewport` | Independent frame extractors, scientific scenes (`ViewportScene`, `SceneFrame`, `Series1D`), controls, and admission policy |
| `lupum` | Convenience bundle enabling both `rlvr` and `viewport` |
| `host` | JSON `Operation` settlement, `beowulf` masking policy, and exclusive `prepare_checked` commits |
| `host,rlvr` | Score the current checked receipt at most once per revision |
| `host,viewport` | Admit rendered frames and bind interactive controls to a committed revision |

Import `lupum::prelude::*` for environment authoring, RLVR (`Episode`,
`EpisodeBatch`, `LaneScore`, `VerifierSession`, `ExactSum64`), and
non-colliding viewport entry types (`ViewId`, `ViewRequest`, `Presentation`,
`ViewportPolicy`, `SceneBuilder`, `ViewportCamera`, `OrthoScaling`). Spatial
and scene geometry types live under `lupum::viewport` so `lupum::prelude::*`
compiles alongside `bevy::prelude::*`. The
[isolated Bevy 0.20.1 adapter](https://github.com/LupumLabs/lupum/blob/main/engine/components/examples/bevy-bridge/README.md)
exercises both preludes together and verifies a WGSL texture upload against a
headless reference image while keeping Bevy outside this SDK.

## Minimal Atomic Transition

```rust
use lupum::prelude::*;

struct Gauge;

impl Environment for Gauge {
    type State = u32;
    type Scratch = ();
    type Action = u32;
    type Delta = u32;
    type Observation = u32;
    type Certificate = ();
    type Refusal = ();
    type Error = lupum::Exhausted;

    fn step(
        current: &u32,
        amount: &u32,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        ctx.work().charge(1)?;
        Ok(match current.checked_add(*amount) {
            Some(next) => Proposal::accept(next, next, ()),
            None => Proposal::Refused {
                reason: (),
                observation: *current,
            },
        })
    }

    fn commit(state: &mut u32, _: &mut (), next: u32) {
        *state = next;
    }
}

impl Operation for Gauge {
    type Input = u32;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new("demo.gauge", CapabilitySet::EMPTY, Limits::new(8, 16, 64)?)
    }
}

fn main() {
    let limits = Gauge::manifest().unwrap().limits();
    let mut app = EnvAppBuilder::<Gauge>::new(0, (), limits, 0).build().unwrap();

    let accepted = app.step(&3, CancelSignal::NEVER).unwrap();
    assert_eq!(accepted.spent_work(), 1);

    let refused = app.step(&u32::MAX, CancelSignal::NEVER).unwrap();
    assert!(matches!(refused, StepOutcome::Refused { observation: 3, .. }));
    assert_eq!(*app.state(), 3);
    assert_eq!((app.steps_left(), app.work_left()), (6, 12));
}
```

## Follow One Decision

1. **Separate semantic state from scratch.** Implement
   [`Environment`](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/src/lib.rs)
   with durable data in `State` and reusable working buffers in `Scratch`.
   `Scratch` may be dirty after any attempt; keep `Delta` small when a buffer
   swap can publish the computed step.
2. **Build a sealed application.** Start `EnvAppBuilder` from known state or
   call `from_seed` for a metered reset and initial observation. Register
   plugins, admission/verification hooks, and named views, then consume the
   builder with `build()`.
3. **Step or record an episode.** Call `step` on `EnvApp`, or wrap it in an
   `Episode` to verify and log every decision. A domain refusal leaves `State`
   untouched and can still earn a score; an error aborts the step. Spent
   credits stay spent in either outcome.
4. **Fork counterfactual lanes.** Branch from one trusted base using bounded
   per-lane action logs. `ForkGroup::finish` replays each lane before exposing
   an `EpisodeBatch`, reusing a single scratch buffer across lanes by default.
5. **Render on demand.** Request frames through
   `present(&request, &mut viewer_credits, cancel)`. Viewing draws from a
   separate allowance and leaves solver state, revision, and transcript
   untouched. Admit raw scenes with `ViewportScene::decode`.

In hosted mode (`host`), `prepare_checked` acquires exclusive authority to
settle one candidate. A strict host may require a matching presentation, check
local evidence, or both. Only `commit()` publishes the receipt and staged
frame; dropping the pending settlement discards both cleanly.

## Reference Examples

Run all three examples as tests from a `LupumLabs/lupum` checkout to exercise
zero-allocation stepping, counterfactual advantages, and hosted control
admission:

```sh
cargo test --locked --manifest-path engine/components/Cargo.toml -p lupum \
  --all-features --example convection --example counterfactual --example tabular \
  -- --nocapture --skip intuitif_operational_producer_fast_controls
```

- **[Convection](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/examples/convection.rs):**
  A periodic 3D grid solver swaps double-buffered fields with zero heap
  allocations during headless stepping, verification, and recording (guarded by
  a regression test), while an independent viewport extractor projects volume
  slices, mask frames, and exact binary64 heat under a separate viewer budget.
- **[Counterfactual reservoir plans](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/examples/counterfactual.rs):**
  Two forked lanes share one forecast under a stateful verifier using
  `GateMode::LatestStep` and fixed deterministic work tariffs independent of
  wall-clock time, completing training decisions without heap allocations and
  producing exact, order-independent centered and leave-one-out advantages.
- **[Tabular selection](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/examples/tabular/main.rs):**
  A JSON host pairs checked column counts with a screen-space `Series1D` bar
  chart and a `Choice` control, rejecting stale revisions and out-of-range
  selections.

## Trust Boundary, Portability, and Proofs

Native environments must bound their own memory and serialization, precharge
work, poll cancellation, and avoid external side effects during `step`.
Cooperative work accounting assumes trusted Rust code; a WebAssembly host must
enforce memory, fuel, and isolation independently, and any renderer owns GPU
limits, staging memory, and export permissions.

`StepError`, `EpisodeError`, and `BatchError` keep full private diagnostics and
source chains inside trusted runtimes. Across the `beowulf` boundary, surface
only redacted `RolloutError` and `ScoreError` values; receipts and raw
candidate payloads remain private.

Sealed schedules and revision identities use `Arc` on targets with
pointer-width atomics and fall back to `Rc` elsewhere (checked against
`thumbv6m-none-eabi`):

```sh
cargo check --locked --manifest-path engine/components/Cargo.toml \
  -p lupum --lib --no-default-features --target thumbv6m-none-eabi
```

The [integer kernel](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/src/kernel/mod.rs)
isolates accounting, decision rules, score bounds, layout, and clock arithmetic
for Lean 4 extraction; see the
[proof workspace](https://github.com/LupumLabs/lupum/blob/main/proofs/README.md)
for theorem boundaries. Downstream builds wanting checked integer arithmetic in
release mode matching the extracted kernel should set
`[profile.release] overflow-checks = true` in their workspace root.

## Upgrading from 0.1.4

Version 0.1.5 replaces the 0.1.4 `Component` trait with the `Environment` /
`Proposal` / `Delta` contract and moves view types under `lupum::viewport`.
Read the [0.1.4 to 0.1.5 migration guide](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/MIGRATION.md)
before upgrading an existing 0.1.4 caller, or pin `lupum = "=0.1.4"` to stay on
the previous API.

## Companion Crates and Links

- [`maximum`](https://crates.io/crates/maximum): feature-gated deterministic components built on `lupum`.
- [`lupum-plugin`](https://crates.io/crates/lupum-plugin): in-process JSON tool adapter for an approved rollout.
- [`maximus`](https://crates.io/crates/maximus): HTTP/SSE gateway, verification host, and `lupum` CLI.
- [`lupi`](https://crates.io/crates/lupi): async HTTP control client and live terminal monitor.
- API docs: [docs.rs/lupum](https://docs.rs/lupum) | Source: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
