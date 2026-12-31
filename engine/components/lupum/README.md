# lupum

Core `#![no_std]` + `alloc` component SDK for the [LUPUM](https://lupum.io)
platform. `lupum` forbids `unsafe` code, performs no I/O, and introduces no
ambient runtime or global registration.

Authors implement `Component` to compute a bounded candidate transition and
describe its visible result declaratively. Hosts separately approve each
operation's `Manifest`, `CapabilitySet`, and `Limits`, validate and mask
outputs before rendering, and commit state only after explicit settlement.

## Breaking Change in 0.1.4: SDK vs Gateway Split

In `0.1.3`, the `lupum` crate shipped the Axum HTTP/SSE gateway and the `lupum`
CLI executable. Starting in **`0.1.4`**, those responsibilities are split
across four permissive (`MIT OR Apache-2.0`) crates:

- **`lupum` (this crate):** Library-only `#![no_std]` + `alloc` component SDK
  (`Component`, `Manifest`, `Limits`, `Event`, `Step`, `Work`, `view`,
  optional `viewport`, `host`, and `rlvr`). No `[[bin]]` target.
- **`lupum-plugin`:** In-process tool adapter (`Adapter`, `Binding`,
  `Parameter`) binding an approved `lupum::Component` rollout behind closed
  JSON schemas.
- **`maximum`:** Opt-in deterministic `lupum::Component` implementations
  (`tabular`, `attest`, `search`, `finance`, `audit`, `audio`, `media`, with
  additional domains arriving in `0.1.x`).
- **`maximus`:** The Axum HTTP/SSE gateway, verification runtime, and `lupum`
  CLI binary (`cargo install maximus`; pass `--features gateway` if default
  features are disabled).

To stay on the pre-split gateway crate and standalone plugin trait, pin
`lupum = "=0.1.3"` and `lupum-plugin = "=0.1.3"`.

## Example

```rust
use lupum::prelude::*;

struct Gauge;

impl Component for Gauge {
    type State = ();
    type Input = u32;
    type Output = u32;
    type Error = ();

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new("demo.gauge", CapabilitySet::EMPTY, Limits::new(8, 8, 64)?)
    }

    fn compute(_: &(), event: Event<'_, u32>, _: &mut Work<'_>) -> Result<Step<(), u32>, ()> {
        let Event::Run(&value) = event else { return Err(()) };
        Ok(Step::new((), value))
    }

    fn view(value: &u32, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Samples", (*value).into())
    }
}
```

## Cargo Features

Default features are empty (`#![no_std]` + `alloc` with `wolves` capabilities
only):

- `viewport`: Declarative 3D/spatial scene and interaction types (`Camera3d`,
  `Mesh`, `Transform`, `ViewportScene`, `ViewportPolicy`, `SceneFrame`) for
  bounded scientific and media views.
- `host`: JSON admission, `beowulf` output masking, single-owner `Rollout`
  execution, and `PendingSettlement` / `Receipt` / `Revision` settlement for
  explicitly trusted native hosts.
- `rlvr`: Enables `host` plus `lupo` exact-sum group advantage scoring over
  committed revisions.

## Trust & Sandboxing Boundary

Cooperative `Work` accounting bounds well-behaved native implementations, but
it cannot sandbox untrusted native code. Untrusted WebAssembly components
require a separate Wasm host enforcing memory ceilings, fuel, isolation, and
cancellation.

## Formal Verification

The `LupumLabs/lupum` monorepo maintains Lean 4 proof suites backing core
platform mathematics and accounting primitives:
[`proofs/Lupum/`](https://github.com/LupumLabs/lupum/blob/main/proofs/Lupum/README.md),
[`proofs/tools/gateway-core/`](https://github.com/LupumLabs/lupum/tree/main/proofs/tools/gateway-core),
and [`proofs/tools/exact-sum/`](https://github.com/LupumLabs/lupum/tree/main/proofs/tools/exact-sum)
(overview in [`proofs/README.md`](https://github.com/LupumLabs/lupum/blob/main/proofs/README.md)).

## Ecosystem Repositories

- [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (`MIT OR Apache-2.0`): `lupum`, `lupum-plugin`, `maximum`, `maximus`, `rhapsody`, `rhapsode` (with bundled `rhapsode/wasm`), `fora`, `wolves`, `cubical`, `minerva`, `beowulf`, `lupo`.
- [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) (`AGPL-3.0-only`): `max`, `navier`, `mhd`, `fusion`, `helena`, `chiaroscuro`.
- [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) (`AGPL-3.0-only`): `ethos`, `kalos`, `kalos-display`, `luff`, `polis`, IDE.
- [`LupumLabs/merci`](https://github.com/LupumLabs/merci) (`AGPL-3.0-only`): `merci`, `helen`, `halina`.

## License

Dual-licensed under either MIT or Apache-2.0, at your option
(`MIT OR Apache-2.0`).
