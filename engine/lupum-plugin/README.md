# lupum-plugin

Expose one host-authorized `lupum::Operation` to an IDE, editor extension, or
agent harness without opening a socket, spawning a thread, or registering
global state. Part of the [LUPUM](https://lupum.io) permissive core
(`MIT OR Apache-2.0`), `lupum-plugin` binds a single approved rollout to an
external tool name and a closed JSON object schema in `#![no_std]` + `alloc`
Rust with `#![forbid(unsafe_code)]` and zero I/O.

## Install

Requires Rust 1.98 or later:

```toml
[dependencies]
lupum-plugin = "0.1.5"
```

Enable the optional `viewport` feature to inspect committed scenes and dispatch
bound renderer controls:

```toml
[dependencies]
lupum-plugin = { version = "0.1.5", features = ["viewport"] }
```

## Binding an Approved Operation

A `Binding` pairs one already-approved `lupum::Rollout` with an external tool
alias and a flat parameter list that produces a closed JSON object schema for
discovery and dispatch. The component's own decoder still enforces nested
types and numerical bounds.

Both the raw incoming arguments object and its `beowulf`-masked form must match
the advertised schema. Keys in the reserved `$serde_json::private::` namespace
are rejected at every depth, and only the admitted payload reaches the
component.

```rust
use lupum_plugin::{Adapter, Binding, Parameter, ParameterType};
use lupum_plugin::lupum::{Operation, Rollout};

fn bind<C: Operation>(approved: Rollout<C>) -> Adapter<C> {
    Adapter::bind(approved, Binding {
        name: "analyze_table",
        operation: "lupum.tabular.analyze",
        description: "Count occupied cells in a CSV column.",
        parameters: &[Parameter {
            name: "csv",
            kind: ParameterType::String,
            required: true,
        }],
    }).expect("host configuration matches the approved operation")
}
```

## Discovery, Settlement, and Refusals

- **Tool discovery:** `Adapter::list_tools` emits a bounded, in-memory
  `tools/list` JSON response containing no session state.
- **Staging calls:** Pass the exact alias and verbatim arguments object to
  `Adapter::call_checked` with a host `CancelSignal` that stays live through
  final commit. `Adapter::call` is a shorthand using `CancelSignal::NEVER`.
- **Two-phase commit:** Call `stage_presentation` when an admitted frame must
  be pinned (its cancellation signal governs extraction only), finish host
  cleanup, recheck cancellation, and call `commit()`. Dropping the pending
  settlement keeps the prior state, receipt, and frame intact while still
  charging attempted work to the rollout budget.
- **Refusals vs. dispatch errors:** A domain refusal still settles; match
  `Receipt::outcome()` to separate refusal from acceptance, and treat only the
  checked reason and observation as local evidence. Dispatch failures return
  `CallError` with no receipt.

## Viewport Controls (`viewport` Feature)

With `viewport` enabled, inspect the committed scene via
`adapter.session().displayed()` and stage local renderer events through
`Adapter::interact` pinned to the exact committed receipt revision. Only
controls in the committed frame with matching host bindings can dispatch; frame
capture still requires ownership of the native rollout.

## Trust Boundary

The embedding application owns transport framing, caller authentication, and
egress policy. Authorizing a local call grants no permission to transmit
receipts, observations, or frames off-host; external egress must be authorized
separately.

## Upgrading from 0.1.3 and 0.1.4

Version 0.1.4 replaced the standalone gateway plugin trait with `Adapter`, and
0.1.5 aligns `lupum-plugin` with `lupum` 0.1.5's `Environment` and `Operation`
contracts:

- Implement `lupum::Environment` and its `lupum::Operation` projection, and
  drop the removed `alloc` and `serde` feature flags.
- Replace `Adapter::select` by extracting a viewport frame and binding controls
  to native actions before creating the adapter; enabling `viewport` alone does
  not turn an ordinary selector into a display grant.
- For the gateway's 0.1.x manifest and invocation protocol, import
  `maximus::lupum_plugin` directly; 0.1.3 standalone trait implementations must
  recompile against the gateway's own trait, manifest, permit, and registration
  handle. See the
  [LUPUM 0.1.5 migration guide](https://github.com/LupumLabs/lupum/blob/main/engine/components/lupum/MIGRATION.md).

## Links and License

- API docs: [docs.rs/lupum-plugin](https://docs.rs/lupum-plugin) | Source: [LupumLabs/lupum](https://github.com/LupumLabs/lupum)
- Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
  [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
