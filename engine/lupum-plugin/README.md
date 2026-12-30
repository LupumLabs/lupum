# lupum-plugin

Embed one authorized `lupum` operation as a local tool. This unreleased adapter targets editor extensions and agent harnesses. It uses `no_std` and `alloc`, forbids unsafe code and performs no I/O.

A binding gives an external name to an approved rollout. Its parameter list supplies a closed JSON object schema for discovery and invocation. The component's decoder enforces the domain contract, including nested values and numerical bounds.

The original arguments and the masked form must both match the advertised schema. The adapter rejects keys in the reserved `$serde_json::private::` namespace at every depth. Only the admitted form reaches the component.

With `viewport`, `Adapter::session` exposes accepted scenes for inspection. A bound adapter supports selection. Capture and viewport interaction require direct ownership of the native rollout.

```rust
use lupum_plugin::{Adapter, Binding, Parameter, ParameterType};
use lupum_plugin::lupum::{Component, Rollout};

fn bind<C: Component>(approved: Rollout<C>) -> Adapter<C> {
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

`Adapter::list_tools` returns a bounded, in-memory `tools/list` result. Pass the exact alias and original arguments object to `Adapter::call`. Prepare any replacement view, finish cleanup and check cancellation before calling `commit`. Dropping the pending call retains the previous state, receipt and view. Attempts still consume the rollout budget.

The embedding application owns transport framing, caller authentication and external egress policy. It must authorize any transmission independently. A local call grants no permission to send a receipt elsewhere.

## Moving from 0.1.3

Version 0.1.4 intentionally breaks the standalone Rust API. Replace `CapabilityPlugin` with `lupum::Component` for new local tools. Remove the old `alloc` and `serde` feature flags. An adapter performs no implicit registration and opens no listener.

For the gateway's existing manifest and invocation protocol, import its `lupum_plugin` module as a unit. A 0.1.3 standalone trait implementation must be recompiled against the gateway's own trait, manifest, permit and registration handle.

Licensed under MIT OR Apache-2.0.
