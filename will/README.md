# will

`will` is the pure, deterministic core behind [`wills`](https://crates.io/crates/wills).
Given a pinned project manifest, its `Pin`, committed evidence `Record`s, and
observed file digests, `will` answers three questions without touching the
filesystem, spawning subprocesses, or requiring OS signal hooks:

- **Which claims does a component rely on?** Claims about the component and
  claims it declares it relies on, closed under premises.
- **What evidence checks each claim?** Each support, from pinned bytes through a
  checker (`kani`, `translation`, or `lean`) to its recorded result, with every
  assumption the chain rests on.
- **If a dependency changes, which proofs must run again?** Checks whose inputs
  change rerun; downstream checks wait on model regeneration and rerun only if
  generated files change.

`will::less` joins recorded Lean declaration graphs with the claim graph to
compute claim dependency cones, unreached declarations, and ranked `sorry`
blockers.

Because `will` has no host I/O or signal dependencies, it compiles cleanly to
`wasm32-unknown-unknown` and sandboxed environments. For on-disk workspaces,
Git staging, checker execution, repair advice, and the `wills` CLI, use
[`wills`](https://crates.io/crates/wills). For the `merciless` and `merciful`
proof-graph CLIs, see [`LupumLabs/merci`](https://github.com/LupumLabs/merci).

## Install

```sh
cargo add will
```

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
