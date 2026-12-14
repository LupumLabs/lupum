# lupe

`#![no_std]` + `alloc` pre-commit metered executor kernel for `lupum`.

Enforces cooperative cancellation (`hce::CancellationToken`), checked block
signatures (`hce::BlockSignature`), and atomic pre-commit work billing
(`hce::WorkMeter`) before any model turn, tool call, or verifier step runs.

`lupe` establishes the clean executor boundary intended to eventually supersede
the unpublished `vave` crate once its extracted Lean/Petri namespace migrates.
