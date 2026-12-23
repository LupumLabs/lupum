# lupe

`lupe` is LUPUM's pre-commit metered step executor (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It checks cooperative cancellation, validates block work signatures, and bills logical work budgets before a model turn, tool call, or verifier step is allowed to run.

## What It Provides

- **Pre-commit work metering (`LupeExecutor`, `WorkBudget`):** Charges `hce::WorkMeter` deterministically before any side effects occur, refusing steps that would exceed the remaining budget.
- **Cooperative cancellation (`hce::CancellationToken`):** Stops pending execution cleanly before dispatch without leaving partial state behind.
- **Checked block signatures (`ExecutionStep::block_signature`, `hce::BlockSignature`):** Composes whole-plan work deltas and peak reservations against `WorkBudget` upfront (leaving chat/tool payload and routing validation to the enclosing host).

## Install

```toml
[dependencies]
lupe = "0.1.3"
```

## Quick Example

`lupe` gates whether each step may execute while the caller performs the actual work. The required `hce` and `loup` types are re-exported from `lupe`:

```rust
use lupe::{
    AdmitOutcome, ExecutionStep, LupeExecutor,
    hce::{NeverCancelled, Verdict, WorkBudget},
    loup::ValidatedName,
};

let step = |read_words| ExecutionStep::ToolCall {
    tool: ValidatedName::new("cargo-check").unwrap(),
    input: String::from("{}"),
    read_words,
    peak_work: 0,
};

// Budget: 15 read words, 10 rounds, 10 actions.
let budget = WorkBudget::new(15, 10, 10);
let mut run = LupeExecutor::new(vec![step(10), step(10)], budget, 8).unwrap();

while let AdmitOutcome::Ready { step_index, .. } = run.admit_next(&NeverCancelled).unwrap() {
    // Execute the admitted step, then record its outcome.
    run.complete_step(step_index, Verdict::Certified(()), "ok").unwrap();
}

// The second step needs 10 read words with only 5 remaining, so it is refused.
assert_eq!(run.receipts().len(), 1);
assert!(matches!(
    run.admit_next(&NeverCancelled),
    Ok(AdmitOutcome::BudgetRefused { .. })
));
```

## Documentation & Ecosystem

- API reference: [docs.rs/lupe](https://docs.rs/lupe)
- Gateway, CLI, monitor, and Python (`lupum.lupe`) / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
