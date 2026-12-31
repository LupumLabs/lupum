# helly

Bounded agreement certificates for immutable partial assignments. `helly` is `#![no_std]`, allocation-free, forbids `unsafe`, and has zero runtime dependencies.

## Overview

A `Binding` constrains a key to a single value. A family of bindings agrees when every pair with equal keys also has equal values, in which case their union extends to a joint partial assignment. Equivalently, the sets of total assignments extending these constraints satisfy the **2-Helly property**: pairwise consistency suffices for a common extension.

```rust
use helly::{Binding, Outcome, check};

let bindings = [Binding::new(7u64, 20u64), Binding::new(7, 20)];
let report = check(&bindings, 1);

match report.outcome {
    Outcome::Agreement(evidence) => assert_eq!(evidence.bindings().len(), 2),
    Outcome::Conflict(conflict) => panic!("conflict at {:?}", conflict.positions()),
    Outcome::Exhausted => panic!("more pair inspections required"),
}
assert_eq!(report.remaining, 0);
```

## Semantics and Resource Accounting

- **Order and budget:** `check` scans unordered position pairs in lexicographic order and spends one budget unit before each inspected pair, including a conflicting pair.
- **Outcomes:**
  - `Outcome::Agreement(evidence)` certifies that every overlapping pair in the borrowed slice agrees.
  - `Outcome::Conflict(conflict)` reports the first conflicting pair `(left, right)` without requiring `Debug` or formatting keys/values.
  - `Outcome::Exhausted` is an inconclusive resource refusal when the inspection allowance runs out before a decision is reached.
- **Complexity:** Empty and singleton slices succeed at zero cost. A slice of length `n` needs at most `n(n - 1) / 2` pair inspections and constant auxiliary space; the implementation never computes `n(n - 1) / 2` in machine arithmetic.
- **Equality contract:** Certificates borrow the checked slice and cannot be forged directly. They rely on lawful, stable `Eq` implementations (consistent `eq` and `ne`, with no interior mutation changing equality during the borrow). The budget bounds pair inspections, not the cost or termination of arbitrary `Eq` implementations.

## Verification

In the [Lupum](https://github.com/LupumLabs/lupum) repository:

- `Minerva.Order.PartialAssignment` proves joint extension and the 2-Helly theorem for indexed partial assignments independently of generated Rust code.
- `Minerva.Verification.Helly.Checker` (together with `Array` and `Dot`) verifies the Charon/Aeneas Lean 4 translation of `helly/src/assignment.rs`, proving that agreement yields a joint extension, conflict excludes one, and exhaustion returns zero remaining budget.

## License

Dual-licensed under [MIT](https://github.com/LupumLabs/lupum/blob/main/helly/LICENSE-MIT) or [Apache-2.0](https://github.com/LupumLabs/lupum/blob/main/helly/LICENSE-APACHE), at your option.
