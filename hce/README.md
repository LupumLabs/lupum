# HCE

Issy's HCE is the measure of all things.
`#![no_std]`, zero-dependency protocol and exact-accumulation primitives shared
across certified mathematical engines, simulation runtimes, and interactive or
agentic hosts:

- `budget`: exact checked `u64` work metering (`WorkBudget`, `WorkUsage`,
  `WorkMeter`, `WorkCharge`, `BudgetExceeded`).
- `owner`: prepare / commit / cancel ownership protocol (`Owner`, `Prepared`)
  enforcing exclusive mutable authority, shared-reference (`&S`) preparation,
  atomic installation, and work-preserving cancellation (cooperative cancellation
  or dropping/unwinding after preparation records `cancelled`, while budget
  errors, domain rejections, or unwinding during preparation record `refused`;
  rollback and immutability guarantees require plain value states `S` free of
  interior mutability and side effects through `&S` or shared aliases).
- `verdict`: four-outcome verification vocabulary (`Certified`, `Refuted`,
  `Inconclusive`, `Refused`) separating mathematical proof/refutation from
  inconclusive evidence and resource or input refusal.
- `frame`: deterministic domain-tagged canonical binary framing
  (`FrameSink`, `FixedFrameWriter`, `FrameWriter`, `FrameReader`,
  `FixedCanonicalId`, `CanonicalId`) with cursor-preserving error semantics.
- `exact_sum`: stack-allocated Kulisch exact binary64 sum and dot-product
  superaccumulator (`ExactSum64`) with zero heap allocations, exact ordering,
  round-to-nearest-even conversion, and tight 1-ULP outward bounds.
- `simulation`: thin, concrete-first entry-point traits (`SimulationModel`,
  `CertifiedObserver`, `CancellationToken`, `Interval64`, `DiagnosticMetric`)
  for plugging deterministic physics and math engines into CAD viewports,
  reinforcement-learning rollouts, and agentic harnesses.

Dual-licensed under `MIT OR Apache-2.0`.
