# cost-circuits lab

Standalone core Lean 4.31.0 mechanization (no Mathlib, zero `sorry`) discharging
the theorems, refutations, and uninstantiated blueprint obligations:

- `CostCircuits/Observers.lean`: H1 numeric-growth `min` refutation, Theorem O1
  finite-bank partition equivalence, Theorem O3 `max`-deletion subset
  distinguishability, 3-register ordered telescope closure (`append` + LIFO
  `popLast`), Theorem O4 integer `(1 + eps)` clipped-sum geometric bucket bound
  plus overflow-free `min(S, N * x)` guard, H2 thresholded-work bucket collision,
  and silent-saturation deletion/underbilling counterexample.
- `CostCircuits/Arithmetic.lean`: overflow-safe `ceilDiv`, complete ascending
  GCD-cancelled `binomW` (`binomW B n k = some r <-> binomSpec n k <= B`),
  descending `C(132, 132)` and raw ascending `C(2^43 + 2, 3)` `u128` overflow
  witnesses, zero-factor precheck witness, H3 per-term vs global-`u128`
  separation (`x/2 + y/2` at `U64_MAX`) plus general `< t` slack bound, and H4
  dyadic relative-error (`256x`) and spurious-refusal counterexamples.
- `CostCircuits/Cuts.lean`: Theorem C1 sequential signature monoid, full proof
  of all six `ChainDPObligations` (`dp_sound`, `dp_optimal`, `dp_failure_iff`,
  `witness_refines_dp`, `actual_work_le_peak`, `budget_characterization`),
  Theorem C3 multi-axis reachability equivalence, and Theorem C6 exact
  `exact <= hold <= lump` and `hold = lump` characterization.
- `CostCircuits/Operational.lean`: five-layer single-stage and multi-stage
  never-underbill composition plus Pattern A uniform constant gate bound.

Build and verify:

```sh
cd proofs/tools/cost-circuits && lake build
```
