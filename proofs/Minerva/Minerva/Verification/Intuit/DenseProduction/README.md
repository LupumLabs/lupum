# Dense case production correspondence

This boundary proves the total behavior of the actual generated
`intuit_dense_produce_cases_extraction_root` for a valid observed presentation,
formula, admitted layout and saturated exclusion table. It reuses the existing
Rust subject, assignment, reason, receipt, limit and buffer carriers. It adds no
runtime operation or replacement semantic producer.

`DenseProduction.constructed` follows actual frontier-query, layout and saturation
returns. The returned saturation supplies `CompleteTable`; producer correctness
is derived from its loops rather than assumed. Every supplied claim, incoming
buffer content and per-call limit has a total generated outcome.

- `Covered` retains the exact saturation, claim and complete reason prefix in
  existing assignment numbering. Every reason is valid and represents its
  semantic law. The selected claim holds in every compatible completion.
- `Counterassignment` retains the first uncovered numbered assignment, saturation,
  claim and work. The producer leaves matching all-node, all-observed-world rows
  in the caller-owned reconstruction buffer. Full saturation proves
  existence of a finite compatible completion refuting the selected claim,
  agreeing with those returned rows. The bound is observed worlds plus
  `2^(atoms + explicit implications)`. This is existential semantic evidence,
  not native materialization, a completion receipt or execution authority.
- Preflight checks input limits, three cell counts and three storage capacities
  in their actual order before work or writes. Refusal returns no outcome and
  preserves every buffer. A work refusal may change active prefixes; all excess
  tails and lengths survive. Arbitrary stale contents do not affect acceptance.

`Plan`, `Targets`, `Selection` and `Scan` define an independent Nat selection and
charged-cost schedule and refine the actual generated functions. Physical target
slots retain order, duplicates, absent slots and out-of-range entries. The first
failed locality check is charged inclusively. Successful work is exact, and
admission is equivalent to preflight readiness and affordability of the schedule.
A separately derived bound is `cases * (1 + caseBound layout)`. Nat bounds may
exceed the machine word: success needs an actual representable allowance, not an
implicit guarantee that a larger machine budget exists. Retrying dirty buffers
restarts at assignment zero with a fresh allowance for the entire schedule.

The proof leaves have these responsibilities:

| Leaf | Responsibility |
| --- | --- |
| `Access` | Exact existing coverage and counterassignment getters |
| `Plan` | Finite search and exact locality/profile work |
| `Targets` | Recorded-slot search, including absent and repeated entries |
| `Preflight` | Ordered refusal and literal generated scan/finish decomposition |
| `Selection` | Conclusion-first reason selection and assignment reconstruction |
| `Meaning` | Selection versus represented semantic reasons, without completeness assumptions |
| `Scan` | First uncovered assignment, exact shared work and all buffer frames |
| `Contract` | Total root outcome, useful acceptance/retry and constructor-to-semantics composition |
| `Examples` | Empty-atom shared-reference fixture, 17-work outcomes, refusal priority, stale retry, and actual admitted construction |

`Contract` is the only new import in `Minerva.Verification.Intuit`. Examples stay
outside public aggregates. `Access` moves the two getter proofs from the retired
flat `Minerva.Verification.IntuitDenseProduction` file into this owning namespace;
the duplicate weaker refusal proof is replaced by `Preflight.root_refusal`.
There is no old-path forwarder and no Rust API or generated behavior change.

Imports name these specific leaves and existing legacy `Intuit.Dense` proofs.
The reused edge cone ends in the canonical `Intuit.Types`/`Intuit.Funs`, existing
Aeneas scalar/loop definitions and intuitionistic finite semantics. It does not
import SymbolicForcing, research modules, policy/runtime abstractions or other
verification subjects. `verify-lean.sh` checks the exact recursive inventory and
edges. `module-guard-counts.tsv` and proof hygiene cover every public theorem and
evidence-producing definition with exact foundation-only axiom guards.

From `proofs/`, run:

```sh
lake build Minerva.Verification.Intuit.DenseProduction.Contract Minerva.Verification.Intuit.DenseProduction.Examples
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva Intuit
```

The maintained [Rust reference](../../../../../../intuit/examples/dense_reference.rs)
executes both returned paths and rechecks coverage. Theorems concern the pinned generated
functions. Relating native Rust execution and ownership to those models remains
conditional on translation adequacy. Structural admission or an incomplete
exclusion table alone establishes no countercompletion theorem. `NotForced` is
nonforcing, not intuitionistic negation; refuting one universal claim does not
establish the opposite universal claim.
