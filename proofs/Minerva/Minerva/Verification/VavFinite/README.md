# Bounded finite-code correspondence

This optional owner relates the actual generated `vav::finite` functions to the
constructive, unbounded Fin/sum/product algebra in
`Minerva.Affect.DependentCode.FiniteNormalizers`. Import specific leaves; there
is no umbrella. `Examples` is an opt-in control leaf.

- `Model` gives recursive native-code/cache validity, all-subcode machine-width
  fit, hard node/depth caps, raw-value realization and normal-index validity.
- `Arithmetic` relates actual checked machine addition/multiplication to Nat,
  including their exact overflow refusals.
- `Construction` proves the actual budget and constructor contracts, exact
  cached metrics, per-call budget bounds and operand-retaining refusal.
- `Normalization` proves actual recursive rank/unrank correspondence, arbitrary
  raw-rank outer totality and Shape/Index-only rank refusal under valid caches.
- `Api` connects public generated calls to chosen normalization/decoding and
  exact raw/API roundtrips and representation-change coherence.
- `Examples` instantiates construction, representation change, row-major ranks,
  empty and singleton fibres, invalid shapes/indices/caches and bounded refusal.

A native `Code` has private fields. Its generated representation is forgeable,
so the correspondence requires `Code.Wf`: every child remains valid even below
an empty product, caches are exact, all subcode cardinalities fit `usize`, and
nodes/depth obey 193/32. `Budget.Wf` permits zero; the budget belongs to each
construction and is not stored in the code. Refused joins retain both exact
original operands. Arithmetic failure precedes node then depth budget refusal.

Payloads are supplied raw values, interpreted by `Realizes`. Successful ranking
is the chosen mathematical encoder; decoding a matching valid `Normal` returns
the chosen decoder and a structurally bounded raw value. An empty fibre has no
invented value. Equal cardinality permits representation change, not type
identity. The unbounded mathematical algebra does not imply machine admission.

The equations distinguish outer Aeneas failure/divergence from inner Rust domain
errors. Physical allocation success, native invocation/compiler adequacy and
allocator/stack cost remain outside the generated-model theorem. There is no
new producer payload operation, capture substitution, generic certificate DAG,
source-family admission, Vave receipt adapter or ownership/erasure authority.

Direct imports are exact: `Model` reads `Vav.Funs` and the pure core;
`Arithmetic` reads `Vav.Funs`; `Construction` and `Normalization` read
`Model`/`Arithmetic`; `Api` reads `Normalization`; `Examples` reads
`Construction`/`Api`. The complete local provider closure is those leaves,
the pure core, canonical `Vav.Funs`/`Vav.Types`, and `Desc.Discriminant`.
External Lean, Mathlib and Aeneas providers retain their pinned boundaries.
No public aggregate re-exports this owner or its examples.

`module-guard-counts.tsv` and `axioms.tsv` record every public declaration's
named footprint. `proofs/verify-lean.sh` checks the exact owner, direct and
transitive imports and guard inventory; Rust hygiene tests exercise positive
closure and named negative import/guard controls. The existing recursive
`Minerva.Verification.*` Lake glob and the Vav verifier build these leaves.
