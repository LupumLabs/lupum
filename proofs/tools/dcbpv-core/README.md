# Unified two-context `dCBPV+` core calculus lab (`D1` to `D10`)

Formalizes a unified two-context (`Γ; Ω`) dependent Call-by-Push-Value core
calculus connecting pure Cartesian dependent values (`Γ`) with linear/affine
owned capabilities (`Ω`), four-outcome trajectory conservation, fail-atomic
3-axis work metering, representation-isomorphism double-category equivariance,
and store-trace adequacy (`Ad4`) on core Lean 4.31.0 (no Mathlib, no imports,
isolated Lake package, zero `sorry`).

Build and verify:

```sh
cd proofs/tools/dcbpv-core && lake build
```

## Hypotheses and verdicts

| ID | Hypothesis tested | Verdict | Witness or theorem |
| --- | --- | --- | --- |
| `D1` | Ordinary Cartesian CBPV thunks (`U B` in `Γ`) can safely capture owned capabilities. | **Refuted / Repaired** | `d1_cartesian_thunk_duplicates_owner` (contraction duplicates a handle and triggers stale-epoch spend); separated into `Γ` (`ValTy`, reusable `uPure`) vs `Ω` (`ResTy`: `owner`, `once`). |
| `D2` | Dependent sequencing (`dlet`) substitution works by plain base-context reindexing without returned-support lifting. | **Refuted / Repaired** | `d2_naive_base_reindex_breaks_dependent_length`; `d2_dlet_substitution_sound`, `d2_dlet_unit_left`, `d2_dlet_unit_right`, and `d2_dlet_assoc` prove exact substitution with `Subst.lift`, unit laws, and dependent associativity. |
| `D3` | Immutable committed `Receipt`s in `Γ` and exclusive `Owner`s in `Ω` can unify `vav`'s fragmented pure/owned types without forging authority. | **Proved** | `d3_receipt_in_gamma_cannot_forge_or_mutate` and `d3_receipt_reusable_owner_linear`: receipts are freely duplicated in pure guards while `Owner` threads linearly in `Ω`. |
| `D4` | `Refused` (pre-commit / budget / domain refusal) and `Faulted` (post-write partial mutation) can be collapsed into one error outcome. | **Refuted / Repaired** | `d4_collapse_refusal_and_fault_unsound`; `d4_four_outcome_accounting` proves `NoAbandon` on normal exits, explicit key stranding on faults, and meter monotonicity for every well-typed `Comp`. |
| `D5` | One-shot suspensions `Once(M; C)` in `Ω` satisfy force-only eta. | **Refuted / Repaired** | `d5_force_only_eta_refuted` (equal force, distinct discard trace tags `1` vs `2`); `d5_once_force_beta` and `d5_once_discard_beta` prove both elimination laws. |
| `D6` | Disjoint-footprint commands commute up to literal global store trace equality. | **Refuted / Repaired** | `d6_global_trace_order_breaks_literal_commutation`; `d6_frame_commutation_mod_projection` proves exact commutation on every cell state and every per-key projected trace `projectTrace k`. |
| `D7` | Canonical publication identity can include cumulative billed work while staying retry-invariant. | **Refuted / Repaired** | `d7_including_billed_breaks_retry_invariance`; `d7_zero_budget_zero_mutation` and `d7_retry_invariant_publication` prove zero-budget safety and retry-invariant publication when `billed` is excluded. |
| `D8` | Transporting signed `dCBPV+` extensions along representation isomorphisms requires Kan-fibrant cubical sets (`P_f C(Bool)`). | **Refuted / Repaired** | `d8_objectwise_powerset_loses_kan_filler` (proved generally + exhaustive `#guard` over all 256 3-cube labelings and 8 shared-edge compatibility checks); `d8_double_category_representation_equivariance`, `d8_conjugate_square`, and `d8_double_square_vcomp` construct the strict double category without Kan, Segal, or univalence. |
| `D9` | Any type-preserving denotational interpretation of `Γ; Ω` transfers operational equivalence without adequacy (`Ad4`). | **Refuted / Repaired** | `d9_trivial_erasure_model_not_adequate`; `d9_trace_adequate_denotation_sound_for_obs_equiv` proves full contextual trace adequacy across arbitrary `dlet` continuations, stores, and meters. |
| `D10` | The unified `Γ; Ω` core calculus subsumes staged `vave` cursor-parity dependent records with zero pre-commit branch slack. | **Proved** | `d10_unified_dcbpv_subsumes_staged_vave_zero_slack` embeds `vaveTwoStageDcbpv` directly in `Comp`, proves exact execution, and proves `vaveParityCert p = vaveActualTailWork (p + 1)` for all `p`. |
