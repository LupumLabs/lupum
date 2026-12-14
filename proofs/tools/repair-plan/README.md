# Repair-plan synthesis lab

Formalization of the repair-plan synthesis model, optimality theorems, and
counterexamples on core Lean 4.31.0 (no Mathlib, no imports, isolated Lake
package, zero `sorry`). All theorems are proved directly rather than left as
uninstantiated obligation fields.

Build and verify:

```sh
cd proofs/tools/repair-plan && lake build
```

## Proved theorems and counterexamples

| Theorem | anchor | Statement summary |
| --- | --- | --- |
| `knownDifferent_iff_not_inImage` | E1, E2 | Definite mismatch holds iff `h` is absent from the expected-output image over compatible worlds. |
| `knownEqual_iff_singleton` | E2 | Over nonempty worlds, definite equality holds iff the expected-output image is the singleton `{h}`. |
| `certificate_drift_sound` | E1, E2 | A current authority certificate fixing `h0` with `h ≠ h0` establishes definite mismatch. |
| `disputed_consumer_history_indistinguishable` | H2 refutation | Two histories with different latest consumer executions produce identical unordered partial snapshots. |
| `missing_member_edited_sibling` | H2 refutation | Repairing a missing generated output via its producer necessarily overwrites an edited sibling in the same family. |
| `consumer_pass_does_not_certify_lineage` | H2 refutation | Consumer verification passing on two digests does not certify generator provenance. |
| `static_plan_not_hindsight_optimal` | E3 | No fixed unconditional batch plan is both sound and hindsight-optimal across early-cutoff worlds. |
| `clique_iff_env` | S1 | A finite batch admits a common total environment iff every pair of partial pin maps is compatible. |
| `compatible_not_transitive` | S1 | Partial-function pin compatibility fails transitivity (`T1 ~ L`, `T2 ~ L`, `¬(T1 ~ T2)`). |
| `greedy_batching_violates_precedence` | S1 | Valid clique batches can violate producer-before-consumer precedence when grouped without DAG order. |
| `matching_cycle_no_two_batches`, `matching_cycle_three_mixed_batches`, `matching_cycle_isolated_needs_four` | H4 refutation, S5 | Complete `2 x 2` cross-dependency on two disjoint axes admits a size-2 compatible matching yet requires 3 mixed batches and 4 isolated batches. |
| `isolation_gap_two_x` | H4 refutation, S6 | `k` independent pairs need `k` mixed batches and at least `2k` isolated batches, refuting any universal `+1` bound. |
| `isolated_two_layer_optimal` | S6 | Uniform-domain two-layer strict write isolation attains the exact optimum `|active writer classes| + |active reader classes|`. |
| `first_check_pin_insufficient` | H5 refutation | Passing check 1's pins does not exclude a later compatible check aborting on a disjoint axis after check 1 writes. |
| `preflight_union_prevents_midbatch_pin_abort` | N2 | Validating the merged pin union `mergeConfigs cfg B` before the first write guarantees every check in `B` matches the environment. |
| `final_records_current` | N1 | Every check in a non-interfering injective sequence of successful steps remains current in the final ledger state. |
| `historic_graphs_preserved` | N4 | Monotone append-only graph retention preserves every archived passing graph across arbitrary subsequent steps. |
| `outside_demand_conflict_infeasible` | P1 | Two producers disjoint on the demanded set `{0, 2}` can still be globally infeasible via collision on undemanded `1`. |
| `disjoint_singleton_env_coupling` | P5 | Three disjoint singleton 2-option families (`K_3`) admit no single-environment choice despite independent per-family feasibility. |
| `laminar_dp_optimal` | P3 | Inclusion-forest DP (`ForestRecurrence`) gives an exact lower bound, constructs an attaining conflict-free cover when finite, and certifies infeasibility when infinite. |
