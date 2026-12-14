# Work-certificate and slack-bounds lab

Formalization of the entry-observation theory, pre-charge trilemma
separations, multi-ticket hold-and-settle ledger, AARA fresh-meter limits,
checked-`u64` `CostCert` refinement, and `vave` zero-slack parity specialization
on core Lean 4.31.0 (no Mathlib, no imports, isolated Lake package, zero `sorry`).

Build and verify:

```sh
cd proofs/tools/work-cert && lake build
```

## Proved theorems and counterexamples

| Theorem | anchor | Statement summary |
| --- | --- | --- |
| `entry_observation_additive` | Theorem 1 | Soundness on `E` and additive slack `<= Delta` on `T` hold iff `listSup E <= F <= listInf T + Delta`. |
| `entry_observation_ratio` | Theorem 1 | Soundness on `E` and multiplicative slack `<= alpha * t + beta` on `T` hold iff `listSup E <= F <= alpha * listInf T + beta`. |
| `supremum_minimizes_false_refusals` | Theorem 1 | Every false entry refusal under `listSup E` is also a false entry refusal under every sound estimator `F`. |
| `hidden_bit_unbounded_ratio` | H1 | For any `(alpha, beta, c)`, a hidden high-arm cost `H` defeats `F <= alpha * (c + 1) + beta`. |
| `h1_literal_counterexample_10_11` | H1 adaptation | Unseen arm costs `10` and `11` still admit `F = 11 <= 2 * 10` and additive slack `<= 1`. |
| `two_axis_nonfungible_slack` | Section 2.4 | Two outcomes `(1, H, 1)` and `(H, 1, 1)` force every sound 3-axis quote to reserve at least `H` on both axes. |
| `ragged_telescope_probe_lower_bound` | Section 5.3 | Any observer probing `< n` row headers leaves an unprobed row whose bump from `0` to `b` adds `b` unobserved work. |
| `dag_unfolding_exp`, `dag_depth_63_exact_u64_and_64_overflows` | H6 | Shared binary DAG unfolds to `2^(d + 1) - 1` visits: exact `2^64 - 1` at `d = 63` and overflow at `d = 64`. |
| `nested_loops_defeat_fixed_degree` | H5 refutation | For any fixed polynomial degree `g` and constant `C`, depth `g + 1` nested loops exceed `C * (n + 1)^g` at `n = C * 2^g + 1`. |
| `anf_dag_exact`, `topo_dag_exact` | H6 | Strict topological straight-line lowering (`Topo -> Schedule`) has exact linear instruction weight. |
| `architecture_budget_ordering` | Section 4.1 | For all valid stage sequences, `exactStep <= hold <= lump`, strictly separated by `[(1, 100), (1, 100)]` (`2 < 101 < 200`). |
| `split_distinguishable_from_unsplit` | H2 | On budget `6` (primitive `5`, heavy tail `202`), unsplit refuses unchanged while split commits the primitive. |
| `naive_refund_breaks_monotonicity` | H3 | Exposing direct refunds on `0 -> 207 -> 6` violates `used_1 <= used_2`. |
| `coupled_move_preserves_inv`, `orphaned_ticket_cannot_release` | H3 | Multi-ticket `(settled, tickets)` ledger preserves `settled + heldSum <= budget` and monotone `settled`; orphaned tickets stay encumbered or burn into `settled` and never release. |
| `aara_telescopes_single_meter` | H4 | Local potential inequalities telescope across consecutive steps on a single persistent meter. |
| `fresh_meter_replay_unbilled`, `cancellation_loop_forces_repayment` | H4 | Replaying a cut on a fresh zero-budget meter executes `L` unbilled work; state-only potential forces `d >= c` on every state-restoring cancellation retry. |
| `checked_eval_refines_nat`, `unselected_arm_overflow_isolated` | Section 5.1 | Checked `u64` straight-line certificate evaluation matches exact `Nat` evaluation with every register `<= 2^64 - 1`, and dense dispatch skips overflow in unselected arms. |
| `vave_store_words_exact` | Section 3 | Proves all four closed-form store-word equations for `vave/src/island.rs`. |
| `vave_parity_specialization_zero_slack` | Section 2.3 / `vave` | Indexing a `Plan::new` 2-entry parity table by `(p + 1) % 2 == 1` eliminates 100% of current `vave` branch slack in `O(1)` without changing `Residual`. |
