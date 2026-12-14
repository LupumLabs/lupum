# `cut-algebra`: Core Lean 4.31.0 Lab (Realizable Cut Gadgets, Mixed Signatures, Series-Parallel DP, and Certifying Duals)

Standalone core Lean 4.31.0 formalization (zero Mathlib, zero external imports,
zero `sorryAx`) directly resolving the `HOLD` left (`H5`) and testing
hypotheses `H1` through `H4`.

## Build

```sh
cd proofs/tools/cut-algebra && lake build
```

## Key Results

1. **Realizable-Gadget Hardness Closing `H5` / `H1` (`m1_*`)**:
   - Models concrete two-step staged dependent blocks `(postBitRevealsCheap, worstCaseWork = a_i, liveVecBytes = a_i)` whose exact checked cost circuits generate `(workSlack = a_i, resBytes = 0)` when merged and `(workSlack = 0, resBytes = a_i)` when split-cut.
   - `m1_partition_iff_realizable_two_axis_cuts`: proves exact Karp equivalence between `PARTITION(a_1, ..., a_n)` and 2-axis cut feasibility `(totalWorkSlack <= T ∧ totalResBytes <= T)` on this 100% program-realizable monotone gadget.
2. **Mixed Consumable-Additive & Reusable-Peak Bi-Monoid (`m2_*`, `m3_*`, `m4_*`)**:
   - `m2_naive_peak_sum_overbills_and_plain_max_underbills`: proves naive sum over-bills when `bridge = 0` while plain `max` is unsound when `bridge > 0`.
   - `m2_hold_settle_reduces_work_not_live_mem_peak`: proves `HoldSettle` reduces additive encumbered peak without reducing reusable live memory across an uncut boundary.
   - `m3_once_linear_max_dominates_and_beats_sum`: proves affine `Once(M; C)` takes `max(sig M, sig C)`, strictly beating additive sum.
   - `m4_frame_interleaved_peak_strictly_exceeds_sequential`: proves interleaved `frame` peak `p1 + p2` strictly exceeds sequential `max p1 p2` whenever `p1 > 0 ∧ p2 > 0`.
   - `m4_mix_seq_assoc`: proves associativity of mixed `(net, workPeak)` sequential composition.
3. **Series-Parallel Staged Tree DP & Greedy Failure (`m5_*`, `m6_*` / `H2`, `H4`)**:
   - `m5_greedy_cut_arbitrarily_suboptimal`: proves greedy earliest-fit cut selection suffers unbounded `M`-to-1 slack blowup against exact DP.
   - `m6_sp_dp_sound_and_optimal`: proves soundness and exact optimality of bottom-up series-parallel tree DP over `leaf`, `seq`, `branch`, and `frame` with rollback-atomicity barriers (`atomic = true` forbids `SplitCut`).
4. **Certifying Integer Lagrangian Dual Verifier (`m7_*`)**:
   - `m7_lagrangian_weak_duality`: proves integer Lagrangian weak duality (`dualLowerBound <= feasiblePrimal`) in `O(m)` verifier steps without floating point, enabling untrusted search + tiny verified optimality-gap checker.
