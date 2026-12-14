import CostCircuits.Observers
import CostCircuits.Arithmetic
import CostCircuits.Cuts
import CostCircuits.Operational

/-!
# CostCircuits: mechanization suite

Imports and axiom-audits all four mechanization modules:
- `CostCircuits.Observers` (Theorems O1 to O4, ordered telescope, H1/H2 refutations, saturation)
- `CostCircuits.Arithmetic` (safe `ceilDiv`, complete GCD-cancelled `binomW`, H3/H4 refutations)
- `CostCircuits.Cuts` (Theorems C1 to C3, C6, and full proof of `ChainDPObligations`)
- `CostCircuits.Operational` (five-layer composition and Pattern A uniform gate bound)
-/

#print axioms CostCircuits.Observers.h1_numeric_growth_breaks_min
#print axioms CostCircuits.Observers.o1_bank_implies_stable_partition
#print axioms CostCircuits.Observers.o1_stable_partition_implies_bank
#print axioms CostCircuits.Observers.o3_max_deletion_distinguishes_all_subsets
#print axioms CostCircuits.Observers.telescope_append_and_lifo_pop_exact
#print axioms CostCircuits.Observers.bucketEstimateSafe_exact_and_no_overflow
#print axioms CostCircuits.Observers.o4_geometric_bucket_clipped_bound
#print axioms CostCircuits.Observers.h2_threshold_bucket_collision
#print axioms CostCircuits.Observers.silent_saturation_breaks_delete_and_underbills

#print axioms CostCircuits.Arithmetic.ceilDiv_sound
#print axioms CostCircuits.Arithmetic.ceilDiv_least
#print axioms CostCircuits.Arithmetic.ceilDiv_le_input
#print axioms CostCircuits.Arithmetic.naive_ceil_overflows_u64
#print axioms CostCircuits.Arithmetic.binomW_sound_and_complete
#print axioms CostCircuits.Arithmetic.descending_binom_overflows_u128
#print axioms CostCircuits.Arithmetic.raw_ascending_binom_overflows_u128
#print axioms CostCircuits.Arithmetic.zero_factor_guard_witness
#print axioms CostCircuits.Arithmetic.h3_perterm_refusal_vs_global_u128
#print axioms CostCircuits.Arithmetic.perterm_ceil_bound
#print axioms CostCircuits.Arithmetic.h4_dyadic_relative_error_blowup
#print axioms CostCircuits.Arithmetic.h4_dyadic_spurious_refusal

#print axioms CostCircuits.Cuts.sig_comp_assoc
#print axioms CostCircuits.Cuts.sig_comp_mono
#print axioms CostCircuits.Cuts.dp_sound
#print axioms CostCircuits.Cuts.dp_optimal
#print axioms CostCircuits.Cuts.dp_failure_iff
#print axioms CostCircuits.Cuts.witness_refines_dp
#print axioms CostCircuits.Cuts.actual_work_le_peak
#print axioms CostCircuits.Cuts.budget_characterization
#print axioms CostCircuits.Cuts.c3_multiaxis_feasible_iff_reach
#print axioms CostCircuits.Cuts.c6_exact_le_hold_le_lump
#print axioms CostCircuits.Cuts.c6_hold_eq_lump_iff
#print axioms CostCircuits.Cuts.c6_strict_gap_control

#print axioms CostCircuits.Operational.five_layer_stage_sound
#print axioms CostCircuits.Operational.five_layer_plan_never_underbills
#print axioms CostCircuits.Operational.pattern_a_uniform_gate_bound
