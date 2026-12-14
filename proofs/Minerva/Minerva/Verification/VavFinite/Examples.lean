import Minerva.Verification.VavFinite.Construction
import Minerva.Verification.VavFinite.Api

/-! Opt-in controls for actual finite-code construction and supplied payloads.

No producer emits these values. Generated-model equations retain their physical
allocation boundary; zero fibres supply no invented payload.
-/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavFinite.Examples

private def leaf (width : Usize) : finite.Code := ⟨.Fin width⟩
private def product23 : finite.Code :=
  ⟨.Product ⟨6#usize, 3#usize, 2#usize⟩ (.Fin 2#usize) (.Fin 3#usize)⟩
private def sum23 : finite.Code :=
  ⟨.Sum ⟨5#usize, 3#usize, 2#usize⟩ (.Fin 2#usize) (.Fin 3#usize)⟩
private def product03 : finite.Code :=
  ⟨.Product ⟨0#usize, 3#usize, 2#usize⟩ (.Fin 0#usize) (.Fin 3#usize)⟩
private def sum02 : finite.Code :=
  ⟨.Sum ⟨2#usize, 3#usize, 2#usize⟩ (.Fin 0#usize) (.Fin 2#usize)⟩

private theorem product23_wf : Code.Wf product23 :=
  .product (.fin _) (.fin _) ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
private theorem sum23_wf : Code.Wf sum23 :=
  .sum (.fin _) (.fin _) ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
private theorem product03_wf : Code.Wf product03 :=
  .product (.fin _) (.fin _) ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
private theorem sum02_wf : Code.Wf sum02 :=
  .sum (.fin _) (.fin _) ⟨rfl, rfl, rfl⟩ (by decide) (by decide)

private theorem joined23 (product : Bool) :
    finite.Metrics.joined ⟨2#usize, 1#usize, 1#usize⟩ ⟨3#usize, 1#usize, 1#usize⟩
      finite.Budget.MAX product = ok (.Ok ⟨if product then 6#usize else 5#usize, 3#usize, 2#usize⟩) := by
  obtain ⟨metrics, run, width, nodes, depth⟩ := metrics_joined_ok
    ⟨2#usize, 1#usize, 1#usize⟩ ⟨3#usize, 1#usize, 1#usize⟩ finite.Budget.MAX product
    (by decide) (by decide) (by cases product <;> scalar_tac)
    (by simp only [finite.Budget.MAX, finite.MAX_NODES]; decide)
    (by simp only [finite.Budget.MAX, finite.MAX_DEPTH]; decide)
  have same : metrics = ⟨if product then 6#usize else 5#usize, 3#usize, 2#usize⟩ := by
    cases metrics
    congr 1
    · apply UScalar.eq_of_val_eq
      cases product <;> simpa using width
    · apply UScalar.eq_of_val_eq
      simpa using nodes
    · apply UScalar.eq_of_val_eq
      simpa using depth
  exact same ▸ run

/-- This is an actual constructor equation, followed by the invariant derived
from that equation and the supplied per-construction budget. -/
theorem actual_product23 :
    finite_product (leaf 2#usize) (leaf 3#usize) finite.Budget.MAX = ok (.Ok product23) ∧
      Code.Wf product23 := by
  have call : finite.Code.product (leaf 2#usize) (leaf 3#usize) finite.Budget.MAX =
      ok (.Ok product23) := by
        simp only [finite.Code.product, finite.Code.join, leaf,
          finite.Node.metrics, bind_tc_ok, joined23]
        rfl
  exact ⟨call, (product_success (fin_wf _) (fin_wf _) _ budget_max_wf call).1⟩

theorem actual_sum23 :
    finite_sum (leaf 2#usize) (leaf 3#usize) finite.Budget.MAX = ok (.Ok sum23) ∧
      Code.Wf sum23 := by
  have call : finite.Code.sum (leaf 2#usize) (leaf 3#usize) finite.Budget.MAX =
      ok (.Ok sum23) := by
        simp only [finite.Code.sum, finite.Code.join, leaf,
          finite.Node.metrics, bind_tc_ok, joined23]
        rfl
  exact ⟨call, (sum_success (fin_wf _) (fin_wf _) _ budget_max_wf call).1⟩

theorem product_last_rank :
    finite_normalize product23 (.Pair (.Index 1#usize) (.Index 2#usize)) =
      ok (.Ok ⟨6#usize, 5#usize⟩) := by
  obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes product23 product23_wf
    (.Pair (.Index 1#usize) (.Index 2#usize))
    ((⟨1, by decide⟩ : Fin 2), (⟨2, by decide⟩ : Fin 3)) (.pair (.index rfl) (.index rfl))
  have same : normal = ⟨6#usize, 5#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
  exact same ▸ run

/-- Rank is row-major: multiplying the first rank by the second width matters. -/
theorem product_rank_orientation :
    finite_normalize product23 (.Pair (.Index 0#usize) (.Index 1#usize)) =
      ok (.Ok ⟨6#usize, 1#usize⟩) ∧
    finite_normalize product23 (.Pair (.Index 1#usize) (.Index 0#usize)) =
      ok (.Ok ⟨6#usize, 3#usize⟩) := by
  constructor
  · obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes product23 product23_wf
      (.Pair (.Index 0#usize) (.Index 1#usize))
      ((⟨0, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 3)) (.pair (.index rfl) (.index rfl))
    have same : normal = ⟨6#usize, 1#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
    exact same ▸ run
  · obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes product23 product23_wf
      (.Pair (.Index 1#usize) (.Index 0#usize))
      ((⟨1, by decide⟩ : Fin 2), (⟨0, by decide⟩ : Fin 3)) (.pair (.index rfl) (.index rfl))
    have same : normal = ⟨6#usize, 3#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
    exact same ▸ run

theorem sum_right_offset :
    finite_normalize sum23 (.Right (.Index 2#usize)) = ok (.Ok ⟨5#usize, 4#usize⟩) := by
  obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes sum23 sum23_wf
    (.Right (.Index 2#usize)) (Sum.inr (⟨2, by decide⟩ : Fin 3)) (.right (.index rfl))
  have same : normal = ⟨5#usize, 4#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
  exact same ▸ run

theorem empty_left_sum :
    finite_normalize sum02 (.Right (.Index 1#usize)) = ok (.Ok ⟨2#usize, 1#usize⟩) := by
  obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes sum02 sum02_wf
    (.Right (.Index 1#usize)) (Sum.inr (⟨1, by decide⟩ : Fin 2)) (.right (.index rfl))
  have same : normal = ⟨2#usize, 1#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
  exact same ▸ run

theorem zero_product_has_no_index (rank : Usize) :
    finite_index product03 rank = ok (.Err .Index) :=
  Code.index_refusal product03 product03_wf rank (by change 0 ≤ rank.val; omega)

theorem singleton_supplied_value :
    finite_normalize (leaf 1#usize) (.Index 0#usize) = ok (.Ok ⟨1#usize, 0#usize⟩) := by
  obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes (leaf 1#usize) (fin_wf _)
    (.Index 0#usize) (⟨0, by decide⟩ : Fin 1) (.index rfl)
  have same : normal = ⟨1#usize, 0#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
  exact same ▸ run

theorem zero_budget_is_valid_but_refuses_leaf :
    finite_budget 0#usize 0#usize = ok (.Ok ⟨0#usize, 0#usize⟩) ∧
      finite_fin 0#usize ⟨0#usize, 0#usize⟩ = ok (.Err (.Limit .Nodes)) := by
  exact ⟨rfl, rfl⟩

theorem wrong_shape_refuses :
    finite_normalize (leaf 6#usize) (.Pair (.Index 1#usize) (.Index 2#usize)) =
      ok (.Err .Shape) := by
  simp only [leaf]
  rw [finite_normalize, finite.Code.normalize, finite.Node.rank]
  rfl

theorem index_outside_refuses :
    finite_normalize (leaf 6#usize) (.Index 6#usize) = ok (.Err .Index) := by
  simp only [leaf]
  rw [finite_normalize, finite.Code.normalize, finite.Node.rank]
  rfl

theorem malformed_cache_excluded :
    ¬ Code.Wf ⟨.Product ⟨0#usize, 3#usize, 2#usize⟩ (.Fin 2#usize) (.Fin 3#usize)⟩ := by
  intro wf
  cases wf with
  | product _ _ exact_metrics _ _ =>
      have width := exact_metrics.width
      change 0 = 6 at width
      omega

theorem fin6_last_rank :
    finite_normalize (leaf 6#usize) (.Index 5#usize) = ok (.Ok ⟨6#usize, 5#usize⟩) := by
  obtain ⟨normal, run, at_index⟩ := Code.normalize_realizes (leaf 6#usize) (fin_wf _)
    (.Index 5#usize) (⟨5, by decide⟩ : Fin 6) (.index rfl)
  have same : normal = ⟨6#usize, 5#usize⟩ := Normal.At.unique at_index ⟨rfl, rfl⟩
  exact same ▸ run

/-- The supplied index actually changes into a pair through the same Normal. -/
theorem fin6_to_product23 :
    finite_normalize (leaf 6#usize) (.Index 5#usize) = ok (.Ok ⟨6#usize, 5#usize⟩) ∧
    finite_decode product23 ⟨6#usize, 5#usize⟩ =
      ok (.Ok (.Pair (.Index 1#usize) (.Index 2#usize))) :=
  ⟨fin6_last_rank, Code.normalize_decode product23 product23_wf _ _ product_last_rank⟩

theorem product23_to_fin6 :
    finite_normalize product23 (.Pair (.Index 1#usize) (.Index 2#usize)) =
      ok (.Ok ⟨6#usize, 5#usize⟩) ∧
    finite_decode (leaf 6#usize) ⟨6#usize, 5#usize⟩ = ok (.Ok (.Index 5#usize)) :=
  ⟨product_last_rank, Code.normalize_decode (leaf 6#usize) (fin_wf _) _ _ fin6_last_rank⟩

theorem sum_value_decodes :
    finite_decode sum23 ⟨5#usize, 4#usize⟩ = ok (.Ok (.Right (.Index 2#usize))) :=
  Code.normalize_decode sum23 sum23_wf _ _ sum_right_offset

theorem decoded_product_bounds :
    Value.nodes (.Pair (.Index 1#usize) (.Index 2#usize)) ≤ 3 ∧
      Value.depth (.Pair (.Index 1#usize) (.Index 2#usize)) ≤ 2 :=
  Realizes.bounds (node := product23.node)
    (value := ((⟨1, by decide⟩ : Fin 2), (⟨2, by decide⟩ : Fin 3)))
    (.pair (.index rfl) (.index rfl))

theorem zero_product_decode_refuses_before_division :
    finite_decode product03 ⟨0#usize, 0#usize⟩ = ok (.Err .Index) :=
  Code.decode_index_refusal product03 product03_wf _ rfl (Nat.le_refl 0)

theorem mismatched_width_precedes_bad_rank :
    finite_decode product23 ⟨0#usize, 100#usize⟩ = ok (.Err .WidthMismatch) :=
  Code.decode_width_refusal product23 product23_wf _ (by decide)

private def maxWidth : Usize := Usize.ofNatCore Usize.max (by scalar_tac)

/-- Arithmetic refusal retains operands and precedes even a zero budget. -/
theorem overflow_before_budget_retains :
    finite_sum (leaf maxWidth) (leaf 1#usize) ⟨0#usize, 0#usize⟩ =
      ok (.Err ⟨.Overflow, leaf maxWidth, leaf 1#usize⟩) := by
  apply join_overflow (fin_wf _) (fin_wf _) _ false
  change Usize.max < Usize.max + 1
  omega

theorem node_budget_retains_operands :
    finite_product (leaf 2#usize) (leaf 3#usize) ⟨2#usize, 32#usize⟩ =
      ok (.Err ⟨.Limit .Nodes, leaf 2#usize, leaf 3#usize⟩) := by
  apply join_nodes (fin_wf _) (fin_wf _) _ true
  · change 2 * 3 ≤ Usize.max
    scalar_tac
  · decide

theorem depth_budget_retains_operands :
    finite_product (leaf 2#usize) (leaf 3#usize) ⟨3#usize, 1#usize⟩ =
      ok (.Err ⟨.Limit .Depth, leaf 2#usize, leaf 3#usize⟩) := by
  apply join_depth (fin_wf _) (fin_wf _) _ true
  · change 2 * 3 ≤ Usize.max
    scalar_tac
  · decide
  · decide

theorem actual_representation_change :
    Code.Changes (leaf 6#usize) product23 (.Index 5#usize)
      (.Pair (.Index 1#usize) (.Index 2#usize)) :=
  ⟨⟨6#usize, 5#usize⟩, fin6_to_product23⟩

theorem actual_representation_composition :
    Code.Changes (leaf 6#usize) (leaf 6#usize) (.Index 5#usize) (.Index 5#usize) := by
  exact Code.changes_comp (leaf 6#usize) (fin_wf _) product23 product23_wf
    (leaf 6#usize) (fin_wf _) rfl rfl _ _ _ actual_representation_change
    ⟨⟨6#usize, 5#usize⟩, product23_to_fin6⟩

theorem actual_representation_identity (after : finite.Value)
    (changed : Code.Changes (leaf 6#usize) (leaf 6#usize) (.Index 5#usize) after) :
    after = .Index 5#usize :=
  Code.changes_id (leaf 6#usize) (fin_wf _) _ _ changed

end Minerva.Verification.VavFinite.Examples

/-- info: 'Minerva.Verification.VavFinite.Examples.actual_product23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.actual_product23

/-- info: 'Minerva.Verification.VavFinite.Examples.actual_sum23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.actual_sum23

/-- info: 'Minerva.Verification.VavFinite.Examples.product_last_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.product_last_rank

/-- info: 'Minerva.Verification.VavFinite.Examples.product_rank_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.product_rank_orientation

/-- info: 'Minerva.Verification.VavFinite.Examples.sum_right_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.sum_right_offset

/-- info: 'Minerva.Verification.VavFinite.Examples.empty_left_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.empty_left_sum

/-- info: 'Minerva.Verification.VavFinite.Examples.zero_product_has_no_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.zero_product_has_no_index

/-- info: 'Minerva.Verification.VavFinite.Examples.singleton_supplied_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.singleton_supplied_value

/-- info: 'Minerva.Verification.VavFinite.Examples.zero_budget_is_valid_but_refuses_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.zero_budget_is_valid_but_refuses_leaf

/-- info: 'Minerva.Verification.VavFinite.Examples.wrong_shape_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.wrong_shape_refuses

/-- info: 'Minerva.Verification.VavFinite.Examples.index_outside_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.index_outside_refuses

/-- info: 'Minerva.Verification.VavFinite.Examples.malformed_cache_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.malformed_cache_excluded

/-- info: 'Minerva.Verification.VavFinite.Examples.fin6_last_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.fin6_last_rank

/-- info: 'Minerva.Verification.VavFinite.Examples.fin6_to_product23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.fin6_to_product23

/-- info: 'Minerva.Verification.VavFinite.Examples.product23_to_fin6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.product23_to_fin6

/-- info: 'Minerva.Verification.VavFinite.Examples.sum_value_decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.sum_value_decodes

/-- info: 'Minerva.Verification.VavFinite.Examples.decoded_product_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.decoded_product_bounds

/-- info: 'Minerva.Verification.VavFinite.Examples.zero_product_decode_refuses_before_division' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.zero_product_decode_refuses_before_division

/-- info: 'Minerva.Verification.VavFinite.Examples.mismatched_width_precedes_bad_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.mismatched_width_precedes_bad_rank

/-- info: 'Minerva.Verification.VavFinite.Examples.overflow_before_budget_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.overflow_before_budget_retains

/-- info: 'Minerva.Verification.VavFinite.Examples.node_budget_retains_operands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.node_budget_retains_operands

/-- info: 'Minerva.Verification.VavFinite.Examples.depth_budget_retains_operands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.depth_budget_retains_operands

/-- info: 'Minerva.Verification.VavFinite.Examples.actual_representation_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.actual_representation_change

/-- info: 'Minerva.Verification.VavFinite.Examples.actual_representation_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.actual_representation_composition

/-- info: 'Minerva.Verification.VavFinite.Examples.actual_representation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Examples.actual_representation_identity
