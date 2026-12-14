import MinervaOrder.FutureEvidenceCallablePayloadTransport

/-!
# Executable record admission and future repacking
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples

open CategoryTheory Seeds NativeCallable

private def layout : Layout Nat 0 1 ∅ where
  names := ⟨Sum.elim Fin.elim0 Fin.val, by
    intro left right same
    cases left with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases right with
      | inl j => exact Fin.elim0 j
      | inr j => exact congrArg Sum.inr (Fin.ext same)⟩
  outside _ := by simp

private def index : CallablePair 0 1 where
  lower := .var 0
  upper := .const none
  normalized _ _ := Bool.le_true _

private def full : CallablePair 0 1 where
  lower := .const none
  upper := .const none
  normalized _ _ := le_refl _

private def future : (∅ : Finset Nat) ⟶ {0} := homOfLE (Finset.empty_subset _)

theorem root_packs_upper_input :
    (pack layout (𝟙 _) index (.const none) [true, false, true]).map (·.tag) =
      some .upperInput := by decide

theorem empty_input_refuses_nonempty :
    (pack layout (𝟙 _) index .empty [true]).isNone = true := by decide

theorem empty_list_packs_empty :
    (pack layout (𝟙 _) index .empty []).map (·.tag) = some .empty := by decide

private def record : Record layout (𝟙 _) index :=
  (pack layout (𝟙 _) index (.const none) [true, false, true]).get (by decide)

theorem growth_repackages_lower : (record.grow future).tag = .lower := by decide

theorem growth_preserves_payload :
    (record.grow future).input = .const none ∧
      (record.grow future).bits = [true, false, true] :=
  ⟨grow_input record future, grow_bits record future⟩

theorem future_indices_equal :
    (index.native layout).restrict future = (full.native layout).restrict future := by
  apply Refinement.ext
  · apply Behavior.ext
    intro endpoint later
    ext b
    have unique : b = PUnit.unit := Subsingleton.elim _ _
    subst b
    change (PUnit.unit ∈ (Formula.native (.var 0) layout).app (future ≫ later)) ↔
      PUnit.unit ∈ (Formula.native (.const none) layout).app (future ≫ later)
    rw [show future ≫ later = homOfLE (leOfHom (future ≫ later)) from Subsingleton.elim _ _,
      Formula.mem_native, Formula.mem_native]
    have present : 0 ∈ endpoint := (leOfHom later) (Finset.mem_singleton_self _)
    simp [Formula.eval, Expr.truth, constantBits, layout, present]
  · rfl

theorem future_cast_returns_actual_pack :
    pack layout future full (record.grow future).input (record.grow future).bits =
      some ((record.grow future).transport (right := full) future_indices_equal) :=
  transport_returned future_indices_equal (record.grow future)

theorem future_cast_preserves_payload :
    ((record.grow future).transport (right := full) future_indices_equal).input = .const none ∧
      ((record.grow future).transport (right := full) future_indices_equal).bits = [true, false, true] := by
  rw [transport_input, transport_bits]
  exact growth_preserves_payload

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.root_packs_upper_input' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.root_packs_upper_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.empty_input_refuses_nonempty' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.empty_input_refuses_nonempty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.empty_list_packs_empty' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.empty_list_packs_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.growth_repackages_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.growth_repackages_lower

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.growth_preserves_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.growth_preserves_payload

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_indices_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_indices_equal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_cast_returns_actual_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_cast_returns_actual_pack

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_cast_preserves_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Examples.future_cast_preserves_payload
