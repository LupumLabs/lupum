import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairConstraints
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairOperations
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearchBudget

/-!
# Actual solved coefficients construct distinct callable programs
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples

open Unrestricted.Callable

def leftRef : Ref 2 := ⟨0, 1⟩
def rightRef : Ref 2 := ⟨0, 0⟩

def separation : System 0 2 1 where
  equations := [leftRef.normalization, rightRef.normalization]
  negative _ := leftRef.equalities rightRef
  current := leftRef.observations .empty ++ rightRef.observations .empty

def left : Admitted separation := ⟨leftRef, by simp [separation]⟩
def right : Admitted separation := ⟨rightRef, by simp [separation]⟩

theorem separation_solved : separation.solve.isSome = true := by decide

def solvedBounds : CommonBounds separation := separation.solve.get separation_solved

theorem bounds_returned : separation.solve = some solvedBounds :=
  (Option.some_get separation_solved).symm

def layout : Layout Nat 0 1 ∅ where
  names := ⟨Sum.elim Fin.elim0 Fin.val, by
    intro left right same
    cases left with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases right with
      | inl j => exact Fin.elim0 j
      | inr j => exact congrArg Sum.inr (Fin.ext same)⟩
  outside _ := by simp

theorem emitted_programs_differ :
    (left.program solvedBounds layout).decode ≠ (right.program solvedBounds layout).decode :=
  left.value_ne right solvedBounds layout 0 rfl

theorem left_current_empty : Unit.current (left.value solvedBounds layout) = Table.empty.apply := by
  apply left.current_table solvedBounds layout .empty
  intro observation member
  exact List.mem_append_left _ member

theorem right_current_empty : Unit.current (right.value solvedBounds layout) = Table.empty.apply := by
  apply right.current_table solvedBounds layout .empty
  intro observation member
  exact List.mem_append_right _ member

theorem same_table_does_not_identify :
    Unit.current (left.value solvedBounds layout) = Unit.current (right.value solvedBounds layout) ∧
      left.value solvedBounds layout ≠ right.value solvedBounds layout := by
  exact ⟨left_current_empty.trans right_current_empty.symm, emitted_programs_differ⟩

theorem shared_lower_equal : (solvedBounds.code leftRef.lower).Equivalent
    (solvedBounds.code rightRef.lower) := fun _ _ => rfl

def aliasedRef : Ref 1 := ⟨0, 0⟩

def impossibleIdentity : System 0 1 0 where
  equations := [aliasedRef.normalization]
  negative := Fin.elim0
  current := aliasedRef.observations .identity

theorem aliased_identity_rejected : impossibleIdentity.solve.isNone = true := by decide

theorem zero_limit_refuses : (separation.search 0).isLimited = true := by decide

theorem adequate_limit_returns :
    (match separation.search 64 with | .found _ => true | _ => false) = true := by decide

theorem composition_uses_actual_programs :
    (((left.pair solvedBounds).compose (right.pair solvedBounds)).program layout).decode =
      Program.decode ((left.program solvedBounds layout).substitute
        (fun _ => right.program solvedBounds layout)) :=
  decode_composed_program (left.pair solvedBounds) (right.pair solvedBounds) layout

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.left

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.right

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.separation_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.separation_solved

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.solvedBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.solvedBounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.bounds_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.bounds_returned

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.layout' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.layout

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.emitted_programs_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.emitted_programs_differ

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.left_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.left_current_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.right_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.right_current_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.same_table_does_not_identify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.same_table_does_not_identify

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.shared_lower_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.shared_lower_equal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.aliased_identity_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.aliased_identity_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.zero_limit_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.zero_limit_refuses

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.adequate_limit_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.adequate_limit_returns

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.composition_uses_actual_programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Examples.composition_uses_actual_programs
