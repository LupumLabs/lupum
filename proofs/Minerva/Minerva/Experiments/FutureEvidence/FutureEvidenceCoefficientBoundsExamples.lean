import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientBounds
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientExamples
import Mathlib.Tactic.FinCases

/-!
# The common upper tuple is necessary
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

def triangleBounds : CommonBounds triangle where
  low _ := .empty
  high _ := .const none
  middle j i := if i.val = j.val then .const none else .empty
  low_equations := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    rfl
  high_equations := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    rfl
  middle_equations := by
    intro j e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    fin_cases j <;> rfl
  low_high := by
    intro i fixed
    exact Bool.false_le _
  low_middle := by
    intro j i fixed
    exact Bool.false_le _
  middle_high := by
    intro j i fixed
    exact Bool.le_true _
  negative := by
    intro j
    fin_cases j
    · refine ⟨⟨.var 0, .var 2⟩, by simp [triangle], (Equation.not_holds_iff _ _).mpr ?_⟩
      exact ⟨Fin.elim0, Fin.elim0, by decide⟩
    · refine ⟨⟨.var 1, .var 2⟩, ?_, (Equation.not_holds_iff _ _).mpr ?_⟩
      · change _ ∈ [Equation.mk (.var 1) (.var 2)]
        exact List.mem_singleton_self _
      · exact ⟨Fin.elim0, Fin.elim0, by decide⟩
  current := by
    intro observation member
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl

theorem joining_middle_tuples_breaks_equation :
    ¬ (Equation.mk (.inter (.var 0) (.var 1)) (.var 2) : Equation 0 3).Holds
      (fun i => .union (triangleBounds.middle 0 i) (triangleBounds.middle 1 i)) := by
  apply (Equation.not_holds_iff _ _).mpr
  exact ⟨Fin.elim0, Fin.elim0, by decide⟩

theorem triangle_pair_selects_upper :
    (triangleBounds.code 2).eval Fin.elim0 (fun _ => true) = true := by
  exact triangleBounds.code_pair 2 Fin.elim0 (fun _ => true) ⟨0, 1, by decide, rfl, rfl⟩

theorem triangle_single_selects_middle (j : Fin 2) :
    (triangleBounds.code 2).eval Fin.elim0 (fun i => decide (i = j)) = false := by
  rw [CommonBounds.code_single]
  fin_cases j <;> rfl

theorem triangle_constructor_realizes : triangle.Realizes triangleBounds.code :=
  triangleBounds.realizes

def staticOnly : System 1 1 0 where
  equations := [⟨.var 0, .const (some 0)⟩]
  negative := Fin.elim0
  current := [(0, false)]

def staticOnlyBounds : CommonBounds staticOnly where
  low _ := .const (some 0)
  high _ := .const (some 0)
  middle := Fin.elim0
  low_equations := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    rfl
  high_equations := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    intro fixed input
    rfl
  middle_equations j := Fin.elim0 j
  low_high _ _ := le_refl _
  low_middle j := Fin.elim0 j
  middle_high j := Fin.elim0 j
  negative j := Fin.elim0 j
  current := by
    intro observation member
    obtain rfl := List.mem_singleton.mp member
    rfl

theorem zero_clause_constructor_keeps_static :
    (staticOnlyBounds.code 0).Equivalent (.const (some 0)) := by
  intro fixed input
  have zero : input = fun _ => false := by funext i; exact Fin.elim0 i
  rw [zero, CommonBounds.code_zero]
  rfl

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.joining_middle_tuples_breaks_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.joining_middle_tuples_breaks_equation

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_pair_selects_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_pair_selects_upper

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_single_selects_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_single_selects_middle

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_constructor_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_constructor_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_clause_constructor_keeps_static' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_clause_constructor_keeps_static

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangleBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangleBounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.staticOnlyBounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.staticOnlyBounds
