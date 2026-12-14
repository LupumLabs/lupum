import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearchBudget
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientBoundsExamples

/-!
# Finite search regressions
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

theorem properInterval_search : properInterval.solve.isSome = true := by decide

theorem staticOnly_search : staticOnly.solve.isSome = true := by decide

theorem triangle_search : triangle.solve.isSome = true :=
  triangle.solve_isSome.mpr ⟨2, triangleCoefficients, triangle_realizes⟩

def emptyNegative : System 0 1 1 where
  equations := []
  negative _ := []
  current := []

theorem empty_negative_rejected : emptyNegative.solve.isNone = true := by decide

def inconsistentCurrent : System 0 1 0 where
  equations := []
  negative := Fin.elim0
  current := [(0, false), (0, true)]

theorem inconsistent_current_rejected : inconsistentCurrent.solve.isNone = true := by decide

def disjunctiveNegative : System 0 1 1 where
  equations := []
  negative _ := [⟨.var 0, .var 0⟩, ⟨.var 0, .empty⟩]
  current := [(0, false)]

theorem one_disequality_suffices : disjunctiveNegative.solve.isSome = true := by decide

theorem zero_limit_refuses_satisfiable : (properInterval.search 0).isLimited = true := by decide

theorem zero_limit_refuses_unsatisfiable : (emptyNegative.search 0).isLimited = true := by decide

theorem full_limit_finishes :
    (properInterval.search (CoefficientSearch.enumerate 0 1 2).length).isLimited = false :=
  properInterval.search_not_limited _ (le_refl _)

theorem full_limit_returns_bounds :
    (match properInterval.search 16 with | .found _ => true | _ => false) = true := by decide

theorem full_limit_proves_unsatisfiable :
    (match emptyNegative.search 8 with | .unsatisfiable _ => true | _ => false) = true := by decide

def vacuousSystem : System 0 0 0 where
  equations := []
  negative := Fin.elim0
  current := []

theorem zero_arity_solved :
    (match vacuousSystem.search 1 with | .found _ => true | _ => false) = true := by decide

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.properInterval_search

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.staticOnly_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.staticOnly_search

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.triangle_search

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.empty_negative_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.empty_negative_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.inconsistent_current_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.inconsistent_current_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.one_disequality_suffices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.one_disequality_suffices

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_limit_refuses_satisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_limit_refuses_satisfiable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_limit_refuses_unsatisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_limit_refuses_unsatisfiable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_finishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_finishes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_returns_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_returns_bounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_proves_unsatisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.full_limit_proves_unsatisfiable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_arity_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Examples.zero_arity_solved
