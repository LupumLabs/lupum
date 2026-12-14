import Minerva.Experiments.FutureEvidence.FutureEvidenceCandidateReflection

/-!
# A static anchor admits witnesses with more fresh names than the solver needs

The source witness uses two fresh names. Completeness proves acceptance by a
system with one negative clause, without exhaustively running that search.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples

open CallablePair Unrestricted.Callable

def anchor : CallablePair 1 0 := ⟨.empty, .const (some 0), fun _ _ => Bool.false_le _⟩

def pairs : Fin 2 → CallablePair 1 2 := Fin.cases (ofStatic anchor) (fun _ =>
  ⟨.empty, .union (.const (some 0)) (.union (.var 0) (.var 1)), fun _ _ => Bool.false_le _⟩)

def layout : Layout Nat 1 2 ∅ where
  names := ⟨Sum.elim (fun _ => 0) (Fin.cases 1 (fun _ => 2)), by decide⟩
  outside _ := by simp

def candidate : Candidate 2 0 0 := ⟨fun _ => .empty, Fin.elim0, Fin.elim0⟩

def classes : Fin 3 → Fin 2 := Fin.lastCases 1 (Fin.lastCases 1 (Fin.lastCases 0 Fin.elim0))

def source : Graph 1 2 classes :=
  .snoc (.snoc (.snoc .empty 0 (.anchor anchor)) 1 (.classValue 1)) 1 (.join 0 1)

theorem coefficient_witness :
    (candidate.system source.equations).Realizes (pairCoefficients pairs) := by
  constructor
  · unfold Equation.Holds
    decide
  · unfold Equation.Holds
    decide
  · decide

theorem native_witness :
    (∀ i, (source.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
      (pairs (classes i)).value layout) ∧
    Function.Injective (fun i => (pairs i).value layout) ∧
    ∀ i, (pairs i).table = candidate.tables i :=
  (source.realizes_iff candidate pairs layout).mp coefficient_witness

theorem solver_admits_two_fresh : (candidate.system source.equations).solve.isSome = true :=
  source.solve_of_native candidate pairs layout native_witness.1 native_witness.2.1 native_witness.2.2

theorem solver_fresh_count : (distinctPairs 2).length = 1 := by decide

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.anchor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.anchor

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.pairs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.pairs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.layout

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.candidate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.candidate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.classes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.classes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.source

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.coefficient_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.coefficient_witness

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.native_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.native_witness

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.solver_admits_two_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.solver_admits_two_fresh

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.solver_fresh_count' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.ReflectionExamples.solver_fresh_count
