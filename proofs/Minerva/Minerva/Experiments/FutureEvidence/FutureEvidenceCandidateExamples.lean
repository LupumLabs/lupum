import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableCandidate
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearchBudget

/-!
# Generated constraints retain shared identities and reject inconsistent candidates
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples

open CategoryTheory Unrestricted.Callable CallablePair
open scoped Classical

def identityAnchor : CallablePair 0 0 := ⟨.empty, .const none, fun _ _ => Bool.false_le _⟩

def candidate : Candidate 2 1 2 where
  tables _ := .identity
  data _ := true
  rows := Fin.cases {0} (fun _ => {1})

def classes : Fin 5 → Fin 2 :=
  Fin.lastCases 1 (Fin.lastCases 0 (Fin.lastCases 0 (Fin.lastCases 0 (Fin.lastCases 1 Fin.elim0))))

def source : Graph 0 2 classes :=
  .snoc (.snoc (.snoc (.snoc (.snoc .empty 1 (.anchor identityAnchor))
    0 (.classValue 0)) 0 (.compose 1 0)) 0 (.join 2 0)) 1 (.meet 3 0)

def system : System 0 4 1 := candidate.system source.equations

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem system_solved : system.solve.isSome = true := by decide

def bounds : CommonBounds system := system.solve.get system_solved

theorem actual_bounds_returned : system.solve = some bounds := (Option.some_get system_solved).symm

def layout : Layout Nat 0 1 ∅ where
  names := ⟨Sum.elim Fin.elim0 Fin.val, by
    intro i j same
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j => exact congrArg Sum.inr (Fin.ext same)⟩
  outside _ := by simp

def profile : Profile system 2 1 2 := candidate.profile source.equations

def programs : Fin 5 → Program (unitDisplay Nat) 1 ∅ :=
  source.programs (fun i => (profile.callables i).program bounds layout) layout.staticOnly

theorem equations_count : system.equations.length = 12 := source.system_equations_length candidate
theorem negative_count : (distinctPairs 2).length = 1 := by decide
theorem current_count : system.current.length = 4 := by decide

theorem source_code_preserved : (source.admit candidate).programs bounds layout = programs :=
  source.admit_programs candidate bounds layout

theorem programs_decode (i : Fin 5) :
    (programs i).decode = profile.value bounds layout (classes i) :=
  source.decode_programs candidate bounds layout i

theorem source_values_alias : (programs 2).decode = (programs 3).decode := by
  rw [programs_decode, programs_decode]
  rfl

theorem source_values_distinct : (programs 2).decode ≠ (programs 4).decode := by
  intro same
  rw [programs_decode, programs_decode] at same
  exact (by decide : classes 2 ≠ classes 4) ((profile.value_eq_iff bounds layout _ _).mp same)

def endpoint : Endpoint.Graph (Fin 5) 1 2 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .empty (.input 0))
    (.app (.inter (.const {2}) (.const {3})) 0))
    (.app (.inter (.const {2}) (.const {4})) 0))
    (.app (.inter (.var 0) (.var 1)) 0)) (.app (.union (.var 0) (.var 1)) 0)

theorem source_current :
    (fun i => decide (PUnit.unit ∈
      (Unit.graphNative (profile.dataEvidence ∅) (profile.nativeRows bounds layout)
        (endpoint.mapCallables (fun n => (programs n).decode)) i).app (𝟙 ∅))) =
      (endpoint.mapCallables classes).eval profile.environment :=
  source.source_current candidate bounds layout endpoint

theorem current_outputs :
    (endpoint.mapCallables classes).eval profile.environment =
      Fin.cases true (Fin.cases true (Fin.cases false (Fin.cases false (fun _ => true)))) := by decide

def conflictingAliases : Graph 0 2 (Fin.lastCases 1 Fin.elim0) :=
  .snoc .empty 1 (.classValue 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conflicting_aliases_rejected : (candidate.system conflictingAliases.equations).solve = none := by decide

def twoTop : Candidate 2 0 0 := ⟨fun _ => .top, Fin.elim0, Fin.elim0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem distinct_top_classes_rejected : (twoTop.system (static := 0) []).solve = none := by decide

def emptyCandidate : Candidate 0 0 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem empty_candidate_accepted : (emptyCandidate.system (static := 0) []).solve.isSome = true := by decide

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.identityAnchor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.identityAnchor

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.candidate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.candidate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.classes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.classes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.system' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.system

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.system_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.system_solved

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.bounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.actual_bounds_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.actual_bounds_returned

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.layout' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.layout

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.profile' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.profile

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.equations_count' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.equations_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.negative_count' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.negative_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.current_count' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.current_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_code_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_code_preserved

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.programs_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.programs_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_values_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_values_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_values_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_values_distinct

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.endpoint

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.source_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.current_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.current_outputs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.conflictingAliases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.conflictingAliases

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.conflicting_aliases_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.conflicting_aliases_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.twoTop' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.twoTop

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.distinct_top_classes_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.distinct_top_classes_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.emptyCandidate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.emptyCandidate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.empty_candidate_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Examples.empty_candidate_accepted
