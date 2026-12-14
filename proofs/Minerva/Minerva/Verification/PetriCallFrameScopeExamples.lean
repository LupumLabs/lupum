import Minerva.Verification.PetriCallFrameScope

namespace Minerva.Verification.PetriCallFrame.ScopeExamples

open _root_.Petri.CallFrame

theorem self_reference_rejected :
    callsInScope 0 [⟨"call", [.result 0]⟩] = false := by
  simp [callsInScope, valuesInScope, inScope]

theorem forward_reference_rejected :
    callsInScope 0 [⟨"first", [.result 1]⟩, ⟨"second", []⟩] = false := by
  simp [callsInScope, valuesInScope, inScope]

theorem earlier_result_accepted :
    callsInScope 0 [⟨"first", []⟩, ⟨"second", [.result 0]⟩] = true ∧
      callsInScope 1 [⟨"call", [.result 0]⟩] = true := by
  simp [callsInScope, valuesInScope, inScope]

theorem nested_forward_reference_rejected :
    inScope 1 (.construct "pair" [.usize 0, .reference (.project (.result 1) (.tuple 0))]) = false := by
  simp [inScope, valuesInScope]

theorem scope_does_not_establish_sorts :
    inScope 0 (.equal (.usize 0) (.usize 1)) = true ∧
      decode [] [] (.equal (.usize 0) (.usize 1)) = none := by
  simp [inScope, decode]

/-- Gate positions are absent from the profile; this accepts final-range references only. -/
theorem completed_gate_scope :
    observationInScope 0 ⟨[⟨.result 0, true⟩], [⟨"call", []⟩], .result 0⟩ = true ∧
      observationInScope 0 ⟨[⟨.result 1, true⟩], [⟨"call", []⟩], .result 0⟩ = false := by
  simp [callsInScope, valuesInScope, inScope, observationInScope]

theorem generated_profiles_scoped :
    [bodyPaths, wrapperPaths, choicePaths, indexPaths, selectionPaths, selectPaths].all
      (fun paths => paths.all (observationInScope 0)) = true := by
  simp [bodyPaths, wrapperPaths, choicePaths, indexPaths, selectionPaths, selectPaths,
    bodyCalls, contentCalls, applyCall, returned, member, payload, coordinate, selectionValue,
    observationInScope, callsInScope, inScope, valuesInScope]

end Minerva.Verification.PetriCallFrame.ScopeExamples

/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.self_reference_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.self_reference_rejected
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.forward_reference_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.forward_reference_rejected
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.earlier_result_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.earlier_result_accepted
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.nested_forward_reference_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.nested_forward_reference_rejected
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.scope_does_not_establish_sorts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.scope_does_not_establish_sorts
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.completed_gate_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.completed_gate_scope
/-- info: 'Minerva.Verification.PetriCallFrame.ScopeExamples.generated_profiles_scoped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ScopeExamples.generated_profiles_scoped
