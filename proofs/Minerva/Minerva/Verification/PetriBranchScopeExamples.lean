import Minerva.Verification.PetriBranchScope

namespace Minerva.Verification.PetriCallFrame.BranchExamples

open _root_.Petri.CallFrame

def malformed : Frame := { values := [(1, .result 0)], live := [0, 1, 2] }

def tailCode : Code := .call "later" [] 2 (.assign 0 (.use (.constant 0)) .ret)

def earlyBranch : Code := .branch (.copy ⟨1, []⟩) tailCode tailCode

def paths : List Observation :=
  [⟨[⟨.result 0, false⟩], [⟨"later", []⟩], .usize 0⟩,
   ⟨[⟨.result 0, true⟩], [⟨"later", []⟩], .usize 0⟩]

theorem completed_scope_does_not_imply_branch_scope :
    normalize earlyBranch malformed = some paths ∧
      paths.all (observationInScope 0) = true ∧ ¬ BranchesScoped earlyBranch malformed := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [paths, observationInScope, callsInScope, valuesInScope, inScope]
  · intro valid
    have early := (valid (.result 0) malformed rfl).1
    simp [malformed, inScope] at early

theorem both_arms_checked :
    ¬ BranchesScoped (.branch (.constant 0) .ret earlyBranch) malformed := by
  intro valid
  have right := (valid (.usize 0) malformed rfl).2.2
  have early := (right (.result 0) (malformed.gated (.usize 0) true) rfl).1
  simp [malformed, Frame.gated, inScope] at early

theorem branch_scope_survives_failed_return :
    BranchesScoped (.branch (.copy ⟨1, []⟩) .ret .ret) initial ∧
      normalize (.branch (.copy ⟨1, []⟩) .ret .ret) initial = none := by
  exact ⟨branches_scoped initial_scoped _, rfl⟩

theorem gate_insertion_requires_current_scope :
    ¬ FrameScoped (initial.gated (.result 0) true) := by
  intro valid
  have inside := valid.gates ⟨.result 0, true⟩ (by simp [initial, Frame.gated])
  simp [initial, Frame.gated, inScope] at inside

end Minerva.Verification.PetriCallFrame.BranchExamples

/-- info: 'Minerva.Verification.PetriCallFrame.BranchExamples.completed_scope_does_not_imply_branch_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.BranchExamples.completed_scope_does_not_imply_branch_scope
/-- info: 'Minerva.Verification.PetriCallFrame.BranchExamples.both_arms_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.BranchExamples.both_arms_checked
/-- info: 'Minerva.Verification.PetriCallFrame.BranchExamples.branch_scope_survives_failed_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.BranchExamples.branch_scope_survives_failed_return
/-- info: 'Minerva.Verification.PetriCallFrame.BranchExamples.gate_insertion_requires_current_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.BranchExamples.gate_insertion_requires_current_scope
