import Minerva.Verification.PetriFrameScope

/-!
# Result availability at branch points

This assertion follows successful operations in the canonical reflected code.
It checks both arms, including prefixes of paths that never return. No branch
position is inferred from the completed observation's gate list.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

/-- Every successfully reached branch operand is available in its current frame. -/
def BranchesScoped : Code → Frame → Prop
  | .ret, _ => True
  | .assign slot value code, frame =>
    ∀ next, frame.assign slot value = some next → BranchesScoped code next
  | .call label arguments destination code, frame =>
    ∀ next, frame.call label arguments destination = some next → BranchesScoped code next
  | .storage slot live code, frame => BranchesScoped code (frame.storage slot live)
  | .observe place code, frame =>
    ∀ value, frame.read place = some value → BranchesScoped code frame
  | .drop slot code, frame => frame.dropped slot = true → BranchesScoped code frame
  | .branch operand left right, frame =>
    ∀ value next, frame.operand operand = some (value, next) →
      inScope next.calls.length value = true ∧
        BranchesScoped left (next.gated value false) ∧ BranchesScoped right (next.gated value true)

theorem branches_scoped {frame : Frame} (valid : FrameScoped frame) (code : Code) :
    BranchesScoped code frame := by
  induction code generalizing frame with
  | ret => trivial
  | assign slot value code ih =>
    intro next actual
    exact ih (assign_scoped valid actual)
  | call label arguments destination code ih =>
    intro next actual
    exact ih (call_scoped valid actual)
  | storage slot live code ih => exact ih (storage_scoped valid slot live)
  | observe place code ih => intro value actual; exact ih valid
  | drop slot code ih => intro actual; exact ih valid
  | branch operand left right leftIH rightIH =>
    intro value next actual
    obtain ⟨inside, nextValid, sameCalls⟩ := operand_scoped valid actual
    have nextInside : inScope next.calls.length value = true := sameCalls.symm ▸ inside
    exact ⟨nextInside, leftIH (gated_scoped nextValid value false nextInside),
      rightIH (gated_scoped nextValid value true nextInside)⟩

theorem execution_scoped {code : Code} {frame : Frame} {observation : Observation}
    (run : Executes code frame observation) (valid : FrameScoped frame) :
    observationInScope 0 observation = true := by
  induction run with
  | ret actual => exact finish_scoped valid actual
  | assign actual next ih => exact ih (assign_scoped valid actual)
  | call actual next ih => exact ih (call_scoped valid actual)
  | storage next ih => exact ih (storage_scoped valid _ _)
  | observe actual next ih => exact ih valid
  | drop actual next ih => exact ih valid
  | none actual next ih =>
    obtain ⟨inside, nextValid, sameCalls⟩ := operand_scoped valid actual
    exact ih (gated_scoped nextValid _ false (sameCalls.symm ▸ inside))
  | some actual next ih =>
    obtain ⟨inside, nextValid, sameCalls⟩ := operand_scoped valid actual
    exact ih (gated_scoped nextValid _ true (sameCalls.symm ▸ inside))

theorem normalized_scoped {code : Code} {frame : Frame} {observations : List Observation}
    (valid : FrameScoped frame) (actual : normalize code frame = some observations) :
    ∀ observation ∈ observations, observationInScope 0 observation = true := by
  intro observation member
  exact execution_scoped ((normalize_iff code frame observations actual observation).mp member) valid

theorem inputs_scoped (values : List Value) (valid : valuesInScope 0 values = true) :
    FrameScoped (inputs values) := by
  refine ⟨?_, rfl, ?_⟩
  · intro entry member
    exact (valuesInScope_iff 0 values).mp valid entry.2 (List.of_mem_zip member).2
  · intro gate member; cases member

theorem client_branches_scoped :
    BranchesScoped Reflected.body initial ∧ BranchesScoped Reflected.wrapper initial ∧
      BranchesScoped Reflected.choose (inputs [.input "choice", .input "value"]) ∧
      BranchesScoped Reflected.index (inputs [.input "retired"]) ∧
      BranchesScoped Reflected.selection (inputs [.input "application"]) ∧
      BranchesScoped Reflected.select (inputs [.reference (.input "source"), .input "index"]) := by
  refine ⟨branches_scoped initial_scoped _, branches_scoped initial_scoped _, ?_, ?_, ?_, ?_⟩
  all_goals apply branches_scoped; apply inputs_scoped; simp [valuesInScope, inScope]

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.branches_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.branches_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.execution_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.execution_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.normalized_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.normalized_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.inputs_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inputs_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.client_branches_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.client_branches_scoped
