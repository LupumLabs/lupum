import SemanticBridge.Payload
import DependentPayload.Prefix

namespace SemanticBridge.Payload

open Aeneas Aeneas.Std dependent_payload

theorem checked_normal_iff (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize)
    (inputCode outputCode : Packet) :
    CallAt world index payload budget inputCode outputCode ↔
      encodeInput world index payload budget = inputCode ∧
        encodeModel (DependentPayload.Prefix.normalForm world index payload budget.val) = outputCode := by
  rw [← checkAt_iff]
  simp only [checkAt, Bool.and_eq_true, beq_iff_eq, DependentPayload.Prefix.pack_normal]

theorem accepted_normal_form {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {inputCode outputCode : Packet} (checked : CallAt world index payload budget inputCode outputCode) :
    encodeModel (DependentPayload.Prefix.normalForm world index payload budget.val) = outputCode :=
  ((checked_normal_iff _ _ _ _ _ _).mp checked).2

theorem accepted_not_admitted_work {world : Slice Bool} {index : Index} {payload : Payload}
    {budget remaining : Usize} {inputCode : Packet}
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Err .NotAdmitted, remaining))) :
    DependentPayload.ValidInputs world.val.length index payload ∧
      budget.val = remaining.val + DependentPayload.work index payload :=
  DependentPayload.Prefix.not_admitted_work
    (DependentPayload.Prefix.returned_normal (accepted_return checked rfl)).symm

end SemanticBridge.Payload

/-- info: 'SemanticBridge.Payload.checked_normal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.checked_normal_iff

/-- info: 'SemanticBridge.Payload.accepted_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_normal_form

/-- info: 'SemanticBridge.Payload.accepted_not_admitted_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_not_admitted_work
