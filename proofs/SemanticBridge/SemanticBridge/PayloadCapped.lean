import SemanticBridge.PayloadPrefix
import DependentPayload.Capped

namespace SemanticBridge.Payload

open Aeneas Aeneas.Std dependent_payload

theorem checked_capped_iff (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Usize) (within : budget.val ≤ maximum) (inputCode outputCode : Packet) :
    CallAt world index payload budget inputCode outputCode ↔
      encodeInput world index payload budget = inputCode ∧
        encodeModel (DependentPayload.Capped.erase
          (DependentPayload.Capped.normalForm world index payload ⟨budget.val, within⟩)) = outputCode := by
  rw [checked_normal_iff, DependentPayload.Capped.normal_exact]

theorem accepted_capped_normal_form {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {inputCode outputCode : Packet} (checked : CallAt world index payload budget inputCode outputCode)
    (maximum : ℕ) (within : budget.val ≤ maximum) :
    encodeModel (DependentPayload.Capped.erase
      (DependentPayload.Capped.normalForm world index payload ⟨budget.val, within⟩)) = outputCode :=
  ((checked_capped_iff maximum world index payload budget within inputCode outputCode).mp checked).2

theorem accepted_capped_return {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {inputCode : Packet} {out : core.result.Result Record PackError × Usize}
    (checked : CallAt world index payload budget inputCode (encodeReturn out))
    (maximum : ℕ) (within : budget.val ≤ maximum) :
    DependentPayload.Capped.erase (DependentPayload.Capped.normalForm world index payload ⟨budget.val, within⟩) =
      DependentPayload.observe out :=
  (DependentPayload.Capped.returned_normal within (accepted_return checked rfl)).symm

end SemanticBridge.Payload

/-- info: 'SemanticBridge.Payload.checked_capped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.checked_capped_iff

/-- info: 'SemanticBridge.Payload.accepted_capped_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_capped_normal_form

/-- info: 'SemanticBridge.Payload.accepted_capped_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_capped_return
