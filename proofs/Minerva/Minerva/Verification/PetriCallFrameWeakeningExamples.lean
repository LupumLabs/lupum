import Minerva.Verification.PetriCallFrameWeakening

namespace Minerva.Verification.PetriCallFrame.Examples

open _root_.Petri.CallFrame

theorem unshifted_result_captures_earlier_value :
    decode [] [.boolean true, .boolean false] (.result 0) = some (.boolean true) ∧
      decode [] [.boolean true, .boolean false] (shiftValue 1 (.result 0)) = some (.boolean false) := by
  simp [decode, shiftValue]

theorem future_result_stays_unavailable (inputs : Inputs) (leading results : List Datum)
    (index : Nat) (outside : results.length ≤ index) :
    decode inputs (leading ++ results) (shiftValue leading.length (.result index)) = none := by
  rw [decode_shift]
  exact decode_unreturned inputs results index outside

theorem returned_owner_is_preserved (inputs : Inputs) (leading : List Datum)
    (owner : minerva.metis.petri.fusion.Execution) (record : minerva.metis.petri.fusion.Record) :
    decode inputs (leading ++ [.pair (.owner owner) (.record record)])
      (shiftValue leading.length (.project (.result 0) (.tuple 0))) = some (.owner owner) := by
  rw [decode_shift]
  simp [decode, projectDatum]

end Minerva.Verification.PetriCallFrame.Examples

/-- info: 'Minerva.Verification.PetriCallFrame.Examples.unshifted_result_captures_earlier_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.Examples.unshifted_result_captures_earlier_value
/-- info: 'Minerva.Verification.PetriCallFrame.Examples.future_result_stays_unavailable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.Examples.future_result_stays_unavailable
/-- info: 'Minerva.Verification.PetriCallFrame.Examples.returned_owner_is_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.Examples.returned_owner_is_preserved
