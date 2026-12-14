import Petri.ClientCallMeaning

/-!
# Relocating a generated call frame's result binders

An earlier result prefix shifts every local result coordinate. Decoding and
generated calls retain their exact values, including returned execution owners.
This is a law of the reflected value semantics, not a transformation of Rust or
Charon instructions, a channel encoding, or a native ownership theorem.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

mutual
  def shiftValue (offset : Nat) : Value → Value
    | .input key => .input key
    | .result index => .result (offset + index)
    | .usize value => .usize value
    | .equal left right => .equal (shiftValue offset left) (shiftValue offset right)
    | .reference value => .reference (shiftValue offset value)
    | .tuple values => .tuple (shiftValues offset values)
    | .construct label values => .construct label (shiftValues offset values)
    | .project value field => .project (shiftValue offset value) field
  termination_by value => sizeOf value

  def shiftValues (offset : Nat) : List Value → List Value
    | [] => []
    | value :: values => shiftValue offset value :: shiftValues offset values
  termination_by values => sizeOf values
end

def shiftCall (offset : Nat) (call : Call) : Call :=
  { call with arguments := shiftValues offset call.arguments }

mutual
  theorem shiftValue_zero (value : Value) : shiftValue 0 value = value := by
    cases value with
    | input | usize => simp only [shiftValue]
    | result => simp [shiftValue]
    | equal left right => simp only [shiftValue, shiftValue_zero left, shiftValue_zero right]
    | reference value => simp only [shiftValue, shiftValue_zero value]
    | tuple values => simp only [shiftValue, shiftValues_zero values]
    | construct label values => simp only [shiftValue, shiftValues_zero values]
    | project value field => simp only [shiftValue, shiftValue_zero value]
  termination_by sizeOf value

  theorem shiftValues_zero (values : List Value) : shiftValues 0 values = values := by
    cases values with
    | nil => simp only [shiftValues]
    | cons value values => simp only [shiftValues, shiftValue_zero value, shiftValues_zero values]
  termination_by sizeOf values
end

mutual
  theorem shiftValue_add (first second : Nat) (value : Value) :
      shiftValue first (shiftValue second value) = shiftValue (first + second) value := by
    cases value with
    | input | usize => simp only [shiftValue]
    | result => simp [shiftValue, Nat.add_assoc]
    | equal left right => simp only [shiftValue, shiftValue_add first second left, shiftValue_add first second right]
    | reference value => simp only [shiftValue, shiftValue_add first second value]
    | tuple values => simp only [shiftValue, shiftValues_add first second values]
    | construct label values => simp only [shiftValue, shiftValues_add first second values]
    | project value field => simp only [shiftValue, shiftValue_add first second value]
  termination_by sizeOf value

  theorem shiftValues_add (first second : Nat) (values : List Value) :
      shiftValues first (shiftValues second values) = shiftValues (first + second) values := by
    cases values with
    | nil => simp only [shiftValues]
    | cons value values => simp only [shiftValues, shiftValue_add first second value, shiftValues_add first second values]
  termination_by sizeOf values
end

mutual
  theorem decode_shift (inputs : Inputs) (leading results : List Datum) (value : Value) :
      decode inputs (leading ++ results) (shiftValue leading.length value) = decode inputs results value := by
    cases value with
    | input => simp only [shiftValue, decode]
    | usize value =>
      simp only [shiftValue]
      cases value with
      | zero => simp only [decode]
      | succ value => cases value <;> simp [decode]
    | result => simp [shiftValue, decode, List.getElem?_append_right (Nat.le_add_right _ _)]
    | equal left right => simp only [shiftValue, decode, decode_shift inputs leading results left,
        decode_shift inputs leading results right]
    | reference value => simp only [shiftValue, decode, decode_shift inputs leading results value]
    | tuple values => simp only [shiftValue, decode, decodeValues_shift inputs leading results values]
    | construct label values => simp only [shiftValue, decode, decodeValues_shift inputs leading results values]
    | project value field => simp only [shiftValue, decode, decode_shift inputs leading results value]
  termination_by sizeOf value

  theorem decodeValues_shift (inputs : Inputs) (leading results : List Datum) (values : List Value) :
      decodeValues inputs (leading ++ results) (shiftValues leading.length values) =
        decodeValues inputs results values := by
    cases values with
    | nil => simp only [shiftValues, decodeValues]
    | cons value values => simp only [shiftValues, decodeValues, decode_shift inputs leading results value,
        decodeValues_shift inputs leading results values]
  termination_by sizeOf values
end

theorem callMeaning_shift (inputs : Inputs) (leading results : List Datum) (call : Call) :
    callMeaning inputs (leading ++ results) (shiftCall leading.length call) =
      callMeaning inputs results call := by
  simp only [callMeaning, shiftCall, decodeValues_shift]

/-- Each appended result remains the same complete generated return. -/
theorem calls_shift (inputs : Inputs) (leading earlier : List Datum)
    (calls : List Call) (values : List Datum) :
    Calls inputs (leading ++ earlier) (calls.map (shiftCall leading.length)) values ↔
      Calls inputs earlier calls values := by
  induction calls generalizing earlier values with
  | nil => cases values <;> rfl
  | cons call calls ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      simp only [List.map_cons, Calls, callMeaning_shift, List.append_assoc, ih]

theorem gateMeaning_shift (inputs : Inputs) (leading results : List Datum) (gate : Gate) :
    gateMeaning inputs (leading ++ results) ⟨shiftValue leading.length gate.value, gate.some⟩ ↔
      gateMeaning inputs results gate := by
  simp only [gateMeaning, decode_shift]

theorem meaning_shift {inputs : Inputs} {observation : Observation} {returned : Datum}
    (meaning : Meaning inputs observation returned) (leading : List Datum) :
    Calls inputs leading (observation.calls.map (shiftCall leading.length)) meaning.results ∧
      (∀ gate ∈ observation.gates,
        gateMeaning inputs (leading ++ meaning.results)
          ⟨shiftValue leading.length gate.value, gate.some⟩) ∧
      decode inputs (leading ++ meaning.results) (shiftValue leading.length observation.returned) =
        some returned := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.append_nil] using
      (calls_shift inputs leading [] observation.calls meaning.results).mpr meaning.calls
  · intro gate member
    exact (gateMeaning_shift inputs leading meaning.results gate).mpr (meaning.gates gate member)
  · rw [decode_shift, meaning.result]

open Aeneas Aeneas.Std
open minerva.metis.petri

/-- Every actual wrapper return admits the same relocated call and result values. -/
theorem client_return_shift (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : _root_.Petri.Client.Admitted prepared code) (source : _root_.Petri.Fusion.ValidState)
    (commit nextCommit : Bool) (owner : fusion.Execution) (report : vave.petri.Report)
    (actual : vave.petri.Prepared.run prepared source.owner commit nextCommit = Result.ok (owner, report))
    (leading : List Datum) :
    ∃ values, Calls (inputValues prepared source.owner commit nextCommit) leading
      (wrapperPaths[0].calls.map (shiftCall leading.length)) values ∧
      decode (inputValues prepared source.owner commit nextCommit) (leading ++ values)
        (shiftValue leading.length wrapperPaths[0].returned) = some (.pair (.owner owner) (.report report)) := by
  obtain ⟨target, state, ⟨run⟩, rfl, rfl⟩ :=
    _root_.Petri.Client.run_result prepared code valid source commit nextCommit owner report actual
  have relocated := meaning_shift run.wrapper_meaning leading
  exact ⟨run.wrapper_meaning.results, relocated.1, relocated.2.2⟩

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.shiftValue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.shiftValue_zero
/-- info: 'Minerva.Verification.PetriCallFrame.shiftValues_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.shiftValues_zero
/-- info: 'Minerva.Verification.PetriCallFrame.shiftValue_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.shiftValue_add
/-- info: 'Minerva.Verification.PetriCallFrame.shiftValues_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.shiftValues_add
/-- info: 'Minerva.Verification.PetriCallFrame.decode_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_shift
/-- info: 'Minerva.Verification.PetriCallFrame.decodeValues_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decodeValues_shift
/-- info: 'Minerva.Verification.PetriCallFrame.callMeaning_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.callMeaning_shift
/-- info: 'Minerva.Verification.PetriCallFrame.calls_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.calls_shift
/-- info: 'Minerva.Verification.PetriCallFrame.gateMeaning_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.gateMeaning_shift
/-- info: 'Minerva.Verification.PetriCallFrame.meaning_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.meaning_shift
/-- info: 'Minerva.Verification.PetriCallFrame.client_return_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.client_return_shift
