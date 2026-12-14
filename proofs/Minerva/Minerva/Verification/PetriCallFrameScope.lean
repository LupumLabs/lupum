import Minerva.Verification.PetriCallFrameWeakening

/-!
# Checked local result scopes

The checked view retains the existing reflected syntax and proves that every
result reference is available. Calls are checked before adding their result;
gates and the final value use the complete result scope. The existing profile
does not retain gate positions, so this does not establish branch chronology.
This checks neither named inputs, value sorts, call signatures nor native
execution authority.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

mutual
  def inScope (size : Nat) : Value → Bool
    | .input _ | .usize _ => true
    | .result index => decide (index < size)
    | .equal left right => inScope size left && inScope size right
    | .reference value | .project value _ => inScope size value
    | .tuple values | .construct _ values => valuesInScope size values
  termination_by value => sizeOf value

  def valuesInScope (size : Nat) : List Value → Bool
    | [] => true
    | value :: values => inScope size value && valuesInScope size values
  termination_by values => sizeOf values
end

abbrev ScopedValue (size : Nat) := { value : Value // inScope size value = true }

def checkValue (size : Nat) (value : Value) : Option (ScopedValue size) :=
  if valid : inScope size value = true then some ⟨value, valid⟩ else none

theorem checkValue_exact (size : Nat) (value : Value) :
    (checkValue size value).map Subtype.val = if inScope size value then some value else none := by
  simp only [checkValue]
  split <;> simp_all

def resultValue {size : Nat} (index : Fin size) : ScopedValue size :=
  ⟨.result index.val, by simp [inScope, index.isLt]⟩

def callsInScope : Nat → List Call → Bool
  | _, [] => true
  | size, call :: calls => valuesInScope size call.arguments && callsInScope (size + 1) calls

def observationInScope (earlier : Nat) (observation : Observation) : Bool :=
  callsInScope earlier observation.calls &&
    observation.gates.all (fun gate => inScope (earlier + observation.calls.length) gate.value) &&
    inScope (earlier + observation.calls.length) observation.returned

abbrev ScopedObservation (earlier : Nat) :=
  { observation : Observation // observationInScope earlier observation = true }

def checkObservation (earlier : Nat) (observation : Observation) : Option (ScopedObservation earlier) :=
  if valid : observationInScope earlier observation = true then some ⟨observation, valid⟩ else none

theorem checkObservation_exact (earlier : Nat) (observation : Observation) :
    (checkObservation earlier observation).map Subtype.val =
      if observationInScope earlier observation then some observation else none := by
  simp only [checkObservation]
  split <;> simp_all

mutual
  theorem decode_scoped (inputs : Inputs) (results : List Datum) (value : Value) (returned : Datum)
      (actual : decode inputs results value = some returned) : inScope results.length value = true := by
    cases value with
    | input | usize => simp only [inScope]
    | result index =>
      simp only [decode] at actual
      have inside := (List.getElem?_eq_some_iff.mp actual).1
      simp [inScope, inside]
    | equal left right =>
      cases leftCall : decode inputs results left with
      | none => simp [decode, leftCall] at actual
      | some leftValue =>
        cases leftValue <;> simp [decode, leftCall] at actual
        cases rightCall : decode inputs results right with
        | none => simp [rightCall] at actual
        | some rightValue =>
          simp only [inScope, Bool.and_eq_true]
          exact
            ⟨decode_scoped inputs results left _ leftCall, decode_scoped inputs results right _ rightCall⟩
    | reference value =>
      cases decoded : decode inputs results value with
      | none => simp [decode, decoded] at actual
      | some inner => simpa only [inScope] using decode_scoped inputs results value inner decoded
    | project value field =>
      cases decoded : decode inputs results value with
      | none => simp [decode, decoded] at actual
      | some inner => simpa only [inScope] using decode_scoped inputs results value inner decoded
    | tuple values =>
      cases decoded : decodeValues inputs results values with
      | none => simp [decode, decoded] at actual
      | some inner => simpa only [inScope] using decodeValues_scoped inputs results values inner decoded
    | construct label values =>
      cases decoded : decodeValues inputs results values with
      | none => simp [decode, decoded] at actual
      | some inner => simpa only [inScope] using decodeValues_scoped inputs results values inner decoded
  termination_by sizeOf value

  theorem decodeValues_scoped (inputs : Inputs) (results : List Datum) (values : List Value)
      (returned : List Datum) (actual : decodeValues inputs results values = some returned) :
      valuesInScope results.length values = true := by
    cases values with
    | nil => simp only [valuesInScope]
    | cons value values =>
      cases decoded : decode inputs results value with
      | none => simp [decodeValues, decoded] at actual
      | some head =>
        cases decodedTail : decodeValues inputs results values with
        | none => simp [decodeValues, decoded, decodedTail] at actual
        | some tail =>
          simp only [valuesInScope, Bool.and_eq_true]
          exact
            ⟨decode_scoped inputs results value head decoded,
              decodeValues_scoped inputs results values tail decodedTail⟩
  termination_by sizeOf values
end

theorem calls_scoped (inputs : Inputs) (earlier values : List Datum) (calls : List Call)
    (actual : Calls inputs earlier calls values) : callsInScope earlier.length calls = true := by
  induction calls generalizing earlier values with
  | nil => simp only [callsInScope]
  | cons call calls ih =>
    cases values with
    | nil => cases actual
    | cons value values =>
      obtain ⟨called, rest⟩ := actual
      cases decoded : decodeValues inputs earlier call.arguments with
      | none => simp [callMeaning, decoded] at called
      | some arguments =>
        simp only [callsInScope, Bool.and_eq_true]
        exact ⟨decodeValues_scoped inputs earlier call.arguments arguments decoded, by simpa only [List.length_append, List.length_singleton] using ih _ _ rest⟩

theorem meaning_scoped {inputs : Inputs} {observation : Observation} {returned : Datum}
    (meaning : Meaning inputs observation returned) : observationInScope 0 observation = true := by
  have count := meaning.calls.length
  have calls := calls_scoped inputs [] meaning.results observation.calls meaning.calls
  have gates : ∀ gate ∈ observation.gates, inScope observation.calls.length gate.value = true := by
    intro gate member
    have actual := meaning.gates gate member
    unfold gateMeaning at actual
    obtain ⟨value, decoded, _⟩ := Option.bind_eq_some_iff.mp actual
    simpa only [count] using decode_scoped inputs meaning.results gate.value value decoded
  have result := decode_scoped inputs meaning.results observation.returned returned meaning.result
  simp only [observationInScope, Nat.zero_add, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨calls, gates⟩, count ▸ result⟩

mutual
  theorem inScope_shift (offset size : Nat) (value : Value) :
      inScope (offset + size) (shiftValue offset value) = inScope size value := by
    cases value with
    | input | usize => simp only [shiftValue, inScope]
    | result => simp [shiftValue, inScope]
    | equal left right => simp only [shiftValue, inScope,
        inScope_shift offset size left, inScope_shift offset size right]
    | reference value => simp only [shiftValue, inScope, inScope_shift offset size value]
    | project value field => simp only [shiftValue, inScope, inScope_shift offset size value]
    | tuple values => simp only [shiftValue, inScope, valuesInScope_shift offset size values]
    | construct label values => simp only [shiftValue, inScope, valuesInScope_shift offset size values]
  termination_by sizeOf value

  theorem valuesInScope_shift (offset size : Nat) (values : List Value) :
      valuesInScope (offset + size) (shiftValues offset values) = valuesInScope size values := by
    cases values with
    | nil => simp only [shiftValues, valuesInScope]
    | cons value values => simp only [shiftValues, valuesInScope,
        inScope_shift offset size value, valuesInScope_shift offset size values]
  termination_by sizeOf values
end

def shiftScopedValue (offset : Nat) {size : Nat} (value : ScopedValue size) :
    ScopedValue (offset + size) :=
  ⟨shiftValue offset value.val, by rw [inScope_shift]; exact value.property⟩

theorem callsInScope_shift (offset size : Nat) (calls : List Call) :
    callsInScope (offset + size) (calls.map (shiftCall offset)) = callsInScope size calls := by
  induction calls generalizing size with
  | nil => simp only [List.map_nil, callsInScope]
  | cons call calls ih =>
    simp only [List.map_cons, callsInScope, shiftCall, valuesInScope_shift, Nat.add_assoc, ih]

def shiftObservation (offset : Nat) (observation : Observation) : Observation :=
  { gates := observation.gates.map (fun gate => ⟨shiftValue offset gate.value, gate.some⟩)
    calls := observation.calls.map (shiftCall offset)
    returned := shiftValue offset observation.returned }

theorem observationInScope_shift (offset earlier : Nat) (observation : Observation) :
    observationInScope (offset + earlier) (shiftObservation offset observation) =
      observationInScope earlier observation := by
  simp only [observationInScope, shiftObservation, callsInScope_shift, List.length_map,
    List.all_map, Function.comp_def, Nat.add_assoc, inScope_shift]

def shiftScopedObservation (offset : Nat) {earlier : Nat}
    (observation : ScopedObservation earlier) : ScopedObservation (offset + earlier) :=
  ⟨shiftObservation offset observation.val, by rw [observationInScope_shift]; exact observation.property⟩

def checkedMeaning {inputs : Inputs} {observation : Observation} {returned : Datum}
    (meaning : Meaning inputs observation returned) : ScopedObservation 0 :=
  ⟨observation, meaning_scoped meaning⟩

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.checkValue_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.checkValue_exact
/-- info: 'Minerva.Verification.PetriCallFrame.checkObservation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.checkObservation_exact
/-- info: 'Minerva.Verification.PetriCallFrame.decode_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.decodeValues_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decodeValues_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.calls_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.calls_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.meaning_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.meaning_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.inScope_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inScope_shift
/-- info: 'Minerva.Verification.PetriCallFrame.valuesInScope_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.valuesInScope_shift
/-- info: 'Minerva.Verification.PetriCallFrame.callsInScope_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.callsInScope_shift
/-- info: 'Minerva.Verification.PetriCallFrame.observationInScope_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.observationInScope_shift
