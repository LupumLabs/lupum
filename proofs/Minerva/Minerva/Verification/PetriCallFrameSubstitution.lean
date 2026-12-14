import Minerva.Verification.PetriFrameScope

/-!
# Substitution beneath actual result binders

Entries are checked at their destination scope. Semantic correspondence retains
complete generated values; lifting adds the same return on both sides. These
laws relocate reflected observations, not native execution authority.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

structure ResultSubstitution (source target : Nat) where
  entry : Fin source → ScopedValue target

def ResultSubstitution.replacement {source target : Nat}
    (σ : ResultSubstitution source target) (index : Nat) : Value :=
  if inside : index < source then (σ.entry ⟨index, inside⟩).val
  else .result (target + (index - source))

mutual
  def substituteValue {source target : Nat} (σ : ResultSubstitution source target) : Value → Value
    | .input key => .input key
    | .result index => σ.replacement index
    | .usize value => .usize value
    | .equal left right => .equal (substituteValue σ left) (substituteValue σ right)
    | .reference value => .reference (substituteValue σ value)
    | .tuple values => .tuple (substituteValues σ values)
    | .construct label values => .construct label (substituteValues σ values)
    | .project value field => .project (substituteValue σ value) field
  termination_by value => sizeOf value

  def substituteValues {source target : Nat} (σ : ResultSubstitution source target) : List Value → List Value
    | [] => []
    | value :: values => substituteValue σ value :: substituteValues σ values
  termination_by values => sizeOf values
end

theorem replacement_scoped {source target : Nat} (σ : ResultSubstitution source target)
    (index : Nat) : inScope target (σ.replacement index) = decide (index < source) := by
  unfold ResultSubstitution.replacement
  split
  · rename_i inside
    simpa only [inside, decide_true] using (σ.entry ⟨index, inside⟩).property
  · simp only [inScope]
    simp_all

mutual
  theorem inScope_substitute {source target : Nat} (σ : ResultSubstitution source target)
      (value : Value) : inScope target (substituteValue σ value) = inScope source value := by
    cases value with
    | input | usize => simp only [substituteValue, inScope]
    | result index => simpa only [substituteValue, inScope] using replacement_scoped σ index
    | equal left right => simp only [substituteValue, inScope,
        inScope_substitute σ left, inScope_substitute σ right]
    | reference value | project value _ => simp only [substituteValue, inScope, inScope_substitute σ value]
    | tuple values | construct _ values => simp only [substituteValue, inScope, valuesInScope_substitute σ values]
  termination_by sizeOf value

  theorem valuesInScope_substitute {source target : Nat} (σ : ResultSubstitution source target)
      (values : List Value) : valuesInScope target (substituteValues σ values) = valuesInScope source values := by
    cases values with
    | nil => simp only [substituteValues, valuesInScope]
    | cons value values => simp only [substituteValues, valuesInScope,
        inScope_substitute σ value, valuesInScope_substitute σ values]
  termination_by sizeOf values
end

def substituteScopedValue {source target : Nat} (σ : ResultSubstitution source target)
    (value : ScopedValue source) : ScopedValue target :=
  ⟨substituteValue σ value.val, by rw [inScope_substitute]; exact value.property⟩

structure ResultSubstitution.Corresponds {source target : Nat}
    (σ : ResultSubstitution source target) (inputs : Inputs) (before after : List Datum) : Prop where
  source_length : before.length = source
  target_length : after.length = target
  entries : ∀ index : Fin source, decode inputs after (σ.entry index).val = before[index.val]?

mutual
  theorem decode_substitute {source target : Nat} (σ : ResultSubstitution source target)
      {inputs : Inputs} {before after : List Datum} (agree : σ.Corresponds inputs before after)
      (value : Value) : decode inputs after (substituteValue σ value) = decode inputs before value := by
    cases value with
    | input => simp only [substituteValue, decode]
    | usize value => cases value with
      | zero => simp only [substituteValue, decode]
      | succ value => cases value <;> simp [substituteValue, decode]
    | result index =>
      simp only [substituteValue, ResultSubstitution.replacement]
      split
      · simpa only [decode] using agree.entries ⟨index, by assumption⟩
      · have unavailable : before.length ≤ index := by have := agree.source_length; omega
        have mappedUnavailable : after.length ≤ target + (index - source) := by
          have := agree.target_length
          omega
        simp only [decode, List.getElem?_eq_none unavailable, List.getElem?_eq_none mappedUnavailable]
    | equal left right => simp only [substituteValue, decode,
        decode_substitute σ agree left, decode_substitute σ agree right]
    | reference value | project value _ => simp only [substituteValue, decode, decode_substitute σ agree value]
    | tuple values | construct _ values => simp only [substituteValue, decode, decodeValues_substitute σ agree values]
  termination_by sizeOf value

  theorem decodeValues_substitute {source target : Nat} (σ : ResultSubstitution source target)
      {inputs : Inputs} {before after : List Datum} (agree : σ.Corresponds inputs before after)
      (values : List Value) : decodeValues inputs after (substituteValues σ values) =
        decodeValues inputs before values := by
    cases values with
    | nil => simp only [substituteValues, decodeValues]
    | cons value values => simp only [substituteValues, decodeValues,
        decode_substitute σ agree value, decodeValues_substitute σ agree values]
  termination_by sizeOf values
end

mutual
  theorem decode_append {inputs : Inputs} {earlier : List Datum} (later : List Datum)
      (value : Value) (scope : inScope earlier.length value = true) :
      decode inputs (earlier ++ later) value = decode inputs earlier value := by
    cases value with
    | input => simp only [decode]
    | usize value => cases value with
      | zero => simp only [decode]
      | succ value => cases value <;> simp [decode]
    | result index =>
      have inside : index < earlier.length := by simpa only [inScope, decide_eq_true_eq] using scope
      simp only [decode, List.getElem?_append_left inside]
    | equal left right =>
      simp only [inScope, Bool.and_eq_true] at scope
      simp only [decode, decode_append later left scope.1, decode_append later right scope.2]
    | reference value | project value _ =>
      simp only [inScope] at scope
      simp only [decode, decode_append later value scope]
    | tuple values | construct _ values =>
      simp only [inScope] at scope
      simp only [decode, decodeValues_append later values scope]
  termination_by sizeOf value

  theorem decodeValues_append {inputs : Inputs} {earlier : List Datum} (later : List Datum)
      (values : List Value) (scope : valuesInScope earlier.length values = true) :
      decodeValues inputs (earlier ++ later) values = decodeValues inputs earlier values := by
    cases values with
    | nil => simp only [decodeValues]
    | cons value values =>
      simp only [valuesInScope, Bool.and_eq_true] at scope
      simp only [decodeValues, decode_append later value scope.1, decodeValues_append later values scope.2]
  termination_by sizeOf values
end

def ResultSubstitution.identity (size : Nat) : ResultSubstitution size size :=
  ⟨resultValue⟩

def ResultSubstitution.comp {first middle last : Nat}
    (σ : ResultSubstitution first middle) (τ : ResultSubstitution middle last) :
    ResultSubstitution first last :=
  ⟨fun index => substituteScopedValue τ (σ.entry index)⟩

def ResultSubstitution.lift {source target : Nat} (σ : ResultSubstitution source target) :
    ResultSubstitution (source + 1) (target + 1) where
  entry index :=
    if inside : index.val < source then
      ⟨(σ.entry ⟨index.val, inside⟩).val,
        inScope_mono (by omega) _ (σ.entry ⟨index.val, inside⟩).property⟩
    else resultValue ⟨target, by omega⟩

theorem ResultSubstitution.Corresponds.identity (inputs : Inputs) (values : List Datum) :
    (ResultSubstitution.identity values.length).Corresponds inputs values values := by
  refine ⟨rfl, rfl, ?_⟩
  intro index
  simp only [ResultSubstitution.identity, resultValue, decode]

theorem ResultSubstitution.Corresponds.comp {first middle last : Nat}
    {σ : ResultSubstitution first middle} {τ : ResultSubstitution middle last}
    {inputs : Inputs} {before between after : List Datum}
    (left : σ.Corresponds inputs before between) (right : τ.Corresponds inputs between after) :
    (σ.comp τ).Corresponds inputs before after := by
  refine ⟨left.source_length, right.target_length, ?_⟩
  intro index
  exact (decode_substitute τ right (σ.entry index).val).trans (left.entries index)

theorem ResultSubstitution.Corresponds.lift {source target : Nat}
    {σ : ResultSubstitution source target} {inputs : Inputs} {before after : List Datum}
    (agree : σ.Corresponds inputs before after) (returned : Datum) :
    σ.lift.Corresponds inputs (before ++ [returned]) (after ++ [returned]) := by
  refine ⟨by simp [agree.source_length], by simp [agree.target_length], ?_⟩
  intro index
  simp only [ResultSubstitution.lift]
  split
  · rename_i inside
    have scope : inScope after.length (σ.entry ⟨index.val, inside⟩).val = true := by
      simpa only [agree.target_length] using (σ.entry ⟨index.val, inside⟩).property
    rw [decode_append [returned] _ scope, agree.entries]
    symm
    exact List.getElem?_append_left (by have := agree.source_length; omega)
  · rename_i outside
    have last : index.val = source := by have := index.isLt; omega
    simp only [resultValue, decode]
    rw [List.getElem?_append_right (by have := agree.target_length; omega),
      List.getElem?_append_right (by have := agree.source_length; omega)]
    simp [agree.source_length, agree.target_length, last]

def ResultSubstitution.call {source target : Nat} (σ : ResultSubstitution source target)
    (call : Call) : Call := { call with arguments := substituteValues σ call.arguments }

theorem callMeaning_substitute {source target : Nat} (σ : ResultSubstitution source target)
    {inputs : Inputs} {before after : List Datum} (agree : σ.Corresponds inputs before after)
    (call : Call) : callMeaning inputs after (σ.call call) = callMeaning inputs before call := by
  simp only [callMeaning, ResultSubstitution.call, decodeValues_substitute σ agree]

def ResultSubstitution.calls {source target : Nat} (σ : ResultSubstitution source target) : List Call → List Call
  | [] => []
  | call :: calls => σ.call call :: σ.lift.calls calls

theorem calls_substitute {source target : Nat} (σ : ResultSubstitution source target)
    {inputs : Inputs} {before after : List Datum} (agree : σ.Corresponds inputs before after)
    (calls : List Call) (values : List Datum) :
    Calls inputs after (σ.calls calls) values ↔ Calls inputs before calls values := by
  induction calls generalizing source target before after values with
  | nil => cases values <;> rfl
  | cons call calls ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      simp only [ResultSubstitution.calls, Calls, callMeaning_substitute σ agree]
      exact and_congr_right fun _ => ih σ.lift (agree.lift value) values

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.replacement_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.replacement_scoped

/-- info: 'Minerva.Verification.PetriCallFrame.inScope_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inScope_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.valuesInScope_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.valuesInScope_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.decode_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.decodeValues_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decodeValues_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.decode_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decode_append

/-- info: 'Minerva.Verification.PetriCallFrame.decodeValues_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.decodeValues_append

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.identity

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.comp

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.lift

/-- info: 'Minerva.Verification.PetriCallFrame.callMeaning_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.callMeaning_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.calls_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.calls_substitute
