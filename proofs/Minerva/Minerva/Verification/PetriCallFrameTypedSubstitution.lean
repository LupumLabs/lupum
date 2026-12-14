import Minerva.Verification.PetriCallFrameTyping
import Minerva.Verification.PetriCallFrameSubstitution

/-!
# Type preservation beneath actual returns

Typed substitutions reuse the checked result substitution and its existing syntax.
Type agreement preserves admission; semantic correspondence separately preserves
the complete values. Neither permits duplication of native execution authority.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

structure ResultSubstitution.Typed {source target : Nat}
    (substitution : ResultSubstitution source target) (before after : ValueContext) : Prop where
  inputs : before.inputs = after.inputs
  source_length : before.results.length = source
  target_length : after.results.length = target
  entries : ∀ index : Fin source,
    infer after (substitution.entry index).val = before.results[index.val]?

theorem ResultSubstitution.Typed.replacement {source target : Nat}
    {substitution : ResultSubstitution source target} {before after : ValueContext}
    (typed : substitution.Typed before after) (index : Nat) :
    infer after (substitution.replacement index) = before.results[index]? := by
  unfold ResultSubstitution.replacement
  split
  · exact typed.entries ⟨index, by assumption⟩
  · simp only [infer]
    rw [List.getElem?_eq_none (by have := typed.target_length; omega),
      List.getElem?_eq_none (by have := typed.source_length; omega)]

mutual
  theorem infer_substitute {source target : Nat}
      {substitution : ResultSubstitution source target} {before after : ValueContext}
      (typed : substitution.Typed before after) (value : Value) :
      infer after (substituteValue substitution value) = infer before value := by
    cases value with
    | input => simp only [substituteValue, infer, typed.inputs]
    | result index => simpa only [substituteValue, infer] using typed.replacement index
    | usize index =>
      cases index with
      | zero => simp [substituteValue, infer]
      | succ index => cases index <;> simp [substituteValue, infer]
    | equal left right => simp only [substituteValue, infer,
        infer_substitute typed left, infer_substitute typed right]
    | reference value | project value _ =>
      simp only [substituteValue, infer, infer_substitute typed value]
    | tuple values | construct _ values =>
      simp only [substituteValue, infer, inferValues_substitute typed values]
  termination_by sizeOf value

  theorem inferValues_substitute {source target : Nat}
      {substitution : ResultSubstitution source target} {before after : ValueContext}
      (typed : substitution.Typed before after) (values : List Value) :
      inferValues after (substituteValues substitution values) = inferValues before values := by
    cases values with
    | nil => simp only [substituteValues, inferValues]
    | cons value values => simp only [substituteValues, inferValues,
        infer_substitute typed value, inferValues_substitute typed values]
  termination_by sizeOf values
end

def TypedValue.substitute {source target : Nat}
    {substitution : ResultSubstitution source target} {before after : ValueContext}
    (typed : substitution.Typed before after) {type : ValueType} (value : TypedValue before type) :
    TypedValue after type :=
  ⟨substituteValue substitution value.val, (infer_substitute typed value.val).trans value.property⟩

theorem ResultSubstitution.Typed.identity (context : ValueContext) :
    (ResultSubstitution.identity context.results.length).Typed context context := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro index
  simp only [ResultSubstitution.identity, resultValue, infer]

theorem ResultSubstitution.Typed.comp {first middle last : Nat}
    {left : ResultSubstitution first middle} {right : ResultSubstitution middle last}
    {before between after : ValueContext}
    (leftTyped : left.Typed before between) (rightTyped : right.Typed between after) :
    (left.comp right).Typed before after := by
  refine ⟨leftTyped.inputs.trans rightTyped.inputs, leftTyped.source_length,
    rightTyped.target_length, ?_⟩
  intro index
  exact (infer_substitute rightTyped (left.entry index).val).trans (leftTyped.entries index)

theorem ResultSubstitution.Corresponds.typed {source target : Nat}
    {substitution : ResultSubstitution source target} {inputs : Inputs} {before after : List Datum}
    (agree : substitution.Corresponds inputs before after) :
    substitution.Typed (contextOf inputs before) (contextOf inputs after) := by
  refine ⟨rfl, by simpa [contextOf] using agree.source_length,
    by simpa [contextOf] using agree.target_length, ?_⟩
  intro index
  rw [infer_exact, agree.entries]
  simp [contextOf, List.getElem?_map]

mutual
  theorem infer_append (context : ValueContext) (later : List ValueType) (value : Value)
      (scope : inScope context.results.length value = true) :
      infer { context with results := context.results ++ later } value = infer context value := by
    cases value with
    | input => simp only [infer]
    | usize index =>
      cases index with
      | zero => simp [infer]
      | succ index => cases index <;> simp [infer]
    | result index =>
      have inside : index < context.results.length := by simpa only [inScope, decide_eq_true_eq] using scope
      simp only [infer, List.getElem?_append_left inside]
    | equal left right =>
      simp only [inScope, Bool.and_eq_true] at scope
      simp only [infer, infer_append context later left scope.1, infer_append context later right scope.2]
    | reference value | project value _ =>
      simp only [inScope] at scope
      simp only [infer, infer_append context later value scope]
    | tuple values | construct _ values =>
      simp only [inScope] at scope
      simp only [infer, inferValues_append context later values scope]
  termination_by sizeOf value

  theorem inferValues_append (context : ValueContext) (later : List ValueType) (values : List Value)
      (scope : valuesInScope context.results.length values = true) :
      inferValues { context with results := context.results ++ later } values = inferValues context values := by
    cases values with
    | nil => simp only [inferValues]
    | cons value values =>
      simp only [valuesInScope, Bool.and_eq_true] at scope
      simp only [inferValues, infer_append context later value scope.1,
        inferValues_append context later values scope.2]
  termination_by sizeOf values
end

theorem ResultSubstitution.Typed.lift {source target : Nat}
    {substitution : ResultSubstitution source target} {before after : ValueContext}
    (typed : substitution.Typed before after) (returned : ValueType) :
    substitution.lift.Typed { before with results := before.results ++ [returned] }
      { after with results := after.results ++ [returned] } := by
  refine ⟨typed.inputs, by simp [typed.source_length], by simp [typed.target_length], ?_⟩
  intro index
  simp only [ResultSubstitution.lift]
  split
  · rename_i inside
    have scope : inScope after.results.length (substitution.entry ⟨index.val, inside⟩).val = true := by
      simpa only [typed.target_length] using (substitution.entry ⟨index.val, inside⟩).property
    rw [infer_append after [returned] _ scope, typed.entries,
      List.getElem?_append_left (by have := typed.source_length; omega)]
  · have last : index.val = source := by have := index.isLt; omega
    simp only [resultValue, infer]
    rw [List.getElem?_append_right (by have := typed.target_length; omega),
      List.getElem?_append_right (by have := typed.source_length; omega)]
    simp [typed.source_length, typed.target_length, last]

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.replacement

/-- info: 'Minerva.Verification.PetriCallFrame.infer_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.infer_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.inferValues_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inferValues_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.identity

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.comp

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Corresponds.typed

/-- info: 'Minerva.Verification.PetriCallFrame.infer_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.infer_append

/-- info: 'Minerva.Verification.PetriCallFrame.inferValues_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inferValues_append

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.lift
